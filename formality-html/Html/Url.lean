-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Percent
public import Url.LocalPath

public section
@[expose] section
/-
# `Html.Url` — the type that makes `javascript:` unspeakable

`href` and `src` are the contexts where **character escaping is irrelevant and
the scheme is everything**. `javascript:alert(1)` contains no `<`, no `>`, no
quote and no `&`; a perfect escaper passes it through unchanged and the page is
owned. So the defence cannot be a function over strings — it has to be a type
whose values cannot *express* the attack.

`Url` has four constructors and none of them lets a caller state a scheme.
The caller picks a shape; the scheme is a consequence of the shape.

There is no `Url.unsafeRaw`. That is the whole design: an escape hatch here
would make every theorem in `Html.Theory` conditional on nobody using it, which
is a convention, which is what this project deletes.

## THE BUG FOUND IN THE PREDECESSOR — READ THIS

The renderer this package replaced states theorem `url_scheme`:

    startsWith u.toString "/" ∨ startsWith u.toString "https://"
      ∨ startsWith u.toString "mailto:"

and its docstring claims "none renders as a scheme-relative `//host` URL".
**The theorem does not say that.** `startsWith "//evil.com" "/"` is `true` —
`"/"` is a prefix of `"//evil.com"` — so the first disjunct is satisfied by
exactly the attack the docstring says it excludes. The theorem is true, is
kernel-checked, and would keep holding if `percentEncodePath`'s empty-segment
filter were deleted tomorrow.

TheoDD-comment-required: regression theorem added — `Url.toString_no_scheme_relative`
  states the property the old docstring only claimed: the second character of a
  `.path` render is never `/`. It fails under mutation (checked: deleting the
  `filter (!·.isEmpty)` in `percentEncodePath` breaks the proof, not merely a
  test). The weak `url_scheme` is kept as `toString_scheme_shape` with its
  weakness documented in place, because it is still the right statement for the
  `https`/`mailto` arms — it was only vacuous for `path`.

The general lesson, which is the CLAUDE.md one restated: **a prefix test with a
one-character prefix constrains one character.** If the property you mean is
about the second character, say so about the second character.

## RFCs THAT DO APPLY HERE

Unlike HTML itself (a Living Standard — see `Html.Escape`'s header), URLs *do*
have frozen documents, and this module cites them honestly:

  * **RFC 3986 §2.3** — the unreserved set `A-Za-z0-9-._~`, which is what
    `percentEncode` passes through untouched.
  * **RFC 3986 §4.2** — "relative reference", which is where the
    scheme-relative `//authority` form comes from. This is the form the bug
    above was about.
  * **RFC 2397** — `data:` URLs. Deliberately NOT expressible: `data:text/html`
    is a same-origin script vector in several browsers' history.

What this module does *not* claim is to be an RFC 3986 parser. It is a
*constructor* — it builds URLs that are valid by construction rather than
validating ones handed to it. Its percent-encoding is formality-rfc3986's
(below); the parser is there too (`Rfc3986.UriReference.parse?`), and a
constructor taking a parsed URI should take its output rather than re-derive
the grammar.
-/

namespace Html

/-! ## Percent-encoding (RFC 3986 §2.3, §2.5)

formality-rfc3986's (the standards ladder's RFC 3986 rung): `isUnreserved` is
§2.3's unreserved set, `hexDigit` an upper-case hex digit (§2.1, *"URI
producers and normalizers should use uppercase hexadecimal digits"*), and
`percentEncode` is `Rfc3986.Percent.encodeText` — §2.5, UTF-8 first, then
every octet that is not an unreserved character as its triplet. This module
used to carry its own copies; they were deleted on 2026-10-30, so the tree has
one percent codec. -/

export Rfc3986.Percent (isUnreserved hexDigit)

/-- Percent-encode a string for a URL path or query component.

Unreserved characters (RFC 3986 §2.3) pass through; **everything else** —
including `:`, `/`, `?`, `#` and every byte of a non-ASCII character's UTF-8
encoding — becomes `%XX`. Encoding the UTF-8 *bytes* rather than the code point
is required by RFC 3986 §2.5.

Note this is deliberately more aggressive than a spec-minimal encoder. It
encodes `:` too, which is what stops a path from being reread as a scheme. -/
def percentEncode (s : String) : String := Rfc3986.Percent.encodeText s

/-- Join already-encoded segments with `/`.

**Why this is a hand-written structural recursion and not `String.intercalate`.**
`String.intercalate` is defined via a `private` helper `String.intercalate.go`,
which is inaccessible from another module — so a proof about the first
character of its output cannot proceed by `simp`/`unfold` at all. The goal
reduces to `String.intercalate.go✝ a "/" as = ...` and stops there.

That is not a reason to abandon the property; it is a reason to define the
function so the property is statable. This version is a two-case structural
recursion whose equation lemmas are ordinary and whose head character is
visible: `joinSlash (s :: rest)` begins with `s`, full stop.

This is the CLAUDE.md rule in practice — *provability beats brevity*. The
stdlib one-liner was shorter and made the theorem unreachable. -/
def joinSlash : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ "/" ++ joinSlash rest

/-- Percent-encode a path: split on `/`, encode each segment, **drop the empty
ones**, rejoin with `/`.

**Dropping empty segments is the security property, not tidiness.** An empty
segment is exactly what produces a doubled slash, and a doubled slash at the
front of an `href` is an RFC 3986 §4.2 network-path reference that a browser
resolves against `https://evil.com` — a cross-origin navigation from a value
the author believed was a same-origin path. Filtering them means
`Url.path "//evil.com"` renders `/evil.com`.

`Html.Theory.toString_no_scheme_relative` is the theorem, and it is the one the
predecessor's `url_scheme` failed to state.

**ORDER MATTERS, AND IT IS THE PROVABILITY THAT DECIDES IT.** The obvious
spelling filters the *raw* segments and then encodes
(`(splitOn "/").filter (...) |>.map percentEncode`), which is what this
function said until the theorem was actually attempted. Both orders compute the
same string — differentially checked on eighteen inputs including `"//"`,
`"a//b"`, `"///"` and `" / "` — but only this one makes
`toString_no_scheme_relative` provable.

The reason is precise. `joinSlash` can only emit a leading `/` if its FIRST
segment is empty, so the theorem needs "every joined segment is non-empty".
Filter-then-encode makes that a claim about `percentEncode`: *a non-empty
string encodes to a non-empty string*. That is true, but proving it means
reaching inside `String.toUTF8`, and Lean 4.33 has no lemma saying a character's
UTF-8 encoding is non-empty — `utf8Encode` is opaque to the logic. The proof
stalls on a fact about Unicode that the standard library declines to state.

Encode-then-filter makes the same claim a property of `List.filter`: every
element surviving `filter (!·.isEmpty)` is non-empty, by `List.mem_filter`.
Nothing about `percentEncode` is needed at all.

So a change that alters no output moved the proof obligation from an
unreachable fact about UTF-8 onto a one-line fact about `filter`. That is the
same move `joinSlash` makes against `String.intercalate` just above, and it is
worth naming as a pattern: **when a proof stalls, look for the arrangement of
the same computation whose obligation lands on a datatype you have lemmas for.**

Side effects, stated here rather than discovered later: `a//b` collapses to
`a/b`, and a trailing slash is dropped.

**The segments come from `pathSegments`** (2026-11-13): the same
split, as `List.splitOn` on the characters rather than `String.splitOn`. Same
output (differentially checked on eighteen inputs, `Html.Test.Site`), but
`String.splitOn` is the legacy position-walking loop, about which nothing is
proved, while `List.splitOn` has `List.splitOn_intercalate`. That lemma is
what proves a site's asset links render exactly as the paths its routes are
registered at (`Html.Asset.href_toString`), for every asset rather than for
the ones a test tried. (It does NOT make `Url.toString` kernel-reducible in a
`module`: `List.splitOn` and the UTF-8 encoder are not exposed by core.) -/
def pathSegments (s : String) : List String := (s.toList.splitOn '/').map String.ofList

def percentEncodePath (s : String) : String :=
  joinSlash (((pathSegments s).map percentEncode).filter (fun seg => !seg.isEmpty))

/-! ## The type -/

/-- A query string: `k=v&k=v`, every key and value percent-encoded by
`percentEncode`, so a value can never contribute a `&`, `=`, `#` or `/` of its
own. Shared by every constructor that carries a query, so there is ONE
rendering of a query in this module rather than one per arm. -/
def renderQuery (q : List (String × String)) : String :=
  String.intercalate "&" (q.map (fun (k, v) => percentEncode k ++ "=" ++ percentEncode v))

/-- `base`, followed by `?` and the query when there is one. -/
def withQuery (base : String) : List (String × String) → String
  | [] => base
  | q => base ++ "?" ++ renderQuery q

/-- The `/path` part of an absolute URL: empty for an empty path, otherwise a
slash and the encoded path. Never `//`: `percentEncodePath` drops empty
segments (`percentEncodePath_head_ne_slash`). -/
def absPath (p : String) : String :=
  let ep := percentEncodePath p
  if ep.isEmpty then "" else "/" ++ ep

/-- `:port`, or nothing. A port is a NUMBER, so this is the only way a `:` enters
an `https` authority (`Theory.https_host_cannot_escape_authority`). -/
def portSuffix : Option UInt16 → String
  | none => ""
  | some n => ":" ++ Nat.repr n.toNat

/-- How a `LocalPath` prints inside a `Url`'s `Repr`: its value. (formality-parse
gives `LocalPath` no `Repr`; this one is local to `Url`'s deriving.) -/
def reprLocalPath (p : _root_.Url.LocalPath) (_ : Nat) : Std.Format := repr p.value

local instance : Repr _root_.Url.LocalPath := ⟨reprLocalPath⟩

/-- A URL that is safe to place in an `href`/`src` attribute.

Four shapes, no scheme argument. A caller who wants `javascript:` cannot
express it — not "is rejected at runtime", but *has no way to write it down*. -/
inductive Url where
  /-- A same-origin absolute path with optional query parameters. Rendered as
  `/` ++ the encoded path, so the single leading slash is structural. -/
  | path (p : String) (query : List (String × String) := [])
  /-- `https://host[:port]/path[?query]`.

  No general `http` constructor: cleartext to another machine is a downgrade a
  caller should have to leave this type to get. The host is percent-encoded
  like any other component, so it cannot carry an authority of its own — no
  `@` (userinfo), no `:` (a port), no `/`, `?` or `#`
  (`Theory.https_host_cannot_escape_authority`). The port, when there is one,
  is a NUMBER, which is the only way a `:` enters the authority.

  `query` and `port` were added on 2026-10-11 for a site's listing photos: a
  presigned S3 GET carries its signature in the query, so without a query
  field the URL a photo is served from was not representable — and the
  alternative, a string assembled beside this type, is the hole this module
  exists to close. -/
  | https (host : String) (p : String := "") (query : List (String × String) := [])
      (port : Option UInt16 := none)
  /-- `http://127.0.0.1:port/path[?query]` — **cleartext, to this machine
  only.**

  The host is not a parameter: there is no way to write cleartext to anywhere
  but the loopback address. That is the whole design of this constructor, and
  `Theory.cleartext_only_to_loopback` states it for every `Url`. It exists for
  development services a browser reaches on loopback — LocalStack's S3, for a
  site's local photo store — where there is no network hop for TLS to protect
  and
  no certificate a browser would accept. A deployment facing users renders
  `https`; which one a page uses is decided by the endpoint the operator
  configured, not by this module. -/
  | httpLoopback (port : UInt16) (p : String := "") (query : List (String × String) := [])
  /-- `mailto:addr`. -/
  | mailto (addr : String)
  /-- `#id` — a reference to an element of THIS document (RFC 3986 §4.4, a
  same-document reference). The id is percent-encoded like any component, so
  it cannot contribute a `/`, `?`, `:` or a second `#`: the result never
  leaves the page, and never names a scheme.

  Added 2026-10-22 for an annotated RFC page, which links a requirement's
  index entry to its place in the text. Without it an in-page
  link was not representable — and the alternative, an `href` string beside
  this type, is the hole this module exists to close. A fragment on a
  *cross-page* link (`/rfc?id=9700#c-2.1`) is still not representable: a
  fragment belongs to the document it names, and this type has one document. -/
  | anchor (id : String)
  /-- A same-origin path-and-query already validated as a
  `Url.LocalPath` (one leading `/`, never `//`, no `\`, `#`, space or
  control character), rendered as its value.

  Added 2026-11-14 because `attr "action"` stopped accepting a `String`: a
  sign-in flow's form actions are `LocalPath`s, and without this arm the only
  way to put one in an `action` was to split it back into
  segments for `Url.path` — re-deriving a grammar the value already carries a
  proof of. The `LocalPath` is the evidence; this arm just lets it be used. -/
  | localPath (p : _root_.Url.LocalPath)
deriving Repr, DecidableEq

/-- Render a URL. The result still passes through `escapeAttr` at render time;
this function's job is the **scheme and structure**, not the characters. -/
def Url.toString : Url → String
  | .path p q =>
      -- `percentEncodePath` drops empty segments, so its result never begins
      -- with `/`. Prefixing exactly one `/` therefore yields exactly one
      -- leading slash: `Url.path "/evil.com"` and `Url.path "//evil.com"` both
      -- render as "/evil.com". See `toString_no_scheme_relative`.
      withQuery ("/" ++ percentEncodePath p) q
  | .https host p q port =>
      withQuery ("https://" ++ (percentEncode host ++ portSuffix port) ++ absPath p) q
  | .httpLoopback port p q =>
      withQuery ("http://127.0.0.1:" ++ Nat.repr port.toNat ++ absPath p) q
  | .mailto a => "mailto:" ++ percentEncode a
  | .anchor i => "#" ++ percentEncode i
  | .localPath p => p.value

instance : ToString Url := ⟨Url.toString⟩

end Html
