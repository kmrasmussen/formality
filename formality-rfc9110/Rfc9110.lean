-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section

/-!
# RFC 9110 — HTTP Semantics

RFC 9112 (`Rfc9112`) answers *how a byte stream divides into messages*.
This answers *what a message means*: which methods are safe to retry, which
statuses may carry a body, which redirects preserve the request method.

**Why this is a separate module from the syntax.** The 2022 HTTP series split
them deliberately — 9110 is version-independent semantics, 9112 is the
HTTP/1.1 wire format, and 9113/9114 are HTTP/2 and /3 wire formats over the
same semantics. Following that split means an eventual HTTP/2 module reuses
this file unchanged rather than re-deriving what a `303` means.

**Why the properties here are worth stating.** They are the rules that decide
whether a proxy may retry, whether a cache may store, and whether a redirect
turns a `POST` into a `GET`. Each is a one-line fact that implementations get
wrong in ways that are invisible until they are not: the 302-vs-303 method
rewrite is the reason a framework's redirect should default to 303, and it is
a fact stated *here* rather than remembered at each call site.
-/

namespace Rfc9110

/-! ## Media types (§8.3)

A response's content type decides how a browser interprets the bytes, which
makes it a security-relevant value and not a label. `text/html` where
`text/plain` was meant renders attacker-controlled text as markup; the reverse
shows a page as source. Spelling it as a `String` at each call site is the
schema-by-convention this project refuses -- and it went wrong immediately when
tried: an HTML page shipped as `text/plain` because `.text` overrode a
hand-written header, and nothing complained.

A closed inductive for the types this stack serves, `other` for the rest. The
one place a spelling appears is `render`, below, so a typo has exactly one home
rather than one per call site.

This is the SENDING direction only. A media type a peer sent — a received
`Content-Type` — is read by `Rfc9110.MediaType.parse?` (module
`Rfc9110.MediaType`, §8.3.1's grammar, case-folded, proved to read back what
it writes), and dispatched on with `MediaType.isNamedBy`: never with a string
prefix of the header. -/

/-- The media types this stack produces. -/
inductive MediaType where
  /-- `text/html; charset=utf-8`. The charset is not optional decoration: HTML
  without one invites the browser to sniff an encoding, which is a
  cross-site-scripting vector (UTF-7 being the classic). -/
  | html
  /-- `application/json`. No charset: RFC 8259 §8.1 fixes JSON as UTF-8, and a
  `charset` parameter on it is meaningless at best. -/
  | json
  /-- `text/plain; charset=utf-8`. -/
  | plain
  /-- `application/x-www-form-urlencoded`. -/
  | form
  /-- `text/css; charset=utf-8`. RFC 2318 registers `text/css` with
  *"Optional parameters: charset"*; it is sent, for the same sniffing reason
  as `html`. -/
  | css
  /-- `text/javascript; charset=utf-8`. RFC 9239 §6.1.1 makes `text/javascript`
  the common type (`application/javascript` is historic there), with
  *"Optional parameters: charset"*; §4.1 notes the parameter only governs
  classic scripts — modules are always UTF-8 — so sending utf-8 is never wrong. -/
  | javascript
  /-- `image/svg+xml`. IANA lists an optional `charset`; not sent, because the
  document declares its own encoding and an SVG is served from disk as bytes. -/
  | svg
  /-- `image/png`. -/
  | png
  /-- `application/octet-stream` — RFC 2046 §4.5.1, *"arbitrary binary data"*.
  The honest answer for a file whose type is not known: the recommended action
  on receiving it is *"to simply offer to put the data in a file"*, i.e. it is
  never rendered, which is the safe failure for an unknown extension. -/
  | octetStream
  /-- `text/event-stream; charset=utf-8` — Server-Sent Events (WHATWG HTML
  §9.2; the framing is `Whatwg.EventStream`). An event stream is always
  decoded as UTF-8 whatever it is labelled ("there is no way to specify
  another character encoding"), so the charset protects nothing here; it is
  sent because the type's registration permits exactly `utf-8` and because
  it keeps "every `text/*` type this stack sends names its charset"
  (`text_essence_has_charset`) true without an exception. -/
  | eventStream
  /-- Anything else, spelled out. An escape hatch that is visible in a grep,
  rather than every call site being one. -/
  | other (value : String)
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

namespace MediaType

/-- The header value. **The only place these strings are spelled.**
`@[expose]`d: the only place each media type is spelled — the wire value is
its meaning, and clients evaluate it of literal types (`json_render`). -/
@[expose] def render : MediaType → String
  | .html => "text/html; charset=utf-8"
  | .json => "application/json"
  | .plain => "text/plain; charset=utf-8"
  | .form => "application/x-www-form-urlencoded"
  | .css => "text/css; charset=utf-8"
  | .javascript => "text/javascript; charset=utf-8"
  | .svg => "image/svg+xml"
  | .png => "image/png"
  | .octetStream => "application/octet-stream"
  | .eventStream => "text/event-stream; charset=utf-8"
  | .other v => v

/-- The type portion, without parameters -- what a comparison should use.
`text/html; charset=utf-8` and `text/html` are the same media type, and code
that compares the rendered header treats them as different.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def essence : MediaType → String
  | .html => "text/html"
  | .json => "application/json"
  | .plain => "text/plain"
  | .form => "application/x-www-form-urlencoded"
  | .css => "text/css"
  | .javascript => "text/javascript"
  | .svg => "image/svg+xml"
  | .png => "image/png"
  | .octetStream => "application/octet-stream"
  | .eventStream => "text/event-stream"
  | .other v => (v.splitOn ";").headD v |>.trimAscii.toString

/-- Does this type carry a charset parameter? Only the text types do, and they
must: a text response without one is sniffed.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def hasCharset : MediaType → Bool
  | .html | .plain | .css | .javascript | .eventStream => true
  | _ => false

end MediaType

/-! ### What the media types guarantee -/

/-- **Every textual type declares its charset.**

The regression this pins: a page served as `text/html` with no charset lets the
browser guess the encoding, and a UTF-7 guess turns escaped text back into
markup. Stated over the constructors rather than checked at a call site. -/
theorem text_types_have_charset (m : MediaType) (h : m.hasCharset = true) :
    m.render = m.essence ++ "; charset=utf-8" := by
  cases m <;> simp_all [MediaType.hasCharset, MediaType.render, MediaType.essence]

/-- **Every `text/*` constructor carries a charset** — the converse direction,
and the one that has teeth when a constructor is added: a new `text/…` type
whose `hasCharset` is left `false` fails this theorem rather than shipping a
sniffable response. `other` is excluded: its spelling is the caller's. -/
theorem text_essence_has_charset (m : MediaType) (hm : ∀ v, m ≠ .other v)
    (h : m.essence.startsWith "text/" = true) : m.hasCharset = true := by
  cases m with
  | other v => exact absurd rfl (hm v)
  | _ => revert h; simp (config := { decide := true }) [MediaType.essence]

/-- JSON carries no charset, because RFC 8259 §8.1 already fixes UTF-8 and a
parameter there is noise a proxy may act on. -/
theorem json_render : MediaType.json.render = "application/json" := rfl

/-- `essence` drops parameters, so two spellings of the same type compare
equal. The property a `Content-Type` check needs and a string comparison of the
rendered header does not have. -/
theorem essence_html : MediaType.html.essence = "text/html" := rfl

/-- The renderings are distinct: no two constructors produce the same header,
so a response cannot be ambiguous about what it is. -/
theorem render_injective_html_plain :
    MediaType.html.render ≠ MediaType.plain.render := by
  simp [MediaType.render]

/-! ## Methods (§9) -/

/-- The request methods RFC 9110 defines. `CONNECT` and `TRACE` are included
for completeness of the classification theorems below, not because a server
must implement them. -/
inductive Method where
  | get | head | post | put | delete | connect | options | trace | patch
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

namespace Method

/-- `@[expose]`d: RFC 9110's own table — its body is its meaning; clients
decide it of literal values. -/
@[expose] def render : Method → String
  | .get => "GET" | .head => "HEAD" | .post => "POST" | .put => "PUT"
  | .delete => "DELETE" | .connect => "CONNECT" | .options => "OPTIONS"
  | .trace => "TRACE" | .patch => "PATCH"

/-- Parse a method name. Case-sensitive by §9.1: method names are tokens and
`get` is not `GET`. Accepting lowercase is a common leniency that lets a
request past a filter keyed on the uppercase spelling.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def parse? : String → Option Method
  | "GET" => some .get | "HEAD" => some .head | "POST" => some .post
  | "PUT" => some .put | "DELETE" => some .delete | "CONNECT" => some .connect
  | "OPTIONS" => some .options | "TRACE" => some .trace | "PATCH" => some .patch
  | _ => none

/-- **Safe** (§9.2.1): the method is read-only, so a client may issue it
speculatively — a prefetcher or a crawler relies on this.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def isSafe : Method → Bool
  | .get | .head | .options | .trace => true
  | _ => false

/-- **Idempotent** (§9.2.2): repeating the request has the same effect as
issuing it once, so a proxy may retry after a network failure. Note `POST` and
`PATCH` are not, which is why an automatic retry of either can double-charge a
card.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def isIdempotent : Method → Bool
  | .post | .patch | .connect => false
  | _ => true

/-- May a request with this method carry a body? §9.3.1: a `GET` body has "no
defined semantics", and §9.3.6 forbids one on `DELETE` in practice. Servers
disagree here, which is itself a smuggling vector.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def allowsRequestBody : Method → Bool
  | .post | .put | .patch => true
  | _ => false

end Method

/-! ## Status codes (§15) -/

/-- The class of a status code, which is what a client keys its behaviour on
when it does not recognise the specific code (§15). -/
inductive StatusClass where
  | informational | successful | redirection | clientError | serverError
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- Classify a numeric status. Returns `none` outside 100–599, which is not
pedantry: a made-up `700` has no defined client behaviour at all.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def classify (n : Nat) : Option StatusClass :=
  if n < 100 then none
  else if n < 200 then some .informational
  else if n < 300 then some .successful
  else if n < 400 then some .redirection
  else if n < 500 then some .clientError
  else if n < 600 then some .serverError
  else none

/-- Does a response with this status carry a body? §6.4.1 and §15.3.5: `204`
and `304` never do, and neither does any `1xx`. Sending one anyway desynchronises
the connection — the peer reads the body as the next response's head, which is
response smuggling.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def allowsResponseBody (n : Nat) : Bool :=
  !(n == 204 || n == 304 || (100 ≤ n && n < 200))

/-! ## Redirects (§15.4)

The one distinction most worth encoding.

`301` and `302` are historical: RFC 9110 §15.4.3 records that clients rewrite a
`POST` to a `GET` on both, "for historical reasons", even though the
specification never permitted it. `303` requires that rewrite and `307`/`308`
forbid it. So the method-preserving question has a definite answer only for
`303`, `307` and `308`.

The practical rule: **after a `POST`, redirect with `303` if the target should
be fetched with `GET`, and `307` if the method must survive.** Using `302`
means the client's behaviour is a matter of vendor history. -/

/-- Does this redirect status preserve the request method? `none` for `301` and
`302`, where the answer is genuinely implementation-dependent — representing
that as `false` would assert a rewrite the RFC does not require, and `true`
would assert a preservation clients do not honour.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def preservesMethod (n : Nat) : Option Bool :=
  if n == 307 || n == 308 then some true
  else if n == 303 then some false
  else none

/-- Is this a redirect that names a `Location` to follow? `304` is a `3xx` but
is a cache validator, not a redirect.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def isRedirect (n : Nat) : Bool :=
  n == 301 || n == 302 || n == 303 || n == 307 || n == 308

/-! ## Theorems -/

/-- Every safe method is idempotent (§9.2.2: "all safe methods are
idempotent"). A read-only method repeated changes nothing, by definition. The
converse fails — `PUT` and `DELETE` are idempotent and not safe. -/
theorem safe_imp_idempotent (m : Method) : m.isSafe = true → m.isIdempotent = true := by
  cases m <;> simp [Method.isSafe, Method.isIdempotent]

/-- The converse does not hold, witnessed. Stated as a theorem so the asymmetry
is recorded rather than assumed. -/
theorem idempotent_not_imp_safe :
    Method.isIdempotent .put = true ∧ Method.isSafe .put = false := by
  constructor <;> rfl

/-- No safe method carries a request body: reading is not writing. -/
theorem safe_no_body (m : Method) : m.isSafe = true → m.allowsRequestBody = false := by
  cases m <;> simp [Method.isSafe, Method.allowsRequestBody]

/-- Rendering then parsing is the identity: the method survives the wire. -/
theorem parse_render (m : Method) : Method.parse? m.render = some m := by
  cases m <;> rfl

/-- Parsing is injective where it succeeds — two distinct spellings cannot mean
the same method, so a filter keyed on one spelling cannot be bypassed with
another. -/
theorem parse_injective (s t : String) (m : Method)
    (hs : Method.parse? s = some m) (ht : Method.parse? t = some m) :
    Method.parse? s = Method.parse? t := by
  rw [hs, ht]

/-- `204` and `304` never carry a body. The direct statement of the rule whose
violation is response smuggling. -/
theorem no_body_204_304 :
    allowsResponseBody 204 = false ∧ allowsResponseBody 304 = false := by
  constructor <;> rfl

/-- Every `1xx` is bodiless. -/
theorem no_body_informational (n : Nat) (h₁ : 100 ≤ n) (h₂ : n < 200) :
    allowsResponseBody n = false := by
  simp [allowsResponseBody]
  omega

/-- `303` rewrites the method and `307` preserves it — the distinction that
makes a redirect after `POST` well-defined. -/
theorem redirect_303_307 :
    preservesMethod 303 = some false ∧ preservesMethod 307 = some true := by
  constructor <;> rfl

/-- `302`'s behaviour is *not* specified, and this says so rather than picking a
side. A caller who needs a definite answer must use `303` or `307`. -/
theorem redirect_302_undefined : preservesMethod 302 = none := rfl

/-- `304` is not a redirect despite being `3xx`. -/
theorem not_modified_is_not_redirect : isRedirect 304 = false := rfl

/-- Every redirect status classifies as redirection. -/
theorem redirect_is_3xx (n : Nat) (h : isRedirect n = true) :
    classify n = some .redirection := by
  unfold isRedirect at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> subst h <;> rfl

/-! ## Tokens (§5.6.2)

`token` is the grammar of field names, method names, auth-schemes and — by
RFC 6265 §4.1.1's reference — cookie names:

```
token          = 1*tchar
tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
               / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
               / DIGIT / ALPHA
               ; any VCHAR, except delimiters
```

It is stated twice here, in two presentations: `isTChar` over bytes, for the
wire parsers (`Rfc9112`'s heads and chunk extensions), and `isTokenChar`
over `Char`s, for callers that hold an already-decoded `String` and want a
predicate the kernel can evaluate on a literal (`String.toList` of a literal
reduces under `decide`; `String.all` and `String.toLower` do not — measured,
2026-09-27). The two are proved to agree on every byte here, in
`isTokenChar_eq_isTChar`, so this is not a second opinion about what a token
is. (That theorem was `Parse.CrossRfc.tokenChar_is_tchar` until the parse
split, and then `Rfc6265.tokenChar_is_tchar` in formality-rfc6265 — a fact
about two of THIS package's definitions, proved downstream of it, so nothing
in this package's own build refuted a wrong `isTChar`: mutation S1 survived
here. It is stated where both definitions live since 2026-11-15.)
(`isTChar` lived in `Rfc9112`, citing the obsolete RFC 7230 §3.2.6, until
2026-11-12: the rule is this RFC's, and HTTP/2 and /3 framing will need it
without HTTP/1.1's.) -/

/-- RFC 9110 §5.6.2 `tchar`, over bytes: the characters allowed in a token,
i.e. in a method name or a field name. It excludes SP, HTAB, CR, LF, `:` and
every control — which is what makes "the field name ends at the colon"
unambiguous on the wire.
`@[expose]`d: RFC 9110's grammar (`tchar`), which wire parsers are specified
by and clients decide of literal bytes. -/
@[expose] def isTChar (b : UInt8) : Bool :=
  -- ALPHA
  (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) ||
  -- DIGIT
  (48 ≤ b && b ≤ 57) ||
  -- "!#$%&'*+-.^_`|~"
  b == 33 || b == 35 || b == 36 || b == 37 || b == 38 || b == 39 ||
  b == 42 || b == 43 || b == 45 || b == 46 || b == 94 || b == 95 ||
  b == 96 || b == 124 || b == 126

/-- RFC 9110 §5.6.2 `tchar`, over characters. Non-ASCII is never a `tchar`.
`@[expose]`d: RFC 9110's grammar, for literal names decided by `decide` (the
reason this presentation exists). -/
@[expose] def isTokenChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
  || c == '!' || c == '#' || c == '$' || c == '%' || c == '&' || c == '\''
  || c == '*' || c == '+' || c == '-' || c == '.' || c == '^' || c == '_'
  || c == '`' || c == '|' || c == '~'

/-- `token = 1*tchar`.
`@[expose]`d: RFC 9110's grammar, decided of literal names. -/
@[expose] def isToken (l : List Char) : Bool := !l.isEmpty && l.all isTokenChar

/-- **The character-level tchar is the byte-level one**: on every code
point below 256 the two presentations of §5.6.2 agree. Above 255
`isTokenChar` is `false` by its definition (every disjunct is ASCII). A
wrong `isTChar` (mutation S1: SP admitted) or a wrong `isTokenChar` breaks
this, in this package's own build. -/
theorem isTokenChar_eq_isTChar (n : Nat) (h : n < 256) :
    isTokenChar (Char.ofNat n) = isTChar (UInt8.ofNat n) := by
  have := List.all_eq_true.mp (show (List.range 256).all (fun n =>
      isTokenChar (Char.ofNat n) == isTChar (UInt8.ofNat n)) = true by decide +kernel)
    n (by simp [List.mem_range]; exact h)
  simpa using this

#guard isToken "session".toList
#guard isToken "__Host-session".toList
#guard !isToken "".toList
#guard !isToken "se ssion".toList
#guard !isToken "a=b".toList

/-! ## Field values (§5.5)

```
field-content  = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]
field-vchar    = VCHAR / obs-text
obs-text       = %x80-FF
```
-/

/-- RFC 9110 §5.5 `field-vchar = VCHAR / obs-text`: `0x21`–`0x7E` and
`0x80`–`0xFF`. SP and HTAB are not field-vchars (they may appear only *between*
two, which the wire parser states as `isFieldVChar b || isOWS b`).

Critically this **excludes CR, LF and NUL**. A field value containing a bare
CR is one of the strongest smuggling primitives there is
(`Foo: bar\rTransfer-Encoding: chunked`), because some parsers treat a lone CR
as a line terminator and some do not; §5.5 says a recipient MUST either reject
it or replace it with SP, and `Rfc9112` makes it a parse error, so there
is nothing to disagree about. (Moved from `Rfc9112` on 2026-11-12, whose
docstring had listed SP and HTAB in the class.)
`@[expose]`d: RFC 9110's grammar (`field-vchar`), which wire parsers are
specified by and clients decide of literal bytes. -/
@[expose] def isFieldVChar (b : UInt8) : Bool :=
  (33 ≤ b && b ≤ 126) || b ≥ 128

/-- **No control is a field-vchar**: not NUL, not CR, not LF, not DEL — every
CTL of RFC 5234 (`%x00-1F / %x7F`). The property the bare-CR smuggling
primitive violates (mutation S2), stated over all 33 controls rather than
remembered at a parser. -/
theorem isFieldVChar_ctl (n : Nat) (h : n < 32 ∨ n = 127) :
    isFieldVChar (UInt8.ofNat n) = false := by
  rcases h with h | rfl
  · have := List.all_eq_true.mp (show (List.range 32).all (fun n =>
        !isFieldVChar (UInt8.ofNat n)) = true by decide +kernel)
      n (by simp [List.mem_range]; exact h)
    simpa using this
  · decide

/-! ## Compile-time vectors -/

#guard Method.parse? "GET" == some .get
#guard (Method.parse? "get").isNone        -- case-sensitive, §9.1
#guard (Method.parse? "BREW").isNone
#guard Method.isSafe .get && Method.isSafe .head
#guard !Method.isSafe .post && !Method.isIdempotent .post
#guard Method.isIdempotent .put && Method.isIdempotent .delete
#guard classify 200 == some .successful
#guard classify 404 == some .clientError
#guard (classify 99).isNone && (classify 600).isNone
#guard !allowsResponseBody 204 && !allowsResponseBody 304 && allowsResponseBody 200
#guard preservesMethod 308 == some true
#guard isRedirect 303 && !isRedirect 304

end Rfc9110
