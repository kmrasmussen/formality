-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.RedirectUri
public import Jose.Rfc.Rfc7519
public import Spec
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Oauth.HttpsIdentifier` — an issuer or resource identifier, as a value

Four documents name a server by a URL, and each says what that URL may be:

| document | the identifier | the rule |
|---|---|---|
| RFC 8414 §2 | an authorization server's `issuer` | "a URL that uses the "https" scheme and has no query or fragment components" |
| RFC 9728 §1.2 | a protected resource's resource identifier | "a URL that uses the "https" scheme and has no fragment component" |
| RFC 8707 §2 | the `resource` request parameter | "MUST be an absolute URI, as specified by Section 4.3 of [RFC3986]"; "MUST NOT include a fragment component"; "SHOULD NOT include a query component" |
| MCP authorization, "Canonical Server URI" | the MCP server's resource identifier | RFC 8707's, with "the canonical form uses lowercase scheme and host components" |

Until 2026-11-10 all of them were `String`s on every side of the stack
(RFC8707-MATRIX F1, RFC8414-MATRIX F3, RFC9728-MATRIX F5): the AS's issuer
was whatever `scheme://authority` boot was given (`http://evil.example` too),
its resource check was "exactly one `://` and no `#`", and the client split
URLs with `String.splitOn`. This module is the type they share.

## The type

`HttpsIdentifier` is a formality-rfc3986 `AbsoluteUri` — RFC 3986 §4.3's
`absolute-URI`, so a scheme and **no fragment by the grammar** (RFC 8707 §2's
MUST) — placed by the same rule `Oauth.RedirectUri` places a redirect URI
(`RedirectTarget.ofComponents`, held as a proof field):

* `https` with a non-empty host, never an IPvFuture literal; or
* `http` to a host `Url.LoopbackHost` classifies as this machine by value —
  `127.0.0.0/8`, `::1`, or the name `localhost` (a declared decision, below).
  What such a host *resolves* to is checked where it is dialled
  (`Tls.Confidential.loopback`: every address, or nothing), not here; this
  type says what is written.
* No userinfo: RFC 9110 §4.2.4, "A sender MUST NOT generate the userinfo
  subcomponent … when an "http" or "https" URI reference is generated".

`Issuer` adds RFC 8414 §2's "no query" as a proof field.

## Decision: a query in a resource identifier is supported

| | |
|---|---|
| **What the standards say** | RFC 8707 §2: a resource indicator "SHOULD NOT include a query component, but it is recognized that there are cases that make a query component a useful and necessary part of the resource parameter". RFC 9728 §3.1 places the well-known suffix "between the host component and the path and/or query components". |
| **What we do** | `HttpsIdentifier` admits a query, and the well-known URL keeps it after the inserted suffix (`wellKnownUrl_insert`). A client in this stack can discover, and ask a token for, a conforming resource whose identifier has one. What we *produce* has none: a resource server built on `Oauth.ResourceServer.Endpoint` refuses a query in its own identifier (a route cannot be mounted at a query) — strict in what we produce, which costs no peer anything. An issuer has none by type (RFC 8414 §2's MUST). |
| **The alternative** | A splitter that returns `none` for any `?` makes the client silently fall back to the root metadata document, unable to use such a resource at all — a conforming peer refused without a word. |
| **Accepted by** | Support rather than a declared refusal; pending the project maintainer. |

## Decision: `http` only to a loopback host

RFC 8414 and RFC 9728 say `https`. A loopback `http` identifier is admitted
because compose and test instances run plain HTTP on this machine, and
plaintext to loopback — the IP literals and the name `localhost`, every
resolved address checked at the dial — is acceptable there.
It is the `loopback` constructor of the shared `RedirectTarget`, so deleting
it is one arm of `RedirectTarget.ofComponents`, for redirect URIs and
identifiers at once. A `http://` identifier to any other host has no
inhabitant (`HttpsIdentifier.place_cases`).

## The well-known URL is one construction (RFC 8414 §3.1, RFC 9728 §3.1)

`wellKnownUrl` inserts `/.well-known/<suffix>` between the authority and the
path, after removing one terminating `/` of the path, and keeps the query. Every
reader and server in the tree derives its metadata URL from it: the MCP
client's candidates (`McpHttpClient.Discovery`), the resource server's route
and challenge (`Oauth.ResourceServer.Endpoint.metadataPath`), the authorization
server's route (`OauthAsServer.asMetadataRoute`). Until 2026-11-10 there were
four constructions (RFC8414-MATRIX F4, RFC9728-MATRIX F4), each right by
reading.

## Comparing resource identifiers: scheme and host case-folded (M4)

MCP: "While the canonical form uses lowercase scheme and host components,
implementations SHOULD accept uppercase scheme and host components for
robustness and interoperability." RFC 3986 §6.2.2.1 makes those two
components case-insensitive. `canonical` lower-cases exactly them
(formality-rfc3986's `AbsoluteUri.lowerSchemeHost`, total because validity is
kept), and two identifiers name the same resource exactly when their canonical
forms are equal (`canonicalString_eq_iff`). The path, the query and the port
are compared as written: `https://rs.example/MCP` is not `https://rs.example/mcp`.

**Not used for `iss`, `aud`, or the self-identifier binding.** RFC 9207 §2.4
and MCP's response validation forbid case folding of `iss`; RFC 7519 §2
compares a StringOrURI "as case-sensitive strings with no transformations or
canonicalizations applied", which is `aud`; RFC 8414 §3.3 / RFC 9728 §3.3 say
"identical" (`Oauth.bindToExpected`). The fold is for the `resource`
*parameter* an authorization server receives — and the server then records the
canonical form, so the audience it mints is a configured resource's canonical
string and the exact `aud` comparison at the resource server still holds
(`OauthAs.authorize_resource_canonical`).
-/

namespace Oauth

open Rfc3986 (AbsoluteUri Components)

/-! ## The type -/

/-- Why a string is not an identifier this layer admits. -/
inductive IdentifierRefusal where
  /-- Not an RFC 3986 §4.3 `absolute-URI`: not a URI, no scheme, or a
  fragment (RFC 8707 §2: "MUST NOT include a fragment component"). -/
  | notAbsolute
  /-- Absolute, but not `https` with a host or `http` to loopback (the reason
  is `RedirectTarget.ofComponents`'s). -/
  | place (r : RedirectRefusal)
  /-- An issuer with a query: RFC 8414 §2. -/
  | query
  deriving DecidableEq, Repr

def IdentifierRefusal.describe : IdentifierRefusal → String
  | .notAbsolute => "not an absolute URI without a fragment (RFC 3986 §4.3, RFC 8707 §2)"
  | .place .userinfo => "an identifier must not contain a userinfo (RFC 9110 §4.2.4)"
  | .place .emptyHost => "an https identifier must have a non-empty host (RFC 9110 §4.2.2)"
  | .place (.httpNotLoopback h) =>
    s!"http is allowed only to a loopback host (127.0.0.0/8, [::1], localhost), not '{h}': use https (RFC 8414 §2, RFC 9728 §1.2)"
  | .place (.scheme s) => s!"an identifier must be https, or http to a loopback host, not '{s}:'"
  | .place r => r.describe
  | .query => "an issuer identifier must not contain a query (RFC 8414 §2)"

/-- **A server's identifier**: an absolute URI (no fragment, by RFC 3986 §4.3's
grammar), `https` with a host or `http` to a loopback host, no userinfo. -/
structure HttpsIdentifier where
  uri : AbsoluteUri
  /-- Where it is: an `https` host, or a loopback host. -/
  place : RedirectTarget
  placed : RedirectTarget.ofComponents uri.toComponents = .ok place

/-- **A resource identifier** (RFC 8707 §2, RFC 9728 §1.2) as this stack
accepts one: an `HttpsIdentifier`. Its query is allowed (the decision in the
module header). -/
abbrev ResourceIndicator := HttpsIdentifier

namespace HttpsIdentifier

/-- The identifier as a string, as written (RFC 3986 §5.3 recomposition of
the parsed components, which is the string parsed: `toString_parse`). -/
def toString (i : HttpsIdentifier) : String := i.uri.toString

instance : ToString HttpsIdentifier := ⟨toString⟩
instance : Repr HttpsIdentifier := ⟨fun i _ => repr i.toString⟩

/-- Equality is equality of the URI: the rest is determined by it. -/
instance : DecidableEq HttpsIdentifier := fun a b =>
  if h : a.uri = b.uri then isTrue (by
    obtain ⟨u, p, hp⟩ := a; obtain ⟨v, q, hq⟩ := b
    simp only at h; subst h
    rw [hp] at hq; cases hq; rfl)
  else isFalse (fun e => h (e ▸ rfl))

/-- Place an absolute URI. -/
def ofAbsolute (u : AbsoluteUri) : Except IdentifierRefusal HttpsIdentifier :=
  match h : RedirectTarget.ofComponents u.toComponents with
  | .ok t => .ok ⟨u, t, h⟩
  | .error e => .error (.place e)

/-- **The one constructor from a string.** -/
def parse (s : String) : Except IdentifierRefusal HttpsIdentifier :=
  match AbsoluteUri.parse? s with
  | none => .error .notAbsolute
  | some u => ofAbsolute u

theorem ofAbsolute_uri {u : AbsoluteUri} {i : HttpsIdentifier} (h : ofAbsolute u = .ok i) : i.uri = u := by
  unfold ofAbsolute at h
  split at h
  · cases h; rfl
  · cases h

/-- **What `parse` admits is the string it was given.** -/
theorem toString_parse {s : String} {i : HttpsIdentifier} (h : parse s = .ok i) : i.toString = s := by
  unfold parse at h
  split at h
  · cases h
  · rename_i u hu
    rw [toString, ofAbsolute_uri h]
    exact AbsoluteUri.toString_parse? hu

/-- **Every identifier reads back as itself**: `parse` is a bijection between
the identifiers and the strings it admits (`toString_parse` is the other
half). What makes a typed identifier's wire form its equality: two
identifiers are equal exactly when their strings are (`toString_injective`). -/
theorem parse_toString (i : HttpsIdentifier) : parse i.toString = .ok i := by
  obtain ⟨u, p, hp⟩ := i
  simp only [parse, toString, AbsoluteUri.parse?_toString, ofAbsolute]
  split
  · rename_i t ht; rw [hp] at ht; cases ht; rfl
  · rename_i e he; rw [hp] at he; cases he

theorem toString_injective {a b : HttpsIdentifier} (h : a.toString = b.toString) : a = b := by
  have := parse_toString a; rw [h, parse_toString b] at this; cases this; rfl

/-- An identifier written in code, checked by the kernel at elaboration.
`kernel_decide`, never `decide +kernel`: a refused literal must fail fast,
not explain itself by `whnf` through the RFC 3986 parser (the 23 GB OOM of
2026-11-07, `Oauth.RedirectUri.ofLiteral`). -/
def ofLiteral (s : String) (h : (parse s).toBool = true := by kernel_decide) : HttpsIdentifier :=
  match e : parse s, h with
  | .ok i, _ => i
  | .error _, h => absurd h (by simp [Except.toBool])

/-- **A literal identifier is the string written** — without evaluating the
parser (`toString_parse`). -/
@[simp] theorem toString_ofLiteral (s : String) (h : (parse s).toBool = true) :
    (ofLiteral s h).toString = s := by
  unfold ofLiteral
  split
  · rename_i i e _; exact toString_parse e
  · exfalso; simp_all [Except.toBool]

/-- The components. -/
def components (i : HttpsIdentifier) : Components := i.uri.toComponents

/-- The path, as written (`""` for a root identifier). -/
def path (i : HttpsIdentifier) : String := i.components.path

/-- The query, as written. -/
def query (i : HttpsIdentifier) : Option String := i.components.query

/-- `scheme://authority`. -/
def origin (i : HttpsIdentifier) : String :=
  String.ofList (Rfc3986.schemePart i.components.scheme ++ Rfc3986.authorityPart i.components.authority)

/-- `?query`, or nothing. -/
def queryPart : Option String → String
  | some q => "?" ++ q
  | none => ""

theorem fragment_none (i : HttpsIdentifier) : i.components.fragment = none := i.uri.fragment_none

/-- **An identifier's string contains no `#`**: RFC 3986 §4.3's `absolute-URI`
has no fragment component, so the delimiter appears nowhere in the string
either. This is what makes RFC 6749 §3.1's "The endpoint URI MUST NOT include a
fragment component" a fact about the type rather than a check on a string — and
it is decided by the grammar's own `mayContain`, not re-read from
`Components.split`. -/
theorem toString_noHash (i : HttpsIdentifier) : '#' ∉ i.toString.toList :=
  Rfc3986.Abnf.Lang.not_mem (Rfc3986.AbsoluteUri.lang_toString i.uri)
    Rfc3986.absoluteURI_excludes

/-- **The identifier is its origin, its path and its query**, in that order —
RFC 3986 §5.3's recomposition with no fragment. -/
theorem toString_split (i : HttpsIdentifier) : i.toString = i.origin ++ i.path ++ queryPart i.query := by
  have hf := i.fragment_none
  simp only [toString, AbsoluteUri.toString, Rfc3986.Uri.toString, Rfc3986.UriReference.toString,
    Rfc3986.Components.recompose, Rfc3986.Components.toChars, origin, path, query, components] at hf ⊢
  rw [hf]
  cases hq : i.uri.toComponents.query <;>
    simp [Rfc3986.delimited, queryPart, String.ofList_append, String.append_assoc]

/-! ## The request target (RFC 9112 §3.2.1, RFC 6749 §3.2)

What a client puts on the request line to reach a URI: the path and the query
as written, `/` for an empty path (RFC 9112 §3.2.1: "If the target URI's path
component is empty, the client MUST send "/" as the path within the
origin-form of request-target"). RFC 6749 §3.2's "MUST be retained" is the
query half: an endpoint's query is sent, verbatim.

An MCP client's request-target function is the same function over a
`Rfc3986.Uri`; both belong in formality-rfc3986. -/

/-- **The origin-form request target of a path and a query**: the path (`/`
when empty) and `?query`, as written. -/
def originForm (path : String) (query : Option String) : String :=
  (if path = "" then "/" else path) ++ queryPart query

/-- The request target that reaches the identifier. -/
def requestTarget (i : HttpsIdentifier) : String := originForm i.path i.query

/-- **The query is retained, as written**: the request target ends in the
identifier's own `?query` (nothing when it has none), after its path (`/` for
an empty one). -/
theorem requestTarget_query (i : HttpsIdentifier) :
    i.requestTarget = (if i.path = "" then "/" else i.path) ++ queryPart i.query := rfl

/-- **Origin and request target recompose the identifier** — exactly, when it
has a path; with the `/` RFC 9112 §3.2.1 sends for an empty one otherwise
(RFC 3986 §6.2.3: for `http` and `https` an empty path and `/` are
equivalent). -/
theorem origin_requestTarget (i : HttpsIdentifier) :
    (i.path ≠ "" → i.origin ++ i.requestTarget = i.toString) ∧
      (i.path = "" → i.origin ++ i.requestTarget = i.origin ++ "/" ++ queryPart i.query) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [toString_split, requestTarget, originForm, h, ↓reduceIte, String.append_assoc]
  · simp only [requestTarget, originForm, h, ↓reduceIte, String.append_assoc]

/-- **The place is `https` or loopback `http`, and nothing else**: there is no
identifier for plain `http` to another machine. -/
theorem place_cases (i : HttpsIdentifier) :
    ∃ sch a, i.components.scheme = some sch ∧ i.components.authority = some a ∧ a.userinfo = none ∧
      ((Rfc3986.Normalize.lowerString sch = "https" ∧ a.host ≠ "") ∨
        (Rfc3986.Normalize.lowerString sch = "http" ∧ Url.LoopbackHost.isLoopback a.hostValue = true)) := by
  obtain ⟨_, sch, a, hs, ha, hu, hk⟩ := ofComponents_sound i.placed
  refine ⟨sch, a, hs, ha, hu, ?_⟩
  rcases hk with ⟨h1, h2, _⟩ | ⟨h1, l, hl, _⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, by simp [Url.LoopbackHost.isLoopback, hl]⟩

/-! ## The origin, as an identifier -/

theorem authority_isSome (i : HttpsIdentifier) : i.components.authority.isSome = true := by
  obtain ⟨_, _, _, ha, _⟩ := i.place_cases
  simp [ha]

/-- `RedirectTarget.ofComponents` reads the fragment, the scheme and the
authority, and nothing else. -/
theorem ofComponents_congr {c d : Components} (hf : c.fragment = d.fragment) (hs : c.scheme = d.scheme)
    (ha : c.authority = d.authority) : RedirectTarget.ofComponents c = RedirectTarget.ofComponents d := by
  simp only [RedirectTarget.ofComponents, hf, hs, ha]

/-- The components of the origin: the scheme and authority, an empty path. -/
def originComponents (i : HttpsIdentifier) : Components :=
  { scheme := i.components.scheme, authority := i.components.authority }

theorem originComponents_valid (i : HttpsIdentifier) : i.originComponents.Valid := by
  have hv := i.uri.valid
  refine ⟨hv.scheme, hv.authority, ?_, trivial, trivial⟩
  simp only [originComponents, Rfc3986.pathRule, authority_isSome, ite_true]
  exact Rfc3986.Abnf.lang_star_nil

/-- **The origin of an identifier, as an identifier** (`scheme://authority`,
no path, no query): what MCP's root metadata candidate is for. Total: the
origin of an admitted identifier is admitted (the place reads only the
scheme and the authority, `ofComponents_congr`). -/
def originId (i : HttpsIdentifier) : HttpsIdentifier :=
  ⟨⟨⟨⟨i.originComponents, i.originComponents_valid⟩, i.uri.scheme_isSome⟩, rfl⟩, i.place, by
    rw [← i.placed]; exact ofComponents_congr (by simp [originComponents]; exact i.fragment_none.symm) rfl rfl⟩

theorem originId_path (i : HttpsIdentifier) : i.originId.path = "" := rfl
theorem originId_query (i : HttpsIdentifier) : i.originId.query = none := rfl
theorem originId_origin (i : HttpsIdentifier) : i.originId.origin = i.origin := rfl

/-- The origin identifier is the origin string. -/
theorem originId_toString (i : HttpsIdentifier) : i.originId.toString = i.origin := by
  rw [toString_split, originId_origin, originId_path, originId_query]; simp [queryPart]

/-- The components of the identifier at another path, without a query. -/
def withPathComponents (i : HttpsIdentifier) (p : String) : Components :=
  { scheme := i.components.scheme, authority := i.components.authority, path := p }

theorem withPathComponents_valid (i : HttpsIdentifier) {p : String}
    (hp : Rfc3986.Grammar.pathAbempty.accepts p.toList = true) : (i.withPathComponents p).Valid := by
  have hv := i.uri.valid
  refine ⟨hv.scheme, hv.authority, ?_, trivial, trivial⟩
  simp only [withPathComponents, Rfc3986.pathRule, authority_isSome, ite_true]
  exact (Rfc3986.Abnf.accepts_iff (by decide)).mp hp

/-- **The identifier of a path under the same origin** — the same scheme and
authority, so the same place (`ofComponents_congr`); `p` an RFC 3986
`path-abempty` (empty, or `/`-initial segments), decided by the recognizer,
which a literal discharges with `by decide`. How a server names a resource it
mounts below its own origin (`OauthAsServer`'s demo `<issuer>/mcp`). -/
def withPath (i : HttpsIdentifier) (p : String)
    (hp : Rfc3986.Grammar.pathAbempty.accepts p.toList = true) : HttpsIdentifier :=
  ⟨⟨⟨⟨i.withPathComponents p, i.withPathComponents_valid hp⟩, i.uri.scheme_isSome⟩, rfl⟩, i.place, by
    rw [← i.placed]; exact ofComponents_congr (by simp [withPathComponents]; exact i.fragment_none.symm) rfl rfl⟩

theorem withPath_path (i : HttpsIdentifier) (p : String) (hp) : (i.withPath p hp).path = p := rfl
theorem withPath_query (i : HttpsIdentifier) (p : String) (hp) : (i.withPath p hp).query = none := rfl

/-- **Below a root identifier, the path is appended**: `<origin>` and `/mcp`
make `<origin>/mcp`. -/
theorem withPath_toString {i : HttpsIdentifier} (hr : i.path = "") (hq : i.query = none) (p : String) (hp) :
    (i.withPath p hp).toString = i.toString ++ p := by
  rw [toString_split, toString_split, withPath_path, withPath_query, hr, hq]
  have : (i.withPath p hp).origin = i.origin := rfl
  simp [this, queryPart]

end HttpsIdentifier

/-! ## The well-known URL (RFC 8414 §3.1, RFC 9728 §3.1) -/

/-- `/.well-known/<suffix>` (RFC 8615). -/
def wellKnownPrefix (suffix : String) : String := "/.well-known/" ++ suffix

/-- RFC 8414 §3.1: "any terminating "/" MUST be removed before inserting"; one
is removed (RFC 9728 §3.1 likewise). -/
def dropTerminatingSlash (path : String) : String :=
  if path.toList.getLast? = some '/' then String.ofList path.toList.dropLast else path

/-- **The path a metadata document is served at**, for an identifier with
path `path`: the suffix inserted before the path. A server's route and a
client's URL are both this (`HttpsIdentifier.wellKnownUrl`). -/
def wellKnownPath (suffix path : String) : String := wellKnownPrefix suffix ++ dropTerminatingSlash path

theorem dropTerminatingSlash_empty : dropTerminatingSlash "" = "" := by simp [dropTerminatingSlash]

/-- At the root, the metadata path is the bare prefix. -/
theorem wellKnownPath_root (suffix : String) : wellKnownPath suffix "" = wellKnownPrefix suffix := by
  simp [wellKnownPath, dropTerminatingSlash_empty]

namespace HttpsIdentifier

/-- **The metadata URL of an identifier**: its origin, the well-known path
for its path, its query. -/
def wellKnownUrl (suffix : String) (i : HttpsIdentifier) : String :=
  i.origin ++ wellKnownPath suffix i.path ++ queryPart i.query

/-- **RFC 8414 §3.1 / RFC 9728 §3.1, as a theorem**: the identifier is
`origin ++ path ++ query`, and its metadata URL is the same with
`/.well-known/<suffix>` inserted between the authority and the path, one
terminating `/` of the path removed, the query kept. -/
theorem wellKnownUrl_insert (suffix : String) (i : HttpsIdentifier) :
    i.toString = i.origin ++ i.path ++ queryPart i.query ∧
      i.wellKnownUrl suffix = i.origin ++ "/.well-known/" ++ suffix ++ dropTerminatingSlash i.path ++ queryPart i.query := by
  refine ⟨i.toString_split, ?_⟩
  simp [wellKnownUrl, wellKnownPath, wellKnownPrefix, String.append_assoc]

/-- An identifier at its origin has its metadata at the origin's well-known
path. -/
theorem wellKnownUrl_originId (suffix : String) (i : HttpsIdentifier) :
    i.originId.wellKnownUrl suffix = i.origin ++ wellKnownPrefix suffix := by
  simp [wellKnownUrl, originId_origin, originId_path, originId_query, wellKnownPath_root, queryPart]

/-- OpenID Connect Discovery's (different) convention, which MCP lists third
for an issuer with a path: the suffix *appended* to the path. -/
def appendedUrl (suffix : String) (i : HttpsIdentifier) : String :=
  i.origin ++ dropTerminatingSlash i.path ++ wellKnownPrefix suffix ++ queryPart i.query

end HttpsIdentifier

/-! ## RFC 7519 §2's teeth

One witness, stated once: a value containing `:` that is **not** a URI, so a
claim parser that admits it is wrong. (Many colon strings are URIs —
`tenant:42` is one, scheme `tenant`, path `42`; the space is what makes this
one fail.) `Jose.Theory` uses the same string as its Spec's counter; the
refusal theorems of `Oauth.Subject`, `Oauth.Audience` and the claim readers
are checked against this one statement. -/

/-- **A value with `:` that is not an RFC 3986 URI**: `tenant:42 west`. -/
def colonNotUri : String := "tenant:42 west"

/-- …and the parser refuses it, so it is a value RFC 7519 §2 forbids as a
claim value. -/
theorem colonNotUri_not_uri : ¬ Rfc3986.Grammar.URI.Lang colonNotUri.toList := by
  intro h
  have hn : (Rfc3986.Uri.parse? colonNotUri).isNone = true := by kernel_decide
  have hs := Rfc3986.Uri.parse?_isSome_iff.mpr h
  rw [Option.isNone_iff_eq_none.mp hn] at hs
  cases hs

/-! ## The issuer -/

/-- **An authorization server's issuer identifier** (RFC 8414 §2): an
`HttpsIdentifier` with no query. -/
structure Issuer where
  id : HttpsIdentifier
  noQuery : id.query = none

namespace Issuer

def toString (i : Issuer) : String := i.id.toString
instance : ToString Issuer := ⟨toString⟩
instance : Repr Issuer := ⟨fun i _ => repr i.toString⟩
/-- The wire form, wherever a `String` is expected: an issuer goes into `iss`,
metadata and redirects exactly as written. -/
instance : Coe Issuer String := ⟨toString⟩

instance : DecidableEq Issuer := fun a b =>
  if h : a.id = b.id then isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

def ofId (i : HttpsIdentifier) : Except IdentifierRefusal Issuer :=
  match h : i.query with
  | none => .ok ⟨i, h⟩
  | some _ => .error .query

/-- **The one constructor from a string.** -/
def parse (s : String) : Except IdentifierRefusal Issuer :=
  (HttpsIdentifier.parse s).bind ofId

theorem toString_parse {s : String} {i : Issuer} (h : parse s = .ok i) : i.toString = s := by
  unfold parse at h
  cases hp : HttpsIdentifier.parse s with
  | error e => simp [hp, Except.bind] at h
  | ok j =>
    simp only [hp, Except.bind, ofId] at h
    split at h
    · cases h; exact HttpsIdentifier.toString_parse hp
    · cases h

/-- **Every issuer reads back as itself** (`HttpsIdentifier.parse_toString`). -/
theorem parse_toString (i : Issuer) : parse i.toString = .ok i := by
  obtain ⟨id, hq⟩ := i
  simp only [parse, toString, HttpsIdentifier.parse_toString, Except.bind, ofId]
  split
  · rename_i h; rfl
  · rename_i q h; rw [hq] at h; cases h

/-- **Equal issuers are equal strings, and conversely** — RFC 8414 §3.3's
"identical" comparison is the comparison of the type. -/
theorem toString_injective {a b : Issuer} (h : a.toString = b.toString) : a = b := by
  have := parse_toString a; rw [h, parse_toString b] at this; cases this; rfl

/-- An issuer written in code (`kernel_decide`, as `HttpsIdentifier.ofLiteral`). -/
def ofLiteral (s : String) (h : (parse s).toBool = true := by kernel_decide) : Issuer :=
  match e : parse s, h with
  | .ok i, _ => i
  | .error _, h => absurd h (by simp [Except.toBool])

/-- **An issuer identifier is a StringOrURI** — RFC 7519 §2's `iss` (and
`iss` is what `Jose.Rfc7519` lists beside `sub` and `aud`), by RFC 8414 §2's
`https` URL. `Jose.StringOrUri.ofUri`, so the proof is
`Rfc3986.Uri.lang_toString` and no parser runs. The issuer claim's value,
typed where the issuer is. -/
def toClaim (i : Issuer) : Jose.StringOrUri := Jose.StringOrUri.ofUri i.id.uri.toUri

/-- The claim is the identifier's own text. -/
theorem toClaim_value (i : Issuer) : i.toClaim.value = i.toString := rfl

/-- **A literal issuer is the string written** — without evaluating the
parser (`toString_parse`), so a statement about a literal's string costs no
kernel run of RFC 3986. -/
@[simp] theorem toString_ofLiteral (s : String) (h : (parse s).toBool = true) : (ofLiteral s h).toString = s := by
  unfold ofLiteral
  split
  · rename_i i e _; exact toString_parse e
  · exfalso; simp_all [Except.toBool]

/-- An issuer with no path: every endpoint of an authorization server whose
routes are mounted at the root is the issuer followed by its path. -/
def AtRoot (i : Issuer) : Prop := i.id.path = ""

instance (i : Issuer) : Decidable i.AtRoot := inferInstanceAs (Decidable (_ = _))

/-- **An issuer at the root is its origin**, and its RFC 8414 metadata is at
`<issuer>/.well-known/oauth-authorization-server`. -/
theorem wellKnownUrl_atRoot {i : Issuer} (h : i.AtRoot) (suffix : String) :
    i.id.wellKnownUrl suffix = i.toString ++ wellKnownPrefix suffix := by
  have hs := i.id.toString_split
  unfold AtRoot at h
  simp only [HttpsIdentifier.wellKnownUrl, h, i.noQuery, wellKnownPath_root, toString, hs,
    HttpsIdentifier.queryPart, String.append_empty]

end Issuer

/-! ## Comparing resource identifiers (MCP "Canonical Server URI", RFC 3986 §6.2.2.1) -/

namespace HttpsIdentifier

/-- **The canonical form**: the scheme and the host lower case, everything
else as written (MCP: "the canonical form uses lowercase scheme and host
components"). -/
def canonical (i : HttpsIdentifier) : AbsoluteUri := i.uri.lowerSchemeHost

def canonicalString (i : HttpsIdentifier) : String := i.canonical.toString

/-- **Two identifiers name the same resource**: equal once the scheme and the
host are case-folded (RFC 3986 §6.2.2.1), every other component as written. -/
def Same (a b : HttpsIdentifier) : Prop :=
  a.components.lowerSchemeHost = b.components.lowerSchemeHost

instance (a b : HttpsIdentifier) : Decidable (a.Same b) := inferInstanceAs (Decidable (_ = _))

/-- **The canonical strings are equal exactly when the identifiers are the
same resource** — no two different resources share a canonical form, since a
valid URI is its own string (`AbsoluteUri.toString_injective`). -/
theorem canonicalString_eq_iff (a b : HttpsIdentifier) : a.canonicalString = b.canonicalString ↔ a.Same b := by
  constructor
  · intro h
    have := AbsoluteUri.toString_injective h
    unfold Same components
    simpa [canonical, AbsoluteUri.lowerSchemeHost_components] using this
  · intro h
    show Rfc3986.Components.recompose a.components.lowerSchemeHost
      = Rfc3986.Components.recompose b.components.lowerSchemeHost
    rw [show a.components.lowerSchemeHost = b.components.lowerSchemeHost from h]

/-- `Same` keeps the path and the query as written. -/
theorem Same.path_query {a b : HttpsIdentifier} (h : a.Same b) : a.path = b.path ∧ a.query = b.query := by
  have := congrArg Components.path h
  have := congrArg Components.query h
  exact ⟨by assumption, by assumption⟩

end HttpsIdentifier

/-- The canonical form of a resource identifier given as a string, if it is
one. -/
def canonicalResource? (s : String) : Option String :=
  (HttpsIdentifier.parse s).toOption.map (·.canonicalString)

/-- A `resource` parameter as an authorization server records it: its
canonical form if it is an identifier, else as sent (it then matches no
configured resource, whose canonical form it cannot be unless it is one). -/
def canonicalResource (s : String) : String := (canonicalResource? s).getD s

/-- **How an authorization server matches a requested resource against a
configured one**: both are identifiers, and they name the same resource. -/
def resourceMatches (requested configured : String) : Bool :=
  match canonicalResource? requested, canonicalResource? configured with
  | some x, some y => x == y
  | _, _ => false

/-- The property, over matchers: a match is exactly "both parse, and they are
the same resource under RFC 3986 §6.2.2.1 on the scheme and host". -/
def MatchesSameResource (m : String → String → Bool) : Prop :=
  ∀ a b, m a b = true ↔
    ∃ ra rb, HttpsIdentifier.parse a = .ok ra ∧ HttpsIdentifier.parse b = .ok rb ∧ ra.Same rb

theorem canonicalResource?_eq_some {s c : String} :
    canonicalResource? s = some c ↔ ∃ r, HttpsIdentifier.parse s = .ok r ∧ r.canonicalString = c := by
  unfold canonicalResource?
  cases h : HttpsIdentifier.parse s <;> simp [Except.toOption]

theorem resourceMatches_iff : MatchesSameResource resourceMatches := by
  intro a b
  unfold resourceMatches
  constructor
  · intro h
    split at h
    · rename_i x y hx hy
      obtain ⟨ra, hra, rfl⟩ := canonicalResource?_eq_some.mp hx
      obtain ⟨rb, hrb, rfl⟩ := canonicalResource?_eq_some.mp hy
      exact ⟨ra, rb, hra, hrb, (HttpsIdentifier.canonicalString_eq_iff ra rb).mp (by simpa using h)⟩
    · cases h
  · rintro ⟨ra, rb, hra, hrb, hs⟩
    have hx : canonicalResource? a = some ra.canonicalString := canonicalResource?_eq_some.mpr ⟨ra, hra, rfl⟩
    have hy : canonicalResource? b = some rb.canonicalString := canonicalResource?_eq_some.mpr ⟨rb, hrb, rfl⟩
    rw [hx, hy]
    simp [(HttpsIdentifier.canonicalString_eq_iff ra rb).mpr hs]

/-! ### With teeth: the two plausible wrong matchers -/

set_option maxRecDepth 100000 in
/-- The upper-case spelling of an MCP endpoint matches it. -/
theorem resourceMatches_upper :
    resourceMatches "HTTPS://SEATS.EXAMPLE.COM/mcp" "https://seats.example.com/mcp" = true := by
  kernel_decide

set_option maxRecDepth 100000 in
/-- A different path is a different resource, whatever its case. -/
theorem resourceMatches_path_case :
    resourceMatches "https://rs.example/MCP" "https://rs.example/mcp" = false := by
  kernel_decide

/-- **MCP's SHOULD, with teeth.** The counter is an AS that compares
byte for byte (`cfg.resources.contains res`), which
refuses `HTTPS://SEATS.EXAMPLE.COM/mcp`, violating the SHOULD. -/
def resourceMatchSpec : Formality.Spec (String → String → Bool) where
  prop := MatchesSameResource
  impl := resourceMatches
  satisfies := resourceMatches_iff
  counter := fun a b => a == b
  rejects := by
    intro h
    have := (h "HTTPS://SEATS.EXAMPLE.COM/mcp" "https://seats.example.com/mcp").mpr
      ((resourceMatches_iff _ _).mp resourceMatches_upper)
    simp at this

/-- **Only the scheme and the host fold, with teeth.** The counter is the
over-eager fix — lower-case the whole URI — which would make
`https://rs.example/MCP` and `https://rs.example/mcp` one resource, so a token
for one path is accepted for another. -/
def resourcePathExactSpec : Formality.Spec (String → String → Bool) where
  prop := MatchesSameResource
  impl := resourceMatches
  satisfies := resourceMatches_iff
  counter := fun a b => Rfc3986.Normalize.lowerString a == Rfc3986.Normalize.lowerString b
  rejects := by
    intro h
    have hc : (Rfc3986.Normalize.lowerString "https://rs.example/MCP"
        == Rfc3986.Normalize.lowerString "https://rs.example/mcp") = true := by decide
    have := (resourceMatches_iff _ _).mpr ((h _ _).mp hc)
    rw [resourceMatches_path_case] at this
    cases this

end Oauth
