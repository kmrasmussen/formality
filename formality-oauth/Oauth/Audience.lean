-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Identifier

public section
@[expose] section

/-!
# `Oauth.Audience` — a token's `aud`, a type of its own

RFC 7519 §4.1.3: "The `aud` (audience) claim identifies the recipients that
the JWT is intended for. … In the general case, the `aud` value is an array of
case-sensitive strings, each containing a StringOrURI value." RFC 9068 §3
fills it with the resource indicator (RFC 8707) the token was requested for;
RFC 7662 §2.2 reports it back.

## Why not `String`, and why not `ResourceIndicator`

Were `AccessClaims.aud`, `ActiveClaims.aud` and
`Expected.resource` `String`s, the resource server's audience rule
`x.resource ∈ c.aud` and its wrong twins — a client id in the audience
(`r.client.wire ∈ c.aud`, the RFC 7662 two-audiences swap), an issuer in
the audience — all would compile. Composing
OAuth's promise ("a token names the resource it was issued for") with MCP's
("a tool runs only if the token's audience is this server") needs both sides
to speak one TYPE for the resource, and a `String` is not one.

Reading `aud` as a `List ResourceIndicator` would refuse what a conforming
peer may send: RFC 7519 allows any StringOrURI, and a token for several
recipients may name ours beside a non-URI one. That would be a strengthening
against conforming peers, undeclared. So:

* an `Audience` is the wire string in a type of its own — compared as the
  protocol compares it (`wire_injective`, RFC 7519's case-sensitive
  comparison), and **read from a peer through `ofWire?`**, which is §2
  exactly (`ofWire?_isSome_iff`): a value containing `:` that is not a URI is
  refused;
* a resource enters an audience only through `ofResource`, and an issuer only
  through `ofIssuer` — named injections, so "this resource is the audience"
  is `Audience.ofResource x.resource ∈ c.aud`, and nothing else typechecks.
  `ofResource_injective` says the injection loses nothing: two resources with
  one audience are one resource.

## The residual: `aud` is not yet a StringOrURI *by type*

`Subject` holds a `Jose.StringOrUri` (`Oauth.Principal`: a value containing
`:` must be a URI, so it has no inhabitant that §2 forbids). `Audience` does
not — yet — because the AS's *own* audiences come from stored resource
strings (an authorization server's stored-audience function, applied to a grant or
code row's `resource : String`), and typing that store is a further step.
`ofWire` is therefore still total: it is the constructor for **our** stored
resource, and every value a **peer** sends goes through `ofWire?` at the claim
parser. What this buys today: no token this stack *accepts* carries a §2
violating audience. What it does not: `AccessClaims.aud` could still be built
with one by `ofWire` from a row the AS wrote, which
needs one of two decisions — type the rows' `resource` as a
`ResourceIndicator`, or make the mint refuse a stored resource that is not an
identifier (a fallible claims constructor). Not taken.

TheoDD-comment-required: made unrepresentable for `sub` (`Subject.claim :
Jose.StringOrUri`) and for every peer-read `aud`/`sub` (`ofWire?`, used by the
RFC 9068 and RFC 7662 claim readers, regression-checked by
`Oauth.AccessToken.audClaim_refuses_nonStringOrUri`); not yet for `aud` as a
value, because it is built from an untyped store — the two options are named
above rather than guessed.
-/

namespace Oauth

/-- **One recipient a token is intended for** (RFC 7519 §4.1.3). -/
structure Audience where
  /-- The audience as the protocol carries it. -/
  wire : String
  deriving DecidableEq, Hashable

namespace Audience

/-- **Our own audience: a stored resource, as the wire carries it.** Total
because the AS's code and grant rows hold their resource as a `String`
(an authorization server's stored-audience function); typing that store is
stated in this module's residual paragraph. A value a **peer** sent is read
through `ofWire?`. -/
def ofWire (s : String) : Audience := ⟨s⟩

theorem wire_ofWire (s : String) : (ofWire s).wire = s := rfl
theorem ofWire_wire (a : Audience) : ofWire a.wire = a := rfl

/-- **Read an audience from the wire**, subject to RFC 7519 §2: `none` exactly when the string contains `:` and is
not an RFC 3986 URI. This is the reader a *peer's* `aud` member goes through
(`Oauth.AccessToken.audClaim`, `Oauth.Introspection`): §2 makes a value
containing `:` a URI, so a token whose audience is `tenant:42 west` is
malformed — refused, as it must be, and never a value this stack accepts. -/
def ofWire? (s : String) : Option Audience :=
  (Jose.StringOrUri.ofString? s).map fun c => ofWire c.value

/-- `ofWire?` keeps the string it read. -/
theorem wire_ofWire? {s : String} {a : Audience} (h : ofWire? s = some a) : a.wire = s := by
  unfold ofWire? at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Jose.StringOrUri.ofString?_value hc

/-- **`ofWire?` is §2, exactly** — admitted iff the value has no `:` or is a
URI (neither stricter nor looser than RFC 7519 §2). -/
theorem ofWire?_isSome_iff (s : String) :
    (ofWire? s).isSome ↔ (':' ∈ s.toList → Rfc3986.Grammar.URI.Lang s.toList) := by
  unfold ofWire?
  rw [Option.isSome_map, Jose.StringOrUri.ofString?_isSome_iff]


/-- The refusal is not vacuous: `tenant:42 west` — a colon, and a space no URI
may contain — is not an audience (`Oauth.colonNotUri_not_uri`). -/
theorem ofWire?_refuses_colon_not_uri : ofWire? Oauth.colonNotUri = none := by
  cases h : ofWire? Oauth.colonNotUri with
  | none => rfl
  | some _ =>
    exact absurd ((ofWire?_isSome_iff _).mp (by rw [h]; rfl) (by decide)) Oauth.colonNotUri_not_uri

theorem wire_injective {a b : Audience} (h : a.wire = b.wire) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- **A colon-free value reads back as itself** — the read-back law of the
constructor our own audiences use. -/
theorem ofWire?_ofWire (s : String) (h : ':' ∉ s.toList) : ofWire? s = some (ofWire s) := by
  cases hw : ofWire? s with
  | none => exact absurd ((ofWire?_isSome_iff s).mpr (fun hc => absurd hc h)) (by rw [hw]; simp)
  | some a =>
    rw [show a = ofWire s from wire_injective (by rw [wire_ofWire? hw, wire_ofWire])]

instance : Repr Audience := ⟨fun a _ => repr a.wire⟩
instance : ToString Audience := ⟨wire⟩

/-- **A resource as an audience** (RFC 9068 §3, RFC 8707 §2): the identifier,
as written. -/
def ofResource (r : ResourceIndicator) : Audience := ⟨r.toString⟩

/-- **An authorization server as an audience** (RFC 7523 §3: an assertion's
`aud` names the AS; and the counter-example of an AS that names itself in its
access tokens). -/
def ofIssuer (i : Issuer) : Audience := ⟨i.toString⟩

/-- **Two resources with one audience are one resource**
(`HttpsIdentifier.toString_injective`). -/
theorem ofResource_injective {a b : ResourceIndicator} (h : ofResource a = ofResource b) : a = b :=
  HttpsIdentifier.toString_injective (congrArg wire h)

/-- …and the audience a resource reads as from the wire is that resource. -/
theorem ofResource_wire (r : ResourceIndicator) : (ofResource r).wire = r.toString := rfl

end Audience

end Oauth
