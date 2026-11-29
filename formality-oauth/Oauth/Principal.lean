-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Identifier
public import Jose.Rfc.Rfc7519
public import Spec
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Oauth.Subject` and `Oauth.Principal` — who a token is about, and the account key

RFC 7519 §4.1.2: "The `sub` (subject) claim identifies the principal that is
the subject of the JWT. … The subject value MUST either be scoped to be
locally unique in the context of the issuer or be globally unique." So a
subject alone names nobody: the **account key** is the pair — the issuer that
vouched, and the subject it vouched for (OIDC Core §2: "the sub and iss
Claims, used together, are the only Claims that an RP can rely upon as a
stable identifier for the End-User").

Until 2026-11-15 every side of the stack held both halves as
`String`: `AccessClaims.iss`/`.sub`, `ActiveClaims.iss`/`.sub`, the session
cookie's `issuer`/`subject`, `Formality.Ownership.Ident`. Two strings side by
side are a convention, and the convention's two failure modes both compiled:
**swapping them** (an issuer where a subject goes), and **keying by one**
(`sub` alone, so the same `sub` at a second provider is the same account —
the collision `Auth.SessionClaims` warns about in prose).

## The types

* `Subject` — the `sub` claim as the protocol carries it, **a
  `Jose.StringOrUri`** (RFC 7519 §2 applied to §4.1.2's claim): "any value containing a \":\" character MUST be a URI
  [RFC3986]". Reading one from the wire is `ofWire?`, which is §2 exactly
  (`ofWire?_isSome_iff`) — the claim parser refuses `tenant:42 west` — and the
  values this stack *produces* carry their proof from the source: `ofNoColon`
  for a decimal account id (`Authz.tenantSubject`), `ofClaim` for an existing
  StringOrURI.
  The type's other work is that it is not a `String`: a subject cannot be
  compared with an issuer, a client or a resource by mistake.
* `Issuer` is `Oauth.Issuer` (RFC 8414 §2; `Oauth.Identifier`): an identifier,
  not a string — and `Issuer.toClaim` is the `iss` claim's StringOrURI.
* `Principal` — the pair, as ONE value. `principalKeySpec` pins the property
  that makes it the key: it separates principals that differ in either half,
  and its counter is the subject-only key.
-/

namespace Oauth

/-- **A subject identifier** (RFC 7519 §4.1.2 `sub`), as the protocol carries
it: a `Jose.StringOrUri` (§2 — a value containing `:` MUST be an RFC 3986
URI). Unique only within its issuer: see `Principal`. -/
structure Subject where
  /-- The `sub` claim's value: a StringOrURI (§2). -/
  claim : Jose.StringOrUri
  deriving DecidableEq, Hashable

namespace Subject

/-- The identifier as the protocol carries it. -/
def wire (s : Subject) : String := s.claim.value

/-- **Our own subject, written colon-free** — a value this stack produces
whose spelling is known not to contain `:` (`Authz.tenantSubject`'s decimal
account id). §2 constrains only values *with* a colon. -/
def ofNoColon (s : String) (h : ':' ∉ s.toList) : Subject := ⟨.ofNoColon s h⟩

/-- A subject already known to be a StringOrURI. -/
def ofClaim (c : Jose.StringOrUri) : Subject := ⟨c⟩

/-- **Read a subject from the wire** — `none` exactly when the string contains
`:` and is not a URI (§2's requirement, neither stricter nor looser). Total
over every value §4.1.2 allows. -/
def ofWire? (s : String) : Option Subject := (Jose.StringOrUri.ofString? s).map ofClaim

/-- A literal subject (fixtures), its parse decided by the kernel. -/
def ofLiteral (s : String) (h : (Jose.StringOrUri.ofString? s).isSome = true := by decide) :
    Subject := ⟨.ofLiteral s h⟩

theorem wire_ofNoColon (s : String) (h : ':' ∉ s.toList) : (ofNoColon s h).wire = s := rfl
theorem wire_ofClaim (c : Jose.StringOrUri) : (ofClaim c).wire = c.value := rfl
theorem ofWire?_wire {s : String} {v : Subject} (h : ofWire? s = some v) : v.wire = s := by
  unfold ofWire? at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Jose.StringOrUri.ofString?_value hc
theorem ofWire?_claim {s : String} {v : Subject} (h : ofWire? s = some v) :
    Jose.StringOrUri.ofString? s = some v.claim := by
  unfold ofWire? at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hc

/-- **`ofWire?` is §2, exactly**: a subject is admitted iff the value has no
`:` or is a URI. -/
theorem ofWire?_isSome_iff (s : String) :
    (ofWire? s).isSome ↔ (':' ∈ s.toList → Rfc3986.Grammar.URI.Lang s.toList) := by
  unfold ofWire?
  rw [Option.isSome_map, Jose.StringOrUri.ofString?_isSome_iff]


/-- The refusal is not vacuous: `tenant:42 west` — a colon, and a space no URI
may contain — is not a subject (`Oauth.colonNotUri_not_uri`). -/
theorem ofWire?_refuses_colon_not_uri : Subject.ofWire? Oauth.colonNotUri = none := by
  cases h : ofWire? Oauth.colonNotUri with
  | none => rfl
  | some _ =>
    exact absurd ((ofWire?_isSome_iff _).mp (by rw [h]; rfl) (by decide)) Oauth.colonNotUri_not_uri

/-- **Equal subjects are equal strings, and conversely** — RFC 7519's
case-sensitive comparison is the type's. -/
theorem wire_injective {a b : Subject} (h : a.wire = b.wire) : a = b := by
  have := Jose.StringOrUri.eq_iff_value.mpr h
  cases a; cases b; simp_all

/-- **A colon-free value reads back as itself** — the read-back law of the
constructor our own subjects use. -/
theorem ofWire?_ofNoColon (s : String) (h : ':' ∉ s.toList) : ofWire? s = some (ofNoColon s h) := by
  cases hw : ofWire? s with
  | none => exact absurd ((ofWire?_isSome_iff s).mpr (fun hc => absurd hc h)) (by rw [hw]; simp)
  | some a =>
    rw [show a = ofNoColon s h from wire_injective (by rw [ofWire?_wire hw, wire_ofNoColon])]

@[simp] theorem ofLiteral_wire (s : String) (h : (Jose.StringOrUri.ofString? s).isSome = true) :
    (ofLiteral s h).wire = s := Jose.StringOrUri.ofLiteral_value s h

instance : Repr Subject := ⟨fun s _ => repr s.wire⟩
instance : ToString Subject := ⟨wire⟩

end Subject

/-- **A principal: a subject at an issuer** — the account key (RFC 7519
§4.1.2, OIDC Core §2). -/
structure Principal where
  issuer : Issuer
  subject : Subject
  deriving DecidableEq

namespace Principal

instance : Repr Principal := ⟨fun p _ => repr (p.issuer.toString, p.subject.wire)⟩

/-- **Two principals are one exactly when both halves are.** -/
theorem eq_iff {a b : Principal} : a = b ↔ a.issuer = b.issuer ∧ a.subject = b.subject := by
  cases a; cases b; simp

/-- **The same subject at another issuer is another principal.** -/
theorem ne_of_issuer {a b : Principal} (h : a.issuer ≠ b.issuer) : a ≠ b :=
  fun e => h (eq_iff.mp e).1

/-- …and on the wire: two principals are one exactly when their issuers'
strings and their subjects' strings are (`Issuer.toString_injective`,
`Subject.wire_injective`) — the comparison a store keyed by two text columns
makes. -/
theorem eq_iff_wire {a b : Principal} :
    a = b ↔ a.issuer.toString = b.issuer.toString ∧ a.subject.wire = b.subject.wire := by
  rw [eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1 ▸ rfl, h2 ▸ rfl⟩,
         fun ⟨h1, h2⟩ => ⟨Issuer.toString_injective h1, Subject.wire_injective h2⟩⟩

/-! ### With teeth: keying by the subject alone -/

/-- An account key: whatever a store indexes principals by. -/
abbrev Key (K : Type) := Principal → K

/-- **A key is an account key when it separates principals**: two principals
with one key are one principal. -/
def Separates {K : Type} (k : Key K) : Prop := ∀ a b, k a = k b → a = b

/-- Two principals with one subject at two issuers. -/
def sameSubjectAt (iss : String) (h : (Issuer.parse iss).toBool = true := by kernel_decide) :
    Principal :=
  ⟨Issuer.ofLiteral iss h, Subject.ofNoColon "1" (by decide)⟩

/-- **The pair is the account key, with teeth.** The counter is the key the
session layer warns about (`Auth.SessionClaims.issuer`'s docstring): `sub`
alone, under which subject `1` at one provider is subject `1` at another —
the account collision that appears the day a second identity provider is
added. -/
def principalKeySpec : Formality.Spec (Σ K : Type, Key K) where
  prop k := Separates k.2
  impl := ⟨Principal, id⟩
  satisfies := fun _ _ h => h
  counter := ⟨Subject, Principal.subject⟩
  rejects := by
    intro h
    have := h (sameSubjectAt "https://a.example") (sameSubjectAt "https://b.example") rfl
    have hi := congrArg (fun p : Principal => p.issuer.toString) this
    simp only [sameSubjectAt, Issuer.toString_ofLiteral] at hi
    revert hi; decide

end Principal

end Oauth
