-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Introspected

public section
@[expose] section

/-!
# `Formality.Ownership` — the owner signed in, and authority the grantor delegated

FRAMEWORK CODE, moved from the first application that needed it
(2026-10-18). Generic over the app: an app supplies a resource
type and a policy, nothing else. `Ident`, `ownerSpec` and `owns` are in
`Authz.Ident` (the grant needs them); `ownerOnly` is in `Authz.App`.

## Two certificates

* `Owner identOf owners r` — **the owner of `r`, signed in**: a principal
  (of whatever session type the app's sign-in produces) and a PROOF that its
  identity is `owners r`. formality-authz may not import the sign-in glue
  (`#forbid_imports Oidc Auth` in `Authz.lean`), so the principal type and how
  its identity is read (`identOf`) are parameters; an application instantiates
  them at its own principal type.
* `Delegated dec x may r` — **authority over `r` an agent holds under a
  grant**: the grant as a `Granted` (loaded from the PEP's own table, or the
  AS's signed introspection answer — there is no third producer), and a PROOF
  that the app's chosen relation `may` admits the grant's GRANTOR — the
  consenting identity the AS recorded (`Granted.grantor_recorded`) — for `r`.

`may` is a parameter with no default, exactly as `App.policy` is a field with
no default: the app names its relation (`owns owners` for owner-only).
-/

namespace Formality.Ownership

variable {R : Type}

/-- **The owner of `r`, signed in.** A principal, and the proof that its
identity is `owners r`. Principal pattern (proof field, not private
constructor). -/
structure Owner {P : Type} (identOf : P → Ident) (owners : R → Ident) (r : R) where
  principal : P
  isOwner : (owners r).admits (identOf principal).issuer (identOf principal).subject = true

/-- The owner of `r` this principal is, if it is. -/
def Owner.of? {P : Type} (identOf : P → Ident) (owners : R → Ident) (r : R) (p : P) :
    Option (Owner identOf owners r) :=
  if h : (owners r).admits (identOf p).issuer (identOf p).subject = true then some ⟨p, h⟩ else none

/-- **Every `Owner` IS the resource's owner** — for every value of the type. -/
theorem Owner.is_owner {P : Type} {identOf : P → Ident} {owners : R → Ident} {r : R}
    (w : Owner identOf owners r) : identOf w.principal = owners r := by
  obtain ⟨h1, h2⟩ := ownerSpec.satisfies.1 _ _ _ w.isOwner
  cases hi : identOf w.principal
  rw [hi] at h1 h2
  simp only at h1 h2
  rw [h1, h2]

/-- **`Owner.of?` admits exactly the owner.** -/
theorem Owner.of?_isSome {P : Type} (identOf : P → Ident) (owners : R → Ident) (r : R) (p : P) :
    (Owner.of? identOf owners r p).isSome = true ↔
      (identOf p).issuer = (owners r).issuer ∧ (identOf p).subject = (owners r).subject := by
  unfold Owner.of?
  split
  · rename_i h; simpa [Ident.admits] using h
  · rename_i h; simpa [Ident.admits] using h

open Authz Oauth.AccessToken Oauth.Introspection

/-- **Authority over `r` an agent holds under a grant**: the grant, established
by one of the two producers (`Granted`), and the proof that the app's relation
`may` admits the grant's grantor — the identity that CONSENTED, as the AS
recorded it — for `r`. -/
structure Delegated {D : Type} (dec : DetailsDecoder (List D)) (x : Expected)
    (may : Ident → R → Prop) (r : R) where
  granted : Granted dec x
  admitted : may granted.grant.grantor r

/-- Mint a `Delegated` from an established grant, if the relation admits its
grantor. The only constructor a caller needs. -/
def Delegated.of? {D : Type} {dec : DetailsDecoder (List D)} {x : Expected}
    (may : Ident → R → Prop) [∀ p r, Decidable (may p r)] (r : R) (a : Granted dec x) :
    Option (Delegated dec x may r) :=
  if h : may a.grant.grantor r then some ⟨a, h⟩ else none

/-- **`Delegated.of?` admits exactly the grants whose grantor `may` admits.** -/
theorem Delegated.of?_isSome {D : Type} {dec : DetailsDecoder (List D)} {x : Expected}
    (may : Ident → R → Prop) [∀ p r, Decidable (may p r)] (r : R) (a : Granted dec x) :
    (Delegated.of? may r a).isSome = true ↔ may a.grant.grantor r := by
  unfold Delegated.of?; split <;> simp_all

/-- **Under owner-only, a `Delegated` is the owner's grant** — the consenting
identity IS `owners r`. -/
theorem Delegated.grantor_owns {D : Type} {dec : DetailsDecoder (List D)} {x : Expected}
    {owners : R → Ident} {r : R} (d : Delegated dec x (owns owners) r) :
    d.granted.grant.grantor = owners r :=
  d.admitted.symm

/-- For the log: who consented, and to which client. -/
def Delegated.describe {D : Type} {dec : DetailsDecoder (List D)} {x : Expected}
    {may : Ident → R → Prop} {r : R} (d : Delegated dec x may r) : String :=
  s!"grant {d.granted.grant.id} by {d.granted.grant.grantor.subject} at {d.granted.grant.grantor.issuer} to {d.granted.tokenClient.wire}"

end Formality.Ownership
