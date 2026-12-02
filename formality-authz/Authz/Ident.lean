-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section
@[expose] section

/-!
# `Formality.Ownership.Ident` — who a person is, across every application

An **identity** is a subject AT an issuer: the pair an OpenID Provider vouches
for. Both halves matter — the same `sub` at another provider is another
person. It is what a grant records as its grantor (the consenting
user, not the authorization server's account number) and what every
application's policy is asked about (`Authz.Policy`).

Moved here from the first application that needed an ownership certificate
(2026-10-18). The
session certificate (`Formality.Ownership.Owner`) and the delegated-authority
certificate (`Formality.Ownership.Delegated`) are in `Authz.Ownership`; this
file is the part the grant itself needs, so it imports nothing but `Spec`.
-/

namespace Formality.Ownership

/-- An owning identity: a subject at an issuer. -/
structure Ident where
  issuer : String
  subject : String
  deriving DecidableEq, Repr

/-- **Is this `(issuer, subject)` this identity?** The admission predicate the
`Owner` certificate's proof field is stated with; `ownerSpec` pins it. -/
def Ident.admits (o : Ident) (issuer subject : String) : Bool :=
  issuer == o.issuer && subject == o.subject

/-- The plausible wrong admission: every signed-in subject (a deployment that
admits any signed-in user, under which any learner could rewrite the deck every
other learner studies). -/
def admitsAnySignedIn (_ : Ident) (_ _ : String) : Bool := true

/-- **The owner, and only the owner, is admitted**: whatever the predicate
admits is the identity (safety), and it admits the identity (so "nobody" does
not pass vacuously). Counter: any-signed-in. -/
def ownerSpec : Formality.Spec (Ident → String → String → Bool) where
  prop := fun admits =>
    (∀ o iss sub, admits o iss sub = true → iss = o.issuer ∧ sub = o.subject)
    ∧ ∀ o, admits o o.issuer o.subject = true
  impl := Ident.admits
  satisfies := ⟨fun o iss sub h => by simpa [Ident.admits] using h,
                fun o => by simp [Ident.admits]⟩
  counter := admitsAnySignedIn
  rejects := fun ⟨h, _⟩ => by
    have := h ⟨"https://op", "alice"⟩ "https://op" "bob" rfl
    simp at this

/-- **"`p` owns `r`"** under an ownership FUNCTION (every resource has exactly
one owner): the static form of `ownerOnly`, for a certificate that is minted
once rather than checked per write (`Delegated`). -/
def owns {R : Type} (owners : R → Ident) (p : Ident) (r : R) : Prop := owners r = p

instance {R : Type} (owners : R → Ident) (p : Ident) (r : R) : Decidable (owns owners p r) :=
  inferInstanceAs (Decidable (owners r = p))

end Formality.Ownership
