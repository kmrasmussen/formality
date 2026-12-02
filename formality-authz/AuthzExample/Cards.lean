-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import all Init.Data.Repr
public import Authz.Prog

public section
@[expose] section

/-!
# "Write my cards from last year" — the generic layer, on a second app

The target example for the generic layer (2026-10-18), on a toy card deck
(the shape of a first card app, without touching it, whose
migration is a later step). It
exercises all three parts of the A+C design at once:

* **footprint (C)**: the operation's type says it may read and write cards,
  and nothing else; the grant must hold `cards:read` before its first effect;
* **policy (A)**: every write is checked against the deck's chosen policy, `ownerOnly`
  — the grantor's cards only;
* **a RAR filter (A, app-owned `Covered`, K1-b)**: an `authorization_details`
  entry `{createdIn := 2025}` lets the agent write only cards created in 2025,
  decided against each card as it is written.

The operation itself is ordinary Lean: a `for` loop over the deck, an `if`,
a counter — and it reads its own grant (`g.grantor`, `g.details`) to decide
what to try. The PEP does not trust that: a sloppier operation that tries
every card is refused as a whole (all or nothing), and the theorems below
hold for EVERY body, not for this one.
-/

namespace Authz.Cards

open Formality.Ownership (Ident)

/-- A card: who owns it (an OIDC identity), when it was created, its front. -/
structure Card where
  id : Nat
  owner : Ident
  createdIn : Nat
  front : String
  deriving DecidableEq, Repr

structure Deck where
  cards : List Card
  deriving Repr

def Deck.card? (d : Deck) (id : Nat) : Option Card := d.cards.find? (·.id == id)

/-- The RAR entry: "cards created in this year". -/
structure CardFilter where
  createdIn : Nat
  deriving DecidableEq, Repr

def cardsRead : Oauth.ScopeToken := ⟨"cards:read", by decide⟩

inductive Kind where
  | readCard
  | writeCard
  deriving DecidableEq, Repr

def Kind.need : Kind → Need
  | .readCard => .scope cardsRead
  | .writeCard => .detail

inductive Call (g : Grant CardFilter) where
  | readCard (id : Nat)
  | writeCard (id : Nat) (front : String)

def Call.kind {g : Grant CardFilter} : Call g → Kind
  | .readCard _ => .readCard
  | .writeCard _ _ => .writeCard

def Call.Ret {g : Grant CardFilter} : Call g → Type
  | .readCard _ => Option Card
  | .writeCard _ _ => Unit

/-- A write: set a card's front. -/
structure SetFront where
  id : Nat
  front : String
  deriving DecidableEq, Repr

def Deck.apply (d : Deck) (w : SetFront) : Deck :=
  ⟨d.cards.map fun c => if c.id = w.id then { c with front := w.front } else c⟩

/-- **The filter**: the card exists and some entry of the grant names the
year it was created. Checked against the card AS IT IS when written. -/
def Covers (g : Grant CardFilter) (d : Deck) (id : Nat) : Prop :=
  match d.card? id with
  | some c => ∃ f ∈ g.details, f.createdIn = c.createdIn
  | none => False

instance (g : Grant CardFilter) (d : Deck) (id : Nat) : Decidable (Covers g d id) := by
  unfold Covers; split <;> infer_instance

def Call.denote (g : Grant CardFilter) (_ : Ctx) (d : Deck) : (e : Call g) → Option (e.Ret × List SetFront)
  | .readCard id => some (d.card? id, [])
  | .writeCard id front => (d.card? id).map fun _ => ((), [⟨id, front⟩])

def Call.request {g : Grant CardFilter} : Call g → Nat
  | .readCard id => id
  | .writeCard id _ => id

/-- Who owns card `id` in deck `d`. -/
def cardOwner (d : Deck) (id : Nat) : Option Ident := (d.card? id).map (·.owner)

/-- **The card app, declared.** -/
abbrev cards : App where
  Detail := CardFilter
  Data := Deck
  Kind := Kind
  kinds := [.readCard, .writeCard]
  mem_kinds := fun k => by cases k <;> decide
  need := Kind.need
  -- One scope: flat, declared.
  scopeOrder := .flat
  Eff := Call
  kind := Call.kind
  Ret := Call.Ret
  Req := Nat
  request := fun _ _ e => e.request
  Covered := Covers
  Write := SetFront
  apply := Deck.apply
  denote := Call.denote
  -- The deck's policy, chosen explicitly: owner-only over each card's owner.
  policy := Formality.Ownership.ownerOnly (fun w => [w.id]) cardOwner

unif_hint (A : App) where A =?= cards ⊢ A.Detail =?= CardFilter
unif_hint (A : App) where A =?= cards ⊢ A.Data =?= Deck
unif_hint (A : App) where A =?= cards ⊢ A.Write =?= SetFront
unif_hint (A : App) where A =?= cards ⊢ A.Kind =?= Kind

/-! ## The operation the target example asks for -/

section Op
variable {ε : Effects.Footprint Kind} {g : Grant CardFilter}

def readCard (id : Nat) (h : Kind.readCard ∈ ε := by decide) : Prog cards ε g (Option Card) :=
  Prog.perform (A := cards) (Call.readCard id) h

def writeCard (id : Nat) (front : String) (h : Kind.writeCard ∈ ε := by decide) : Prog cards ε g Unit :=
  Prog.perform (A := cards) (Call.writeCard id front) h

/-- **"Write my cards from last year"**: for each card id, read it; if it is
the grantor's and from a year the grant names, rewrite its front. Ordinary
Lean — and it reads its own grant to decide what to try. -/
def rewriteMine (ids : List Nat) (rewrite : String → String) :
    Prog cards [.readCard, .writeCard] g Nat := do
  let mut n := 0
  for id in ids do
    if let some c ← readCard id then
      if c.owner = g.grantor ∧ g.details.any (·.createdIn == c.createdIn) then
        writeCard id (rewrite c.front)
        n := n + 1
  return n

/-- **The sloppy version**: rewrites every card it can read. The PEP refuses
it as a whole the moment it reaches a card the grant does not reach. -/
def rewriteAll (ids : List Nat) (rewrite : String → String) :
    Prog cards [.readCard, .writeCard] g Unit := do
  for id in ids do
    if let some c ← readCard id then
      writeCard id (rewrite c.front)

end Op

/-! ## What holds for EVERY body under this app -/

theorem find?_map_id (cs : List Card) (f : Card → Card) (hf : ∀ c, (f c).id = c.id) (id : Nat) :
    (cs.map f).find? (·.id == id) = (cs.find? (·.id == id)).map f := by
  rw [List.find?_map]
  have : ((fun x : Card => x.id == id) ∘ f) = (fun x => x.id == id) := funext fun c => by simp [hf]
  rw [this]

/-- A write changes no card's owner or year. -/
theorem card?_apply (d : Deck) (w : SetFront) (id : Nat) :
    ((d.apply w).card? id).map (fun c => (c.owner, c.createdIn)) =
      (d.card? id).map (fun c => (c.owner, c.createdIn)) := by
  unfold Deck.apply Deck.card?
  rw [find?_map_id _ _ (fun c => by by_cases h : c.id = w.id <;> simp [h])]
  cases d.cards.find? (·.id == id) with
  | none => rfl
  | some c => by_cases h : c.id = w.id <;> simp [h]

theorem card?_applyAll (d : Deck) (ws : List SetFront) (id : Nat) :
    ((cards.applyAll d ws).card? id).map (fun c => (c.owner, c.createdIn)) =
      (d.card? id).map (fun c => (c.owner, c.createdIn)) := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih => exact (ih (d.apply w)).trans (card?_apply d w id)

theorem owner_applyAll (d : Deck) (ws : List SetFront) (id : Nat) :
    cardOwner (cards.applyAll d ws) id = cardOwner d id := by
  have := congrArg (Option.map Prod.fst) (card?_applyAll d ws id)
  rw [Option.map_map, Option.map_map] at this
  exact this

/-- **Every card any body writes was the grantor's** — in the tables the run
started from. From the generic `interp_admitted`, and this app's law that writes
do not move ownership. -/
theorem interp_writes_own (g : Grant CardFilter) (ctx : Ctx) {ε : Effects.Footprint Kind} {α : Type}
    (body : Prog cards ε g α) (d : Deck) (a : α) (ws : List SetFront)
    (h : interp g ctx d body = .ok (a, ws)) :
    ∀ w ∈ ws, (d.card? w.id).map (·.owner) = some g.grantor := by
  intro w hw
  obtain ⟨pre, ws₁, _, hok⟩ := interp_admitted g ctx body d a ws h w hw ((), w.id) (List.mem_singleton.mpr rfl)
  have e1 := owner_applyAll d pre w.id
  have e2 := owner_applyAll (cards.applyAll d pre) ws₁ w.id
  obtain ⟨hown, _, _⟩ := hok
  have : cardOwner d w.id = some g.grantor := by
    rcases hown with h' | h'
    · rw [← e1]; exact h'
    · rw [← e1, ← e2]; exact h'
  exact this

/-- **Every card any body writes was created in a year the grant names** — the
RAR filter, from the generic trace. -/
theorem interp_writes_filtered (g : Grant CardFilter) (ctx : Ctx) {ε : Effects.Footprint Kind} {α : Type}
    (body : Prog cards ε g α) (d : Deck) (a : α) (ws : List SetFront)
    (h : interp g ctx d body = .ok (a, ws)) :
    ∀ w ∈ ws, ∃ c, d.card? w.id = some c ∧ ∃ f ∈ g.details, f.createdIn = c.createdIn := by
  intro w hw
  obtain ⟨pre, ws₁, e, r, _, ⟨hn, hd, _⟩, hw₁⟩ := (interp_trace g ctx body d a ws h).mem w hw
  cases e with
  | readCard id =>
    have : (some ((cards.applyAll d pre).card? id, []) : Option (Option Card × List SetFront)) = some (r, ws₁) := hd
    cases this; cases hw₁
  | writeCard id front =>
    change ((cards.applyAll d pre).card? id).map (fun _ => ((), [⟨id, front⟩])) = some (r, ws₁) at hd
    change Covers g (cards.applyAll d pre) id at hn
    unfold Covers at hn
    cases hc : (cards.applyAll d pre).card? id with
    | none => rw [hc] at hd; cases hd
    | some c =>
      rw [hc] at hd hn
      cases hd
      have hw' : w = ⟨id, front⟩ := List.mem_singleton.mp hw₁
      subst hw'
      have := card?_applyAll d pre id
      rw [hc] at this
      cases hc0 : d.card? id with
      | none => rw [hc0] at this; cases this
      | some c0 =>
        rw [hc0] at this
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨f, hf, hfy⟩ := hn
        exact ⟨c0, rfl, f, hf, hfy.trans this.2⟩

/-! ## Teeth -/

def alice : Ident := ⟨"https://op.example", "alice"⟩
def bob : Ident := ⟨"https://op.example", "bob"⟩

/-- The AS's issuer: the `iss` of its access tokens. -/
def asIssuer : String := "https://as.example"

/-- Alice (AS account 1) grants writes to her 2025 cards. -/
def aliceGrant : Grant CardFilter :=
  { id := id% 1, tenant := 1, grantor := alice, client := .ofOpaque "agent",
    scopes := ⟨[cardsRead], by decide⟩, details := [⟨2025⟩] }

/-- Card 1: Alice's, 2025. Card 2: Bob's, 2025. Card 3: Alice's, 2024.
Card 4, 2025, is owned by `https://as.example`'s subject `"1"` — the identity
an access token for Alice's account names (`Grant.tokenSubject`), which is
NOT Alice: an AS account number at the AS is not a person at an OP. -/
def deck : Deck :=
  ⟨[⟨1, alice, 2025, "a"⟩, ⟨2, bob, 2025, "b"⟩, ⟨3, alice, 2024, "c"⟩,
    ⟨4, ⟨asIssuer, "1"⟩, 2025, "d"⟩]⟩

def ctx0 : Ctx := ⟨"rs", 0⟩

example : (runUnder aliceGrant ctx0 deck (rewriteMine [1, 2, 3] (· ++ "!"))).written = [⟨1, "a!"⟩] := by
  decide
example : (runUnder aliceGrant ctx0 deck (rewriteAll [1, 2, 3] (· ++ "!"))).written = [] := by
  decide

abbrev WriteInterp := (g : Grant CardFilter) → Ctx → Deck → Prog cards [.writeCard] g Unit →
  Except (Refusal Nat) (Unit × List SetFront)

/-- **The ownership check, with teeth.** Counter: the PEP that checks needs
but not ownership — Alice's grant rewrites Bob's 2025 card. -/
def ownershipSpec : Formality.Spec WriteInterp where
  prop i := ∀ g ctx d body a ws, i g ctx d body = .ok (a, ws) →
    ∀ w ∈ ws, (d.card? w.id).map (·.owner) = some g.grantor
  impl := fun g ctx d body => interp g ctx d body
  satisfies := fun g ctx d body a ws h => interp_writes_own g ctx body d a ws h
  counter := fun g ctx d body => interpIgnoringOwner g ctx d body
  rejects := by
    intro h
    have := h aliceGrant ctx0 deck (writeCard 2 "mine now") () [⟨2, "mine now"⟩] (by rfl) _
      (List.mem_singleton.mpr rfl)
    revert this
    decide

/-- **The RAR filter, with teeth.** Counter: the scope-only PEP, which lets a
`.detail`-gated write through — Alice's grant rewrites her 2024 card. -/
def filterSpec : Formality.Spec WriteInterp where
  prop i := ∀ g ctx d body a ws, i g ctx d body = .ok (a, ws) →
    ∀ w ∈ ws, ∃ c, d.card? w.id = some c ∧ ∃ f ∈ g.details, f.createdIn = c.createdIn
  impl := fun g ctx d body => interp g ctx d body
  satisfies := fun g ctx d body a ws h => interp_writes_filtered g ctx body d a ws h
  counter := fun g ctx d body => interpScopeOnly g ctx d body
  rejects := by
    intro h
    obtain ⟨c, hc, f, hf, hy⟩ := h aliceGrant ctx0 deck (writeCard 3 "x") () [⟨3, "x"⟩] (by rfl) _
      (List.mem_singleton.mpr rfl)
    have : c = ⟨3, alice, 2024, "c"⟩ := Option.some.inj (hc.symm.trans rfl)
    subst this
    simp [aliceGrant] at hf
    subst hf
    cases hy

/-- **The policy is asked about the person who consented, with teeth**.
Counter: the PEP that asks the SAME policy about the access
token's `(iss, sub)` — the AS's issuer and Alice's account number — the
self-contained-JWT habit of treating `sub` as the user. Its write to card 4
(owned by "subject 1 at the AS", which is not Alice) goes through; the real
PEP asks about `alice` and refuses it. -/
def grantorSpec : Formality.Spec WriteInterp where
  prop i := ∀ g ctx d body a ws, i g ctx d body = .ok (a, ws) →
    ∀ w ∈ ws, (d.card? w.id).map (·.owner) = some g.grantor
  impl := fun g ctx d body => interp g ctx d body
  satisfies := fun g ctx d body a ws h => interp_writes_own g ctx body d a ws h
  counter := fun g ctx d body => interpAsTokenSubject asIssuer g ctx d body
  rejects := by
    intro h
    have := h aliceGrant ctx0 deck (writeCard 4 "x") () [⟨4, "x"⟩] (by rfl) _
      (List.mem_singleton.mpr rfl)
    revert this
    decide

/-- And the real PEP refuses that write: the policy is asked about `alice`. -/
example : (runUnder aliceGrant ctx0 deck (writeCard (ε := [.writeCard]) 4 "x")).written = [] := by
  decide

end Authz.Cards
