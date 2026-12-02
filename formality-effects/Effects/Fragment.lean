-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Mandate
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Mandate

public section

/-! **Exposed bodies**: `Vocab.picks`, `Vocab.ofSig`, `Fragment.denote`,
`Fragment.toMandate`, `Atom.denote`, `Fragment.normal`, `Fragment.usable`,
`Fragment.permitsFirst`, `Fragment.after`, `Fragment.afterAll`,
`Fragment.narrowsAtom`, `Fragment.narrows?`, `Fragment.NarrowsSound`,
`Fragment.narrowsKindsOnly`, `Fragment.narrowsAndEither`. Each is the fragment
as data, its meaning, or the decision procedure a client runs: its body IS the
statement, and a client decides `narrows? V f g` on closed fragments by
unfolding it. -/

/-!
# `Effects.Mandate.Fragment` — the mandate fragment as syntax

`Effects.Mandate` builds mandates with functions: `allowAll`, `denyAll`,
`kinds`, `atMost`, `and`. A function cannot be published, compared or decoded.
This module makes the fragment a small piece of DATA, `Fragment κ`, with a
meaning in `Mandate.Over` (`denote`) and, at a signature, in `Mandate`
(`toMandate`). Five forms:

* `allowAll`, `denyAll`;
* `only ks` — every step is picked out by one of the selectors `ks` (a
  footprint; the fragment's name for `Mandate.kinds`);
* `atMost ks n` — at most `n` steps are picked out by one of `ks` (a budget);
* `and a b`.

`κ` is the vocabulary of SELECTORS, `L` that of LETTERS (the steps of a run);
a `Vocab κ L` says which letters each selector picks out, and lists the
letters (finitely many — the narrowing procedure inspects each one). At a
signature both are the signature's kinds (`Vocab.ofSig`); at an agent's level
the selectors are calls and safety classes (`Effects.ToolSpec`).

## Two properties every fragment has

* **Blind to answers** (`toMandate_ignoresAnswers`): `toMandate` is an
  `ofOps` mandate, so slice 2a's bridge applies unchanged.
* **Blind to order** (`allows_perm`): whether a run is allowed depends only on
  how many steps of each letter it has. That is what makes the RESIDUAL
  simple: `allows_cons` — a run `l :: t` is allowed iff `l` may come first
  (`permitsFirst`) and `t` is allowed by what is left (`after`, each budget
  that picks `l` one lower). The residual is a few counters; it is the live
  monitor's state and the tool proofs' induction step, one definition for both.

## Narrowing, decided on the syntax

`narrows? V f g` decides `Narrows (f.denote V) (g.denote V)`. It reads `f` in
its NORMAL FORM (`normal`, a flat list of atoms, `allows_normal`) and `g` one
conjunct at a time (`and` on the right is exactly both, slice 1's
`narrows_and`):

* `allowAll` on the right: yes. `denyAll`: no letter is USABLE by `f` (a letter
  under a budget of zero can never occur). `only S`: every usable letter is
  picked by `S`.
* `atMost T n`: every usable letter `T` picks must be under some budget of `f`
  (else it repeats without limit), and the sum of the budgets that meet those
  letters must be at most `n`.

**`narrows?_sound`** is unconditional. The procedure is NOT complete when
`f`'s budgets overlap: it sums every budget that meets `T`, an upper bound on
the most `T`-steps `f` allows, not the maximum. `Example.overlap_incomplete`
states the witness (three pairwise-overlapping budgets of one, and "at most
one of all three") as a theorem, so the incompleteness is seen, not assumed.
A refusal there is SAFE: the server refuses the call. The
exact answer is an integer programme; v0.6.0 does not ship it.

**Why `narrows?` takes fragments and not mandates.** `Narrows` on arbitrary
mandates is undecidable. A mandate is any decidable, prefix-closed predicate
allowing the empty run. Take a Turing machine and let a run of length `n` be
allowed exactly when the machine has not halted within `n` steps: decidable,
prefix-closed, allowing `[]`. It is narrowed by `denyAll`'s complement —
`allowAll` narrows it — exactly when the machine never halts. So no procedure
decides `Narrows` for every mandate; it is decided here for the fragment only.

## `Formality.Spec`s

* `narrowsSpec` — property: `NarrowsSound`. Counter: `narrowsKindsOnly`, a
  checker that compares which letters may occur and ignores budgets, so it
  accepts `atMost 5` as narrowing `atMost 3`.
* `narrowsAndSpec` — same property. Counter: `narrowsAndEither`, which reads
  `and` on the right as "either side", a conjunction read as a choice
  . Refused by "read-only and at most three
  calls" against a writer.

## The honest wall

* **Completeness is stated only as the overlap witness**, not as the theorem
  `narrows?_complete` under disjoint budgets that the design sketches. The
  procedure is sound; its completeness on disjoint budgets is argued in the
  docstring of `narrowsAtom` and is OPEN as a theorem.
* **No answer-dependent atoms, no `or`/`not`, no argument selectors, no
  amounts, no time windows** — the tool-specification design says why each is out of
  v0.6.0.
-/

namespace Effects

namespace Mandate

open Mandate (Over)

/-! ## Vocabularies -/

/-- **A vocabulary**: which letters each selector picks out, and every letter.
`letters` is finite and complete (`mem_letters`), as `Sig.kinds` is; it is
what the narrowing procedure ranges over. -/
structure Vocab (κ : Type) (L : Type) where
  /-- Does the selector pick out the letter? -/
  sel : κ → L → Bool
  /-- Every letter. -/
  letters : List L
  mem_letters : ∀ l, l ∈ letters

namespace Vocab

variable {κ L : Type}

/-- Does one of the selectors `ks` pick out `l`? -/
@[expose] def picks (V : Vocab κ L) (ks : List κ) (l : L) : Bool := ks.any (V.sel · l)

theorem picks_nil (V : Vocab κ L) (l : L) : V.picks [] l = false := rfl

/-- **A signature's own vocabulary**: selectors and letters are its kinds, and a
kind picks out itself. -/
@[expose, reducible] def ofSig (σ : Sig.{u}) : Vocab σ.Kind σ.Kind where
  sel k l := k == l
  letters := σ.kinds
  mem_letters := σ.mem_kinds

theorem picks_ofSig (σ : Sig.{u}) (ks : List σ.Kind) (l : σ.Kind) :
    (ofSig σ).picks ks l = true ↔ l ∈ ks := by
  simp only [picks, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨k, hk, he⟩ => he ▸ hk, fun h => ⟨l, h, rfl⟩⟩

end Vocab

/-! ## The fragment -/

/-- **A mandate in the fragment, as data.** -/
inductive Fragment (κ : Type) where
  /-- Every run. -/
  | allowAll
  /-- Only the empty run. -/
  | denyAll
  /-- Every step is picked out by one of `ks`. A footprint. -/
  | only (ks : List κ)
  /-- At most `n` steps are picked out by one of `ks`. A budget. -/
  | atMost (ks : List κ) (n : Nat)
  /-- Both. -/
  | and (a b : Fragment κ)
  deriving Repr, DecidableEq, Inhabited

namespace Fragment

variable {κ L : Type}

/-- **The meaning**: the letter-generic mandate a fragment denotes. -/
@[expose] def denote (V : Vocab κ L) : Fragment κ → Over L
  | .allowAll => .allowAll
  | .denyAll => .denyAll
  | .only ks => .all (fun l => V.picks ks l = true)
  | .atMost ks n => .atMost (fun l => V.picks ks l = true) n
  | .and f g => (denote V f).and (denote V g)

/-- **At a signature, with kinds as selectors**: an event mandate that ignores
answers. -/
@[expose] def toMandate {σ : Sig.{u}} (f : Fragment σ.Kind) : Mandate σ :=
  ofOps ((f.denote (Vocab.ofSig σ)).comap σ.kind)

theorem toMandate_allows {σ : Sig.{u}} (f : Fragment σ.Kind) (t : List (Event σ)) :
    f.toMandate.allows t ↔ (f.denote (Vocab.ofSig σ)).allows (t.map (σ.kind ∘ Event.op)) := by
  simp [toMandate, ofOps_allows, Over.comap, List.map_map]

/-- **Blind to answers.** -/
theorem toMandate_ignoresAnswers {σ : Sig.{u}} (f : Fragment σ.Kind) :
    f.toMandate.IgnoresAnswers :=
  ofOps_ignoresAnswers _

/-- **`only` is `Mandate.kinds`**: the fragment's footprint means the footprint. -/
theorem only_allows_iff {σ : Sig.{u}} (ε : Footprint σ.Kind) (t : List (Event σ)) :
    (Fragment.only ε).toMandate.allows t ↔ (Mandate.kinds ε).allows t := by
  simp [toMandate_allows, denote, Over.all, Vocab.picks_ofSig, Mandate.kinds, ofOps_allows,
    OpMandate.kinds]

/-- **`atMost [k] n` is `Mandate.atMost k n`.** -/
theorem atMost_allows_iff {σ : Sig.{u}} (k : σ.Kind) (n : Nat) (t : List (Event σ)) :
    (Fragment.atMost [k] n).toMandate.allows t ↔ (Mandate.atMost k n).allows t := by
  simp only [toMandate_allows, denote, Over.atMost, Over.count, Mandate.atMost, ofOps_allows,
    OpMandate.atMost, Vocab.picks_ofSig, List.mem_singleton]
  rw [List.countP_map, List.countP_map]
  simp [Function.comp_def]

/-! ## The normal form: a flat list of atoms -/

/-- **An atom**: a footprint or a budget. `denyAll` is `only []`; `allowAll` is
the empty list of atoms. -/
inductive Atom (κ : Type) where
  | only (ks : List κ)
  | atMost (ks : List κ) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What an atom allows. -/
@[expose] def Atom.denote (V : Vocab κ L) : Atom κ → Over L
  | .only ks => .all (fun l => V.picks ks l = true)
  | .atMost ks n => .atMost (fun l => V.picks ks l = true) n

/-- **The normal form**: the conjunction of these atoms. -/
@[expose] def normal : Fragment κ → List (Atom κ)
  | .allowAll => []
  | .denyAll => [.only []]
  | .only ks => [.only ks]
  | .atMost ks n => [.atMost ks n]
  | .and f g => f.normal ++ g.normal

/-- **The normal form means the fragment.** -/
theorem allows_normal (V : Vocab κ L) (f : Fragment κ) (t : List L) :
    (f.denote V).allows t ↔ ∀ a ∈ f.normal, (a.denote V).allows t := by
  induction f with
  | allowAll => simp [denote, normal, Over.allowAll]
  | denyAll =>
    simp only [denote, normal, Over.denyAll, List.mem_singleton, forall_eq, Atom.denote,
      Over.all, Vocab.picks_nil]
    constructor
    · rintro rfl; simp
    · intro h; cases t with
      | nil => rfl
      | cons a t => exact absurd (h a (by simp)) (by simp)
  | only ks => simp [denote, normal, Atom.denote]
  | atMost ks n => simp [denote, normal, Atom.denote]
  | and f g ihf ihg =>
    simp only [denote, normal, Over.and, List.mem_append]
    rw [ihf, ihg]
    exact ⟨fun ⟨a, b⟩ x hx => hx.elim (a x) (b x), fun h => ⟨fun x hx => h x (.inl hx),
      fun x hx => h x (.inr hx)⟩⟩

/-! ## The residual -/

/-- **May the letter come first?** Every footprint picks it, and every budget
that picks it is not yet spent. -/
@[expose] def permitsFirst (V : Vocab κ L) : Fragment κ → L → Bool
  | .allowAll, _ => true
  | .denyAll, _ => false
  | .only ks, l => V.picks ks l
  | .atMost ks n, l => !V.picks ks l || 0 < n
  | .and f g, l => permitsFirst V f l && permitsFirst V g l

/-- **What is left after one step `l`**: each budget that picks `l` one lower. -/
@[expose] def after (V : Vocab κ L) : Fragment κ → L → Fragment κ
  | .allowAll, _ => .allowAll
  | .denyAll, _ => .denyAll
  | .only ks, _ => .only ks
  | .atMost ks n, l => .atMost ks (if V.picks ks l then n - 1 else n)
  | .and f g, l => .and (after V f l) (after V g l)

/-- What is left after a run. -/
@[expose] def afterAll (V : Vocab κ L) (f : Fragment κ) (t : List L) : Fragment κ :=
  t.foldl (after V) f

/-- **No budget anywhere**: footprints only (`only`, `allowAll`, `denyAll`,
and their conjunctions). What is left after any run is the fragment itself
(`afterAll_budgetFree`), so a mandate of this shape needs no history — the one
an endpoint with no principal may hold (decisions/0002 Q3). -/
@[expose] def budgetFree : Fragment κ → Bool
  | .atMost _ _ => false
  | .and a b => budgetFree a && budgetFree b
  | _ => true

theorem after_budgetFree (V : Vocab κ L) {f : Fragment κ} (hb : f.budgetFree = true) (l : L) :
    f.after V l = f := by
  induction f with
  | allowAll => rfl
  | denyAll => rfl
  | only ks => rfl
  | atMost ks n => simp [budgetFree] at hb
  | and a b iha ihb =>
    simp only [budgetFree, Bool.and_eq_true] at hb
    simp [after, iha hb.1, ihb hb.2]

theorem afterAll_budgetFree (V : Vocab κ L) {f : Fragment κ} (hb : f.budgetFree = true)
    (t : List L) : f.afterAll V t = f := by
  induction t with
  | nil => rfl
  | cons l t ih =>
    show List.foldl (after V) (f.after V l) t = f
    rw [after_budgetFree V hb]
    exact ih

/-- **The residual law**: `l :: t` is allowed iff `l` may come first and `t` is
allowed by what is left. -/
theorem allows_cons (V : Vocab κ L) (f : Fragment κ) (l : L) (t : List L) :
    (f.denote V).allows (l :: t) ↔
      f.permitsFirst V l = true ∧ ((f.after V l).denote V).allows t := by
  induction f with
  | allowAll => simp [denote, permitsFirst, after, Over.allowAll]
  | denyAll => simp [denote, permitsFirst, Over.denyAll]
  | only ks => simp [denote, permitsFirst, after, Over.all]
  | atMost ks n =>
    simp only [denote, permitsFirst, after, Over.atMost, Over.count, List.countP_cons]
    by_cases h : V.picks ks l = true <;> simp [h] <;> omega
  | and f g ihf ihg =>
    simp only [denote, permitsFirst, after, Over.and, Bool.and_eq_true]
    rw [ihf, ihg]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- **The residual of a run**: `h ++ t` is allowed iff `h` is and `t` is allowed
by what `h` leaves. The server stores `afterAll V f h`, never `h`. -/
theorem allows_append (V : Vocab κ L) (f : Fragment κ) (h t : List L) :
    (f.denote V).allows (h ++ t) ↔
      (f.denote V).allows h ∧ ((f.afterAll V h).denote V).allows t := by
  induction h generalizing f with
  | nil => simp [afterAll, (f.denote V).allows_nil]
  | cons l h ih =>
    simp only [List.cons_append, allows_cons, afterAll, List.foldl_cons]
    rw [ih]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **Blind to order**: a permutation of an allowed run is allowed. -/
theorem allows_perm (V : Vocab κ L) (f : Fragment κ) {t t' : List L} (hp : t.Perm t') :
    (f.denote V).allows t ↔ (f.denote V).allows t' := by
  rw [allows_normal, allows_normal]
  refine forall_congr' fun a => imp_congr_right fun _ => ?_
  cases a with
  | only ks => simp only [Atom.denote, Over.all]; exact ⟨fun h x hx => h x (hp.mem_iff.mpr hx),
      fun h x hx => h x (hp.mem_iff.mp hx)⟩
  | atMost ks n => simp only [Atom.denote, Over.atMost, Over.count]; rw [hp.countP_eq]

/-- **Closed under deleting letters**: a sub-run (`List.Sublist`) of an allowed
run is allowed. Every atom is a footprint or a budget, and neither is broken by
dropping a step — the fragment has no "must also do". What lets a property of a
run with markers in it (an agent's calls) be read off on its operations alone
(`Mcp.MandatedTools.world_allowed`). -/
theorem allows_sublist (V : Vocab κ L) (f : Fragment κ) {s t : List L} (hs : s.Sublist t)
    (ht : (f.denote V).allows t) : (f.denote V).allows s := by
  rw [allows_normal] at ht ⊢
  intro a ha
  have h := ht a ha
  cases a with
  | only ks => simp only [Atom.denote, Over.all] at h ⊢; exact fun x hx => h x (hs.subset hx)
  | atMost ks n =>
    simp only [Atom.denote, Over.atMost, Over.count] at h ⊢
    exact Nat.le_trans hs.countP_le h

/-! ## Narrowing -/

/-- **A letter the left side can ever use**: every footprint atom picks it, and
every budget atom that picks it is above zero. -/
@[expose] def usable (V : Vocab κ L) (f : Fragment κ) (l : L) : Bool :=
  f.normal.all fun
    | .only ks => V.picks ks l
    | .atMost ks n => !V.picks ks l || 0 < n

/-- The budgets of the normal form. -/
@[expose] def budgets (f : Fragment κ) : List (List κ × Nat) :=
  f.normal.filterMap fun
    | .only _ => none
    | .atMost ks n => some (ks, n)

theorem mem_budgets {f : Fragment κ} {ks : List κ} {n : Nat} :
    (ks, n) ∈ f.budgets ↔ Atom.atMost ks n ∈ f.normal := by
  simp only [budgets, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | only _ => simp at h
    | atMost ks' n' => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ha
  · intro h; exact ⟨_, h, rfl⟩

/-- **Every letter of an allowed run is usable.** -/
theorem usable_of_mem {V : Vocab κ L} {f : Fragment κ} {t : List L}
    (ht : (f.denote V).allows t) {l : L} (hl : l ∈ t) : f.usable V l = true := by
  rw [allows_normal] at ht
  simp only [usable, List.all_eq_true]
  intro a ha
  have := ht a ha
  cases a with
  | only ks => exact this l hl
  | atMost ks n =>
    simp only [Atom.denote, Over.atMost, Over.count] at this
    by_cases hp : V.picks ks l = true
    · have : 0 < List.countP (fun a => decide (V.picks ks a = true)) t :=
        List.countP_pos_iff.mpr ⟨l, hl, by simp [hp]⟩
      simp [hp]; omega
    · simp [hp]

/-- **One conjunct on the right.** `f` narrows:
* `allowAll` — always;
* `denyAll` — iff no letter is usable;
* `only S` — iff every usable letter is picked by `S`;
* `atMost T n` — when every usable letter `T` picks is under some budget, and
  the budgets meeting those letters sum to at most `n`. Sound always. Complete
  when `f`'s budgets are pairwise disjoint on usable letters: then a run using
  one letter of each meeting budget up to its bound is allowed and has exactly
  that sum of `T`-steps (OPEN as a theorem; `Example.overlap_incomplete` is why
  disjointness is needed). -/
@[expose] def narrowsAtom (V : Vocab κ L) (f : Fragment κ) : Fragment κ → Bool
  | .allowAll => true
  | .denyAll => V.letters.all fun l => !f.usable V l
  | .only S => V.letters.all fun l => !f.usable V l || V.picks S l
  | .atMost T n =>
    let U := V.letters.filter fun l => f.usable V l && V.picks T l
    (U.all fun l => f.budgets.any fun b => V.picks b.1 l) &&
      decide (((f.budgets.filter fun b => U.any (V.picks b.1)).map (·.2)).sum ≤ n)
  | .and _ _ => false

/-- **`narrows? V f g`**: does `f` narrow `g`? `and` on the right is both. -/
@[expose] def narrows? (V : Vocab κ L) (f : Fragment κ) : Fragment κ → Bool
  | .and a b => narrows? V f a && narrows? V f b
  | g => narrowsAtom V f g

/-- One more step adds, to the summed counts, how many predicates pick it. -/
theorem sum_countP_cons (bs : List (L → Bool)) (l : L) (t : List L) :
    (bs.map fun b => (l :: t).countP b).sum =
      (bs.map fun b => t.countP b).sum + bs.countP (fun b => b l) := by
  induction bs with
  | nil => simp
  | cons b bs ihb =>
    simp only [List.map_cons, List.sum_cons]
    rw [ihb]
    simp only [List.countP_cons]
    cases b l <;> simp
    all_goals omega

/-- Counting through a cover: if every `p`-step of `t` is picked by one of the
predicates `bs`, `t` has at most as many `p`-steps as the `bs`-steps summed. -/
theorem countP_le_sum_of_cover (p : L → Bool) (bs : List (L → Bool)) (t : List L)
    (hcov : ∀ l ∈ t, p l = true → ∃ b ∈ bs, b l = true) :
    t.countP p ≤ (bs.map fun b => t.countP b).sum := by
  induction t with
  | nil => simp
  | cons l t ih =>
    have ih := ih (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
    have hsplit := sum_countP_cons bs l t
    rw [hsplit, List.countP_cons]
    by_cases hpl : p l = true
    · obtain ⟨b, hb, hbl⟩ := hcov l (List.mem_cons_self) hpl
      have : 0 < bs.countP (fun b => b l) := List.countP_pos_iff.mpr ⟨b, hb, by simp [hbl]⟩
      simp [hpl]; omega
    · simp [hpl]; omega

theorem sum_countP_le {V : Vocab κ L} {f : Fragment κ} {t : List L}
    (ht : (f.denote V).allows t) (bs : List (List κ × Nat)) (hbs : ∀ b ∈ bs, b ∈ f.budgets) :
    (bs.map fun b => t.countP (V.picks b.1)).sum ≤ (bs.map (·.2)).sum := by
  rw [allows_normal] at ht
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ht _ (mem_budgets.mp (hbs b (List.mem_cons_self)))
    simp only [Atom.denote, Over.atMost, Over.count] at h1
    have h2 := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
    have : t.countP (V.picks b.1) = t.countP (fun a => decide (V.picks b.1 a = true)) := by
      simp
    omega

theorem narrowsAtom_sound (V : Vocab κ L) (f g : Fragment κ) (h : narrowsAtom V f g = true) :
    (f.denote V).Narrows (g.denote V) := by
  intro t ht
  cases g with
  | allowAll => trivial
  | and _ _ => simp [narrowsAtom] at h
  | denyAll =>
    simp only [narrowsAtom, List.all_eq_true, Bool.not_eq_true'] at h
    show t = []
    cases t with
    | nil => rfl
    | cons l t =>
      have := usable_of_mem ht (List.mem_cons_self)
      rw [h l (V.mem_letters l)] at this; cases this
  | only S =>
    simp only [narrowsAtom, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    intro l hl
    rcases h l (V.mem_letters l) with hu | hS
    · rw [usable_of_mem ht hl] at hu; cases hu
    · exact hS
  | atMost T n =>
    simp only [narrowsAtom, Bool.and_eq_true] at h
    obtain ⟨hcov, hsum⟩ := h
    have hsum := of_decide_eq_true hsum
    rw [List.all_eq_true] at hcov
    show Over.count _ t ≤ n
    simp only [Over.count]
    let U := V.letters.filter fun l => f.usable V l && V.picks T l
    let B := f.budgets.filter fun b => U.any (V.picks b.1)
    have hle := countP_le_sum_of_cover (V.picks T) (B.map fun b => V.picks b.1) t (by
      intro l hl hT
      have hU : l ∈ U := by
        simp [U, V.mem_letters l, usable_of_mem ht hl, hT]
      obtain ⟨b, hb, hbl⟩ := List.any_eq_true.mp (hcov l hU)
      exact ⟨V.picks b.1, List.mem_map.mpr ⟨b, List.mem_filter.mpr
        ⟨hb, List.any_eq_true.mpr ⟨l, hU, hbl⟩⟩, rfl⟩, hbl⟩)
    have hs := sum_countP_le ht B (fun b hb => (List.mem_filter.mp hb).1)
    rw [List.map_map] at hle
    have : (fun a => decide (V.picks T a = true)) = V.picks T := by funext a; simp
    rw [this]
    exact Nat.le_trans hle (Nat.le_trans hs hsum)

/-- **`narrows?` is sound**: when it says yes, every run the left side allows,
the right side allows. -/
theorem narrows?_sound (V : Vocab κ L) (f g : Fragment κ) (h : narrows? V f g = true) :
    (f.denote V).Narrows (g.denote V) := by
  induction g with
  | and a b iha ihb =>
    simp only [narrows?, Bool.and_eq_true] at h
    exact Over.narrows_and (iha h.1) (ihb h.2)
  | allowAll => exact narrowsAtom_sound V f _ h
  | denyAll => exact narrowsAtom_sound V f _ h
  | only _ => exact narrowsAtom_sound V f _ h
  | atMost _ _ => exact narrowsAtom_sound V f _ h

/-- At a signature: a sound `narrows?` gives `Mandate.Narrows` of `toMandate`. -/
theorem narrows?_sound_toMandate {σ : Sig.{u}} (f g : Fragment σ.Kind)
    (h : narrows? (Vocab.ofSig σ) f g = true) : f.toMandate.Narrows g.toMandate := by
  intro t ht
  have := (toMandate_allows f t).mp ht
  exact (toMandate_allows g t).mpr (narrows?_sound _ f g h _ this)

/-! ## The `Formality.Spec`s -/

/-- A narrowing checker. -/
abbrev Checker (κ L : Type) := Vocab κ L → Fragment κ → Fragment κ → Bool

/-- **A checker is sound**: its yes is `Narrows`. -/
@[expose] def NarrowsSound (chk : Checker κ L) : Prop :=
  ∀ V f g, chk V f g = true → (f.denote V).Narrows (g.denote V)

/-- **The plausible mistake**: compare which letters may occur,
ignore the budgets. `atMost T n` on the right is read as `only T`'s check, so
"at most 5" narrows "at most 3". -/
@[expose] def narrowsKindsOnly (V : Vocab κ L) (f : Fragment κ) : Fragment κ → Bool
  | .and a b => narrowsKindsOnly V f a && narrowsKindsOnly V f b
  | .atMost T _ => V.letters.all fun l => !f.usable V l || !V.picks T l ||
      f.budgets.any fun b => V.picks b.1 l
  | g => narrowsAtom V f g

/-- **The other plausible mistake**: `and` on the right read
as "either side". -/
@[expose] def narrowsAndEither (V : Vocab κ L) (f : Fragment κ) : Fragment κ → Bool
  | .and a b => narrowsAndEither V f a || narrowsAndEither V f b
  | g => narrowsAtom V f g

namespace Example

/-- Three letters, each its own selector. -/
inductive ABC where
  | a | b | c
  deriving DecidableEq, Repr

/-- The vocabulary of `ABC`: a letter picks out itself. -/
@[expose] def abc : Vocab ABC ABC where
  sel k l := k == l
  letters := [.a, .b, .c]
  mem_letters l := by cases l <;> simp

/-- **The incompleteness witness**: budgets of one on `{a,b}`, `{b,c}`, `{a,c}`
allow at most one step in all (two steps would put two in one pair), so the
left side narrows "at most one of `{a,b,c}`" — and `narrows?` says no. -/
@[expose] def pairs : Fragment ABC :=
  .and (.atMost [.a, .b] 1) (.and (.atMost [.b, .c] 1) (.atMost [.a, .c] 1))

theorem pairs_narrows : (pairs.denote abc).Narrows ((Fragment.atMost [.a, .b, .c] 1).denote abc) := by
  intro t ht
  simp only [pairs, denote, Over.and, Over.atMost, Over.count] at ht ⊢
  obtain ⟨h1, h2, h3⟩ := ht
  -- every step is one of a, b, c; count by letter
  have key : ∀ t : List ABC,
      t.countP (fun l => decide (abc.picks [.a, .b, .c] l = true)) * 2 =
        t.countP (fun l => decide (abc.picks [.a, .b] l = true)) +
        t.countP (fun l => decide (abc.picks [.b, .c] l = true)) +
        t.countP (fun l => decide (abc.picks [.a, .c] l = true)) := by
    intro t
    induction t with
    | nil => simp
    | cons l t ih => cases l <;> simp [abc, Vocab.picks] at ih ⊢ <;> omega
  have := key t
  omega

theorem overlap_incomplete :
    narrows? abc pairs (.atMost [.a, .b, .c] 1) = false := by decide

/-- A writer, and "read-only and at most three": the counter `narrowsAndEither`
accepts the writer because it is within "at most three". -/
@[expose] def oneWrite : Fragment ABC := .and (.only [.c]) (.atMost [.c] 1)

@[expose] def readOnlyAndThree : Fragment ABC := .and (.only [.a, .b]) (.atMost [.a, .b, .c] 3)

end Example

open _root_.Effects.Mandate.Fragment.Example in
/-- **`Formality.Spec`: `narrows?` is sound, and ignoring budgets is not.**
Witness: `atMost [a] 5` against `atMost [a] 3`, at the run of four `a`s. -/
def narrowsSpec : Formality.Spec (Checker ABC ABC) where
  prop := NarrowsSound
  impl := narrows?
  satisfies := narrows?_sound
  counter := narrowsKindsOnly
  rejects hs := by
    have h := hs abc (.atMost [.a] 5) (.atMost [.a] 3) (by decide) [.a, .a, .a, .a]
      (by decide)
    exact absurd h (by decide)

open _root_.Effects.Mandate.Fragment.Example in
/-- **`Formality.Spec`: `and` on the right is both, not either.** Witness: one
write against "read-only and at most three", at the run `[c]`. -/
def narrowsAndSpec : Formality.Spec (Checker ABC ABC) where
  prop := NarrowsSound
  impl := narrows?
  satisfies := narrows?_sound
  counter := narrowsAndEither
  rejects hs := by
    have h := hs abc oneWrite readOnlyAndThree (by decide) [.c] (by decide)
    exact absurd h (by decide)

end Fragment

end Mandate

end Effects
