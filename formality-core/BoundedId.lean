-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

-- Run-time Lean-free, and Lean-free at EVERY phase: nothing here imports a
-- `Lean*` module, not even `meta`. `declare_id` is a macro (MacroM has the
-- current namespace, which is all it needs), so a legacy (non-`module`)
-- importer — which holds its imports at every phase — still links no libLean.
-- Pinned like `Spec`, by `CoreAll`'s `#forbid_runtime_imports` walk, and not by
-- `#lean_free_at_runtime`, whose `meta import LeanFree` would undo exactly that.

/-!
# `BoundedId` — an id that is exact on every boundary it crosses

**The defect it removes.** An id was a `Nat`, and every boundary converted it
by hand: `Int64.ofNat` into SQLite (which wraps: `2^64 + 5 ↦ 5`, so a forged
large number aliases a real row), `Int64.toNatClampNeg` out of it (which reads
`-1` as row `0`), `String.toNat?` out of a URL (which accepts `"007"` and
`"1_000"`, two spellings of one id). Each boundary was a private decision, and
each was wrong in a different direction.

**The type.** `BoundedId tag` is a `Nat` with a proof that it is below
`idBound = 2^53`. An id at or above the bound has no inhabitant, so no encoder
can wrap one (`toInt64_injective`), and every decoder is one of three named
functions that refuse — with a `BoundError` saying what came in — rather than
reduce. `tag` is a phantom naming the kind of id: two ids declared with
`declare_id` are different types and do not unify.

**Why 2^53.** One constant chosen so that an id is exact on every boundary: a
SQLite INTEGER (`< 2^63`), a JSON number under I-JSON (RFC 7493 §2.2: integers
beyond ±(2^53−1) SHOULD NOT be numbers), and a JavaScript `Number`
(`Number.MAX_SAFE_INTEGER = 2^53 − 1`). A widely regarded best practice,
cited, not an opinion of ours. The cost — an id in `[2^53, 2^63)` that
SQLite could store is refused on read — never arises from autoincrement rowids.

**Literals.** `id% 5` (checked by `decide`), not `(5 : TenantId)`: in Lean 4.35
instance search does not evaluate a bound check on a literal, and the only
`OfNat` instances that synthesize wrap or clamp, which is the defect
(`BoundedId.SelfTest` pins the refusal).

**What it does not say.** Who may mint an id of a kind. That is the owning
package's story (`#mints`, a private constructor upstream); this type only makes
the number exact.
-/

@[expose] public section

namespace Formality

/-- The exclusive bound on every id: 2^53. One constant, chosen so an id is exact
on EVERY boundary it crosses: a SQLite INTEGER (< 2^63), a JSON number (I-JSON,
RFC 7493 §2.2: integers beyond ±(2^53−1) SHOULD NOT be numbers), and a JavaScript
Number (`Number.MAX_SAFE_INTEGER`). Widely regarded best practice, cited. -/
abbrev idBound : Nat := 2 ^ 53

/-- **An id of kind `tag`.** `tag` is a phantom: `BoundedId `A.TenantId` and
`BoundedId `A.GrantId` are different types, and passing one for the other is a
type mismatch (pinned in `BoundedId.SelfTest`). Declare one with `declare_id`,
which derives the tag from the declared name so it cannot be copied wrongly.

Nat-backed rather than `UInt64`-backed: every value is below 2^63, so it is an
unboxed scalar at run time anyway, and proofs stay in `omega`'s language. **No
arithmetic instances, deliberately**: `succ?` is the only operation, and it is
checked. -/
structure BoundedId (tag : Lean.Name) where
  /-- The number. Below `idBound`, always. -/
  val  : Nat
  /-- The bound. A literal discharges it by `decide`. -/
  isLt : val < idBound := by decide
  deriving DecidableEq, Hashable, Ord, Repr

/-- Why a decode refused. Each case says what came in; none of them wraps,
clamps or reduces. -/
inductive BoundError where
  /-- A signed input below zero (a SQL INTEGER read from a column). -/
  | negative     (i : Int)
  /-- An input at or above `idBound`. -/
  | tooLarge     (n : Nat)
  /-- A text that is not the one canonical decimal spelling of a number:
  `""`, `"007"`, `"1_000"`, `"+5"`, `" 5"`. (`String.toNat?` accepts the first
  three non-empty ones' shapes `"007"` and `"1_000"`.) -/
  | notCanonical (s : String)
  deriving DecidableEq, Repr

namespace BoundedId

variable {tag : Lean.Name}

/-! ## Equality is equality of the number -/

@[ext] theorem ext {a b : BoundedId tag} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem val_inj {a b : BoundedId tag} : a.val = b.val ↔ a = b :=
  ⟨ext, fun h => h ▸ rfl⟩

/-! ## The boundary decoders: every way an id enters the program -/

/-- From an unbounded number: the number itself, or `tooLarge`. Never reduced. -/
def ofNat? (n : Nat) : Except BoundError (BoundedId tag) :=
  if h : n < idBound then .ok ⟨n, h⟩ else .error (.tooLarge n)

/-- From a SQL INTEGER column (an `Int64`): the number itself, `negative`, or
`tooLarge`. Never clamped: `-1` is refused, not read as row `0`. -/
def ofInt64? (i : Int64) : Except BoundError (BoundedId tag) :=
  if 0 ≤ i.toInt then ofNat? i.toInt.toNat else .error (.negative i.toInt)

/-- From text (a path segment, a query value, a `sub` claim): the **canonical
decimal** spelling only — non-empty, ASCII digits, and exactly what `render`
prints for the number it denotes. So `"007"`, `"1_000"`, `"+5"` and `""` are
`notCanonical`, and an id has one spelling (`render_of_ofDecimal?`).

Canonical is defined as *the text `render` would produce* (`n.repr = s`), not by
a second grammar beside `render`: the two cannot disagree.

Cost: the digits are read into a `Nat` before the bound is checked, so a very
long digit string costs time quadratic in its length; a caller reading
untrusted text bounds its length first (as a request-body limit does). -/
def ofDecimal? (s : String) : Except BoundError (BoundedId tag) :=
  let cs := s.toList
  if cs ≠ [] ∧ cs.all Char.isDigit = true then
    let n := Nat.ofDigitChars 10 cs 0
    if n.repr = s then ofNat? n else .error (.notCanonical s)
  else .error (.notCanonical s)

/-! ## The encoders -/

/-- Into a SQL INTEGER. Exact, because every id is below 2^63
(`toInt64_injective`). -/
def toInt64 (x : BoundedId tag) : Int64 := Int64.ofNat x.val

/-- The canonical decimal spelling. -/
def render (x : BoundedId tag) : String := Nat.repr x.val

instance : ToString (BoundedId tag) := ⟨render⟩

instance : LT (BoundedId tag) := ⟨fun a b => a.val < b.val⟩
instance : LE (BoundedId tag) := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : BoundedId tag) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : BoundedId tag) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- The next id, if it is still below the bound. The only arithmetic, checked. -/
def succ? (x : BoundedId tag) : Option (BoundedId tag) :=
  if h : x.val + 1 < idBound then some ⟨x.val + 1, h⟩ else none

/-! ## The generic theorems: one proof each, for every id ever declared -/

theorem val_lt_int64 (x : BoundedId tag) : x.val < 2 ^ 63 :=
  Nat.lt_trans x.isLt (by decide)

/-- `ofNat?` never changes the number. -/
theorem ofNat?_exact {n : Nat} {x : BoundedId tag} (h : ofNat? n = .ok x) : x.val = n := by
  unfold ofNat? at h
  split at h
  · cases h; rfl
  · cases h

/-- `ofNat?` reads every number in range. -/
theorem ofNat?_complete {n : Nat} (h : n < idBound) : ofNat? (tag := tag) n = .ok ⟨n, h⟩ := by
  simp [ofNat?, h]

/-- `ofNat?` refuses exactly the numbers at or above the bound. -/
theorem ofNat?_tooLarge {n : Nat} (h : ¬ n < idBound) :
    ofNat? (tag := tag) n = .error (.tooLarge n) := by
  simp [ofNat?, h]

/-- `ofInt64?` never changes the number: what it reads is what the column held. -/
theorem ofInt64?_exact {i : Int64} {x : BoundedId tag} (h : ofInt64? i = .ok x) :
    (x.val : Int) = i.toInt := by
  unfold ofInt64? at h
  split at h
  · rw [ofNat?_exact h]; exact Int.toNat_of_nonneg ‹_›
  · cases h

/-- The SQL round trip. -/
theorem ofInt64?_toInt64 (x : BoundedId tag) : ofInt64? x.toInt64 = .ok x := by
  have h : (Int64.ofNat x.val).toInt = x.val := Int64.toInt_ofNat_of_lt x.val_lt_int64
  simp only [ofInt64?, toInt64, h, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  exact ofNat?_complete x.isLt

/-- **The `2^64 + 5` defect, unrepresentable**: distinct ids are distinct
SQL integers. `Int64.ofNat` wraps only at 2^64, and no id gets there. -/
theorem toInt64_injective : Function.Injective (toInt64 (tag := tag)) := by
  intro a b h
  have ha : (Int64.ofNat a.val).toInt = a.val := Int64.toInt_ofNat_of_lt a.val_lt_int64
  have hb : (Int64.ofNat b.val).toInt = b.val := Int64.toInt_ofNat_of_lt b.val_lt_int64
  have : (a.val : Int) = b.val := by
    rw [← ha, ← hb]; exact congrArg Int64.toInt h
  exact ext (Int.ofNat.inj this)

/-- The text round trip. -/
theorem ofDecimal?_render (x : BoundedId tag) : ofDecimal? x.render = .ok x := by
  have hl : x.render.toList = Nat.toDigits 10 x.val := Nat.toList_repr
  have hc : x.render.toList ≠ [] ∧ x.render.toList.all Char.isDigit = true := by
    rw [hl]
    exact ⟨Nat.toDigits_ne_nil, List.all_eq_true.mpr fun _ hm =>
      Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm⟩
  have hn : Nat.ofDigitChars 10 x.render.toList 0 = x.val := by
    rw [hl]; exact Nat.ofDigitChars_ten_toDigits
  unfold ofDecimal?
  dsimp only
  have hr : x.val.repr = x.render := rfl
  rw [ite_eq_left hc, hn, ite_eq_left hr]
  exact ofNat?_complete x.isLt

/-- **One spelling per id**: whatever text `ofDecimal?` accepts is exactly what
`render` prints, so two texts never decode to one id. -/
theorem render_of_ofDecimal? {s : String} {x : BoundedId tag} (h : ofDecimal? s = .ok x) :
    x.render = s := by
  unfold ofDecimal? at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hr
      simp only [render, ofNat?_exact h]
      exact hr
    · cases h
  · cases h

/-- `succ?` is the successor, whenever there is one. -/
theorem succ?_val {x y : BoundedId tag} (h : x.succ? = some y) : y.val = x.val + 1 := by
  unfold succ? at h
  split at h
  · cases h; rfl
  · cases h

/-! ## `Formality.Spec`s for the decode boundary

A theorem about `ofNat?` alone cannot show it rules anything out. These state
the property over *decoders*, and exhibit the plausible wrong one each rejects:
the wrapping read that produced the `2^64 + 5` alias, and the clamping read
that turns `-1` into row `0`. -/

/-- A boundary decoder, from an unbounded number. -/
abbrev NatDecoder (tag : Lean.Name) := Nat → Except BoundError (BoundedId tag)

/-- **Exact**: a decoder never changes the number (sound), and it reads every
number in range (complete; without this half a decoder refusing everything would
satisfy the property vacuously). -/
def Exact (d : NatDecoder tag) : Prop :=
  (∀ n x, d n = .ok x → x.val = n) ∧ (∀ n (h : n < idBound), d n = .ok ⟨n, h⟩)

/-- The mistake: reduce, as `Int64.ofNat` did with `2^64 + 5 ↦ 5`. -/
def wrapping : NatDecoder tag := fun n => .ok ⟨n % idBound, Nat.mod_lt _ (by decide)⟩

/-- `ofNat?` is exact; the wrapping decoder is not (it reads `idBound + 5` as `5`). -/
def decodeSpec : Formality.Spec (NatDecoder tag) where
  prop      := Exact
  impl      := ofNat?
  satisfies := ⟨fun _ _ h => ofNat?_exact h, fun _ h => ofNat?_complete h⟩
  counter   := wrapping
  rejects   := fun h => by
    have hne : (idBound + 5) % idBound ≠ idBound + 5 := by decide
    exact hne (h.1 (idBound + 5) _ rfl)

/-- **Exact on a SQL read**: what is read is what the column held, and every
id written comes back. -/
def Int64Exact (d : Int64 → Except BoundError (BoundedId tag)) : Prop :=
  (∀ i x, d i = .ok x → (x.val : Int) = i.toInt) ∧ (∀ x : BoundedId tag, d x.toInt64 = .ok x)

/-- The mistake on a SQL read: clamp, as `Int64.toNatClampNeg` does — `-1`
becomes row `0`. It round-trips every id we wrote, so only the soundness half
catches it. -/
def clamping : Int64 → Except BoundError (BoundedId tag) := fun i => ofNat? i.toNatClampNeg

/-- `ofInt64?` is exact; the clamping read is not (it reads `-1` as `0`). -/
def sqlReadSpec : Formality.Spec (Int64 → Except BoundError (BoundedId tag)) where
  prop      := Int64Exact
  impl      := ofInt64?
  satisfies := ⟨fun _ _ h => ofInt64?_exact h, ofInt64?_toInt64⟩
  counter   := clamping
  rejects   := fun h => by
    have hc : (-1 : Int64).toNatClampNeg = 0 := by decide
    have hi : ((0 : Nat) : Int) ≠ (-1 : Int64).toInt := by decide
    exact hi (h.1 (-1) ⟨0, by decide⟩ (by simp only [clamping, hc]; exact ofNat?_complete _))

end BoundedId

/-! ## Declaring an id, and writing one -/

/-- `declare_id X` — declare an id kind: `abbrev X := Formality.BoundedId <tag>`,
where the tag is `X`'s fully qualified name. A docstring before it is the
abbrev's docstring.

A command rather than a hand-written `abbrev` because of the plausible mistake:
`abbrev GrantId := BoundedId `A.TenantId`, copied from the line above, silently
makes grant ids and tenants one type. Here the tag cannot be typed by hand.

A macro rather than an `elab`: `MacroM` knows the current namespace, which is
all the tag needs, so this module imports nothing from `Lean` at any phase.
`_root_` is refused: the declared name would then not be the namespace-qualified
one the tag is built from. -/
syntax (name := declareId) (docComment)? "declare_id " ident : command

macro_rules
  | `($[$doc?:docComment]? declare_id $x:ident) => do
    let id := x.getId
    if id.getRoot == `_root_ then
      Lean.Macro.throwErrorAt x "declare_id: `_root_` is not supported; declare the id in its namespace"
    let full := (← Lean.Macro.getCurrNamespace) ++ id
    `($[$doc?:docComment]? abbrev $x := Formality.BoundedId $(Lean.quote full))

/-- `id% n` — an id literal, its bound checked by `decide` at elaboration:
`id% 9007199254740992` is a compile error. The id kind comes from the expected
type. (A bare `(5 : TenantId)` does not elaborate: Lean 4.35's instance search
cannot check the bound, and an `OfNat` that wraps or clamps is the defect.) -/
syntax:max "id% " num : term

macro_rules
  | `(id% $n) => `(Formality.BoundedId.mk $n (by decide))

end Formality
