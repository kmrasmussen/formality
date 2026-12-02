-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Below `EffectsDoc.Doc` (2026-11-29): the document carries a published
-- postcondition (`Doc.post`), so the codec needs only the fragment and JSON.
public import Effects.Fragment
public import Rfc8259.Value
public import Rfc8259.Bounded
import Rfc8259.Depth
import Effects.Fragment

public section

/-! **Exposed bodies**: `Atom.toJson`, `Fragment.toJson`, `Fragment.ofAtoms`,
`decodeNames`, `decodeNat`, `Atom.ofJson`, `Unknown.read`, `Fragment.ofJson`.
A wire format: its body IS its specification, and a client proves a listing's
bytes by `rfl` on it. -/

/-!
# `EffectsDoc.Fragment` — the mandate fragment on the wire

A `Mandate.Fragment` published beside the effects document (`Effects.Doc`), in
its NORMAL FORM: one flat `and` of atoms, kinds named by the classification's
spelling.

```json
{ "and": [ { "only": ["clock"] }, { "atMost": { "of": ["clock"], "n": 1 } } ] }
```

`denyAll` is `{"only": []}`; `allowAll` is `{"and": []}`. The encoder emits only
this form and the decoder accepts only it: it is our own format with no other
producers, so the strictness refuses no conforming peer.

## Names

The encoder takes the classification's `name : κ → String`; the decoder a
`lookup : String → Option κ`. `ofJson_toJson` is the round trip under the one
hypothesis that `lookup` inverts `name`, which is what an injective
classification provides. A name the decoder does not know makes the WHOLE
fragment unreadable (`none`); it is never skipped, since skipping a kind out of
`only` would narrow a published postcondition the server did not narrow, and
skipping it out of a budget would drop a bound.

## Unknown conjuncts, and why the rule differs by side

A newer publisher may send an atom this decoder does not know (an object with a
single member of another name). One reading rule per side:

* in a **published postcondition** (`Unknown.allow`), an unknown conjunct is
  dropped — read as `allowAll`. Dropping a conjunct widens the postcondition
  (`drop_widens`), and a wider postcondition is still true of the tool
  (`Mandate.Respects.narrow`);
* in a **mandate** (`Unknown.deny`), an unknown conjunct is read as `denyAll`
  (`{"only": []}`). That narrows (`deny_narrows`): the agent is held to less
  than it was given, never more.

The pair is what lets the fragment grow by a minor version without a flag day.

## Size

`toJson_depth_le`: the document's depth is at most 6, whatever the fragment
(`JsonValue.depth`, a scalar counting 1), so a listing that bounds depth needs
no runtime check for it. Bytes grow only with the number of atoms and kinds.

## The honest wall

* **No version member here.** The `v` integer belongs to the effects document
  that carries the fragment, not to the fragment itself.
* **A published fragment is the server's word**, as `Effects.Doc` is.
-/

namespace Effects

namespace Mandate

namespace Fragment

open Rfc8259 (JsonValue Decimal)

variable {κ L : Type}

/-! ## Encoding -/

/-- Kinds, by name. -/
@[expose] def namesToJson (name : κ → String) (ks : List κ) : JsonValue :=
  .arr (ks.map fun k => .str (name k))

/-- One atom. -/
@[expose] def Atom.toJson (name : κ → String) : Atom κ → JsonValue
  | .only ks => .obj [("only", namesToJson name ks)]
  | .atMost ks n => .obj [("atMost", .obj [("of", namesToJson name ks), ("n", .num (.ofNat n))])]

/-- **A fragment on the wire**: its normal form, as one flat `and`. -/
@[expose] def toJson (name : κ → String) (f : Fragment κ) : JsonValue :=
  .obj [("and", .arr (f.normal.map (Atom.toJson name)))]

/-- **Atoms back to a fragment**: their conjunction. -/
@[expose] def ofAtoms : List (Atom κ) → Fragment κ
  | [] => .allowAll
  | .only ks :: as => .and (.only ks) (ofAtoms as)
  | .atMost ks n :: as => .and (.atMost ks n) (ofAtoms as)

/-- The normal form of a conjunction of atoms is those atoms. -/
theorem normal_ofAtoms (as : List (Atom κ)) : (ofAtoms as).normal = as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [ofAtoms, normal, ih]

/-- **A fragment means what its normal form, read back, means.** -/
theorem allows_ofAtoms_normal (V : Vocab κ L) (f : Fragment κ) (t : List L) :
    ((ofAtoms f.normal).denote V).allows t ↔ (f.denote V).allows t := by
  rw [allows_normal, allows_normal, normal_ofAtoms]

/-! ## Decoding -/

/-- Names back to kinds; `none` if any name is unknown or not a string. -/
@[expose] def decodeNames (lookup : String → Option κ) : List JsonValue → Option (List κ)
  | [] => some []
  | .str s :: rest => do
    let k ← lookup s
    let ks ← decodeNames lookup rest
    pure (k :: ks)
  | _ :: _ => none

/-- A bound: a JSON integer, exactly (no fraction digits, not negative). -/
@[expose] def decodeNat : JsonValue → Option Nat
  | .num ⟨.ofNat n, 0⟩ => some n
  | _ => none

/-- One conjunct: `some (some a)` a known atom, `some none` an UNKNOWN conjunct
(a one-member object of another name), `none` malformed. -/
@[expose] def Atom.ofJson (lookup : String → Option κ) : JsonValue → Option (Option (Atom κ))
  | .obj [("only", .arr ks)] => (decodeNames lookup ks).map fun ks => some (.only ks)
  | .obj [("atMost", .obj [("of", .arr ks), ("n", n)])] => do
    let ks ← decodeNames lookup ks
    let n ← decodeNat n
    pure (some (.atMost ks n))
  | .obj [(k, _)] => if k == "only" || k == "atMost" || k == "and" then none else some none
  | _ => none

/-- **The reading rule for an unknown conjunct.** -/
inductive Unknown where
  /-- A published postcondition: drop it (read as `allowAll`). -/
  | allow
  /-- A mandate: read it as `denyAll`. -/
  | deny
  deriving DecidableEq, Repr

/-- The atoms an unknown conjunct is read as. -/
@[expose] def Unknown.read : Unknown → List (Atom κ)
  | .allow => []
  | .deny => [.only []]

/-- Conjuncts, under a rule. -/
@[expose] def decodeAtoms (rule : Unknown) (lookup : String → Option κ) :
    List JsonValue → Option (List (Atom κ))
  | [] => some []
  | j :: js => do
    let a ← Atom.ofJson lookup j
    let as ← decodeAtoms rule lookup js
    pure (match a with
      | some a => a :: as
      | none => rule.read ++ as)

/-- **A fragment from the wire**, under a rule for unknown conjuncts. -/
@[expose] def ofJson (rule : Unknown) (lookup : String → Option κ) : JsonValue → Option (Fragment κ)
  | .obj [("and", .arr js)] => (decodeAtoms rule lookup js).map ofAtoms
  | _ => none

/-! ## Round trip -/

theorem decodeNames_names (name : κ → String) (lookup : String → Option κ)
    (h : ∀ k, lookup (name k) = some k) (ks : List κ) :
    decodeNames lookup (ks.map fun k => .str (name k)) = some ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [decodeNames, h, ih]

theorem decodeNat_ofNat (n : Nat) : decodeNat (.num (Decimal.ofNat n)) = some n := rfl

theorem Atom.ofJson_toJson (name : κ → String) (lookup : String → Option κ)
    (h : ∀ k, lookup (name k) = some k) (a : Atom κ) :
    Atom.ofJson lookup (a.toJson name) = some (some a) := by
  cases a with
  | only ks => simp [Atom.toJson, namesToJson, Atom.ofJson, decodeNames_names name lookup h]
  | atMost ks n =>
    simp [Atom.toJson, namesToJson, Atom.ofJson, decodeNames_names name lookup h,
      decodeNat_ofNat]

theorem decodeAtoms_toJson (rule : Unknown) (name : κ → String) (lookup : String → Option κ)
    (h : ∀ k, lookup (name k) = some k) (as : List (Atom κ)) :
    decodeAtoms rule lookup (as.map (Atom.toJson name)) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [decodeAtoms, Atom.ofJson_toJson name lookup h, ih]

/-- **Round trip**: under either rule, a fragment published and read back is its
normal form, which means the same (`allows_ofAtoms_normal`). -/
theorem ofJson_toJson (rule : Unknown) (name : κ → String) (lookup : String → Option κ)
    (h : ∀ k, lookup (name k) = some k) (f : Fragment κ) :
    ofJson rule lookup (f.toJson name) = some (ofAtoms f.normal) := by
  simp [ofJson, toJson, decodeAtoms_toJson rule name lookup h]

/-! ## The reading rules -/

/-- **Dropping conjuncts widens**: a conjunction of atoms narrows the
conjunction of any subset of them. -/
theorem drop_widens (V : Vocab κ L) {as bs : List (Atom κ)} (hsub : ∀ a ∈ as, a ∈ bs) :
    ((ofAtoms bs).denote V).Narrows ((ofAtoms as).denote V) := by
  intro t ht
  rw [allows_normal, normal_ofAtoms] at ht ⊢
  exact fun a ha => ht a (hsub a ha)

/-- **Reading an unknown conjunct as `denyAll` narrows anything**: a conjunction
holding `only []` allows only the empty run. -/
theorem deny_narrows (V : Vocab κ L) (as bs : List (Atom κ)) (g : Fragment κ) :
    ((ofAtoms (as ++ Unknown.deny.read ++ bs)).denote V).Narrows (g.denote V) := by
  have hmem : Atom.only [] ∈ as ++ Unknown.deny.read ++ bs := by simp [Unknown.read]
  intro t ht
  rw [allows_normal, normal_ofAtoms] at ht
  have := ht _ hmem
  simp only [Atom.denote, Mandate.Over.all, Vocab.picks_nil] at this
  cases t with
  | nil => exact (g.denote V).allows_nil
  | cons l t => exact absurd (this l (by simp)) (by simp)

/-! ## Size -/

theorem depthItems_names (name : κ → String) (ks : List κ) :
    JsonValue.depthItems (ks.map fun k => .str (name k)) ≤ 1 := by
  induction ks with
  | nil => simp [JsonValue.depthItems]
  | cons k ks ih => simp [JsonValue.depthItems, JsonValue.depth]; omega

theorem Atom.depth_toJson_le (name : κ → String) (a : Atom κ) : (a.toJson name).depth ≤ 4 := by
  have := depthItems_names name
  cases a with
  | only ks =>
    have := this ks
    simp [Atom.toJson, namesToJson, JsonValue.depth, JsonValue.depthMembers]; omega
  | atMost ks n =>
    have := this ks
    simp [Atom.toJson, namesToJson, JsonValue.depth, JsonValue.depthMembers]; omega

/-- **The published fragment is at most 6 deep**, whatever it says. -/
theorem toJson_depth_le (name : κ → String) (f : Fragment κ) : (f.toJson name).depth ≤ 6 := by
  have hitems : ∀ as : List (Atom κ), JsonValue.depthItems (as.map (Atom.toJson name)) ≤ 4 := by
    intro as
    induction as with
    | nil => simp [JsonValue.depthItems]
    | cons a as ih =>
      have := Atom.depth_toJson_le name a
      simp [JsonValue.depthItems]; omega
  have := hitems f.normal
  simp [toJson, JsonValue.depth, JsonValue.depthMembers]; omega

end Fragment

end Mandate

end Effects
