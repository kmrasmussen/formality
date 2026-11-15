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
# `Parse.BytesTheory` — the `ByteArray` ↔ `List` bridge

Serializers across this tree are built the same way: start from
`ByteArray.empty`, `++` pieces on, `push` the odd separator byte, and — where a
collection is involved — `foldl` that append over a list. `formality-git`'s
`Tree.serialize` and `Headers.serialize`, `formality-postgres`'s
`FrontendMessage.cat` and `startupMessage`, and the header emitters in
`formality-oauth` and `formality-openrouter` are all this one shape.

Proving anything about such a function means getting from `ByteArray`
operations to `List` operations, where the library's induction principles live.
This module is that bridge. **Nothing here is a *result*: it is scaffolding**,
and it is deliberately a *leaf* — it imports nothing, not even `Parse.Core`, so
a package can depend on `formality-parse` for these six facts without
elaborating the RFC stack.

## Provenance, and why it lives here

Written inside `formality-git` (as `Git.BytesTheory`) while proving
`Tree.serialize` round-trips, and promoted here once it was clear that **not
one of the six statements mentions anything git-specific** — they are facts
about `ByteArray` and `List` alone. `formality-parse` is the destination
because it is already `ByteArray`-native (its `Cursor` and its `RoundTrip`
predicate are both over `ByteArray`), because it has **no intra-tree
dependencies**, so an edge into it cannot create a cycle, and because eight
packages already require it.

## What was actually in the way — a correction worth carrying

`formality-git`'s `NOTES.md` once diagnosed the blocker as `ByteArray` appends
being opaque, by analogy with its varint `for` loops:

> *"`Tree.serializeEntry` is built from `ByteArray` `++` and `push` … the
> serializer is opaque for the same reason the varint decoders were — different
> constructor, same wall."*

**That diagnosis was wrong, and it is worth recording why, because acting on it
would have meant a structural rewrite of every serializer in the package —
exactly the expensive thing the varint work had to do, and here not needed.**

`ByteArray.++` and `ByteArray.push` are *not* fuel loops. Lean 4.33 ships
`ByteArray.data_append : (l ++ l').data = l.data ++ l'.data` and
`ByteArray.data_push : (a.push b).data = a.data.push b` as ordinary simp
lemmas, and `Git.Theory.frame_data` — which predates this module — already used
both. A serializer built from `++` and `push` alone was always
reasonable-about.

**Three genuinely different obstacles were being conflated by one `rfl`
failure**, and they differ by an order of magnitude in cost:

| What failed to reduce | Why | Cost |
|---|---|---|
| `foldl (++)` over a collection | structural `List.foldl` with an accumulator — needs induction generalizing `init` | **the real gap** — the lemmas below |
| `Bytes.ofLatin1 "100644"` | a `String.foldl` | already bridged; existing work |
| well-founded recursion (`Tree.parseEntries`) | compiles to `WellFounded.fix`, so no ground instance reduces definitionally | **nothing** — it *has* equation lemmas; `rw [f]` and `f.eq_def` both work |
| `Id.run do` + a bounded `for` | `brecOn` over fuel, which the equation compiler does not characterise | a structural rewrite |

Rows three and four are the pair that misled: they present *identically* as
"`rfl` failed", and only one of them is expensive.

**The lesson, which generalizes past this module: `rfl` failing is not a
diagnosis.** Before concluding that a definition needs restructuring for
provability, check whether `rw [f]` and `f.eq_def` work. Well-founded
recursion is reasonable-about; `for`-loop fuel recursion genuinely is not.
-/

namespace Parse.BytesTheory

/-! ## §1. `foldl` of `++` — the gap that was real

A serializer over a collection is `xs.foldl (fun acc x => acc ++ f x) init`.
Both lemmas below are proved by induction **generalizing the accumulator**,
which is the only subtlety: the naive induction fixes `init` and the step case
then needs it at `init ++ f a`.
-/

/-- Folding `++` over a list of byte arrays concatenates their bytes.

The `init` accumulator is generalized, so this applies at any starting point
rather than only at `ByteArray.empty`. -/
theorem foldl_append_data (l : List ByteArray) (init : ByteArray) :
    (l.foldl (init := init) (fun acc b => acc ++ b)).data.toList
      = init.data.toList ++ l.flatMap (fun b => b.data.toList) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, ByteArray.data_append]

/-- The mapped form — **the one the serializers actually have**, since they
    fold `acc ++ serializeSomething x` rather than folding over prepared byte
    arrays. `formality-git`'s `Tree.serialize` and `Headers.serialize`, and
    `formality-postgres`'s `FrontendMessage.cat`, are all instances. -/
theorem foldl_append_map_data {α : Type} (l : List α) (f : α → ByteArray)
    (init : ByteArray) :
    (l.foldl (init := init) (fun acc a => acc ++ f a)).data.toList
      = init.data.toList ++ l.flatMap (fun a => (f a).data.toList) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, ByteArray.data_append]

/-- The common specialization: folding from `ByteArray.empty` is exactly
    `flatMap`. Stated separately because it is what a caller wants at the top
    of a serializer proof, with no `init` to discharge. -/
theorem foldl_append_map_empty {α : Type} (l : List α) (f : α → ByteArray) :
    (l.foldl (init := ByteArray.empty) (fun acc a => acc ++ f a)).data.toList
      = l.flatMap (fun a => (f a).data.toList) := by
  rw [foldl_append_map_data]
  simp

/-! ## §2. Size, as a consequence

`ByteArray.size_append` exists; what does not is the size of a *fold*. It
follows from §1 rather than needing its own induction, which is the point of
having the bridge: one list-level fact, many corollaries.
-/

/-- The length of a folded serialization is the sum of the pieces. Useful
    wherever a declared length has to be checked against what was emitted —
    git's pack header, PostgreSQL's `Int32` length prefix, HTTP's
    `Content-Length`. -/
theorem foldl_append_map_size {α : Type} (l : List α) (f : α → ByteArray) :
    (l.foldl (init := ByteArray.empty) (fun acc a => acc ++ f a)).size
      = (l.map (fun a => (f a).size)).sum := by
  show (l.foldl (init := ByteArray.empty) (fun acc a => acc ++ f a)).data.toList.length = _
  rw [foldl_append_map_data]
  simp only [List.length_append]
  show (ByteArray.empty.data.toList.length + _) = _
  simp only [List.length_flatMap]
  simp

/-! ## §3. `extract` as `take`/`drop`

The reading counterpart. `ByteArray.extract` **clamps** rather than failing
(see the note in `formality-git`'s `Git/Bytes.lean`), and that clamping is
precisely `List.take`
composed with `List.drop`, which the library does have lemmas for.
-/

/-- `extract` is `drop` then `take`, at the list level. This is what lets a
    proof see through a slice taken out of a parsed buffer.

    Note the shape: `take (stop - start)` AFTER `drop start`, and no hypothesis
    that `stop ≤ b.size`. That is the clamping made explicit — an out-of-range
    `stop` yields a short list rather than an error, which is exactly the
    hazard `formality-git`'s `Git/Bytes.lean` documents, and the reason a
    cursor read should return `Option` rather than a short array. -/
theorem extract_data (b : ByteArray) (start stop : Nat) :
    (b.extract start stop).data.toList
      = (b.data.toList.drop start).take (stop - start) := by
  rw [ByteArray.data_extract]
  simp [Array.toList_extract]

/-- The clamping, stated as its own fact: an `extract` never yields more than
    the bytes that were there. Stated because "extract returns what you asked
    for" is the assumption that produces silently-short parses. -/
theorem extract_size_le (b : ByteArray) (start stop : Nat) :
    (b.extract start stop).size ≤ stop - start := by
  have h := extract_data b start stop
  have : (b.extract start stop).size = (b.extract start stop).data.toList.length := rfl
  rw [this, h]
  exact List.length_take_le _ _


/-! ## `ByteArray.foldl` is a list fold

`Url`'s notes record that `foldl_eq_foldl_toList` did not exist and
that `ByteArray.foldl` "unfolds through `foldlM`/`Id`", which is what stopped
its percent-encoding round trip. It is provable directly, by induction on the
`foldlM.loop` counter; added 2026-09-27 for `Rfc3986.percentEncode_bytes`. -/

private theorem foldlM_loop_eq {β : Type} (f : β → UInt8 → β) (b : ByteArray) :
    ∀ (i j : Nat) (acc : β), i + j = b.size →
      ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) b b.size (Nat.le_refl _) i j acc
        = (b.data.toList.drop j).foldl f acc := by
  intro i
  induction i with
  | zero =>
    intro j acc h
    unfold ByteArray.foldlM.loop
    have : ¬ j < b.size := by omega
    have hd : b.data.toList.drop j = [] := by
      rw [List.drop_eq_nil_iff]; simp only [Array.length_toList]; exact Nat.le_of_not_lt this
    simp only [this, dite_false, hd, List.foldl_nil]; rfl
  | succ i ih =>
    intro j acc h
    unfold ByteArray.foldlM.loop
    have hj : j < b.size := by omega
    simp only [hj, dite_true]
    show ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) b b.size _ i (j + 1) (f acc b[j]) = _
    rw [ih (j+1) _ (by omega)]
    have : b.data.toList.drop j = b[j] :: b.data.toList.drop (j+1) := by
      have hj' : j < b.data.toList.length := by
        simp only [Array.length_toList]; exact hj
      rw [List.drop_eq_getElem_cons hj']
      rfl
    rw [this]; rfl

/-- **`ByteArray.foldl` over the whole array is `List.foldl` over its bytes.** -/
theorem foldl_toList {β : Type} (f : β → UInt8 → β) (init : β) (b : ByteArray) :
    b.foldl f init = b.data.toList.foldl f init := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, dite_true, Nat.sub_zero]
  rw [foldlM_loop_eq f b b.size 0 init (by omega)]
  rfl

/-! ## §4. `ByteArray`'s `==` is equality

Lean 4.33 defines `ByteArray.beq` as `lhs.data == rhs.data` (implemented by
`lean_sarray_dec_eq`) but ships **no `LawfulBEq ByteArray` instance**, so a
`b₁ == b₂` check in a parser cannot be turned into `b₁ = b₂` in a theorem. Found
2026-10-11 proving that `Git.Index.parse` checks its trailer: the code compares
digests with `!=`, and the theorem wants an equation. Provided here, at the
lowest layer, because every byte-level parser in the tree compares `ByteArray`s
with `==` and every one will want this. -/

theorem byteArray_beq_iff_eq (a b : ByteArray) : (a == b) = true ↔ a = b := by
  show ByteArray.beq a b = true ↔ a = b
  unfold ByteArray.beq
  rw [_root_.beq_iff_eq]
  exact ⟨fun h => ByteArray.ext h, fun h => h ▸ rfl⟩

instance : LawfulBEq ByteArray where
  eq_of_beq h := (byteArray_beq_iff_eq _ _).mp h
  rfl := (byteArray_beq_iff_eq _ _).mpr rfl

/-! ## `ByteArray.toList` is `data.toList`

`ByteArray.toList` is a hand-written accumulator loop (`toList.loop`), not a
projection, and Lean 4.33 ships no lemma connecting it to `data.toList` — so
any parser that compares or scans bytes through `toList` (`Rfc9112.bytesEq`,
`stripOWS`, `isCanonicalDecimal`) is opaque to proof until this is stated.
Added 2026-10-20 for `Rfc9112.parseRequestHead_render`. -/

private theorem toList_loop_eq (b : ByteArray) :
    ∀ (n i : Nat) (r : List UInt8), b.size - i = n →
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    unfold ByteArray.toList.loop
    have : ¬ i < b.size := by omega
    have hd : b.data.toList.drop i = [] := by
      rw [List.drop_eq_nil_iff]; simp only [Array.length_toList]; exact Nat.le_of_not_lt this
    simp only [this, ite_false, hd, List.append_nil]
  | succ n ih =>
    intro i r h
    unfold ByteArray.toList.loop
    have hi : i < b.size := by omega
    simp only [hi, ite_true]
    rw [ih (i + 1) _ (by omega)]
    have hi' : i < b.data.toList.length := by simp only [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      simp [ByteArray.get!, hi]
    rw [List.drop_eq_getElem_cons hi', hget]
    simp

/-- **`ByteArray.toList` is the list of its bytes.** -/
theorem toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop_eq b b.size 0 [] (by omega)]
  simp

end Parse.BytesTheory
