-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Codec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies.
import all Effects.Codec

-- A Worker module links this; its initializer must not call `lean_initialize()`.
#lean_free_at_runtime

public section

/-! **Exposed bodies**: `bytesLe`,
`textLe`, `seqLe`. Each is a type-level construction or a wire format (`Codec`)
whose bound is part of its type, which a dependent computes with. -/

/-!
# `Effects.Bounded` — payloads that carry their bound, so their codec is total

CBOR heads stop at 2^64 (RFC 8949 §3.1): a byte string, a text string or an
array of 2^64 entries has no encoding, and Lean's `ByteArray`, `String` and
`List` have no bound in the logic. So a codec over them is not total
(`Codec.Total`), and a boundary built on it must either carry a `Fits` premise
in every theorem or refuse at run time (the empty-bytes sentinel).

The design goal is to minimise runtime errors and maximise the ability to
understand at compile time whether or not there is a problem. So the bound goes **into the payload's type**: `Bytes n`, `Text n`, `Seq α n` are
at most `n` bytes, bytes of UTF-8, or elements, and their codecs are total
whenever `n < 2 ^ 64` — a fact about a literal, proved by `decide`
(`bytesLe_total`, `textLe_total`, `seqLe_total`). Everything downstream of the
point where a value gets its bound is known, at compile time, to cross.

**Where the check sits: where unbounded data enters.** `ofByteArray`,
`ofString`, `ofList` are the smart constructors: the bounded value, or a typed
refusal (`Oversize`, carrying the limit and the size) — at the entry point,
never as a late fault at the boundary. A request body, a database row, a
string from the network gets its bound once, where it is parsed.

**`++` and friends carry their own bound arithmetic** (`Bytes.append :
Bytes n → Bytes m → Bytes (n + m)`, `weaken`), so code that builds a payload
from bounded parts needs no proof at all, and a payload built from literals
needs only `by decide` on the sum.
-/

namespace Effects

/-- **A refusal at an entry point**: the payload was `size` long where at most
`limit` is admitted. Typed, so a caller decides what it means (a `413`, an
error row), and never a value of the bounded type. -/
structure Oversize where
  /-- The bound the entry point admits. -/
  limit : Nat
  /-- The size it was handed. -/
  size : Nat
  deriving DecidableEq, Repr

namespace Bounded

/-- At most `n` bytes. -/
abbrev Bytes (n : Nat) : Type := { b : ByteArray // b.size ≤ n }

/-- At most `n` bytes of UTF-8. -/
abbrev Text (n : Nat) : Type := { s : String // s.utf8ByteSize ≤ n }

/-- At most `n` elements. -/
abbrev Seq (α : Type u) (n : Nat) : Type u := { l : List α // l.length ≤ n }

/-! ## Entry points: the bound, or a typed refusal -/

/-- **Bytes from outside, bounded here**: `b`, if it is at most `n` bytes. -/
def ofByteArray (n : Nat) (b : ByteArray) : Except Oversize (Bytes n) :=
  if h : b.size ≤ n then .ok ⟨b, h⟩ else .error ⟨n, b.size⟩

/-- **Text from outside, bounded here.** -/
def ofString (n : Nat) (s : String) : Except Oversize (Text n) :=
  if h : s.utf8ByteSize ≤ n then .ok ⟨s, h⟩ else .error ⟨n, s.utf8ByteSize⟩

/-- **A list from outside, bounded here.** -/
def ofList {α : Type u} (n : Nat) (l : List α) : Except Oversize (Seq α n) :=
  if h : l.length ≤ n then .ok ⟨l, h⟩ else .error ⟨n, l.length⟩

/-- The entry point admits exactly what is within the bound… -/
theorem ofByteArray_ok {n : Nat} {b : ByteArray} (h : b.size ≤ n) : ofByteArray n b = .ok ⟨b, h⟩ := by
  simp [ofByteArray, h]

/-- …and refuses the rest, saying by how much. -/
theorem ofByteArray_error {n : Nat} {b : ByteArray} (h : n < b.size) :
    ofByteArray n b = .error ⟨n, b.size⟩ := by
  simp [ofByteArray, Nat.not_le.mpr h]

theorem ofString_ok {n : Nat} {s : String} (h : s.utf8ByteSize ≤ n) : ofString n s = .ok ⟨s, h⟩ := by
  simp [ofString, h]

theorem ofString_error {n : Nat} {s : String} (h : n < s.utf8ByteSize) :
    ofString n s = .error ⟨n, s.utf8ByteSize⟩ := by
  simp [ofString, Nat.not_le.mpr h]

theorem ofList_ok {α : Type u} {n : Nat} {l : List α} (h : l.length ≤ n) : ofList n l = .ok ⟨l, h⟩ := by
  simp [ofList, h]

theorem ofList_error {α : Type u} {n : Nat} {l : List α} (h : n < l.length) :
    ofList n l = .error ⟨n, l.length⟩ := by
  simp [ofList, Nat.not_le.mpr h]

/-! ## Bound arithmetic: building from bounded parts needs no proof -/

/-- Two byte strings, one after the other: the bounds add. -/
def Bytes.append {n m : Nat} (a : Bytes n) (b : Bytes m) : Bytes (n + m) :=
  ⟨a.val ++ b.val, by rw [ByteArray.size_append]; exact Nat.add_le_add a.property b.property⟩

/-- A looser bound. -/
def Bytes.weaken {n m : Nat} (h : n ≤ m) (a : Bytes n) : Bytes m := ⟨a.val, Nat.le_trans a.property h⟩

def Text.append {n m : Nat} (a : Text n) (b : Text m) : Text (n + m) :=
  ⟨a.val ++ b.val, by rw [String.utf8ByteSize_append]; exact Nat.add_le_add a.property b.property⟩

def Text.weaken {n m : Nat} (h : n ≤ m) (a : Text n) : Text m := ⟨a.val, Nat.le_trans a.property h⟩

def Seq.append {α : Type u} {n m : Nat} (a : Seq α n) (b : Seq α m) : Seq α (n + m) :=
  ⟨a.val ++ b.val, by rw [List.length_append]; exact Nat.add_le_add a.property b.property⟩

def Seq.weaken {α : Type u} {n m : Nat} (h : n ≤ m) (a : Seq α n) : Seq α m :=
  ⟨a.val, Nat.le_trans a.property h⟩

/-- One more element. -/
def Seq.cons {α : Type u} {n : Nat} (x : α) (a : Seq α n) : Seq α (n + 1) :=
  ⟨x :: a.val, Nat.succ_le_succ a.property⟩

/-- Nothing, at any bound. -/
def Seq.nil {α : Type u} {n : Nat} : Seq α n := ⟨[], Nat.zero_le _⟩

/-- Each element mapped: the bound is unchanged. -/
def Seq.map {α β : Type u} {n : Nat} (f : α → β) (a : Seq α n) : Seq β n :=
  ⟨a.val.map f, by rw [List.length_map]; exact a.property⟩

end Bounded

namespace Codec

open Bounded Rfc8949

/-! ## Their codecs, total by construction -/

/-- **At most `n` bytes**: `Codec.bytes`, refined — a longer byte string is
refused on decoding (so a host that answers more than it was asked for faults
the request). Total whenever `n < 2 ^ 64` (`bytesLe_total`). -/
@[expose] def bytesLe (n : Nat) : Codec (Bytes n) :=
  bytes.refine (fun b => if h : b.size ≤ n then some ⟨b, h⟩ else none) Subtype.val
    (fun b => by simp [b.property])
    (fun a b h => by
      simp only [Option.dite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl)

/-- **At most `n` bytes of UTF-8**: `Codec.string`, refined. -/
@[expose] def textLe (n : Nat) : Codec (Text n) :=
  string.refine (fun s => if h : s.utf8ByteSize ≤ n then some ⟨s, h⟩ else none) Subtype.val
    (fun s => by simp [s.property])
    (fun a s h => by
      simp only [Option.dite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl)

/-- **At most `n` elements**: `Codec.list`, refined. -/
@[expose] def seqLe {α : Type u} (c : Codec α) (n : Nat) : Codec (Seq α n) :=
  c.list.refine (fun l => if h : l.length ≤ n then some ⟨l, h⟩ else none) Subtype.val
    (fun l => by simp [l.property])
    (fun a l h => by
      simp only [Option.dite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl)

theorem bytesLe_total {n : Nat} (hn : n < 2 ^ 64) : (bytesLe n).Total := fun b => by
  show bytes.Fits b.val
  simp only [Fits, bytes, Value.encodable, decide_eq_true_eq, Array.length_toList]
  exact Nat.lt_of_le_of_lt b.property hn

theorem textLe_total {n : Nat} (hn : n < 2 ^ 64) : (textLe n).Total := fun s => by
  have := s.property
  show string.Fits s.val
  simp only [Fits, string, Value.encodable, decide_eq_true_eq, Array.length_toList,
    String.toUTF8_eq_toByteArray]
  have e : s.val.toByteArray.data.size = s.val.utf8ByteSize := String.size_toByteArray
  omega

theorem seqLe_total {α : Type u} {c : Codec α} (hc : c.Total) {n : Nat} (hn : n < 2 ^ 64) :
    (seqLe c n).Total := fun l => by
  have := l.property
  show c.list.Fits l.val
  simp only [Fits, list, encodable_array, List.length_map, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨by omega, fun a _ => hc a⟩

end Codec

end Effects
