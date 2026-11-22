-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Deterministic
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Decode
import all Rfc8949.Deterministic

/-!
# `Rfc8949.Bytes` — the `ByteArray` entry points, proved equal to the `List` reference

The reference — `encode`, `decode`, `decodeDet`, `EncodableValue.encodeDet` — works on
`List UInt8`, because a list is what structural recursion and the round-trip
proofs want. Every theorem in this package is stated on it, and stays there.

This module adds the four entry points a caller holding a `ByteArray` uses:

| entry point | defined as (the specification) |
|---|---|
| `encodeBytes x` | `⟨x.encode.toArray⟩`, over a `ShapedItem` |
| `decodeBytes d b` | `decode d b.data.toList` |
| `EncodableValue.encodeDetBytes v` | `⟨v.encodeDet.toArray⟩` |
| `decodeDetBytes d b` | `decodeDet d b.data.toList` |

Each is *defined* as the reference applied through the conversion, so every
theorem about the reference is a theorem about it by unfolding — nothing is
restated. Each also has a second implementation in `Rfc8949.Fast` that never
builds the input as a list: the encoder pushes into one `ByteArray`
accumulator, the decoder walks the `ByteArray` by index. They are proved equal
(`Fast.encodeBytes_eq`, `Fast.decodeBytes_eq`, `Fast.encodeDetBytes_eq`,
`Fast.decodeDetBytes_eq`) — **errors included**, for every input and every
nesting limit — and registered `@[csimp]`, so the compiler runs the fast code
wherever an entry point is called.

**The csimp trap, closed by layout.** formality-parse found that a `@[csimp]` only applies where it is in scope when the
*caller* is compiled. Here each entry point is declared in the same module as
its csimp, so no module can name `decodeBytes` without the replacement being
visible.

**What it does not change.** `Item` and `Value` hold byte and text strings as
`List UInt8`. A decoded byte string therefore still becomes a list (one
allocation per byte), and a value built from a `ByteArray` still starts as
one. That is a representation choice of the
reference, not of this module, and it bounds what this path can save on
large payloads.
-/

public section

namespace Rfc8949

/-! ## The specifications -/

/-- A shaped item's encoding, as a `ByteArray`: the run-time item encoder
(`ShapedItem.encode`) through the conversion. It takes a `ShapedItem`, so
an item whose head §3 cannot write — `.uint .w1 300`, `.simple .w1 24` —
is not an input (until 2026-11-17 it took any `Item`, and
spelled those `18 2c` and `f8 18`).
`@[expose]`d: a public name for a hidden procedure — the equation, so every
theorem about the reference speaks about this entry point; its csimp runs the fast walk. -/
@[expose] def encodeBytes (x : ShapedItem) : ByteArray := ⟨x.encode.toArray⟩

/-- Decode a `ByteArray` holding exactly one data item, nesting at most `d`
deep: `decode` on its bytes.
`@[expose]`d: a public name for a hidden procedure — the equation, so every
theorem about the reference speaks about this entry point; its csimp runs the fast walk. -/
@[expose] def decodeBytes (d : Nat) (b : ByteArray) : Except Error Item := decode d b.data.toList

/-- The deterministic encoding of a data item (§4.2.1), as a `ByteArray`.
`@[expose]`d: a public name for a hidden procedure — the equation, so every
theorem about the reference speaks about this entry point; its csimp runs the fast walk. -/
@[expose] def EncodableValue.encodeDetBytes (v : EncodableValue) : ByteArray := ⟨v.encodeDet.toArray⟩

/-- The deterministic encoding of any `Value` as a `ByteArray`, refusing what
§3 cannot encode (`Value.encodeDet?`, through the conversion).
`@[expose]`d: a public name — `EncodableValue.encodeDetBytes` behind `toEncodable?`. -/
@[expose] def Value.encodeDetBytes? (v : Value) : Option ByteArray :=
  v.toEncodable?.map EncodableValue.encodeDetBytes

/-- The deterministic decoder (§4.2.1) on a `ByteArray`: `decodeDet` on its
bytes.
`@[expose]`d: a public name for a hidden procedure — the equation, so every
theorem about the reference speaks about this entry point; its csimp runs the fast walk. -/
@[expose] def decodeDetBytes (d : Nat) (b : ByteArray) : Except Error Item := decodeDet d b.data.toList

namespace Fast

/-! ## The encoder: one accumulator -/

/-- `be k n` (network byte order), pushed. Each byte is `n >>> 8i`, which is
`n / 256 ^ i` without the power. -/
def pushBe (acc : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => acc
  | k + 1, n => pushBe (acc.push (UInt8.ofNat (n >>> (8 * k)))) k n

/-- A head (§3), pushed. -/
def pushHead (acc : ByteArray) (mt : Nat) (w : Width) (n : Nat) : ByteArray :=
  pushBe (acc.push (UInt8.ofNat (mt * 32 + w.ai n))) w.bytes n

/-- A string's bytes, pushed. -/
def pushList (acc : ByteArray) (l : List UInt8) : ByteArray := l.foldl ByteArray.push acc

/-- An indefinite-length string's chunks, pushed. -/
def pushChunks (mt : Nat) : ByteArray → List (Width × List UInt8) → ByteArray
  | acc, [] => acc
  | acc, (w, b) :: cs => pushChunks mt (pushList (pushHead acc mt w b.length) b) cs

mutual
/-- `encode x`, pushed onto `acc`. The list loops are tail calls, so an
array's width costs no stack (the reference's `encodeList` recurses once per
element); nesting still recurses, once per level.
Private, with its loops: it is total over `Item`, and the entry points that
reach it (`encodeBytes`, `encodeDetBytes`) take only shaped items — public, it
would be the unchecked run-time encoder again under another name. -/
private def encInto (acc : ByteArray) : Item → ByteArray
  | .uint w n => pushHead acc 0 w n
  | .nint w n => pushHead acc 1 w n
  | .bytes w b => pushList (pushHead acc 2 w b.length) b
  | .text w b => pushList (pushHead acc 3 w b.length) b
  | .bytesIndef cs => (pushChunks 2 (acc.push (indefByte 2)) cs).push breakByte
  | .textIndef cs => (pushChunks 3 (acc.push (indefByte 3)) cs).push breakByte
  | .array w xs => listInto (pushHead acc 4 w xs.length) xs
  | .arrayIndef xs => (listInto (acc.push (indefByte 4)) xs).push breakByte
  | .map w kvs => pairsInto (pushHead acc 5 w kvs.length) kvs
  | .mapIndef kvs => (pairsInto (acc.push (indefByte 5)) kvs).push breakByte
  | .tag w t x => encInto (pushHead acc 6 w t) x
  | .simple w v => pushHead acc 7 w v
  | .float p b => pushHead acc 7 p.width b
/-- `encodeList`, pushed. -/
private def listInto (acc : ByteArray) : List Item → ByteArray
  | [] => acc
  | x :: xs => listInto (encInto acc x) xs
/-- `encodePairs`, pushed. -/
private def pairsInto (acc : ByteArray) : List (Item × Item) → ByteArray
  | [] => acc
  | (k, v) :: kvs => pairsInto (encInto (encInto acc k) v) kvs
end

/-- The fast `encodeBytes`. -/
def encodeBytes (x : ShapedItem) : ByteArray := encInto .empty x.item

/-- The fast `EncodableValue.encodeDetBytes`. -/
def encodeDetBytes (v : EncodableValue) : ByteArray := encInto .empty v.value.toDet

/-! ### Proved: the accumulator holds what it held, then the reference's bytes -/

/-- The bytes of a `ByteArray`, as the reference sees them. -/
abbrev bytes (b : ByteArray) : List UInt8 := b.data.toList

theorem bytes_push (acc : ByteArray) (x : UInt8) : bytes (acc.push x) = bytes acc ++ [x] := by
  simp [bytes, ByteArray.data_push]

theorem pushBe_bytes (acc : ByteArray) (k n : Nat) : bytes (pushBe acc k n) = bytes acc ++ be k n := by
  induction k generalizing acc with
  | zero => simp [pushBe, be]
  | succ k ih =>
    simp only [pushBe, ih, bytes_push, be, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, ← UInt8.ofNat_mod_size (x := n / 256 ^ k)]

theorem pushHead_bytes (acc : ByteArray) (mt : Nat) (w : Width) (n : Nat) :
    bytes (pushHead acc mt w n) = bytes acc ++ head mt w n := by
  simp [pushHead, pushBe_bytes, bytes_push, head]

theorem pushList_bytes (acc : ByteArray) (l : List UInt8) : bytes (pushList acc l) = bytes acc ++ l := by
  induction l generalizing acc with
  | nil => simp [pushList]
  | cons x l ih =>
    simp only [pushList, List.foldl_cons] at ih ⊢
    rw [ih, bytes_push, List.append_assoc, List.singleton_append]

theorem pushChunks_bytes (mt : Nat) (acc : ByteArray) (cs : List (Width × List UInt8)) :
    bytes (pushChunks mt acc cs) = bytes acc ++ encodeChunks mt cs := by
  induction cs generalizing acc with
  | nil => simp [pushChunks, encodeChunks]
  | cons c cs ih =>
    obtain ⟨w, b⟩ := c
    simp [pushChunks, encodeChunks, ih, pushList_bytes, pushHead_bytes]

mutual
private theorem encInto_bytes (acc : ByteArray) : ∀ x : Item, bytes (encInto acc x) = bytes acc ++ encode x
  | .uint w n | .nint w n | .simple w n => by simp [encInto, encode, pushHead_bytes]
  | .float p n => by simp [encInto, encode, pushHead_bytes]
  | .bytes w b | .text w b => by simp [encInto, encode, pushHead_bytes, pushList_bytes]
  | .bytesIndef cs | .textIndef cs => by
    simp [encInto, encode, bytes_push, pushChunks_bytes]
  | .array w xs => by simp [encInto, encode, listInto_bytes, pushHead_bytes]
  | .arrayIndef xs => by simp [encInto, encode, listInto_bytes, bytes_push]
  | .map w kvs => by simp [encInto, encode, pairsInto_bytes, pushHead_bytes]
  | .mapIndef kvs => by simp [encInto, encode, pairsInto_bytes, bytes_push]
  | .tag w t x => by simp [encInto, encode, encInto_bytes _ x, pushHead_bytes]
private theorem listInto_bytes (acc : ByteArray) : ∀ xs : List Item,
    bytes (listInto acc xs) = bytes acc ++ encodeList xs
  | [] => by simp [listInto, encodeList]
  | x :: xs => by simp [listInto, encodeList, listInto_bytes _ xs, encInto_bytes _ x]
private theorem pairsInto_bytes (acc : ByteArray) : ∀ kvs : List (Item × Item),
    bytes (pairsInto acc kvs) = bytes acc ++ encodePairs kvs
  | [] => by simp [pairsInto, encodePairs]
  | (k, v) :: kvs => by
    simp [pairsInto, encodePairs, pairsInto_bytes _ kvs, encInto_bytes _ k, encInto_bytes _ v]
end

theorem eq_of_bytes {a b : ByteArray} (h : bytes a = bytes b) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

/-- **The encoder agrees with the reference.** -/
theorem encodeBytes_eq (x : ShapedItem) : Rfc8949.encodeBytes x = encodeBytes x :=
  eq_of_bytes (by simp [Rfc8949.encodeBytes, ShapedItem.encode, encodeBytes, encInto_bytes])

@[csimp] theorem encodeBytes_eq_fast : @Rfc8949.encodeBytes = @encodeBytes :=
  funext encodeBytes_eq

theorem encodeDetBytes_eq (v : EncodableValue) : v.encodeDetBytes = encodeDetBytes v :=
  eq_of_bytes (by simp [EncodableValue.encodeDetBytes, EncodableValue.encodeDet, encodeDetBytes,
    encInto_bytes])

@[csimp] theorem encodeDetBytes_eq_fast : @EncodableValue.encodeDetBytes = @encodeDetBytes :=
  funext encodeDetBytes_eq

/-! ## The decoder: an index into the array

Every function below mirrors one of `Rfc8949.Decode`'s, case for case, with
the remaining input `r : List UInt8` replaced by a position `i` and
`(bytes b).drop i` standing for it. `lift` maps a fast result to the
reference's, and each agreement theorem says `reference (rest b i) = lift b
(fast b i)`. -/

/-- The input from position `i` on, as the reference sees it. -/
abbrev rest (b : ByteArray) (i : Nat) : List UInt8 := (bytes b).drop i

variable {α : Type}

/-- A fast result, as the reference's: a position becomes the input from it on. -/
def lift (b : ByteArray) : Except Error (α × Nat) → Except Error (α × List UInt8)
  | .ok (x, i) => .ok (x, rest b i)
  | .error e => .error e

theorem rest_cons (b : ByteArray) {i : Nat} (h : i < b.size) : rest b i = b[i] :: rest b (i + 1) := by
  rw [rest, List.drop_eq_getElem_cons (by simpa using h)]
  simp [ByteArray.getElem_eq_getElem_data]

theorem rest_nil (b : ByteArray) {i : Nat} (h : ¬ i < b.size) : rest b i = [] := by
  simp only [rest, bytes, List.drop_eq_nil_iff, Array.length_toList, ByteArray.size_data]; omega

/-- The `k` bytes from position `i`, consed onto `acc` from the last one
back: one cell per byte and no intermediate array. (It measured no faster
than the obvious `(b.extract i (i + k)).data.toList`: the cost is the list
cells, which `Item`'s representation requires.) -/
def sliceList (b : ByteArray) (i : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | k + 1, acc => if h : i + k < b.size then sliceList b i k (b[i + k] :: acc) else acc

theorem sliceList_eq (b : ByteArray) (i : Nat) :
    ∀ k acc, k ≤ b.size - i → sliceList b i k acc = (rest b i).take k ++ acc
  | 0, acc, _ => by simp [sliceList]
  | k + 1, acc, hk => by
    have h : i + k < b.size := by omega
    simp only [sliceList, h, dite_true]
    rw [sliceList_eq b i k _ (by omega), List.take_add_one, List.append_assoc]
    congr 1
    have : (rest b i)[k]? = some b[i + k] := by
      simp [rest, List.getElem?_drop, ByteArray.getElem_eq_getElem_data, h]
    simp [this]

/-- `n` bytes from position `i`, as a list (`takeExact`). The guard is
`n ≤ b.size - i`, not `i + n ≤ b.size`: the two differ only when `i` is past
the end, and the first is the one that agrees with `takeExact` there too. -/
def takeAt (b : ByteArray) (n i : Nat) : Except Error (List UInt8 × Nat) :=
  if n ≤ b.size - i then .ok (sliceList b i n [], i + n) else .error .eof

theorem takeExact_rest (b : ByteArray) (n i : Nat) : takeExact n (rest b i) = lift b (takeAt b n i) := by
  simp only [takeExact, List.splitAt_eq, takeAt]
  have hl : ((rest b i).take n).length = min n (b.size - i) := by
    simp [rest, List.length_take, List.length_drop]
  by_cases h : n ≤ b.size - i
  · simp [h, hl, Nat.min_eq_left h, lift, sliceList_eq b i n [] h]
  · have : min n (b.size - i) ≠ n := by omega
    simp [h, hl, this, lift]

/-- `beNat` of the `k` bytes at `i`, accumulated: `acc * 256 ^ k + …`. -/
def beAt (b : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => if h : i < b.size then beAt b k (i + 1) (acc * 256 + b[i].toNat) else acc

theorem beAt_eq (b : ByteArray) : ∀ k i acc, k ≤ b.size - i →
    beAt b k i acc = acc * 256 ^ k + beNat ((rest b i).take k)
  | 0, i, acc, _ => by simp [beAt, beNat]
  | k + 1, i, acc, hk => by
    have hi : i < b.size := by omega
    simp only [beAt, hi, dite_true, rest_cons b hi, List.take_succ_cons, beNat]
    rw [beAt_eq b k (i + 1) _ (by omega)]
    have hlen : ((rest b (i + 1)).take k).length = k := by
      simp [rest, List.length_take, List.length_drop]; omega
    rw [hlen, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]

/-- `readArg`, at a position. -/
def readArgAt (b : ByteArray) (mt : Nat) (w : Width) (i : Nat) : Except Error (Head × Nat) :=
  if w.bytes ≤ b.size - i then .ok (.arg mt w (beAt b w.bytes i 0), i + w.bytes) else .error .eof

theorem readArg_rest (b : ByteArray) (mt : Nat) (w : Width) (i : Nat) :
    readArg mt w (rest b i) = lift b (readArgAt b mt w i) := by
  simp only [readArg, takeExact_rest, takeAt, readArgAt]
  by_cases h : w.bytes ≤ b.size - i
  · simp [h, lift, beAt_eq b _ i 0 h, sliceList_eq b i _ [] h]
  · simp [h, lift]

/-- `readHead`, at a position. -/
def readHeadAt (b : ByteArray) (i : Nat) : Except Error (Head × Nat) :=
  if h : i < b.size then
    let mt := b[i].toNat / 32
    let ai := b[i].toNat % 32
    if ai < 24 then .ok (.arg mt .imm ai, i + 1)
    else if ai = 24 then readArgAt b mt .w1 (i + 1)
    else if ai = 25 then readArgAt b mt .w2 (i + 1)
    else if ai = 26 then readArgAt b mt .w4 (i + 1)
    else if ai = 27 then readArgAt b mt .w8 (i + 1)
    else if ai = 31 then .ok (.indef mt, i + 1)
    else .error (.reserved ai)
  else .error .eof

theorem readHead_rest (b : ByteArray) (i : Nat) : readHead (rest b i) = lift b (readHeadAt b i) := by
  unfold readHeadAt
  split
  · rename_i h
    rw [rest_cons b h]
    simp only [readHead]
    repeat' split
    all_goals first | rfl | exact readArg_rest ..
  · rename_i h
    rw [rest_nil b h]; rfl

/-! ### The loops -/

/-- A fast parser agrees with a reference one at every position. -/
def Agrees (b : ByteArray) (p : List UInt8 → Except Error (α × List UInt8))
    (q : Nat → Except Error (α × Nat)) : Prop := ∀ i, p (rest b i) = lift b (q i)

/-- `seqN`, at a position. -/
def seqNAt (q : Nat → Except Error (α × Nat)) : Nat → Nat → List α → Except Error (List α × Nat)
  | 0, i, acc => .ok (acc.reverse, i)
  | n + 1, i, acc =>
    match q i with
    | .ok (x, j) => seqNAt q n j (x :: acc)
    | .error e => .error e

theorem seqN_rest {b : ByteArray} {p : List UInt8 → Except Error (α × List UInt8)}
    {q : Nat → Except Error (α × Nat)} (h : Agrees b p q) :
    ∀ n i acc, seqN p n (rest b i) acc = lift b (seqNAt q n i acc)
  | 0, i, acc => rfl
  | n + 1, i, acc => by
    simp only [seqN, seqNAt, h i]
    cases q i with
    | error e => rfl
    | ok r => obtain ⟨x, j⟩ := r; exact seqN_rest h n j (x :: acc)

/-- `untilBreak`, at a position. -/
def untilBreakAt (b : ByteArray) (q : Nat → Except Error (α × Nat)) :
    Nat → Nat → List α → Except Error (List α × Nat)
  | fuel, i, acc =>
    if h : i < b.size then
      if b[i] = breakByte then .ok (acc.reverse, i + 1)
      else
        match fuel with
        | 0 => .error .eof
        | f + 1 =>
          match q i with
          | .ok (x, j) => untilBreakAt b q f j (x :: acc)
          | .error e => .error e
    else .error .eof

theorem untilBreak_rest {b : ByteArray} {p : List UInt8 → Except Error (α × List UInt8)}
    {q : Nat → Except Error (α × Nat)} (h : Agrees b p q) :
    ∀ fuel i acc, untilBreak p fuel (rest b i) acc = lift b (untilBreakAt b q fuel i acc)
  | fuel, i, acc => by
    unfold untilBreakAt
    split
    · rename_i hi
      have hr := rest_cons b hi
      split
      · rename_i hb
        rw [hr, hb, untilBreak_break]; rfl
      · rename_i hb
        cases fuel with
        | zero => rw [hr]; unfold untilBreak; simp [hb]; rfl
        | succ f =>
          rw [hr, untilBreak_step _ _ _ _ _ hb, ← hr, h i]
          simp only
          cases q i with
          | error e => rfl
          | ok r => obtain ⟨x, j⟩ := r; exact untilBreak_rest h f j (x :: acc)
    · rename_i hi
      rw [rest_nil b hi]; unfold untilBreak; rfl

/-- `pair`, at a position. -/
def pairAt (q : Nat → Except Error (α × Nat)) (i : Nat) : Except Error ((α × α) × Nat) :=
  match q i with
  | .ok (k, j) =>
    match q j with
    | .ok (v, j') => .ok ((k, v), j')
    | .error e => .error e
  | .error e => .error e

theorem pair_rest {b : ByteArray} {p : List UInt8 → Except Error (α × List UInt8)}
    {q : Nat → Except Error (α × Nat)} (h : Agrees b p q) : Agrees b (pair p) (pairAt q) := by
  intro i
  simp only [pair, pairAt, h i]
  cases q i with
  | error e => rfl
  | ok r =>
    obtain ⟨k, j⟩ := r
    simp only [lift, h j]
    cases q j with
    | error e => rfl
    | ok r' => rfl

/-- `chunk`, at a position. -/
def chunkAt (b : ByteArray) (mt : Nat) (i : Nat) : Except Error ((Width × List UInt8) × Nat) :=
  match readHeadAt b i with
  | .ok (.arg m w n, j) =>
    if m = mt then
      match takeAt b n j with
      | .ok (c, j') => .ok ((w, c), j')
      | .error e => .error e
    else .error .badChunk
  | .ok (.indef _, _) => .error .badChunk
  | .error e => .error e

theorem chunk_rest (b : ByteArray) (mt : Nat) : Agrees b (chunk mt) (chunkAt b mt) := by
  intro i
  simp only [chunk, chunkAt, readHead_rest]
  rcases readHeadAt b i with e | ⟨⟨m, w, n⟩ | m, j⟩
  · rfl
  · simp only [lift]
    split
    · rw [takeExact_rest]
      cases takeAt b n j with
      | error e => rfl
      | ok r => rfl
    · rfl
  · rfl

/-- `major7`, at a position. -/
def major7At (w : Width) (n : Nat) (j : Nat) : Except Error (Item × Nat) :=
  match w with
  | .imm => .ok (.simple .imm n, j)
  | .w1 => if n < 32 then .error (.badSimple n) else .ok (.simple .w1 n, j)
  | .w2 => .ok (.float .half n, j)
  | .w4 => .ok (.float .single n, j)
  | .w8 => .ok (.float .double n, j)

theorem major7_rest (b : ByteArray) (w : Width) (n j : Nat) :
    major7 w n (rest b j) = lift b (major7At w n j) := by
  cases w <;> simp only [major7, major7At] <;> try rfl
  split <;> rfl

/-! ### The item -/

/-- `item`, at a position: the reference's decoder, case for case. -/
def itemAt (b : ByteArray) : Nat → Nat → Nat → Except Error (Item × Nat)
  | d, budget, i =>
    match readHeadAt b i with
    | .error e => .error e
    | .ok (.arg 0 w n, j) => .ok (.uint w n, j)
    | .ok (.arg 1 w n, j) => .ok (.nint w n, j)
    | .ok (.arg 2 w n, j) =>
      match takeAt b n j with
      | .ok (c, j') => .ok (.bytes w c, j')
      | .error e => .error e
    | .ok (.arg 3 w n, j) =>
      match takeAt b n j with
      | .ok (c, j') => .ok (.text w c, j')
      | .error e => .error e
    | .ok (.arg 4 w n, j) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match seqNAt (itemAt b d budget) n j [] with
        | .ok (xs, j') => .ok (.array w xs, j')
        | .error e => .error e
    | .ok (.arg 5 w n, j) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match seqNAt (pairAt (itemAt b d budget)) n j [] with
        | .ok (kvs, j') => .ok (.map w kvs, j')
        | .error e => .error e
    | .ok (.arg 6 w n, j) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match itemAt b d budget j with
        | .ok (x, j') => .ok (.tag w n x, j')
        | .error e => .error e
    | .ok (.arg 7 w n, j) => major7At w n j
    | .ok (.arg _ _ _, _) => .error .eof
    | .ok (.indef 2, j) =>
      match untilBreakAt b (chunkAt b 2) budget j [] with
      | .ok (cs, j') => .ok (.bytesIndef cs, j')
      | .error e => .error e
    | .ok (.indef 3, j) =>
      match untilBreakAt b (chunkAt b 3) budget j [] with
      | .ok (cs, j') => .ok (.textIndef cs, j')
      | .error e => .error e
    | .ok (.indef 4, j) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match untilBreakAt b (itemAt b d budget) budget j [] with
        | .ok (xs, j') => .ok (.arrayIndef xs, j')
        | .error e => .error e
    | .ok (.indef 5, j) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match untilBreakAt b (pairAt (itemAt b d budget)) budget j [] with
        | .ok (kvs, j') => .ok (.mapIndef kvs, j')
        | .error e => .error e
    | .ok (.indef 7, _) => .error .unexpectedBreak
    | .ok (.indef mt, _) => .error (.indefinite mt)

/-! `itemAt`, one case at a time, as `Rfc8949.Decode` states `item` (a `match`
on literal major types does not reduce under `dsimp`). -/

section Equations
variable {b : ByteArray} {d budget i j : Nat}

theorem itemAt_bytes {w : Width} {n : Nat} (h : readHeadAt b i = .ok (.arg 2 w n, j)) :
    itemAt b d budget i = (match takeAt b n j with
      | .ok (c, j') => .ok (.bytes w c, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_text {w : Width} {n : Nat} (h : readHeadAt b i = .ok (.arg 3 w n, j)) :
    itemAt b d budget i = (match takeAt b n j with
      | .ok (c, j') => .ok (.text w c, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_array {w : Width} {n : Nat} (h : readHeadAt b i = .ok (.arg 4 w n, j)) :
    itemAt b (d + 1) budget i = (match seqNAt (itemAt b d budget) n j [] with
      | .ok (xs, j') => .ok (.array w xs, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_map {w : Width} {n : Nat} (h : readHeadAt b i = .ok (.arg 5 w n, j)) :
    itemAt b (d + 1) budget i = (match seqNAt (pairAt (itemAt b d budget)) n j [] with
      | .ok (kvs, j') => .ok (.map w kvs, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_tag {w : Width} {n : Nat} (h : readHeadAt b i = .ok (.arg 6 w n, j)) :
    itemAt b (d + 1) budget i = (match itemAt b d budget j with
      | .ok (x, j') => .ok (.tag w n x, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_bytesIndef (h : readHeadAt b i = .ok (.indef 2, j)) :
    itemAt b d budget i = (match untilBreakAt b (chunkAt b 2) budget j [] with
      | .ok (cs, j') => .ok (.bytesIndef cs, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_textIndef (h : readHeadAt b i = .ok (.indef 3, j)) :
    itemAt b d budget i = (match untilBreakAt b (chunkAt b 3) budget j [] with
      | .ok (cs, j') => .ok (.textIndef cs, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_arrayIndef (h : readHeadAt b i = .ok (.indef 4, j)) :
    itemAt b (d + 1) budget i = (match untilBreakAt b (itemAt b d budget) budget j [] with
      | .ok (xs, j') => .ok (.arrayIndef xs, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

theorem itemAt_mapIndef (h : readHeadAt b i = .ok (.indef 5, j)) :
    itemAt b (d + 1) budget i = (match untilBreakAt b (pairAt (itemAt b d budget)) budget j [] with
      | .ok (kvs, j') => .ok (.mapIndef kvs, j')
      | .error e => .error e) := by rw [itemAt, h]; rfl

end Equations

/-- **The decoder agrees with the reference** at every position, nesting limit
and budget — the value, the position it stops at, and the error. -/
theorem item_rest (b : ByteArray) : ∀ d budget, Agrees b (item d budget) (itemAt b d budget)
  | d, budget, i => by
    have hr := readHead_rest b i
    rcases hq : readHeadAt b i with e | ⟨⟨mt, w, n⟩ | mt, j⟩
    · rw [hq] at hr; rw [item_error hr, itemAt, hq]; rfl
    · rw [hq] at hr
      simp only [lift] at hr
      match mt, d with
      | 0, _ => rw [item_uint hr, itemAt, hq]; rfl
      | 1, _ => rw [item_nint hr, itemAt, hq]; rfl
      | 2, _ =>
        rw [item_bytes hr, itemAt_bytes hq, takeExact_rest]; rcases (takeAt b n j) with _ | ⟨_, _⟩ <;> rfl
      | 3, _ =>
        rw [item_text hr, itemAt_text hq, takeExact_rest]; rcases (takeAt b n j) with _ | ⟨_, _⟩ <;> rfl
      | 4, 0 => rw [item_deep (.inl rfl) hr, itemAt, hq]; rfl
      | 4, d + 1 =>
        rw [item_array hr, itemAt_array hq, seqN_rest (item_rest b d budget)]
        rcases (seqNAt (itemAt b d budget) n j []) with _ | ⟨_, _⟩ <;> rfl
      | 5, 0 => rw [item_deep (.inr (.inl rfl)) hr, itemAt, hq]; rfl
      | 5, d + 1 =>
        rw [item_map hr, itemAt_map hq, seqN_rest (pair_rest (item_rest b d budget))]
        rcases (seqNAt (pairAt (itemAt b d budget)) n j []) with _ | ⟨_, _⟩ <;> rfl
      | 6, 0 => rw [item_deep (.inr (.inr rfl)) hr, itemAt, hq]; rfl
      | 6, d + 1 =>
        rw [item_tag hr, itemAt_tag hq, item_rest b d budget j]
        rcases (itemAt b d budget j) with _ | ⟨_, _⟩ <;> rfl
      | 7, _ => rw [item_major7 hr, itemAt, hq, major7_rest]; rfl
      | mt + 8, _ =>
        have := (readHead_arg_sound hr).1
        omega
    · rw [hq] at hr
      simp only [lift] at hr
      match mt, d with
      | 2, _ =>
        rw [item_bytesIndef hr, itemAt_bytesIndef hq, untilBreak_rest (chunk_rest b 2)]
        rcases (untilBreakAt b (chunkAt b 2) budget j []) with _ | ⟨_, _⟩ <;> rfl
      | 3, _ =>
        rw [item_textIndef hr, itemAt_textIndef hq, untilBreak_rest (chunk_rest b 3)]
        rcases (untilBreakAt b (chunkAt b 3) budget j []) with _ | ⟨_, _⟩ <;> rfl
      | 4, 0 => rw [item_indefDeep (.inl rfl) hr, itemAt, hq]; rfl
      | 4, d + 1 =>
        rw [item_arrayIndef hr, itemAt_arrayIndef hq, untilBreak_rest (item_rest b d budget)]
        rcases (untilBreakAt b (itemAt b d budget) budget j []) with _ | ⟨_, _⟩ <;> rfl
      | 5, 0 => rw [item_indefDeep (.inr rfl) hr, itemAt, hq]; rfl
      | 5, d + 1 =>
        rw [item_mapIndef hr, itemAt_mapIndef hq, untilBreak_rest (pair_rest (item_rest b d budget))]
        rcases (untilBreakAt b (pairAt (itemAt b d budget)) budget j []) with _ | ⟨_, _⟩ <;> rfl
      | 7, _ => rw [item_break hr, itemAt, hq]; rfl
      | 0, _ => rw [item_indefinite (.inl rfl) hr, itemAt, hq]; rfl
      | 1, _ => rw [item_indefinite (.inr (.inl rfl)) hr, itemAt, hq]; rfl
      | 6, _ => rw [item_indefinite (.inr (.inr rfl)) hr, itemAt, hq]; rfl
      | mt + 8, _ =>
        have := (readHead_indef_sound hr).1
        omega

/-! ### The entry points -/

/-- The fast `decodeBytes`: the item at position 0, and nothing after it. -/
def decodeBytes (d : Nat) (b : ByteArray) : Except Error Item :=
  match itemAt b d b.size 0 with
  | .ok (x, j) => if b.size ≤ j then .ok x else .error .trailing
  | .error e => .error e

theorem decodeBytes_eq (d : Nat) (b : ByteArray) : Rfc8949.decodeBytes d b = decodeBytes d b := by
  have h0 : rest b 0 = bytes b := List.drop_zero
  have hl : (bytes b).length = b.size := by simp [bytes]
  simp only [Rfc8949.decodeBytes, decode, decodeBytes]
  rw [show b.data.toList = rest b 0 from h0.symm, show (rest b 0).length = b.size by rw [h0, hl],
    item_rest b d b.size 0]
  cases itemAt b d b.size 0 with
  | error e => rfl
  | ok r =>
    obtain ⟨x, j⟩ := r
    simp only [lift]
    by_cases hj : b.size ≤ j
    · simp [rest_nil b (Nat.not_lt.mpr hj), hj]
    · simp [rest_cons b (Nat.lt_of_not_le hj), hj]

@[csimp] theorem decodeBytes_eq_fast : @Rfc8949.decodeBytes = @decodeBytes :=
  funext fun d => funext fun b => decodeBytes_eq d b

/-- The fast `decodeDetBytes`. -/
def decodeDetBytes (d : Nat) (b : ByteArray) : Except Error Item :=
  match decodeBytes d b with
  | .ok x => if x.deterministic then .ok x else .error .notDeterministic
  | .error e => .error e

theorem decodeDetBytes_eq (d : Nat) (b : ByteArray) :
    Rfc8949.decodeDetBytes d b = decodeDetBytes d b := by
  simp only [Rfc8949.decodeDetBytes, decodeDet, decodeDetBytes, ← decodeBytes_eq]
  rfl

@[csimp] theorem decodeDetBytes_eq_fast : @Rfc8949.decodeDetBytes = @decodeDetBytes :=
  funext fun d => funext fun b => decodeDetBytes_eq d b

end Fast

/-! ## The reference's theorems, at the entry points

Nothing here is new: each is the reference's theorem, through the definition. -/

/-- `decode_iff` at the `ByteArray` entry point. Stated through the
specification `encode` (the item is not yet known to be shaped on the left);
`decodeBytes_encodeBytes` is the same fact from the encoder's side. -/
theorem decodeBytes_iff (d : Nat) (b : ByteArray) (x : Item) :
    decodeBytes d b = .ok x ↔ shaped x = true ∧ depth x ≤ d ∧ encode x = b.data.toList := by
  rw [decodeBytes, decode_iff]

/-- What the decoder returns is shaped (`decode_shaped`, at the entry point). -/
theorem decodeBytes_shaped {d : Nat} {b : ByteArray} {x : Item} (h : decodeBytes d b = .ok x) :
    shaped x = true :=
  decode_shaped h

/-- The run-time encoder's bytes are the specification's. -/
theorem encodeBytes_data (x : ShapedItem) : (encodeBytes x).data.toList = encode x.item := by
  simp [encodeBytes, ShapedItem.encode]

/-- **§5.3's forwarding law at the `ByteArray` entry point.** A decoded item
re-encodes, through the run-time encoder, to exactly the bytes it was decoded
from: nothing is normalised away — not a head's width (`1817`, 23 in a
one-byte argument, stays `1817`), not an indefinite length's chunking.
`decode_iff`'s third conjunct (`encode x = b.data.toList`) through the
conversion. It is the counterpart of `decodeBytes_encodeBytes`: that one says
decoding what the encoder wrote gives the item, this one that encoding what
the decoder read gives the bytes — a forwarding layer's output is its input.
The suite's `forwardSpec` has an encoder that normalises instead, which it
rejects. -/
theorem encodeBytes_decodeBytes {d : Nat} {b : ByteArray} {x : Item}
    (hs : shaped x = true) (h : decodeBytes d b = .ok x) :
    encodeBytes ⟨x, hs⟩ = b := by
  have hx : encode x = b.data.toList := ((decodeBytes_iff d b x).mp h).2.2
  rw [encodeBytes, ShapedItem.encode, hx]

/-- **Regression theorem, at the `ByteArray` entry point.**
Decoding what `encodeBytes` wrote — given the nesting room its own size is —
gives the item back, for every input its type admits. -/
theorem decodeBytes_encodeBytes (x : ShapedItem) :
    decodeBytes (encodeBytes x).size (encodeBytes x) = .ok x.item := by
  have hs : (encodeBytes x).size = x.encode.length := by
    simp [ByteArray.size, encodeBytes]
  rw [decodeBytes, encodeBytes_data, hs, ← ShapedItem.encode_eq]
  exact x.decode_encode

theorem Value.encodeDetBytes?_eq_some_iff (v : Value) (b : ByteArray) :
    v.encodeDetBytes? = some b ↔ v.encodeDet? = some b.data.toList := by
  simp only [Value.encodeDetBytes?, Value.encodeDet?, Option.map_eq_some_iff,
    EncodableValue.encodeDetBytes]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, by simp⟩
  · rintro ⟨e, he, hb⟩
    exact ⟨e, he, ByteArray.ext (Array.toList_inj.mp (by simp [hb]))⟩

theorem Value.encodeDetBytes?_eq_none_iff (v : Value) :
    v.encodeDetBytes? = none ↔ v.encodable = false := by
  simp [Value.encodeDetBytes?, Value.toEncodable?_eq_none_iff]

theorem EncodableValue.encodeDetBytes?_value (e : EncodableValue) :
    e.value.encodeDetBytes? = some e.encodeDetBytes := by
  simp [Value.encodeDetBytes?, e.toEncodable?_value]

/-- What the deterministic decoder accepts is the deterministic encoding of
what it returns, which the checked encoder gives back. -/
theorem decodeDetBytes_canonical (d : Nat) (b : ByteArray) (x : Item)
    (h : decodeDetBytes d b = .ok x) : x.value.encodeDetBytes? = some b :=
  (Value.encodeDetBytes?_eq_some_iff _ _).mpr (decodeDet_canonical d _ x h)

theorem decodeDetBytes_encodeDetBytes (d : Nat) (v : EncodableValue)
    (hk : v.value.keysDistinct = true) (hd : depth v.value.toDet ≤ d) :
    decodeDetBytes d v.encodeDetBytes = .ok v.value.toDet := by
  simp only [decodeDetBytes, EncodableValue.encodeDetBytes, List.toList_toArray]
  exact decodeDet_encodeDet d v hk hd

end Rfc8949
