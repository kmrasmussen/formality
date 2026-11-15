-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Item
-- `import all` (FP-ptjentba): the package's own proofs reason about its
-- siblings' bodies, which no other package sees (NOTES.md, "What is exposed,
-- and why").
import all Rfc8949.Head
import all Rfc8949.Item

/-!
# `Rfc8949.Decode` — the decoder, and that it accepts exactly the well-formed encodings

`item d budget bs` reads one data item from the front of `bs`. It is total by
construction — structural recursion on the nesting limit `d`, on an array's or
map's count, and on a fuel (`budget`) for indefinite-length items — so
"termination on all inputs" is the definition being accepted by Lean, not a
theorem about it. Nothing is fuel-limited in a way that can silently truncate:
the fuel of an indefinite-length loop is the input's length, which bounds the
number of its elements, so it never runs out on a well-formed input
(`item_complete`), and running out is an error, never a short result.

The specification is the encoder (`Rfc8949.Item.encode`), and the decoder is
proved to be its exact inverse:

* `item_complete` — every shaped item within the nesting limit decodes from its
  encoding, whatever follows it;
* `item_sound` — whatever the decoder returns is a shaped item within the
  limit, and the bytes it consumed are exactly that item's encoding.

So "well-formed" (§1.2) has one definition, `WellFormed bs := ∃ x, shaped x ∧
encode x = bs`, and `decode_iff` says the decoder decides it (§3: "A decoder
MUST NOT return a decoded data item when it encounters input that is not a
well-formed encoded CBOR data item"). The bijection makes several of §3's
facts corollaries rather than separate claims: no well-formed item is a prefix
of another (`encode_prefix_free`, §4.2.1's implementation note), and two
shaped items with the same bytes are the same item (`encode_injective`).

**The nesting limit `d`** is the bounded-recursion guard against the
uncontrolled-recursion denial of service of cbor2 (CVE-2026-26209) and
`@stablelib/cbor` (GHSA-5jg4-p4qw-cgfr): the decoder's recursion depth is at
most `d`, and deeper input is refused with `Error.tooDeep`, a declared limit
(`item_sound` says every returned item has `depth ≤ d`). It refuses only what
is deeper (`item_complete`). Every encoding is at least as long as its depth
(`depth_le_length`), so `d := bs.length` is no limit at all: `wellFormed_iff`
decides §3's well-formedness with it. **No reference expansion**: the decoder
interprets no tag (tag 28/29 "shared references" included), so its output is
never larger than its input (`size_le_length`) — the amplification class of
GHSA-cxw4-9qv9-vx5h cannot occur.
-/

public section

namespace Rfc8949

variable {α : Type}

/-- `n` items, one after another (a definite-length array or map). Tail
recursive: a count in the millions does not grow the stack. -/
def seqN (p : List UInt8 → Except Error (α × List UInt8)) :
    Nat → List UInt8 → List α → Except Error (List α × List UInt8)
  | 0, bs, acc => .ok (acc.reverse, bs)
  | n + 1, bs, acc =>
    match p bs with
    | .ok (x, r) => seqN p n r (x :: acc)
    | .error e => .error e

/-- Items until a "break" (an indefinite-length array, map or string). The
fuel bounds the number of items; the decoder passes the input's length, which
bounds it on every input (each item is at least one byte). -/
def untilBreak (p : List UInt8 → Except Error (α × List UInt8)) :
    Nat → List UInt8 → List α → Except Error (List α × List UInt8)
  | _, [], _ => .error .eof
  | fuel, b :: r, acc =>
    if b = breakByte then .ok (acc.reverse, r)
    else
      match fuel with
      | 0 => .error .eof
      | f + 1 =>
        match p (b :: r) with
        | .ok (x, r') => untilBreak p f r' (x :: acc)
        | .error e => .error e

theorem untilBreak_break (p : List UInt8 → Except Error (α × List UInt8)) (fuel : Nat)
    (r : List UInt8) (acc : List α) : untilBreak p fuel (breakByte :: r) acc = .ok (acc.reverse, r) := by
  unfold untilBreak; simp

theorem untilBreak_step (p : List UInt8 → Except Error (α × List UInt8)) (f : Nat) (b : UInt8)
    (r : List UInt8) (acc : List α) (hb : b ≠ breakByte) :
    untilBreak p (f + 1) (b :: r) acc =
      match p (b :: r) with
      | .ok (x, r') => untilBreak p f r' (x :: acc)
      | .error e => .error e := by
  -- Split on `p`'s result: the statement's `match` and `untilBreak`'s compile
  -- to two auxiliary matchers, and on a constructor both reduce (FP-ptjentba).
  conv => lhs; unfold untilBreak
  cases p (b :: r) <;> simp [hb]

/-- A key, then a value. -/
def pair (p : List UInt8 → Except Error (α × List UInt8)) (bs : List UInt8) :
    Except Error ((α × α) × List UInt8) :=
  match p bs with
  | .ok (k, r) =>
    match p r with
    | .ok (v, r') => .ok ((k, v), r')
    | .error e => .error e
  | .error e => .error e

/-- One chunk of an indefinite-length string of major type `mt`: a
definite-length string of the same major type (§3.2.3). -/
def chunk (mt : Nat) (bs : List UInt8) : Except Error ((Width × List UInt8) × List UInt8) :=
  match readHead bs with
  | .ok (.arg m w n, r) =>
    if m = mt then
      match takeExact n r with
      | .ok (b, r') => .ok ((w, b), r')
      | .error e => .error e
    else .error .badChunk
  | .ok (.indef _, _) => .error .badChunk
  | .error e => .error e

/-- Major type 7 (§3.3): a simple value (additional information below 24, or 24
and a byte from 32 up) or a float (25, 26, 27).
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def major7 (w : Width) (n : Nat) (r : List UInt8) : Except Error (Item × List UInt8) :=
  match w with
  | .imm => .ok (.simple .imm n, r)
  | .w1 => if n < 32 then .error (.badSimple n) else .ok (.simple .w1 n, r)
  | .w2 => .ok (.float .half n, r)
  | .w4 => .ok (.float .single n, r)
  | .w8 => .ok (.float .double n, r)

/-- Read one data item from the front of `bs`, nesting at most `d` deep.
`budget` is the fuel of indefinite-length loops: the decoder's entry points
pass the input's length.
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def item : Nat → Nat → List UInt8 → Except Error (Item × List UInt8)
  | d, budget, bs =>
    match readHead bs with
    | .error e => .error e
    | .ok (.arg 0 w n, r) => .ok (.uint w n, r)
    | .ok (.arg 1 w n, r) => .ok (.nint w n, r)
    | .ok (.arg 2 w n, r) =>
      match takeExact n r with
      | .ok (b, r') => .ok (.bytes w b, r')
      | .error e => .error e
    | .ok (.arg 3 w n, r) =>
      match takeExact n r with
      | .ok (b, r') => .ok (.text w b, r')
      | .error e => .error e
    | .ok (.arg 4 w n, r) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match seqN (item d budget) n r [] with
        | .ok (xs, r') => .ok (.array w xs, r')
        | .error e => .error e
    | .ok (.arg 5 w n, r) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match seqN (pair (item d budget)) n r [] with
        | .ok (kvs, r') => .ok (.map w kvs, r')
        | .error e => .error e
    | .ok (.arg 6 w n, r) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match item d budget r with
        | .ok (x, r') => .ok (.tag w n x, r')
        | .error e => .error e
    | .ok (.arg 7 w n, r) => major7 w n r
    -- unreachable: `readHead`'s major type is below 8 (`readHead_arg_sound`)
    | .ok (.arg _ _ _, _) => .error .eof
    | .ok (.indef 2, r) =>
      match untilBreak (chunk 2) budget r [] with
      | .ok (cs, r') => .ok (.bytesIndef cs, r')
      | .error e => .error e
    | .ok (.indef 3, r) =>
      match untilBreak (chunk 3) budget r [] with
      | .ok (cs, r') => .ok (.textIndef cs, r')
      | .error e => .error e
    | .ok (.indef 4, r) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match untilBreak (item d budget) budget r [] with
        | .ok (xs, r') => .ok (.arrayIndef xs, r')
        | .error e => .error e
    | .ok (.indef 5, r) =>
      match d with
      | 0 => .error .tooDeep
      | d + 1 =>
        match untilBreak (pair (item d budget)) budget r [] with
        | .ok (kvs, r') => .ok (.mapIndef kvs, r')
        | .error e => .error e
    | .ok (.indef 7, _) => .error .unexpectedBreak
    | .ok (.indef mt, _) => .error (.indefinite mt)

theorem readHead_indefByte (mt : Nat) (r : List UInt8) (h : mt < 8) :
    readHead (indefByte mt :: r) = .ok (.indef mt, r) := readHead_indef mt r h

/-! ## `item`, one case at a time

The decoder's equations, one per kind of head, so that proofs never unfold its
whole body (a `match` on literal major types that `simp` does not reduce). -/

section Equations
variable {d budget : Nat} {bs r : List UInt8}

theorem item_error {e : Error} (h : readHead bs = .error e) : item d budget bs = .error e := by
  rw [item, h]

theorem item_uint {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 0 w n, r)) :
    item d budget bs = .ok (.uint w n, r) := by rw [item, h]; rfl

theorem item_nint {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 1 w n, r)) :
    item d budget bs = .ok (.nint w n, r) := by rw [item, h]; rfl

theorem item_bytes {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 2 w n, r)) :
    item d budget bs = (match takeExact n r with
      | .ok (b, r') => .ok (.bytes w b, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_text {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 3 w n, r)) :
    item d budget bs = (match takeExact n r with
      | .ok (b, r') => .ok (.text w b, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_array {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 4 w n, r)) :
    item (d + 1) budget bs = (match seqN (item d budget) n r [] with
      | .ok (xs, r') => .ok (.array w xs, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_map {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 5 w n, r)) :
    item (d + 1) budget bs = (match seqN (pair (item d budget)) n r [] with
      | .ok (kvs, r') => .ok (.map w kvs, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_tag {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 6 w n, r)) :
    item (d + 1) budget bs = (match item d budget r with
      | .ok (x, r') => .ok (.tag w n x, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_deep {mt : Nat} {w : Width} {n : Nat} (hmt : mt = 4 ∨ mt = 5 ∨ mt = 6)
    (h : readHead bs = .ok (.arg mt w n, r)) : item 0 budget bs = .error .tooDeep := by
  rcases hmt with rfl | rfl | rfl <;> (rw [item, h]; rfl)

theorem item_major7 {w : Width} {n : Nat} (h : readHead bs = .ok (.arg 7 w n, r)) :
    item d budget bs = major7 w n r := by rw [item, h]; rfl

theorem item_bytesIndef (h : readHead bs = .ok (.indef 2, r)) :
    item d budget bs = (match untilBreak (chunk 2) budget r [] with
      | .ok (cs, r') => .ok (.bytesIndef cs, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_textIndef (h : readHead bs = .ok (.indef 3, r)) :
    item d budget bs = (match untilBreak (chunk 3) budget r [] with
      | .ok (cs, r') => .ok (.textIndef cs, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_arrayIndef (h : readHead bs = .ok (.indef 4, r)) :
    item (d + 1) budget bs = (match untilBreak (item d budget) budget r [] with
      | .ok (xs, r') => .ok (.arrayIndef xs, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_mapIndef (h : readHead bs = .ok (.indef 5, r)) :
    item (d + 1) budget bs = (match untilBreak (pair (item d budget)) budget r [] with
      | .ok (kvs, r') => .ok (.mapIndef kvs, r')
      | .error e => .error e) := by rw [item, h]; rfl

theorem item_indefDeep {mt : Nat} (hmt : mt = 4 ∨ mt = 5) (h : readHead bs = .ok (.indef mt, r)) :
    item 0 budget bs = .error .tooDeep := by
  rcases hmt with rfl | rfl <;> (rw [item, h]; rfl)

theorem item_break (h : readHead bs = .ok (.indef 7, r)) :
    item d budget bs = .error .unexpectedBreak := by rw [item, h]; rfl

theorem item_indefinite {mt : Nat} (hmt : mt = 0 ∨ mt = 1 ∨ mt = 6)
    (h : readHead bs = .ok (.indef mt, r)) : item d budget bs = .error (.indefinite mt) := by
  rcases hmt with rfl | rfl | rfl <;> (rw [item, h]; rfl)

end Equations

/-- Decode a byte string that holds exactly one data item, nesting at most
`d` deep (§3). Bytes after the item are refused (`Error.trailing`).
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def decode (d : Nat) (bs : List UInt8) : Except Error Item :=
  match item d bs.length bs with
  | .ok (x, []) => .ok x
  | .ok (_, _ :: _) => .error .trailing
  | .error e => .error e

/-- §1.2's "well-formed": the byte string is the encoding of an item.
`@[expose]`d: a specification — §1.2's "well-formed" IS this statement; its body is its meaning. -/
@[expose] def WellFormed (bs : List UInt8) : Prop := ∃ x, shaped x = true ∧ encode x = bs

/-! ## The loops, generically -/

theorem seqN_complete (p : List UInt8 → Except Error (α × List UInt8)) (enc : α → List UInt8)
    (B : Nat) : ∀ (xs : List α),
    (∀ x ∈ xs, ∀ r, (enc x ++ r).length ≤ B → p (enc x ++ r) = .ok (x, r)) →
    ∀ r acc, (xs.flatMap enc ++ r).length ≤ B →
      seqN p xs.length (xs.flatMap enc ++ r) acc = .ok (acc.reverse ++ xs, r)
  | [], _, r, acc, _ => by simp [seqN]
  | x :: xs, h, r, acc, hB => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, seqN]
    rw [h x (by simp) _ (by simpa using hB)]
    simp only
    rw [seqN_complete p enc B xs (fun y hy => h y (by simp [hy])) r (x :: acc)
      (by simp at hB ⊢; omega)]
    simp

theorem seqN_sound (p : List UInt8 → Except Error (α × List UInt8)) (enc : α → List UInt8)
    (Q : α → Prop) (hp : ∀ bs x r, p bs = .ok (x, r) → Q x ∧ bs = enc x ++ r) :
    ∀ n bs acc ys r, seqN p n bs acc = .ok (ys, r) →
      ∃ xs, ys = acc.reverse ++ xs ∧ xs.length = n ∧ (∀ x ∈ xs, Q x) ∧ bs = xs.flatMap enc ++ r
  | 0, bs, acc, ys, r, h => by
    simp only [seqN, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp, by simp⟩
  | n + 1, bs, acc, ys, r, h => by
    simp only [seqN] at h
    split at h
    · rename_i x r' hx
      obtain ⟨xs, rfl, hl, hq, he⟩ := seqN_sound p enc Q hp n r' (x :: acc) ys r h
      obtain ⟨qx, rfl⟩ := hp _ _ _ hx
      refine ⟨x :: xs, by simp, by simp [hl], ?_, by simp [he]⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact qx
      · exact hq y hy
    · cases h

theorem untilBreak_complete (p : List UInt8 → Except Error (α × List UInt8))
    (enc : α → List UInt8) (B : Nat) : ∀ (xs : List α),
    (∀ x ∈ xs, ∀ r, (enc x ++ r).length ≤ B → p (enc x ++ r) = .ok (x, r)) →
    (∀ x ∈ xs, ∃ b t, enc x = b :: t ∧ b ≠ breakByte) →
    ∀ fuel r acc, xs.length ≤ fuel → (xs.flatMap enc ++ breakByte :: r).length ≤ B →
      untilBreak p fuel (xs.flatMap enc ++ breakByte :: r) acc = .ok (acc.reverse ++ xs, r)
  | [], _, _, fuel, r, acc, _, _ => by simpa using untilBreak_break p fuel r acc
  | x :: xs, h, hne, fuel, r, acc, hf, hB => by
    obtain ⟨b, t, he, hb⟩ := hne x (by simp)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.flatMap_cons, List.append_assoc, he, List.cons_append]
    rw [untilBreak_step p f b _ acc hb]
    have := h x (by simp) (xs.flatMap enc ++ breakByte :: r) (by simpa [List.append_assoc] using hB)
    rw [he, List.cons_append] at this
    rw [this]
    simp only
    rw [untilBreak_complete p enc B xs (fun y hy => h y (by simp [hy]))
      (fun y hy => hne y (by simp [hy])) f r (x :: acc) (by simp at hf; omega)
      (by simp [he] at hB ⊢; omega)]
    simp

theorem untilBreak_sound (p : List UInt8 → Except Error (α × List UInt8)) (enc : α → List UInt8)
    (Q : α → Prop) (hp : ∀ bs x r, p bs = .ok (x, r) → Q x ∧ bs = enc x ++ r) :
    ∀ fuel bs acc ys r, untilBreak p fuel bs acc = .ok (ys, r) →
      ∃ xs, ys = acc.reverse ++ xs ∧ (∀ x ∈ xs, Q x) ∧ bs = xs.flatMap enc ++ breakByte :: r
  | fuel, [], acc, ys, r, h => by simp [untilBreak] at h
  | fuel, b :: bs, acc, ys, r, h => by
    unfold untilBreak at h
    split at h
    · rename_i hb
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp, by simp [hb]⟩
    · split at h
      · cases h
      · rename_i f
        split at h
        · rename_i x r' hx
          obtain ⟨xs, rfl, hq, he⟩ := untilBreak_sound p enc Q hp f r' (x :: acc) ys r h
          obtain ⟨qx, hbs⟩ := hp _ _ _ hx
          refine ⟨x :: xs, by simp, ?_, by simp [hbs, he]⟩
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact qx
          · exact hq y hy
        · cases h

theorem pair_complete (p : List UInt8 → Except Error (α × List UInt8)) (enc : α → List UInt8)
    (B : Nat) (k v : α)
    (hk : ∀ r, (enc k ++ r).length ≤ B → p (enc k ++ r) = .ok (k, r))
    (hv : ∀ r, (enc v ++ r).length ≤ B → p (enc v ++ r) = .ok (v, r))
    (r : List UInt8) (hB : (enc k ++ enc v ++ r).length ≤ B) :
    pair p (enc k ++ enc v ++ r) = .ok ((k, v), r) := by
  simp only [pair, List.append_assoc]
  rw [hk _ (by simpa [List.append_assoc] using hB)]
  simp only
  rw [hv _ (by simp at hB ⊢; omega)]

theorem pair_sound (p : List UInt8 → Except Error (α × List UInt8)) (enc : α → List UInt8)
    (Q : α → Prop) (hp : ∀ bs x r, p bs = .ok (x, r) → Q x ∧ bs = enc x ++ r)
    (bs : List UInt8) (kv : α × α) (r : List UInt8) (h : pair p bs = .ok (kv, r)) :
    Q kv.1 ∧ Q kv.2 ∧ bs = enc kv.1 ++ enc kv.2 ++ r := by
  simp only [pair] at h
  split at h
  · rename_i k r₁ hk
    split at h
    · rename_i v r₂ hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨qk, rfl⟩ := hp _ _ _ hk
      obtain ⟨qv, rfl⟩ := hp _ _ _ hv
      exact ⟨qk, qv, by simp⟩
    · cases h
  · cases h

/-! ## Chunks -/

/-- A chunk's bytes. -/
def encodeChunk (mt : Nat) (c : Width × List UInt8) : List UInt8 := head mt c.1 c.2.length ++ c.2

theorem chunk_complete (mt : Nat) (hmt : mt < 8) (c : Width × List UInt8)
    (hc : chunkShaped c = true) (r : List UInt8) :
    chunk mt (encodeChunk mt c ++ r) = .ok (c, r) := by
  obtain ⟨w, b⟩ := c
  simp only [encodeChunk, chunk, List.append_assoc]
  rw [readHead_head mt w b.length _ hmt hc]
  simp [takeExact_append]

theorem chunk_sound (mt : Nat) (bs : List UInt8) (c : Width × List UInt8) (r : List UInt8)
    (h : chunk mt bs = .ok (c, r)) : chunkShaped c = true ∧ bs = encodeChunk mt c ++ r := by
  simp only [chunk] at h
  split at h
  · rename_i m w n r₁ hh
    obtain ⟨_, hf, rfl⟩ := readHead_arg_sound hh
    split at h
    · rename_i hm
      subst hm
      split at h
      · rename_i b r₂ ht
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, rfl⟩ := takeExact_sound ht
        subst hl
        exact ⟨hf, by simp [encodeChunk]⟩
      · cases h
    · cases h
  · cases h
  · cases h

/-! ## The first byte of an encoding is never "break" -/

theorem head_first (mt : Nat) (w : Width) (n : Nat) (_hmt : mt < 8) (hai : w.ai n < 31) :
    ∃ t, head mt w n = UInt8.ofNat (mt * 32 + w.ai n) :: t ∧
      UInt8.ofNat (mt * 32 + w.ai n) ≠ breakByte := by
  refine ⟨_, rfl, ?_⟩
  intro h
  have := congrArg UInt8.toNat h
  simp only [breakByte, indefByte, UInt8.toNat_ofNat'] at this
  omega

theorem ai_lt_of_fits (w : Width) (n : Nat) (h : w.fits n = true) : w.ai n < 28 := by
  cases w <;> simp_all [Width.ai, Width.fits_iff, Width.bound] <;> omega

theorem indefByte_ne_break (mt : Nat) (h : mt < 7) : indefByte mt ≠ breakByte := by
  intro e
  have := congrArg UInt8.toNat e
  simp only [breakByte, indefByte, UInt8.toNat_ofNat'] at this
  omega

theorem encode_cons (x : Item) (hx : shaped x = true) :
    ∃ b t, encode x = b :: t ∧ b ≠ breakByte := by
  have hh : ∀ mt w n (r : List UInt8), mt < 8 → w.ai n < 31 →
      ∃ b t, head mt w n ++ r = b :: t ∧ b ≠ breakByte := by
    intro mt w n r hmt hai
    obtain ⟨t, he, hb⟩ := head_first mt w n hmt hai
    exact ⟨_, t ++ r, by rw [he]; rfl, hb⟩
  cases x with
  | uint w n => simpa [encode] using hh 0 w n [] (by decide) (by have := ai_lt_of_fits w n hx; omega)
  | nint w n => simpa [encode] using hh 1 w n [] (by decide) (by have := ai_lt_of_fits w n hx; omega)
  | bytes w b =>
    exact hh 2 w b.length b (by decide) (by have := ai_lt_of_fits w _ hx; omega)
  | text w b =>
    exact hh 3 w b.length b (by decide) (by have := ai_lt_of_fits w _ hx; omega)
  | bytesIndef cs => exact ⟨_, _, rfl, indefByte_ne_break 2 (by decide)⟩
  | textIndef cs => exact ⟨_, _, rfl, indefByte_ne_break 3 (by decide)⟩
  | array w xs =>
    simp only [shaped, Bool.and_eq_true] at hx
    exact hh 4 w xs.length _ (by decide) (by have := ai_lt_of_fits w _ hx.1; omega)
  | arrayIndef xs => exact ⟨_, _, rfl, indefByte_ne_break 4 (by decide)⟩
  | map w kvs =>
    simp only [shaped, Bool.and_eq_true] at hx
    exact hh 5 w kvs.length _ (by decide) (by have := ai_lt_of_fits w _ hx.1; omega)
  | mapIndef kvs => exact ⟨_, _, rfl, indefByte_ne_break 5 (by decide)⟩
  | tag w t x =>
    simp only [shaped, Bool.and_eq_true] at hx
    exact hh 6 w t _ (by decide) (by have := ai_lt_of_fits w _ hx.1; omega)
  | simple w v =>
    simp only [encode]
    have : w.ai v < 31 := by
      cases w <;> simp_all [shaped, simpleShaped, Width.ai] <;> omega
    simpa using hh 7 w v [] (by decide) this
  | float p b =>
    simp only [encode]
    have : p.width.ai b < 31 := by cases p <;> simp [Precision.width, Width.ai]
    simpa using hh 7 p.width b [] (by decide) this

theorem encode_ne_nil (x : Item) : encode x ≠ [] := by
  cases x <;> simp [encode, head]

theorem chunk_first (mt : Nat) (hmt : mt < 7) (c : Width × List UInt8) (hc : chunkShaped c = true) :
    ∃ b t, encodeChunk mt c = b :: t ∧ b ≠ breakByte := by
  obtain ⟨w, b⟩ := c
  have := ai_lt_of_fits w b.length hc
  obtain ⟨t, he, hb⟩ := head_first mt w b.length (by omega) (by omega)
  exact ⟨_, t ++ b, by simp [encodeChunk, he], hb⟩

/-! ## Completeness: every shaped item decodes from its encoding -/

theorem length_le_flatMap {β : Type} (xs : List β) (enc : β → List UInt8)
    (h : ∀ x ∈ xs, enc x ≠ []) : xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    have : (enc x).length ≠ 0 := by simpa using h x (by simp)
    omega

theorem chunks_complete (mt : Nat) (hmt : mt < 7) (cs : List (Width × List UInt8))
    (hc : cs.all chunkShaped = true) (budget : Nat) (r : List UInt8)
    (hB : (encodeChunks mt cs ++ breakByte :: r).length ≤ budget) :
    untilBreak (chunk mt) budget (encodeChunks mt cs ++ breakByte :: r) [] = .ok (cs, r) := by
  have hc' : ∀ c ∈ cs, chunkShaped c = true := by simpa using hc
  have := untilBreak_complete (chunk mt) (encodeChunk mt) budget cs
    (fun c hc₁ r _ => chunk_complete mt (by omega) c (hc' c hc₁) r)
    (fun c hc₁ => chunk_first mt hmt c (hc' c hc₁)) budget r []
    (by
      have := length_le_flatMap cs (encodeChunk mt) (fun c _ => by simp [encodeChunk, head])
      rw [encodeChunks_eq] at hB
      simp [encodeChunk] at hB this ⊢; omega)
    (by rw [encodeChunks_eq] at hB; simpa [encodeChunk] using hB)
  rw [encodeChunks_eq]
  exact this

/-- The items that are not containers decode at every nesting limit. -/
theorem leaf_complete (d : Nat) (x : Item) (hx : shaped x = true) (hd : depth x = 0)
    (budget : Nat) (r : List UInt8) (hB : (encode x ++ r).length ≤ budget) :
    item d budget (encode x ++ r) = .ok (x, r) := by
  cases x with
  | uint w n => exact item_uint (readHead_head 0 w n r (by decide) hx)
  | nint w n => exact item_nint (readHead_head 1 w n r (by decide) hx)
  | bytes w b =>
    simp only [encode, List.append_assoc]
    rw [item_bytes (readHead_head 2 w b.length _ (by decide) hx), takeExact_append]
  | text w b =>
    simp only [encode, List.append_assoc]
    rw [item_text (readHead_head 3 w b.length _ (by decide) hx), takeExact_append]
  | bytesIndef cs =>
    simp only [encode, List.cons_append, List.append_assoc, List.nil_append]
    rw [item_bytesIndef (readHead_indefByte 2 _ (by decide)), chunks_complete 2 (by decide) cs hx budget r (by simp [encode] at hB ⊢; omega)]
  | textIndef cs =>
    simp only [encode, List.cons_append, List.append_assoc, List.nil_append]
    rw [item_textIndef (readHead_indefByte 3 _ (by decide)), chunks_complete 3 (by decide) cs hx budget r (by simp [encode] at hB ⊢; omega)]
  | simple w v =>
    simp only [encode]
    cases w with
    | imm =>
      simp only [shaped, simpleShaped, decide_eq_true_eq] at hx
      rw [item_major7 (readHead_head 7 .imm v r (by decide) (Width.fits_iff.mpr (by simp only [Width.bound]; omega)))]
      rfl
    | w1 =>
      simp only [shaped, simpleShaped, decide_eq_true_eq] at hx
      rw [item_major7 (readHead_head 7 .w1 v r (by decide) (Width.fits_iff.mpr (by simp only [Width.bound]; omega)))]
      simp only [major7, show ¬ v < 32 by omega, ↓reduceIte]
    | _ => simp [shaped, simpleShaped] at hx
  | float p b =>
    simp only [encode]
    rw [item_major7 (readHead_head 7 p.width b r (by decide) hx)]
    cases p <;> rfl
  | _ => simp [depth] at hd

theorem item_complete : ∀ d x, shaped x = true → depth x ≤ d → ∀ budget r,
    (encode x ++ r).length ≤ budget → item d budget (encode x ++ r) = .ok (x, r) := by
  intro d
  induction d with
  | zero => intro x hx hd budget r hB; exact leaf_complete 0 x hx (by omega) budget r hB
  | succ d ih =>
    intro x hx hd budget r hB
    cases x with
    | array w xs =>
      simp only [shaped, Bool.and_eq_true, shapedList_eq, List.all_eq_true] at hx
      have hd : depthList xs ≤ d := by simp only [depth] at hd; omega
      rw [depthList_le] at hd
      simp only [encode, List.append_assoc, encodeList_eq]
      rw [item_array (readHead_head 4 w xs.length _ (by decide) hx.1)]
      rw [seqN_complete (item d budget) encode budget xs
        (fun y hy r' hB' => ih y (hx.2 y hy) (by have := hd y hy; omega) budget r' hB') r []
        (by simp [encode, encodeList_eq] at hB ⊢; omega)]
      simp
    | arrayIndef xs =>
      simp only [shaped, shapedList_eq, List.all_eq_true] at hx
      have hd : depthList xs ≤ d := by simp only [depth] at hd; omega
      rw [depthList_le] at hd
      simp only [encode, List.cons_append, List.append_assoc, List.nil_append,
        encodeList_eq]
      rw [item_arrayIndef (readHead_indefByte 4 _ (by decide))]
      rw [untilBreak_complete (item d budget) encode budget xs
        (fun y hy r' hB' => ih y (hx y hy) (by have := hd y hy; omega) budget r' hB')
        (fun y hy => encode_cons y (hx y hy)) budget r []
        (by
          have := length_le_flatMap xs encode (fun y _ => encode_ne_nil y)
          simp [encode, encodeList_eq] at hB this ⊢; omega)
        (by simp [encode, encodeList_eq] at hB ⊢; omega)]
      simp
    | map w kvs =>
      simp only [shaped, Bool.and_eq_true, shapedPairs_eq, List.all_eq_true, pairShaped] at hx
      have hd : depthPairs kvs ≤ d := by simp only [depth] at hd; omega
      rw [depthPairs_le] at hd
      simp only [encode, List.append_assoc, encodePairs_eq]
      rw [item_map (readHead_head 5 w kvs.length _ (by decide) hx.1)]
      rw [seqN_complete (pair (item d budget)) encodePair budget kvs
        (fun kv hkv r' hB' => by
          obtain ⟨hk, hv⟩ := hx.2 kv hkv
          obtain ⟨dk, dv⟩ := hd kv hkv
          exact pair_complete (item d budget) encode budget kv.1 kv.2
            (fun r'' hB'' => ih kv.1 hk (by omega) budget r'' hB'')
            (fun r'' hB'' => ih kv.2 hv (by omega) budget r'' hB'') r' hB') r []
        (by simp [encode, encodePairs_eq] at hB ⊢; omega)]
      simp
    | mapIndef kvs =>
      simp only [shaped, shapedPairs_eq, List.all_eq_true, pairShaped, Bool.and_eq_true] at hx
      have hd : depthPairs kvs ≤ d := by simp only [depth] at hd; omega
      rw [depthPairs_le] at hd
      simp only [encode, List.cons_append, List.append_assoc, List.nil_append,
        encodePairs_eq]
      rw [item_mapIndef (readHead_indefByte 5 _ (by decide))]
      rw [untilBreak_complete (pair (item d budget)) encodePair budget kvs
        (fun kv hkv r' hB' => by
          obtain ⟨hk, hv⟩ := hx kv hkv
          obtain ⟨dk, dv⟩ := hd kv hkv
          exact pair_complete (item d budget) encode budget kv.1 kv.2
            (fun r'' hB'' => ih kv.1 hk (by omega) budget r'' hB'')
            (fun r'' hB'' => ih kv.2 hv (by omega) budget r'' hB'') r' hB')
        (fun kv hkv => by
          obtain ⟨b, t, he, hb⟩ := encode_cons kv.1 (hx kv hkv).1
          exact ⟨b, t ++ encode kv.2, by simp [encodePair, he], hb⟩) budget r []
        (by
          have := length_le_flatMap kvs encodePair (fun kv _ => by simp [encodePair, encode_ne_nil])
          simp [encode, encodePairs_eq] at hB this ⊢; omega)
        (by simp [encode, encodePairs_eq] at hB ⊢; omega)]
      simp
    | tag w t y =>
      simp only [shaped, Bool.and_eq_true] at hx
      simp only [depth] at hd
      simp only [encode, List.append_assoc]
      rw [item_tag (readHead_head 6 w t _ (by decide) hx.1)]
      rw [ih y hx.2 (by omega) budget r (by simp [encode] at hB ⊢; omega)]
    | _ => exact leaf_complete _ _ hx (by simp [depth]) budget r hB

/-! ## Soundness: whatever the decoder returns, it read exactly that item's encoding -/

theorem chunks_sound (mt : Nat) (budget : Nat) (bs : List UInt8) (cs : List (Width × List UInt8))
    (r : List UInt8) (h : untilBreak (chunk mt) budget bs [] = .ok (cs, r)) :
    cs.all chunkShaped = true ∧ bs = encodeChunks mt cs ++ breakByte :: r := by
  obtain ⟨cs', rfl, hq, he⟩ := untilBreak_sound (chunk mt) (encodeChunk mt)
    (fun c => chunkShaped c = true) (fun bs c r h => chunk_sound mt bs c r h) budget bs [] cs r h
  refine ⟨by simpa using hq, ?_⟩
  rw [he, encodeChunks_eq]
  rfl

/-- The predicate a decoded item satisfies, for the generic loop lemmas. -/
def Within (d : Nat) (x : Item) : Prop := shaped x = true ∧ depth x ≤ d

theorem item_sound (d : Nat) : ∀ budget bs x r, item d budget bs = .ok (x, r) →
    shaped x = true ∧ depth x ≤ d ∧ bs = encode x ++ r := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro budget bs x r h
  -- the loop lemmas' hypothesis, at the next level down
  have step : ∀ d', d' < d → ∀ bs x r, item d' budget bs = .ok (x, r) →
      Within d' x ∧ bs = encode x ++ r := fun d' hd' bs x r h =>
    let ⟨a, b, c⟩ := ih d' hd' budget bs x r h; ⟨⟨a, b⟩, c⟩
  rcases hrh : readHead bs with e | ⟨hd, r₀⟩
  · rw [item_error hrh] at h; cases h
  cases hd with
  | arg mt w n =>
    obtain ⟨hmt, hf, hbs⟩ := readHead_arg_sound hrh
    have cases8 : mt = 0 ∨ mt = 1 ∨ mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6 ∨ mt = 7 := by
      omega
    rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [item_uint hrh] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hf, by simp [depth], by simp [encode, hbs]⟩
    · rw [item_nint hrh] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hf, by simp [depth], by simp [encode, hbs]⟩
    · rw [item_bytes hrh] at h
      split at h
      · rename_i b r' ht
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, rfl⟩ := takeExact_sound ht
        exact ⟨by simp [shaped, hl, hf], by simp [depth], by simp [encode, hbs, hl]⟩
      · cases h
    · rw [item_text hrh] at h
      split at h
      · rename_i b r' ht
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, rfl⟩ := takeExact_sound ht
        exact ⟨by simp [shaped, hl, hf], by simp [depth], by simp [encode, hbs, hl]⟩
      · cases h
    · cases d with
      | zero => rw [item_deep (by simp) hrh] at h; cases h
      | succ d =>
        rw [item_array hrh] at h
        split at h
        · rename_i xs r' hs
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨xs', hxs, hl, hq, he⟩ := seqN_sound (item d budget) encode (Within d)
            (step d (by omega)) n r₀ [] xs r' hs
          simp only [List.reverse_nil, List.nil_append] at hxs
          subst hxs
          refine ⟨?_, ?_, ?_⟩
          · simp only [shaped, Bool.and_eq_true, shapedList_eq, List.all_eq_true]
            exact ⟨hl ▸ hf, fun y hy => (hq y hy).1⟩
          · simp only [depth]
            have : depthList xs ≤ d := (depthList_le xs d).mpr (fun y hy => (hq y hy).2)
            omega
          · simp [encode, hbs, he, hl, encodeList_eq]
        · cases h
    · cases d with
      | zero => rw [item_deep (by simp) hrh] at h; cases h
      | succ d =>
        rw [item_map hrh] at h
        split at h
        · rename_i kvs r' hs
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨kvs', hkvs, hl, hq, he⟩ := seqN_sound (pair (item d budget)) encodePair
            (fun kv => Within d kv.1 ∧ Within d kv.2)
            (fun bs kv r h => by
              obtain ⟨a, b, c⟩ := pair_sound (item d budget) encode (Within d) (step d (by omega))
                bs kv r h
              exact ⟨⟨a, b⟩, by simp [encodePair, c]⟩) n r₀ [] kvs r' hs
          simp only [List.reverse_nil, List.nil_append] at hkvs
          subst hkvs
          refine ⟨?_, ?_, ?_⟩
          · simp only [shaped, Bool.and_eq_true, shapedPairs_eq, List.all_eq_true, pairShaped]
            exact ⟨hl ▸ hf, fun kv hkv => ⟨(hq kv hkv).1.1, (hq kv hkv).2.1⟩⟩
          · simp only [depth]
            have : depthPairs kvs ≤ d :=
              (depthPairs_le kvs d).mpr (fun kv hkv => ⟨(hq kv hkv).1.2, (hq kv hkv).2.2⟩)
            omega
          · simp [encode, hbs, he, hl, encodePairs_eq]
        · cases h
    · cases d with
      | zero => rw [item_deep (by simp) hrh] at h; cases h
      | succ d =>
        rw [item_tag hrh] at h
        split at h
        · rename_i y r' hy
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a, b, c⟩ := ih d (by omega) budget r₀ y r' hy
          exact ⟨by simp [shaped, hf, a], by simp [depth]; omega, by simp [encode, hbs, c]⟩
        · cases h
    · rw [item_major7 hrh] at h
      cases w with
      | imm =>
        simp only [major7, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, by simp [depth], by simp [encode, hbs]⟩
        have := Width.fits_iff.mp hf
        simp only [Width.bound] at this
        simp [shaped, simpleShaped, this]
      | w1 =>
        simp only [major7] at h
        split at h
        · cases h
        · rename_i hn
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, by simp [depth], by simp [encode, hbs]⟩
          have := Width.fits_iff.mp hf
          simp only [Width.bound] at this
          simp only [shaped, simpleShaped, decide_eq_true_eq]
          omega
      | w2 | w4 | w8 =>
        simp only [major7, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hf, by simp [depth], by simp [encode, Precision.width, hbs]⟩
  | indef mt =>
    obtain ⟨hmt, hbs⟩ := readHead_indef_sound hrh
    have cases8 : mt = 0 ∨ mt = 1 ∨ mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6 ∨ mt = 7 := by
      omega
    rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [item_indefinite (by simp) hrh] at h; cases h
    · rw [item_indefinite (by simp) hrh] at h; cases h
    · rw [item_bytesIndef hrh] at h
      split at h
      · rename_i cs r' hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, b⟩ := chunks_sound 2 budget r₀ cs r' hc
        exact ⟨a, by simp [depth], by simp [encode, hbs, b, indefByte]⟩
      · cases h
    · rw [item_textIndef hrh] at h
      split at h
      · rename_i cs r' hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, b⟩ := chunks_sound 3 budget r₀ cs r' hc
        exact ⟨a, by simp [depth], by simp [encode, hbs, b, indefByte]⟩
      · cases h
    · cases d with
      | zero => rw [item_indefDeep (by simp) hrh] at h; cases h
      | succ d =>
        rw [item_arrayIndef hrh] at h
        split at h
        · rename_i xs r' hs
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨xs', hxs, hq, he⟩ := untilBreak_sound (item d budget) encode (Within d)
            (step d (by omega)) budget r₀ [] xs r' hs
          simp only [List.reverse_nil, List.nil_append] at hxs
          subst hxs
          refine ⟨?_, ?_, ?_⟩
          · simp only [shaped, shapedList_eq, List.all_eq_true]
            exact fun y hy => (hq y hy).1
          · simp only [depth]
            have : depthList xs ≤ d := (depthList_le xs d).mpr (fun y hy => (hq y hy).2)
            omega
          · simp [encode, hbs, he, encodeList_eq, indefByte]
        · cases h
    · cases d with
      | zero => rw [item_indefDeep (by simp) hrh] at h; cases h
      | succ d =>
        rw [item_mapIndef hrh] at h
        split at h
        · rename_i kvs r' hs
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨kvs', hkvs, hq, he⟩ := untilBreak_sound (pair (item d budget)) encodePair
            (fun kv => Within d kv.1 ∧ Within d kv.2)
            (fun bs kv r h => by
              obtain ⟨a, b, c⟩ := pair_sound (item d budget) encode (Within d) (step d (by omega))
                bs kv r h
              exact ⟨⟨a, b⟩, by simp [encodePair, c]⟩) budget r₀ [] kvs r' hs
          simp only [List.reverse_nil, List.nil_append] at hkvs
          subst hkvs
          refine ⟨?_, ?_, ?_⟩
          · simp only [shaped, shapedPairs_eq, List.all_eq_true, pairShaped, Bool.and_eq_true]
            exact fun kv hkv => ⟨(hq kv hkv).1.1, (hq kv hkv).2.1⟩
          · simp only [depth]
            have : depthPairs kvs ≤ d :=
              (depthPairs_le kvs d).mpr (fun kv hkv => ⟨(hq kv hkv).1.2, (hq kv hkv).2.2⟩)
            omega
          · simp [encode, hbs, he, encodePairs_eq, indefByte]
        · cases h
    · rw [item_indefinite (by simp) hrh] at h; cases h
    · rw [item_break hrh] at h; cases h

end Rfc8949
