-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# `Rfc8949.Head` — §3: the initial byte and the argument it loads

> The initial byte of each encoded data item contains both information about
> the major type (the high-order 3 bits, described in Section 3.1) and
> additional information (the low-order 5 bits). With a few exceptions, the
> additional information's value describes how to load an unsigned integer
> "argument": Less than 24: The argument's value is the value of the
> additional information. 24, 25, 26, or 27: The argument's value is held in
> the following 1, 2, 4, or 8 bytes, respectively, in network byte order. …
> 28, 29, 30: These values are reserved for future additions to the CBOR
> format. … 31: No argument value is derived. (§3)

A head is therefore a major type, a `Width` (which of the five ways the
argument is carried) and the argument. `head` writes one and `readHead` reads
one back; the two are inverse (`readHead_head`, `readHead_sound`), which is
the whole of §3's first two paragraphs as a theorem. The *width* is part of
the head, not derived from the argument: `0x1817` and `0x17` carry the same
argument 23 in two widths, and keeping them apart is what lets the decoder
accept exactly what the encoder writes (`Rfc8949.Item`), and what lets
deterministic encoding (§4.2.1) be a *checked* property of a decoded item
(`Rfc8949.Deterministic`) rather than a guess about its bytes.
-/

public section

namespace Rfc8949

/-- How a head carries its argument (§3): in the additional information itself
(`imm`, an argument below 24), or in the 1, 2, 4 or 8 bytes after the initial
byte (additional information 24, 25, 26, 27). -/
inductive Width where
  | imm
  | w1
  | w2
  | w4
  | w8
  deriving DecidableEq, Repr, Inhabited

namespace Width

/-- The number of argument bytes after the initial byte.
`@[expose]`d: RFC data — §3's table (additional information 24–27 carry 1, 2, 4, 8 bytes). -/
@[expose] def bytes : Width → Nat
  | imm => 0
  | w1 => 1
  | w2 => 2
  | w4 => 4
  | w8 => 8

/-- The arguments a width can carry are those below its bound.
`@[expose]`d: RFC data — §3's table, the range each width carries. -/
@[expose] def bound : Width → Nat
  | imm => 24
  | w1 => 2 ^ 8
  | w2 => 2 ^ 16
  | w4 => 2 ^ 32
  | w8 => 2 ^ 64

/-- Whether `n` can be carried in width `w`. -/
def fits (w : Width) (n : Nat) : Bool := n < w.bound

/-- The additional information of a head of width `w` with argument `n`.
`@[expose]`d: RFC data — §3's table of additional-information values. -/
@[expose] def ai (w : Width) (n : Nat) : Nat :=
  match w with
  | imm => n
  | w1 => 24
  | w2 => 25
  | w4 => 26
  | w8 => 27

/-- §4.2.1's "as short as possible": the shortest width that carries `n`
("0 to 23 … in the same byte as the major type; 24 to 255 … only with an
additional uint8_t; 256 to 65535 … uint16_t; 65536 to 4294967295 …
uint32_t"; and, implicitly, uint64_t above that).
`@[expose]`d: RFC data — §4.2.1's four ranges, quoted above, as a table. -/
@[expose] def shortest (n : Nat) : Width :=
  if n < 24 then imm
  else if n < 2 ^ 8 then w1
  else if n < 2 ^ 16 then w2
  else if n < 2 ^ 32 then w4
  else w8

theorem bound_eq_pow (w : Width) (h : w ≠ imm) : w.bound = 256 ^ w.bytes := by
  cases w <;> simp_all [bound, bytes]

theorem bound_le (w : Width) : w.bound ≤ 2 ^ 64 := by
  cases w <;> simp [bound]

theorem fits_iff {w : Width} {n : Nat} : w.fits n = true ↔ n < w.bound := by
  unfold fits; exact decide_eq_true_iff

theorem fits_shortest (n : Nat) (h : n < 2 ^ 64) : (shortest n).fits n := by
  rw [fits_iff]
  simp only [shortest]
  repeat' split
  all_goals simp only [bound]; omega

/-- The shortest width is shortest: every width that carries `n` is at least
as long. -/
theorem shortest_le (w : Width) (n : Nat) (h : w.fits n) : (shortest n).bytes ≤ w.bytes := by
  rw [fits_iff] at h
  simp only [shortest]
  cases w <;> simp only [bound] at h <;> (repeat' split) <;> simp only [bytes] <;> omega

end Width

/-- `be k n`: the `k` low-order bytes of `n`, most significant first ("network
byte order", §3).
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def be : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: be k n

/-- The number a big-endian byte string denotes. -/
def beNat : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat * 256 ^ l.length + beNat l

theorem length_be (k n : Nat) : (be k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem beNat_be (k n : Nat) : beNat (be k n) = n % 256 ^ k := by
  induction k with
  | zero => simp [be, beNat, Nat.mod_one]
  | succ k ih =>
    simp only [be, beNat, length_be, ih, UInt8.toNat_ofNat']
    have : n / 256 ^ k % 256 % 2 ^ 8 = n / 256 ^ k % 256 := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (256 ^ k), Nat.add_comm]

theorem beNat_lt (l : List UInt8) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [beNat]
  | cons b l ih =>
    simp only [beNat, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    have : b.toNat * 256 ^ l.length + 256 ^ l.length ≤ 256 ^ l.length * 256 := by
      rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb
    omega

theorem be_congr (k : Nat) : ∀ n m, n % 256 ^ k = m % 256 ^ k → be k n = be k m := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n m h
    simp only [be]
    have hd : (256 ^ k) ∣ 256 ^ (k + 1) := Nat.pow_dvd_pow 256 (Nat.le_succ k)
    have h1 : n % 256 ^ k = m % 256 ^ k := by
      rw [← Nat.mod_mod_of_dvd n hd, ← Nat.mod_mod_of_dvd m hd, h]
    have h2 : n / 256 ^ k % 256 = m / 256 ^ k % 256 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_succ, h]
    rw [h2, ih n m h1]

theorem be_mod (k n : Nat) : be k n = be k (n % 256 ^ k) :=
  be_congr k _ _ (Nat.mod_mod _ _).symm

theorem be_beNat (l : List UInt8) : be l.length (beNat l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, be, beNat]
    have hl := beNat_lt l
    have hp : 0 < 256 ^ l.length := Nat.pow_pos (by decide)
    have h1 : (b.toNat * 256 ^ l.length + beNat l) / 256 ^ l.length = b.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]
    have h2 : (b.toNat * 256 ^ l.length + beNat l) % 256 ^ l.length = beNat l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    rw [h1, be_mod, h2, ih, Nat.mod_eq_of_lt b.toNat_lt]
    simp

/-- A head (§3): the initial byte, then the argument's bytes.
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def head (mt : Nat) (w : Width) (n : Nat) : List UInt8 :=
  UInt8.ofNat (mt * 32 + w.ai n) :: be w.bytes n

/-- §3's layout of a head, stated: the initial byte (`32·mt + ai`), then the
argument's bytes in network byte order. `head` is not exposed; this is what a
client computes a head with. Proved by `(rfl)`, a theorem rather than an
unfolding rule (formality-rfc4648's idiom). -/
theorem head_cons (mt : Nat) (w : Width) (n : Nat) (r : List UInt8) :
    head mt w n ++ r = UInt8.ofNat (mt * 32 + w.ai n) :: (be w.bytes n ++ r) := (rfl)

theorem head_ne_nil (mt : Nat) (w : Width) (n : Nat) : head mt w n ≠ [] := by
  simp [head]

theorem length_head (mt : Nat) (w : Width) (n : Nat) : (head mt w n).length = 1 + w.bytes := by
  simp [head, length_be]; omega

/-- What `readHead` reads: a definite head (major type, width, argument), or
additional information 31 under a major type (an indefinite length, or, under
major type 7, the "break" stop code, §3.2.1). -/
inductive Head where
  | arg (mt : Nat) (w : Width) (n : Nat)
  | indef (mt : Nat)
  deriving DecidableEq, Repr

/-- Why a byte string is not a well-formed encoded data item (§3, Appendix
C's failure points), or why the decoder declined it under a stated limit. -/
inductive Error where
  /-- The input ended inside a data item: a head, an argument, a string's
  bytes, or before an indefinite-length item's "break". -/
  | eof
  /-- Additional information 28, 29 or 30: reserved (§3). -/
  | reserved (ai : Nat)
  /-- Additional information 31 under major type 0, 1 or 6 (§3.2: "not
  well-formed"). -/
  | indefinite (mt : Nat)
  /-- A "break" stop code (0xff) where a data item was expected (§3.2.1). -/
  | unexpectedBreak
  /-- Major type 7, additional information 24, with a value below 32 (§3.3). -/
  | badSimple (v : Nat)
  /-- A chunk of an indefinite-length string that is not a definite-length
  string of the same major type (§3.2.3). -/
  | badChunk
  /-- Nesting of arrays, maps and tags deeper than the decoder's limit —
  a declared limit, not ill-formedness (`Rfc8949.Decode`). -/
  | tooDeep
  /-- Bytes after the single data item a decoder was asked for. -/
  | trailing
  /-- A well-formed item that is not deterministically encoded (§4.2.1),
  refused by the deterministic decoder (`Rfc8949.decodeDet`). -/
  | notDeterministic
  /-- A well-formed item that is not valid (§5.3), refused by the validating
  decoder (`Rfc8949.decodeValid`). -/
  | invalid
  deriving DecidableEq, Repr

/-- Take exactly `n` bytes, or fail with `eof`. Walks `n` bytes, not the whole
input: the decoder never measures what it has not been asked to read. -/
def takeExact (n : Nat) (bs : List UInt8) : Except Error (List UInt8 × List UInt8) :=
  match bs.splitAt n with
  | (a, r) => if a.length = n then .ok (a, r) else .error .eof

theorem takeExact_append (a r : List UInt8) : takeExact a.length (a ++ r) = .ok (a, r) := by
  simp [takeExact, List.splitAt_eq]

theorem takeExact_sound {n : Nat} {bs a r : List UInt8} (h : takeExact n bs = .ok (a, r)) :
    a.length = n ∧ bs = a ++ r := by
  simp only [takeExact, List.splitAt_eq] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by assumption, (List.take_append_drop n bs).symm⟩
  · cases h

/-- Read the argument of a head of width `w` (not `imm`). -/
def readArg (mt : Nat) (w : Width) (bs : List UInt8) : Except Error (Head × List UInt8) :=
  match takeExact w.bytes bs with
  | .ok (a, r) => .ok (.arg mt w (beNat a), r)
  | .error e => .error e

/-- Read one head (§3).
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def readHead : List UInt8 → Except Error (Head × List UInt8)
  | [] => .error .eof
  | b :: r =>
    let mt := b.toNat / 32
    let ai := b.toNat % 32
    if ai < 24 then .ok (.arg mt .imm ai, r)
    else if ai = 24 then readArg mt .w1 r
    else if ai = 25 then readArg mt .w2 r
    else if ai = 26 then readArg mt .w4 r
    else if ai = 27 then readArg mt .w8 r
    else if ai = 31 then .ok (.indef mt, r)
    else .error (.reserved ai)

theorem readArg_be (mt : Nat) (w : Width) (n : Nat) (r : List UInt8) (h : n < 256 ^ w.bytes) :
    readArg mt w (be w.bytes n ++ r) = .ok (.arg mt w n, r) := by
  have := takeExact_append (be w.bytes n) r
  rw [length_be] at this
  simp [readArg, this, beNat_be, Nat.mod_eq_of_lt h]

/-- Reading a head back: `readHead` inverts `head` on every head `head` can
write (a major type below 8, an argument its width carries). -/
theorem readHead_head (mt : Nat) (w : Width) (n : Nat) (r : List UInt8)
    (hmt : mt < 8) (hw : w.fits n) : readHead (head mt w n ++ r) = .ok (.arg mt w n, r) := by
  simp only [Width.fits, decide_eq_true_eq] at hw
  cases w with
  | imm =>
    simp only [Width.bound] at hw
    simp only [head, Width.ai, Width.bytes, be, List.nil_append, List.cons_append, readHead,
      UInt8.toNat_ofNat']
    have h1 : (mt * 32 + n) % 256 / 32 = mt := by omega
    have h2 : (mt * 32 + n) % 256 % 32 = n := by omega
    simp [h1, h2, hw]
  | w1 | w2 | w4 | w8 =>
    simp only [Width.bound] at hw
    simp only [head, Width.ai, List.cons_append, readHead, UInt8.toNat_ofNat']
    first
    | (have h1 : (mt * 32 + 24) % 256 / 32 = mt := by omega
       have h2 : (mt * 32 + 24) % 256 % 32 = 24 := by omega
       simp only [h1, h2]; exact readArg_be mt _ n r (by simp [Width.bytes]; omega))
    | (have h1 : (mt * 32 + 25) % 256 / 32 = mt := by omega
       have h2 : (mt * 32 + 25) % 256 % 32 = 25 := by omega
       simp only [h1, h2]; exact readArg_be mt _ n r (by simp [Width.bytes]; omega))
    | (have h1 : (mt * 32 + 26) % 256 / 32 = mt := by omega
       have h2 : (mt * 32 + 26) % 256 % 32 = 26 := by omega
       simp only [h1, h2]; exact readArg_be mt _ n r (by simp [Width.bytes]; omega))
    | (have h1 : (mt * 32 + 27) % 256 / 32 = mt := by omega
       have h2 : (mt * 32 + 27) % 256 % 32 = 27 := by omega
       simp only [h1, h2]; exact readArg_be mt _ n r (by simp [Width.bytes]; omega))

theorem readArg_sound {mt : Nat} {w : Width} {bs : List UInt8} {h : Head} {r : List UInt8}
    (hw : w ≠ .imm) (e : readArg mt w bs = .ok (h, r)) :
    ∃ n, h = .arg mt w n ∧ w.fits n ∧ bs = be w.bytes n ++ r := by
  unfold readArg at e
  split at e
  · rename_i a r' ht
    simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hl, rfl⟩ := takeExact_sound ht
    refine ⟨beNat a, rfl, ?_, ?_⟩
    · simp only [Width.fits, decide_eq_true_eq, Width.bound_eq_pow w hw]
      have := beNat_lt a; rw [hl] at this; exact this
    · rw [← hl, be_beNat]
  · cases e

theorem Width.ai_ne_imm {w : Width} {n : Nat} (hw : w ≠ .imm) : w.ai n = w.ai 0 := by
  cases w <;> simp_all [Width.ai]

theorem initial_byte {b : UInt8} {ai : Nat} (h : b.toNat % 32 = ai) :
    UInt8.ofNat (b.toNat / 32 * 32 + ai) = b := by
  have := b.toNat_lt
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  omega

theorem readArg_head_sound {b : UInt8} {r' r : List UInt8} {w w' : Width} {mt n : Nat}
    (hw : w ≠ .imm) (hai : b.toNat % 32 = w.ai 0)
    (e : readArg (b.toNat / 32) w r' = .ok (.arg mt w' n, r)) :
    mt < 8 ∧ w'.fits n ∧ b :: r' = head mt w' n ++ r := by
  obtain ⟨n', hh, hf, rfl⟩ := readArg_sound hw e
  simp only [Head.arg.injEq] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  have := b.toNat_lt
  refine ⟨by omega, hf, ?_⟩
  simp only [head, List.cons_append, Width.ai_ne_imm hw, initial_byte hai]

/-- Every definite head `readHead` returns is one `head` writes: the major type
is below 8, the argument fits its width, and the bytes consumed are exactly
`head mt w n`. -/
theorem readHead_arg_sound {bs r : List UInt8} {mt : Nat} {w : Width} {n : Nat}
    (e : readHead bs = .ok (.arg mt w n, r)) : mt < 8 ∧ w.fits n ∧ bs = head mt w n ++ r := by
  match bs, e with
  | b :: r', e =>
    have hb := b.toNat_lt
    simp only [readHead] at e
    by_cases h0 : b.toNat % 32 < 24
    · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, Head.arg.injEq] at e
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
      refine ⟨by omega, Width.fits_iff.mpr (by simp only [Width.bound]; omega), ?_⟩
      simp only [head, Width.ai, Width.bytes, be, List.cons_append, List.nil_append,
        initial_byte (rfl : b.toNat % 32 = _)]
    simp only [h0, ↓reduceIte] at e
    by_cases h24 : b.toNat % 32 = 24
    · simp only [h24, ↓reduceIte] at e; exact readArg_head_sound (w := .w1) (by decide) h24 e
    simp only [h24, ↓reduceIte] at e
    by_cases h25 : b.toNat % 32 = 25
    · simp only [h25, ↓reduceIte] at e; exact readArg_head_sound (w := .w2) (by decide) h25 e
    simp only [h25, ↓reduceIte] at e
    by_cases h26 : b.toNat % 32 = 26
    · simp only [h26, ↓reduceIte] at e; exact readArg_head_sound (w := .w4) (by decide) h26 e
    simp only [h26, ↓reduceIte] at e
    by_cases h27 : b.toNat % 32 = 27
    · simp only [h27, ↓reduceIte] at e; exact readArg_head_sound (w := .w8) (by decide) h27 e
    simp only [h27, ↓reduceIte] at e
    split at e <;> cases e

/-- An indefinite head is one byte: major type `mt`, additional information 31. -/
theorem readHead_indef_sound {bs r : List UInt8} {mt : Nat}
    (e : readHead bs = .ok (.indef mt, r)) : mt < 8 ∧ bs = UInt8.ofNat (mt * 32 + 31) :: r := by
  match bs, e with
  | b :: r', e =>
    have hb := b.toNat_lt
    simp only [readHead] at e
    have arg : ∀ w, readArg (b.toNat / 32) w r' ≠ .ok (.indef mt, r) := by
      intro w h; simp only [readArg] at h; split at h <;> cases h
    by_cases h0 : b.toNat % 32 < 24
    · simp only [h0, ↓reduceIte] at e; cases e
    simp only [h0, ↓reduceIte] at e
    by_cases h24 : b.toNat % 32 = 24
    · simp only [h24, ↓reduceIte] at e; exact absurd e (arg _)
    simp only [h24, ↓reduceIte] at e
    by_cases h25 : b.toNat % 32 = 25
    · simp only [h25, ↓reduceIte] at e; exact absurd e (arg _)
    simp only [h25, ↓reduceIte] at e
    by_cases h26 : b.toNat % 32 = 26
    · simp only [h26, ↓reduceIte] at e; exact absurd e (arg _)
    simp only [h26, ↓reduceIte] at e
    by_cases h27 : b.toNat % 32 = 27
    · simp only [h27, ↓reduceIte] at e; exact absurd e (arg _)
    simp only [h27, ↓reduceIte] at e
    by_cases h31 : b.toNat % 32 = 31
    · simp only [h31, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, Head.indef.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨by omega, by rw [initial_byte h31]⟩
    simp only [h31, ↓reduceIte] at e
    cases e

theorem readHead_indef (mt : Nat) (r : List UInt8) (h : mt < 8) :
    readHead (UInt8.ofNat (mt * 32 + 31) :: r) = .ok (.indef mt, r) := by
  have h1 : (UInt8.ofNat (mt * 32 + 31)).toNat = mt * 32 + 31 := by
    simp only [UInt8.toNat_ofNat']; omega
  simp only [readHead, h1]
  have h2 : (mt * 32 + 31) / 32 = mt := by omega
  have h3 : (mt * 32 + 31) % 32 = 31 := by omega
  simp [h2, h3]

end Rfc8949
