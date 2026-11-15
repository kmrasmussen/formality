-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc4648.Digits
public import Rfc4648.Alphabet
-- `import all`: the codec's proofs reason about `Digits.value`/`expand` and
-- `Alphabet.dec`, which are not exposed (FP-npwac33f); this package's own
-- proofs see its own bodies.
import all Rfc4648.Digits
import all Rfc4648.Alphabet

/-!
# `Rfc4648.Codec` — one encoder and one strict decoder for every RFC 4648 encoding

RFC 4648 defines five encodings with one procedure (§4, §6, §8 say the same
thing three times, §5 and §7 say "identical, except for the alphabet"):

> The encoding process represents 24-bit groups of input bits as output
> strings of 4 encoded characters. … When fewer than 24 input bits are
> available in an input group, bits with value zero are added (on the right)
> to form an integral number of 6-bit groups. Padding at the end of the data
> is performed using the '=' character. (§4)

So a `Scheme` is the procedure's four parameters — the alphabet (whose
`Alphabet.bits` is the 6 of "6-bit groups"), the octets `q` and characters `c` of a
quantum (3 and 4; 5 and 8; 1 and 2), and whether the final quantum is padded
— and `encode`/`decode` are written once. The specification is then proved
once, for every scheme:

* `decode_encode` — every byte string decodes from its encoding;
* `encode_decode` — **canonicality** (§3.5): a string that decodes at all is
  *the* encoding of what it decodes to, so no two spellings denote the same
  bytes (`decode_injective`);
* `encode_bits` — the definition itself: the bits the encoded characters
  carry, read in order, are the input's bits followed by zero bits (§3.5's
  "pad bits MUST be set to zero"), fewer than `Alphabet.bits` of them;
* `encode_padded` — the padded encoding is the unpadded one followed by
  exactly the `=` characters that complete the final quantum (§3.2,
  §4 cases (1)–(3), §6 cases (1)–(5)), and `length_unpadded` its length;
* `mem_encode` — every character of an encoding is in the alphabet or is `=`
  (so never a line feed, §3.1: `encode_no_line_feed`);
* `decode_rejects_nonAlphabet` — a string holding any character outside the
  alphabet is refused (§3.3), and `decode_shape` — a string that decodes is
  alphabet characters followed by exactly the `=` that complete its final
  quantum, so one whose `=` is anywhere else is refused (§3.3's two MAYs: we
  take neither).

## Strictness

`decode` accepts exactly the image of `encode` — that is what
`encode_decode` says — and nothing else: no whitespace, no line breaks, no
other alphabet's characters, no missing, excess or interior padding, and no
non-zero pad bits. Every option RFC 4648 offers a decoder to be lenient is
declined, because each one gives a byte string a second spelling, and a
second spelling at a trust boundary (a MAC tag, a credential) is a collision.

## Why lists and `Nat`

The procedure is arithmetic on a quantum (a number written in base 256, read
back in base `2 ^ bits`, `Rfc4648.Digits`) and recursion on the input, one
quantum at a time. Written as structural/well-founded recursion over
`List UInt8` it is total by construction and every proof is an induction
whose step is a `Digits` law; an imperative loop over `ByteArray` has no
equational lemmas to prove anything with (the obstacle that kept
`Crypto.Base64` at zero theorems).
-/

public section

namespace Rfc4648

/-- Characters needed for `m` octets at `k` bits per character: ⌈8m / k⌉. -/
def sig (k m : Nat) : Nat := (8 * m + k - 1) / k

/-! ## One quantum, as arithmetic -/

/-- The characters' indices for one group of octets: the octets as a base-256
number, shifted left by the zero bits that complete the last character, as
`sig k m` base-`2 ^ k` digits. -/
def groupDigits (k : Nat) (bs : List UInt8) : List Nat :=
  Digits.expand (2 ^ k) (sig k bs.length)
    (Digits.value 256 (bs.map UInt8.toNat) * 2 ^ (k * sig k bs.length - 8 * bs.length))

/-- The inverse, strictly: the number of indices must be one an encoding
produces (`sig k m` for some `m`), and the low bits that no octet holds must
be zero (§3.5). -/
def groupBytes? (k : Nat) (ds : List Nat) : Option (List UInt8) :=
  let m := k * ds.length / 8
  let p := k * ds.length - 8 * m
  let n := Digits.value (2 ^ k) ds
  if sig k m = ds.length ∧ n % 2 ^ p = 0 then
    some ((Digits.expand 256 m (n / 2 ^ p)).map Nat.toUInt8)
  else none

/-- `sig`'s value, ⌈8m / k⌉ as integer division: the formula, stated (the
body is not exposed, FP-npwac33f). -/
theorem sig_eq (k m : Nat) : sig k m = (8 * m + k - 1) / k := (rfl)

theorem sig_bounds {k : Nat} (hk : 0 < k) (m : Nat) :
    8 * m ≤ k * sig k m ∧ k * sig k m < 8 * m + k := by
  have h1 := Nat.div_mul_le_self (8 * m + k - 1) k
  have h2 := Nat.lt_mul_div_succ (8 * m + k - 1) hk
  simp only [sig] at *
  rw [Nat.mul_comm] at h1
  rw [Nat.mul_succ] at h2
  constructor <;> omega

theorem sig_inv {k : Nat} (hk : 0 < k) (hk8 : k ≤ 8) (m : Nat) : k * sig k m / 8 = m := by
  have := sig_bounds hk m
  omega

theorem sig_zero (k : Nat) (hk : 0 < k) : sig k 0 = 0 := by
  simp only [sig, Nat.mul_zero, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

theorem sig_pos {k m : Nat} (hk : 0 < k) (hm : 0 < m) : 0 < sig k m := by
  have := sig_bounds hk m
  rcases Nat.eq_zero_or_pos (sig k m) with h | h
  · rw [h] at this; omega
  · exact h

private theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

private theorem pow256 (m : Nat) : 256 ^ m = 2 ^ (8 * m) := by
  rw [Nat.pow_mul]

private theorem bytes_lt (bs : List UInt8) : ∀ d ∈ bs.map UInt8.toNat, d < 256 := by
  intro d hd
  simp only [List.mem_map] at hd
  obtain ⟨b, -, rfl⟩ := hd
  exact b.toNat_lt

/-- One group round-trips. -/
theorem groupBytes_groupDigits {k : Nat} (hk : 0 < k) (hk8 : k ≤ 8) (bs : List UInt8) :
    groupBytes? k (groupDigits k bs) = some bs := by
  have hb := sig_bounds hk bs.length
  have hinv := sig_inv hk hk8 bs.length
  have hlen : (groupDigits k bs).length = sig k bs.length := Digits.length_expand _ _ _
  simp only [groupBytes?, hlen, hinv]
  -- the number the digits denote is the shifted value itself
  have hv := Digits.value_lt (bytes_lt bs)
  rw [List.length_map, pow256] at hv
  have hp : 0 < 2 ^ (k * sig k bs.length - 8 * bs.length) := Nat.pow_pos (by decide)
  have hX : Digits.value 256 (bs.map UInt8.toNat) * 2 ^ (k * sig k bs.length - 8 * bs.length)
      < (2 ^ k) ^ sig k bs.length := by
    rw [← Nat.pow_mul]
    calc _ < 2 ^ (8 * bs.length) * 2 ^ (k * sig k bs.length - 8 * bs.length) :=
          Nat.mul_lt_mul_of_pos_right hv hp
      _ = 2 ^ (k * sig k bs.length) := by rw [← Nat.pow_add]; congr 1; omega
  simp only [groupDigits, Digits.value_expand, Nat.mod_eq_of_lt hX, Nat.mul_mod_left,
    Nat.mul_div_cancel _ hp, true_and, ite_true]
  have he := Digits.expand_value (bytes_lt bs)
  rw [List.length_map] at he
  rw [he]
  simp [List.map_map, Function.comp_def]

theorem groupBytes_length {k : Nat} {ds : List Nat} {bs : List UInt8}
    (h : groupBytes? k ds = some bs) : bs.length = k * ds.length / 8 := by
  simp only [groupBytes?] at h
  split at h
  · cases h; simp [Digits.length_expand]
  · cases h

/-- Canonicality for one group: digits that decode are the digits of what they
decode to. -/
theorem groupDigits_groupBytes {k : Nat} (hk : 0 < k) {ds : List Nat}
    {bs : List UInt8} (hds : ∀ d ∈ ds, d < 2 ^ k) (h : groupBytes? k ds = some bs) :
    groupDigits k bs = ds := by
  have hlen := groupBytes_length h
  simp only [groupBytes?] at h
  split at h
  · rename_i hc
    obtain ⟨hs, hz⟩ := hc
    cases h
    -- abbreviations
    generalize hm : k * ds.length / 8 = m at hs hz hlen ⊢
    have hb := sig_bounds hk m
    rw [hs] at hb
    have hn := Digits.value_lt hds
    rw [← Nat.pow_mul] at hn
    have hp : 0 < 2 ^ (k * ds.length - 8 * m) := Nat.pow_pos (by decide)
    have hY : Digits.value (2 ^ k) ds / 2 ^ (k * ds.length - 8 * m) < 256 ^ m := by
      rw [pow256, Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add]
      have : 8 * m + (k * ds.length - 8 * m) = k * ds.length := by omega
      rw [this]; exact hn
    have hmapped : ((Digits.expand 256 m (Digits.value (2 ^ k) ds / 2 ^ (k * ds.length - 8 * m))).map
        Nat.toUInt8).map UInt8.toNat
        = Digits.expand 256 m (Digits.value (2 ^ k) ds / 2 ^ (k * ds.length - 8 * m)) := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (Digits.expand 256 m _)]
      apply List.map_congr_left
      intro d hd
      exact toNat_toUInt8 (Digits.expand_lt (by decide) _ _ d hd)
    simp only [groupDigits, List.length_map, Digits.length_expand, hmapped,
      Digits.value_expand, Nat.mod_eq_of_lt hY, hs]
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)]
    exact Digits.expand_value hds
  · cases h

/-- The definition, for one group: the bits the digits carry are the octets'
bits followed by zero bits. -/
theorem groupDigits_bits {k : Nat} (hk : 0 < k) (bs : List UInt8) :
    (groupDigits k bs).flatMap (Digits.expand 2 k)
      = (bs.map UInt8.toNat).flatMap (Digits.expand 2 8)
        ++ List.replicate (k * sig k bs.length - 8 * bs.length) 0 := by
  have hb := sig_bounds hk bs.length
  have hp : 0 < 2 ^ (k * sig k bs.length - 8 * bs.length) := Nat.pow_pos (by decide)
  simp only [groupDigits]
  rw [Digits.flatMap_expand_pow (by decide)]
  generalize hpd : k * sig k bs.length - 8 * bs.length = p at hp ⊢
  have : k * sig k bs.length = 8 * bs.length + p := by omega
  rw [this, Digits.expand_add (by decide), Nat.mul_div_cancel _ hp, Nat.mul_mod_left,
    Digits.expand_zero]
  have h8 : Digits.expand 2 (8 * bs.length) (Digits.value 256 (bs.map UInt8.toNat))
      = (bs.map UInt8.toNat).flatMap (Digits.expand 2 8) := by
    rw [← Digits.flatMap_expand_pow (by decide) 8 bs.length]
    have := Digits.expand_value (bytes_lt bs)
    rw [List.length_map] at this
    show ((Digits.expand 256 bs.length _).flatMap _) = _
    rw [this]
  rw [h8]

/-! ## Schemes -/

/-- The parameters of RFC 4648's one procedure. -/
structure Scheme where
  alphabet : Alphabet
  /-- Octets per quantum: 3 (base 64), 5 (base 32), 1 (base 16). -/
  q : Nat
  /-- Characters per quantum: 4, 8, 2. -/
  c : Nat
  /-- Whether the final quantum is completed with `=` (§3.2). -/
  padded : Bool
  /-- A quantum's octets and its characters carry the same bits. -/
  quantum : alphabet.bits * c = 8 * q
  q_pos : 0 < q
  bits_pos : 0 < alphabet.bits
  bits_le : alphabet.bits ≤ 8

namespace Scheme

variable (S : Scheme)

/-- The same scheme, its final quantum unpadded (§3.2's exception).

`@[expose]`d (FP-cgdv0as7): "the same scheme, `padded := false`" is the whole
of §3.2's exception, and a dependent computes through it
(`formality-parse`'s `HttpAuth.Authorization.encode_shape` reads `unpadded`'s alphabet and padding
flag by reduction). The two facts are also stated, for clients that cite
rather than compute: `unpadded_alphabet`, `unpadded_padded`, `unpadded_q`,
`unpadded_c`. -/
@[expose] def unpadded : Scheme := { S with padded := false }

@[simp] theorem unpadded_alphabet : S.unpadded.alphabet = S.alphabet := rfl
@[simp] theorem unpadded_padded : S.unpadded.padded = false := rfl
@[simp] theorem unpadded_q : S.unpadded.q = S.q := rfl
@[simp] theorem unpadded_c : S.unpadded.c = S.c := rfl

/-- One group of at most `q` octets, as characters. -/
def chunk (bs : List UInt8) : List UInt8 := (groupDigits S.alphabet.bits bs).map S.alphabet.enc

/-- The `=` characters completing a final quantum of `m` octets. -/
def padding (m : Nat) : List UInt8 :=
  if S.padded && m != 0 then List.replicate (S.c - sig S.alphabet.bits m) pad else []

/-- Encode, one quantum at a time; the final quantum padded if the scheme is. -/
def encode (bs : List UInt8) : List UInt8 :=
  -- `drop … = []`, not `length ≤`: the test runs once per quantum, and a
  -- length is a walk of the whole remaining input (quadratic, measured).
  if bs.drop S.q = [] then S.chunk bs ++ S.padding bs.length
  else S.chunk (bs.take S.q) ++ encode (bs.drop S.q)
termination_by bs.length
decreasing_by
  have h : ¬ bs.length ≤ S.q := fun h' => by simp_all [List.drop_eq_nil_iff]
  simp only [List.length_drop]; have := S.q_pos; omega

/-- Characters to group bytes: every character a digit, then `groupBytes?`. -/
def unchunk? (cs : List UInt8) : Option (List UInt8) :=
  (cs.mapM S.alphabet.dec).bind (groupBytes? S.alphabet.bits)

/-- The final quantum (at most `c` characters). Padded: empty, or exactly `c`
characters, digits then only `=`, at least one digit. Unpadded: digits only. -/
def decodeLast (cs : List UInt8) : Option (List UInt8) :=
  if S.padded then
    if cs = [] then some []
    else if cs.length = S.c ∧ (cs.dropWhile (· != pad)).all (· == pad) = true
        ∧ cs.takeWhile (· != pad) ≠ [] then
      S.unchunk? (cs.takeWhile (· != pad))
    else none
  else S.unchunk? cs

theorem c_pos : 0 < S.c := by
  have h := S.quantum
  have := S.q_pos
  rcases Nat.eq_zero_or_pos S.c with hc | hc
  · rw [hc, Nat.mul_zero] at h; omega
  · exact hc

/-- Decode, strictly: whole quanta of digits, then the final quantum. -/
def decode (cs : List UInt8) : Option (List UInt8) :=
  if cs.drop S.c = [] then S.decodeLast cs
  else
    match S.unchunk? (cs.take S.c), decode (cs.drop S.c) with
    | some a, some b => some (a ++ b)
    | _, _ => none
termination_by cs.length
decreasing_by
  have h : ¬ cs.length ≤ S.c := fun h' => by simp_all [List.drop_eq_nil_iff]
  simp only [List.length_drop]; have := S.c_pos; omega

/-! ### Arithmetic of a scheme -/

theorem sig_q : sig S.alphabet.bits S.q = S.c := by
  simp only [sig]
  rw [← S.quantum, Nat.add_sub_assoc S.bits_pos, Nat.mul_add_div S.bits_pos,
    Nat.div_eq_of_lt (by have := S.bits_pos; omega), Nat.add_zero]

theorem sig_add (m : Nat) : sig S.alphabet.bits (S.q + m) = S.c + sig S.alphabet.bits m := by
  simp only [sig]
  rw [Nat.mul_add, ← S.quantum, Nat.add_assoc, Nat.add_sub_assoc (by have := S.bits_pos; omega),
    Nat.mul_add_div S.bits_pos]

theorem sig_le {m : Nat} (h : m ≤ S.q) : sig S.alphabet.bits m ≤ S.c := by
  rw [← S.sig_q]
  exact Nat.div_le_div_right (by omega)

theorem sig_lt {m : Nat} (h : m < S.q) : sig S.alphabet.bits m < S.c := by
  have hb := sig_bounds S.bits_pos m
  have hq := S.quantum
  have h8 := S.bits_le
  -- k * sig m < 8m + k ≤ 8m + 8 ≤ 8q = k * c
  have : S.alphabet.bits * sig S.alphabet.bits m < S.alphabet.bits * S.c := by omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem length_chunk (bs : List UInt8) : (S.chunk bs).length = sig S.alphabet.bits bs.length := by
  simp [chunk, groupDigits, Digits.length_expand]

theorem chunk_digits (bs : List UInt8) :
    ∀ d ∈ groupDigits S.alphabet.bits bs, d < 2 ^ S.alphabet.bits :=
  Digits.expand_lt (Nat.pow_pos (by decide)) _ _

/-! ### Characters ↔ digits -/

theorem mapM_dec_enc {ds : List Nat} (h : ∀ d ∈ ds, d < 2 ^ S.alphabet.bits) :
    (ds.map S.alphabet.enc).mapM S.alphabet.dec = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.mapM_cons, S.alphabet.dec_enc (h d (by simp)),
      ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem mapM_dec_sound {cs : List UInt8} {ds : List Nat} (h : cs.mapM S.alphabet.dec = some ds) :
    ds.map S.alphabet.enc = cs ∧ ∀ d ∈ ds, d < 2 ^ S.alphabet.bits := by
  induction cs generalizing ds with
  | nil => simp at h; subst h; simp
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    obtain ⟨hlt, henc⟩ := S.alphabet.dec_sound hd
    obtain ⟨ih1, ih2⟩ := ih hds'
    refine ⟨by simp [henc, ih1], ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hlt
    · exact ih2 x hx

theorem unchunk_chunk (bs : List UInt8) : S.unchunk? (S.chunk bs) = some bs := by
  simp only [unchunk?, chunk, S.mapM_dec_enc (S.chunk_digits bs), Option.bind_some]
  exact groupBytes_groupDigits S.bits_pos S.bits_le bs

theorem chunk_unchunk {cs bs : List UInt8} (h : S.unchunk? cs = some bs) :
    S.chunk bs = cs ∧ bs.length = S.alphabet.bits * cs.length / 8 := by
  simp only [unchunk?, Option.bind_eq_some_iff] at h
  obtain ⟨ds, hds, hb⟩ := h
  obtain ⟨henc, hlt⟩ := S.mapM_dec_sound hds
  have hl : ds.length = cs.length := by rw [← henc, List.length_map]
  refine ⟨?_, by rw [groupBytes_length hb, hl]⟩
  simp only [chunk, groupDigits_groupBytes S.bits_pos hlt hb, henc]

theorem chunk_ne_pad {bs : List UInt8} : ∀ x ∈ S.chunk bs, x ≠ pad := by
  intro x hx
  simp only [chunk, List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact (S.alphabet.enc_printable (S.chunk_digits bs d hd)).2.2

/-! ### Unfolding -/

theorem encode_short {bs : List UInt8} (h : bs.length ≤ S.q) :
    S.encode bs = S.chunk bs ++ S.padding bs.length := by
  rw [encode]; simp [List.drop_eq_nil_iff.mpr h]

theorem encode_long {bs : List UInt8} (h : S.q < bs.length) :
    S.encode bs = S.chunk (bs.take S.q) ++ S.encode (bs.drop S.q) := by
  rw [encode]; simp [List.drop_eq_nil_iff, Nat.not_le.mpr h]

theorem encode_nil : S.encode [] = [] := by
  rw [encode_short _ (by simp)]
  simp [chunk, groupDigits, sig_zero _ S.bits_pos, Digits.expand, padding]

/-- A whole quantum takes no padding: `sig bits q = c` characters fill it. -/
theorem padding_q : S.padding S.q = [] := by
  unfold padding; simp [S.sig_q]

/-- **The encoder is one quantum at a time** (§4: "proceeding from left to
right, a 24-bit input group is formed …"): a whole leading quantum is encoded
on its own, then the rest. With `chunk_bits6` (or the alphabet's own
`groupDigits`), what a client needs to compute an encoding on closed data
from the interface, without the encoder's body (FP-npwac33f). -/
theorem encode_quantum {g : List UInt8} (hg : g.length = S.q) (rest : List UInt8) :
    S.encode (g ++ rest) = S.chunk g ++ S.encode rest := by
  cases rest with
  | nil => rw [List.append_nil, encode_short _ (by omega), hg, padding_q, encode_nil]
  | cons x xs =>
    rw [encode_long _ (by simp; omega)]
    simp [hg]

/-- **§4's 24-bit group, for a 6-bit alphabet**: three octets `a b c` are the
four characters of the 6-bit groups `a₇…a₂`, `a₁a₀b₇…b₄`, `b₃…b₀c₇c₆`,
`c₅…c₀` — "each 6-bit group is used as an index into an array of 64 printable
characters". The RFC's sentence as a theorem, in `Nat` arithmetic a client
can decide on closed octets (with `Alphabet.enc`, which is the table). -/
theorem chunk_bits6 (h : S.alphabet.bits = 6) (a b c : UInt8) :
    S.chunk [a, b, c] = [S.alphabet.enc (a.toNat / 4), S.alphabet.enc (a.toNat % 4 * 16 + b.toNat / 16),
      S.alphabet.enc (b.toNat % 16 * 4 + c.toNat / 64), S.alphabet.enc (c.toNat % 64)] := by
  simp only [chunk, groupDigits, h, sig, List.length_cons, List.length_nil]
  simp [Digits.expand, Digits.value]
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

/-- **§4, one 24-bit group at a time**, for base 64's parameters (6-bit
characters, 3-octet quanta): `encode_quantum` and `chunk_bits6` together, in
the form `simp` can apply down a closed list of octets — how a client computes
an encoding on concrete data from the interface (FP-npwac33f). -/
theorem encode_bits6_cons3 (h : S.alphabet.bits = 6) (hq : S.q = 3) (a b c : UInt8) (rest : List UInt8) :
    S.encode (a :: b :: c :: rest) = [S.alphabet.enc (a.toNat / 4), S.alphabet.enc (a.toNat % 4 * 16 + b.toNat / 16),
      S.alphabet.enc (b.toNat % 16 * 4 + c.toNat / 64), S.alphabet.enc (c.toNat % 64)] ++ S.encode rest := by
  rw [← S.chunk_bits6 h]
  exact S.encode_quantum (g := [a, b, c]) (by simp [hq]) rest

/-- §4's final quantum of one octet (its case (2): "the final unit of
encoded output will be two characters"): the octet's high six bits, then its
low two bits and four zero bits. Followed by `==` when the scheme pads (`S.padding 1`). -/
theorem chunk_bits6_one (h : S.alphabet.bits = 6) (a : UInt8) :
    S.chunk [a] = [S.alphabet.enc (a.toNat / 4), S.alphabet.enc (a.toNat % 4 * 16)] := by
  simp only [chunk, groupDigits, h, sig, List.length_cons, List.length_nil]
  simp [Digits.expand, Digits.value]
  have ha := a.toNat_lt
  refine ⟨?_, ?_⟩ <;> congr 1 <;> omega

/-- §4's final quantum of two octets (its case (3): "three characters"):
`a₇…a₂`, `a₁a₀b₇…b₄`, then `b₃…b₀` and two zero bits. Followed by `=` when
the scheme pads (`S.padding 2`). -/
theorem chunk_bits6_two (h : S.alphabet.bits = 6) (a b : UInt8) :
    S.chunk [a, b] = [S.alphabet.enc (a.toNat / 4), S.alphabet.enc (a.toNat % 4 * 16 + b.toNat / 16),
      S.alphabet.enc (b.toNat % 16 * 4)] := by
  simp only [chunk, groupDigits, h, sig, List.length_cons, List.length_nil]
  simp [Digits.expand, Digits.value]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega

/-- An unpadded scheme writes no `=` (§3.2's exception). -/
theorem padding_of_padded_false (hp : S.padded = false) (m : Nat) : S.padding m = [] := by
  simp [padding, hp]

/-- The final quantum of one octet, as `encode` writes it (`chunk_bits6_one`,
then `==` if the scheme pads). -/
theorem encode_bits6_one (h : S.alphabet.bits = 6) (hq : S.q = 3) (a : UInt8) :
    S.encode [a] = [S.alphabet.enc (a.toNat / 4), S.alphabet.enc (a.toNat % 4 * 16)] ++ S.padding 1 := by
  rw [encode_short _ (by simp [hq]), S.chunk_bits6_one h]; rfl

/-- The final quantum of two octets, as `encode` writes it (`chunk_bits6_two`,
then `=` if the scheme pads). -/
theorem encode_bits6_two (h : S.alphabet.bits = 6) (hq : S.q = 3) (a b : UInt8) :
    S.encode [a, b] = [S.alphabet.enc (a.toNat / 4), S.alphabet.enc (a.toNat % 4 * 16 + b.toNat / 16),
      S.alphabet.enc (b.toNat % 16 * 4)] ++ S.padding 2 := by
  rw [encode_short _ (by simp [hq]), S.chunk_bits6_two h]; rfl

theorem encode_ne_nil {bs : List UInt8} (h : bs ≠ []) : S.encode bs ≠ [] := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr h
  by_cases hq : bs.length ≤ S.q
  · rw [encode_short _ hq]
    intro he
    have := congrArg List.length he
    simp only [List.length_append, length_chunk, List.length_nil] at this
    have := sig_pos S.bits_pos hpos
    omega
  · rw [encode_long _ (Nat.lt_of_not_le hq)]
    intro he
    have := congrArg List.length he
    simp only [List.length_append, length_chunk, List.length_take, List.length_nil] at this
    rw [Nat.min_eq_left (by omega), S.sig_q] at this
    have := S.c_pos
    omega

theorem decode_short {cs : List UInt8} (h : cs.length ≤ S.c) : S.decode cs = S.decodeLast cs := by
  rw [decode]; simp [List.drop_eq_nil_iff.mpr h]

theorem decode_long {cs : List UInt8} (h : S.c < cs.length) :
    S.decode cs = match S.unchunk? (cs.take S.c), S.decode (cs.drop S.c) with
      | some a, some b => some (a ++ b)
      | _, _ => none := by
  rw [decode, ite_eq_right (by simp [List.drop_eq_nil_iff, Nat.not_le.mpr h])]
  -- `rw` closes the goal by `rfl` exactly when `decode` is `@[expose]`d (the
  -- two `match`es compile to different matchers, equal by unfolding); the
  -- case split closes it either way, so this proof does not depend on the
  -- exposure decision (FP-npwac33f).
  all_goals (cases S.unchunk? (cs.take S.c) <;> cases S.decode (cs.drop S.c) <;> rfl)

/-! ### The final quantum -/

theorem decodeLast_encodeLast {bs : List UInt8} (h : bs.length ≤ S.q) :
    S.decodeLast (S.chunk bs ++ S.padding bs.length) = some bs := by
  unfold decodeLast padding
  by_cases hp : S.padded
  · simp only [hp, ite_true, Bool.true_and]
    by_cases h0 : bs = []
    · subst h0; simp [chunk, groupDigits, sig_zero _ S.bits_pos, Digits.expand]
    · have hpos : 0 < bs.length := List.length_pos_iff.mpr h0
      have hne : bs.length ≠ 0 := by omega
      simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true]
      have hnp := S.chunk_ne_pad (bs := bs)
      have htw : (S.chunk bs ++ List.replicate (S.c - sig S.alphabet.bits bs.length) pad).takeWhile
          (· != pad) = S.chunk bs := by
        rw [List.takeWhile_append_of_pos (fun x hx => by simpa using hnp x hx)]
        cases hr : S.c - sig S.alphabet.bits bs.length with
        | zero => simp
        | succ n => simp [List.replicate_succ]
      have hdw : (S.chunk bs ++ List.replicate (S.c - sig S.alphabet.bits bs.length) pad).dropWhile
          (· != pad) = List.replicate (S.c - sig S.alphabet.bits bs.length) pad := by
        rw [List.dropWhile_append_of_pos (fun x hx => by simpa using hnp x hx)]
        cases hr : S.c - sig S.alphabet.bits bs.length with
        | zero => simp
        | succ n => simp [List.replicate_succ]
      have hcne : S.chunk bs ≠ [] := by
        intro he
        have := congrArg List.length he
        simp only [length_chunk, List.length_nil] at this
        have := sig_pos S.bits_pos hpos
        omega
      have hlen : (S.chunk bs ++ List.replicate (S.c - sig S.alphabet.bits bs.length) pad).length = S.c := by
        rw [List.length_append, length_chunk, List.length_replicate]
        have := S.sig_le h; omega
      have hne' : S.chunk bs ++ List.replicate (S.c - sig S.alphabet.bits bs.length) pad ≠ [] := by
        simp [hcne]
      have hall : (List.replicate (S.c - sig S.alphabet.bits bs.length) pad).all (· == pad) = true := by
        simp
      simp only [hne', ite_false, htw, hdw, hlen, hcne, not_false_eq_true,
        and_true, hall, ite_true]
      exact S.unchunk_chunk bs
  · simp only [hp, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
    exact S.unchunk_chunk bs

theorem encodeLast_decodeLast {cs bs : List UInt8} (hc : cs.length ≤ S.c)
    (h : S.decodeLast cs = some bs) :
    bs.length ≤ S.q ∧ (bs = [] ↔ cs = []) ∧ S.chunk bs ++ S.padding bs.length = cs := by
  have hk := S.bits_pos
  have hq := S.quantum
  unfold decodeLast at h
  -- length of what a body of `s ≤ c` characters decodes to
  have hm : ∀ {body : List UInt8} {bs : List UInt8}, body.length ≤ S.c →
      S.unchunk? body = some bs → bs.length ≤ S.q ∧ S.chunk bs = body := by
    intro body bs hb hu
    obtain ⟨hch, hl⟩ := S.chunk_unchunk hu
    refine ⟨?_, hch⟩
    rw [hl]
    have : S.alphabet.bits * body.length ≤ S.alphabet.bits * S.c := Nat.mul_le_mul_left _ hb
    omega
  by_cases hp : S.padded
  · simp only [hp, ite_true] at h
    by_cases h0 : cs = []
    · subst h0; simp at h; subst h
      simp [chunk, groupDigits, sig_zero _ S.bits_pos, Digits.expand, padding]
    · simp only [h0, ite_false] at h
      split at h
      · rename_i hcond
        obtain ⟨hlen, hall, hbody⟩ := hcond
        have htl : (cs.takeWhile (· != pad)).length ≤ S.c := by
          rw [← hlen]; exact (List.takeWhile_prefix _).length_le
        obtain ⟨hbq, hch⟩ := hm htl h
        have hbne : bs ≠ [] := by
          intro he; subst he
          rw [← hch] at hbody
          simp [chunk, groupDigits, sig_zero _ S.bits_pos, Digits.expand] at hbody
        have hbpos : bs.length ≠ 0 := by
          intro h'; exact hbne (List.eq_nil_of_length_eq_zero h')
        refine ⟨hbq, by simp [hbne, h0], ?_⟩
        simp only [padding, hp, bne_iff_ne, ne_eq, hbpos, not_false_eq_true, ite_true, Bool.true_and]
        conv => rhs; rw [← List.takeWhile_append_dropWhile (p := (· != pad)) (l := cs)]
        rw [hch]
        congr 1
        -- the rest is all `=`, and as long as the quantum needs
        have hrest : ∀ x ∈ cs.dropWhile (· != pad), x = pad := by
          intro x hx; simpa using List.all_eq_true.mp hall x hx
        symm
        rw [List.eq_replicate_iff]
        refine ⟨?_, hrest⟩
        have hsplit := congrArg List.length (List.takeWhile_append_dropWhile (p := (· != pad)) (l := cs))
        rw [List.length_append, ← hch, length_chunk] at hsplit
        omega
      · cases h
  · simp only [hp, Bool.false_eq_true, ite_false] at h
    obtain ⟨hbq, hch⟩ := hm hc h
    refine ⟨hbq, ?_, ?_⟩
    · constructor
      · intro he; subst he; rw [← hch]
        simp [chunk, groupDigits, sig_zero _ S.bits_pos, Digits.expand]
      · intro he; subst he
        simp [unchunk?, groupBytes?, Digits.value, sig_zero _ S.bits_pos, Digits.expand] at h
        exact h
    · simp [padding, hp, hch]

/-! ## The theorems -/

/-- Induction on a list's length: every recursion here peels a quantum. -/
theorem len_induction {P : List UInt8 → Prop}
    (h : ∀ bs, (∀ cs : List UInt8, cs.length < bs.length → P cs) → P bs) (bs : List UInt8) : P bs :=
  (measure List.length).wf.induction bs h

/-- **Round trip.** Every byte string decodes from its encoding. -/
theorem decode_encode (bs : List UInt8) : S.decode (S.encode bs) = some bs := by
  induction bs using len_induction with
  | h bs ih =>
  by_cases hq : bs.length ≤ S.q
  · rw [encode_short _ hq, decode_short]
    · exact S.decodeLast_encodeLast hq
    · rw [List.length_append, length_chunk]
      unfold padding
      split
      · rw [List.length_replicate]; have := S.sig_le hq; omega
      · simp; exact S.sig_le hq
  · have hlt : S.q < bs.length := Nat.lt_of_not_le hq
    have htake : (bs.take S.q).length = S.q := by rw [List.length_take]; omega
    have hchunk : (S.chunk (bs.take S.q)).length = S.c := by rw [length_chunk, htake, S.sig_q]
    have hdne : bs.drop S.q ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; omega
    have hrest := S.encode_ne_nil hdne
    have hrestlen : 0 < (S.encode (bs.drop S.q)).length := List.length_pos_iff.mpr hrest
    have hq0 := S.q_pos
    rw [encode_long _ hlt, decode_long]
    · rw [List.take_left' hchunk, List.drop_left' hchunk, S.unchunk_chunk,
        ih (bs.drop S.q) (by simp; omega)]
      simp
    · rw [List.length_append, hchunk]; omega

/-- **Canonicality** (§3.5). A string that decodes at all is *the* encoding of
what it decodes to: there is no second spelling of any byte string. -/
theorem encode_decode (cs : List UInt8) : ∀ {bs : List UInt8}, S.decode cs = some bs → S.encode bs = cs := by
  induction cs using len_induction with
  | h cs ih =>
  intro bs h
  by_cases hc : cs.length ≤ S.c
  · rw [decode_short _ hc] at h
    obtain ⟨hbq, -, he⟩ := S.encodeLast_decodeLast hc h
    rw [encode_short _ hbq, he]
  · have hlt : S.c < cs.length := Nat.lt_of_not_le hc
    rw [decode_long _ hlt] at h
    split at h
    · rename_i a b ha hb
      cases h
      have htake : (cs.take S.c).length = S.c := by rw [List.length_take]; omega
      obtain ⟨hcha, hla⟩ := S.chunk_unchunk ha
      rw [htake, S.quantum, Nat.mul_div_cancel_left _ (by decide)] at hla
      have hbe := ih (cs.drop S.c) (by simp; have := S.c_pos; omega) hb
      have hbne : b ≠ [] := by
        intro he; subst he
        rw [encode_nil] at hbe
        have := congrArg List.length hbe
        simp at this; omega
      have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
      rw [encode_long _ (by rw [List.length_append]; omega), List.take_left' hla,
        List.drop_left' hla, hcha, hbe, List.take_append_drop]
    · cases h

/-- **No two spellings.** Distinct strings never decode to the same bytes —
the property whose absence is a MAC-tag or credential collision. -/
theorem decode_injective {cs ds bs : List UInt8} (hc : S.decode cs = some bs)
    (hd : S.decode ds = some bs) : cs = ds := by
  rw [← S.encode_decode cs hc, ← S.encode_decode ds hd]

/-- Every character of an encoding is an alphabet character or, in a padded
scheme, `=` (§3.1, §3.2, §4: "a 65-character subset of US-ASCII"). -/
theorem mem_encode (bs : List UInt8) :
    ∀ x ∈ S.encode bs, (∃ i, i < 2 ^ S.alphabet.bits ∧ S.alphabet.enc i = x) ∨ (S.padded ∧ x = pad) := by
  induction bs using len_induction with
  | h bs ih =>
  have hchunk : ∀ (cs : List UInt8), ∀ x ∈ S.chunk cs, ∃ i, i < 2 ^ S.alphabet.bits ∧ S.alphabet.enc i = x := by
    intro cs x hx
    simp only [chunk, List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨d, S.chunk_digits cs d hd, rfl⟩
  intro x hx
  by_cases hq : bs.length ≤ S.q
  · rw [encode_short _ hq, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl (hchunk _ x hx)
    · unfold padding at hx
      split at hx
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact Or.inr ⟨hcond.1, List.eq_of_mem_replicate hx⟩
      · simp at hx
  · rw [encode_long _ (Nat.lt_of_not_le hq), List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl (hchunk _ x hx)
    · exact ih _ (by simp; have := S.q_pos; omega) x hx

/-- **No line feeds** (§3.1 MUST NOT): an encoding contains neither LF nor CR. -/
theorem encode_no_line_feed (bs : List UInt8) : ∀ x ∈ S.encode bs, x ≠ 10 ∧ x ≠ 13 := by
  intro x hx
  rcases S.mem_encode bs x hx with ⟨i, hi, rfl⟩ | ⟨-, rfl⟩
  · have := S.alphabet.enc_printable hi
    constructor <;> intro h <;> rw [h] at this <;> exact absurd this.1 (by decide)
  · decide

/-- **Non-alphabet characters are refused** (§3.3 MUST): a string holding a
character that is neither an alphabet character nor `=` does not decode. -/
theorem decode_rejects_nonAlphabet {cs : List UInt8} {x : UInt8} (hx : x ∈ cs)
    (hdec : S.alphabet.dec x = none) (hpad : x ≠ pad) : S.decode cs = none := by
  cases h : S.decode cs with
  | none => rfl
  | some bs =>
    have he := S.encode_decode cs h
    rw [← he] at hx
    rcases S.mem_encode bs x hx with ⟨i, hi, rfl⟩ | ⟨-, rfl⟩
    · rw [S.alphabet.dec_enc hi] at hdec; cases hdec
    · exact absurd rfl hpad

/-! ### Padding and length (§3.2) -/

theorem padding_unpadded (m : Nat) : S.unpadded.padding m = [] := by
  simp [padding, unpadded]

/-- A scheme that does not pad is its own unpadded form. -/
theorem unpadded_eq_self (hp : S.padded = false) : S.unpadded = S := by
  cases S; simp_all [unpadded]

theorem chunk_unpadded (bs : List UInt8) : S.unpadded.chunk bs = S.chunk bs := (rfl)

/-- How many `=` complete the final quantum of `n` characters. -/
def padCount (n : Nat) : Nat := (S.c - n % S.c) % S.c

/-- The unpadded encoding's length: ⌈8m / bits⌉ characters for `m` octets. -/
theorem length_unpadded (bs : List UInt8) :
    (S.unpadded.encode bs).length = sig S.alphabet.bits bs.length := by
  induction bs using len_induction with
  | h bs ih =>
  by_cases hq : bs.length ≤ S.q
  · rw [encode_short S.unpadded hq, padding_unpadded, List.append_nil, chunk_unpadded, length_chunk]
  · have hlt : S.q < bs.length := Nat.lt_of_not_le hq
    have hu : S.unpadded.q = S.q := rfl
    rw [encode_long S.unpadded hlt, List.length_append, chunk_unpadded, length_chunk,
      ih _ (by simp; have := S.q_pos; omega)]
    simp only [List.length_take, List.length_drop, hu]
    rw [Nat.min_eq_left (by omega), S.sig_q]
    have := S.sig_add (bs.length - S.q)
    rw [Nat.add_sub_cancel' (by omega)] at this
    rw [this]

/-- **Padding** (§3.2 MUST; §4 cases (1)–(3), §6 cases (1)–(5)): the padded
encoding is the unpadded one followed by exactly the `=` characters that
complete its final quantum — none when the input fills it. -/
theorem encode_padded (bs : List UInt8) :
    S.encode bs = S.unpadded.encode bs
      ++ (if S.padded then List.replicate (S.padCount (sig S.alphabet.bits bs.length)) pad else []) := by
  induction bs using len_induction with
  | h bs ih =>
  by_cases hq : bs.length ≤ S.q
  · rw [encode_short _ hq, encode_short S.unpadded hq, padding_unpadded, List.append_nil,
      chunk_unpadded]
    congr 1
    unfold padding padCount
    by_cases hp : S.padded
    · simp only [hp, Bool.true_and, ite_true]
      by_cases h0 : bs.length = 0
      · simp [h0, sig_zero _ S.bits_pos]
      · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ite_true]
        congr 1
        rcases Nat.lt_or_eq_of_le hq with hl | he
        · have h1 := S.sig_lt hl
          have h2 := sig_pos S.bits_pos (m := bs.length) (by omega)
          rw [Nat.mod_eq_of_lt h1,
            Nat.mod_eq_of_lt (by omega : S.c - sig S.alphabet.bits bs.length < S.c)]
        · rw [he, S.sig_q]; simp
    · simp [hp]
  · have hlt : S.q < bs.length := Nat.lt_of_not_le hq
    rw [encode_long _ hlt, encode_long S.unpadded hlt, ih _ (by simp; have := S.q_pos; omega),
      chunk_unpadded, List.append_assoc]
    congr 3
    have := S.sig_add (bs.length - S.q)
    rw [Nat.add_sub_cancel' (by omega)] at this
    simp only [List.length_drop, padCount, this]
    rw [Nat.add_comm, Nat.add_mod_right]

/-- A padded encoding is whole quanta (§4 case (1): "an integral multiple of 4
characters"). -/
theorem length_padded {bs : List UInt8} (hp : S.padded = true) : (S.encode bs).length % S.c = 0 := by
  rw [encode_padded]
  simp only [hp, ↓reduceIte]
  rw [List.length_append, length_unpadded, List.length_replicate]
  unfold padCount
  have hc := S.c_pos
  generalize sig S.alphabet.bits bs.length = n
  have : n % S.c < S.c := Nat.mod_lt _ hc
  rw [Nat.add_mod, Nat.mod_mod]
  rcases Nat.eq_zero_or_pos (n % S.c) with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self]; simp
  · rw [Nat.mod_eq_of_lt (by omega : S.c - n % S.c < S.c), Nat.add_sub_cancel' (by omega),
      Nat.mod_self]

/-- **The definition** (§4, §6, §8; §3.5 MUST): the bits the encoded characters
carry — each character's table index as `Alphabet.bits` binary digits, `=` carrying
none — are the input's bits, most significant first, followed by zero bits:
fewer than one character's worth. -/
theorem encode_bits (bs : List UInt8) :
    ((S.encode bs).filterMap S.alphabet.dec).flatMap (Digits.expand 2 S.alphabet.bits)
      = (bs.map UInt8.toNat).flatMap (Digits.expand 2 8)
        ++ List.replicate (S.alphabet.bits * sig S.alphabet.bits bs.length - 8 * bs.length) 0 := by
  have hchunk : ∀ cs : List UInt8, (S.chunk cs).filterMap S.alphabet.dec = groupDigits S.alphabet.bits cs := by
    intro cs
    have hds := S.chunk_digits cs
    simp only [chunk]
    generalize groupDigits S.alphabet.bits cs = ds at hds ⊢
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp [S.alphabet.dec_enc (hds d (by simp)),
        ih (fun x hx => hds x (by simp [hx]))]
  have hpad : ∀ m, (S.padding m).filterMap S.alphabet.dec = [] := by
    intro m
    unfold padding
    split
    · rw [List.filterMap_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; exact S.alphabet.dec_pad
    · rfl
  induction bs using len_induction with
  | h bs ih =>
  by_cases hq : bs.length ≤ S.q
  · rw [encode_short _ hq, List.filterMap_append, hchunk, hpad, List.append_nil]
    exact groupDigits_bits S.bits_pos bs
  · have hlt : S.q < bs.length := Nat.lt_of_not_le hq
    rw [encode_long _ hlt, List.filterMap_append, hchunk, List.flatMap_append,
      groupDigits_bits S.bits_pos, ih _ (by simp; have := S.q_pos; omega)]
    have htake : (bs.take S.q).length = S.q := by rw [List.length_take]; omega
    rw [htake, S.sig_q, S.quantum, Nat.sub_self, List.replicate_zero, List.append_nil,
      ← List.append_assoc, ← List.flatMap_append, ← List.map_append, List.take_append_drop]
    congr 2
    have hs := S.sig_add (bs.length - S.q)
    rw [Nat.add_sub_cancel' (by omega)] at hs
    have hb := sig_bounds S.bits_pos (bs.length - S.q)
    rw [List.length_drop, hs, Nat.mul_add, S.quantum]
    omega

/-- **`=` only where the encoding puts it** (§3.3's two MAYs, both declined):
a string with `=` before its end, or with more `=` than its final quantum
needs, does not decode. Stated as what every accepted string looks like:
alphabet characters, then the `padCount` `=` that complete the final quantum,
and nothing else. -/
theorem decode_shape {cs bs : List UInt8} (h : S.decode cs = some bs) :
    ∃ body, cs = body ++ (if S.padded then List.replicate (S.padCount body.length) pad else [])
      ∧ ∀ x ∈ body, x ≠ pad := by
  have he := S.encode_decode cs h
  refine ⟨S.unpadded.encode bs, ?_, ?_⟩
  · rw [← he, encode_padded, length_unpadded]
  · intro x hx
    rcases S.unpadded.mem_encode bs x hx with ⟨i, hi, rfl⟩ | ⟨hp, -⟩
    · exact (S.alphabet.enc_printable hi).2.2
    · simp [unpadded] at hp

end Scheme
end Rfc4648
