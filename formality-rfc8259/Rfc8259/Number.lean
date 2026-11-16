-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.RoundTrip.Greedy
import Parse.Bytes.Decimal
import Parse.Laws
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
import all Init.Prelude
import all Init.Data.Array.Basic
public import Rfc8259.Lexical
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical

public section

/-!
# RFC 8259 §6 — the number case of the round-trip law

## What is proved, and the statement that had to change

The goal handed to this file was

```lean
theorem runs_number (n : Decimal) : Runs number (printNumber n).toUTF8 n
```

and **it is false**. Not hard — false, and for a reason that generalises past
numbers, so it is recorded here rather than worked around.

`Runs p bs v` says `p` consumes exactly `bs` from *any* cursor whose remaining
input begins with `bs`, saying nothing about what follows. `number` is built on
`Parser.takeWhile isDigit`, which is **greedy**: it consumes every digit it can
reach. So a cursor whose input is `"123"` and whose `bs` is `"12"` (which is
`printNumber ⟨12, 0⟩`) does not consume `"12"` — it consumes `"123"` and returns
`⟨123, 0⟩`:

```
#eval number.run (Cursor.ofByteArray "123".toUTF8)
  -- Parse.Result.ok ⟨123,0⟩ Cursor(pos=3, size=3)
#eval printNumber ⟨12, 0⟩
  -- "12"
```

`Runs number "12".toUTF8 ⟨12,0⟩` instantiated at that cursor asserts the result
is `.ok ⟨12,0⟩` at position 2. It is `.ok ⟨123,0⟩` at position 3. A
counterexample in three bytes.

**This is a structural fact about greedy parsers, not a defect in `number`.**
A maximal-munch scanner's output is a function of the input *and its suffix*;
`Runs` was built to quantify the suffix away, and for these parsers it cannot
be. Any round-trip law for a greedy scanner has to carry a hypothesis about
what follows. That is the same shape as the JSON grammar's own requirement: a
number is terminated by `,` `]` `}` whitespace or end of input, never by a
digit, and that termination is what makes the grammar unambiguous in the first
place.

## The statement that is true: `RunsBefore`

The chosen form (the second of two considered) quantifies over
suffixes rather than introducing a distinguished terminator byte. It is defined,
with its composition laws and the `takeWhile` theory, in
`Parse.RoundTrip.Greedy` (here until 2026-11-12: it is about
greedy parsers, not about JSON, and `Rfc9112` uses it too):

```lean
def RunsBefore (p) (bs) (v) (bad : UInt8 → Bool) : Prop :=
  ∀ c, Sees c bs → c.pos + bs.size ≤ c.input.size →
    (∀ b, c.input[c.pos + bs.size]? = some b → bad b = false) →
    p.run c = .ok v (advCur c bs.size h)
```

Read: from any cursor seeing `bs`, **whose next byte after `bs` is either absent
(end of input) or rejected by `bad`**, `p` consumes exactly `bs` and yields `v`.
The `= some b → ...` phrasing makes end-of-input the vacuous case for free,
which is exactly right: `takeWhileAux` stops at end of input too.

Why this rather than a terminator byte: a terminator would have to be
existentially chosen and then threaded through every composition, and the array
case needs *one of* `,` `]` `}` and whitespace — a set, not a byte. A predicate
is that set, and it composes without a case split.

`RunsBefore p bs v (fun _ => false)` is `Runs p bs v`, so the two are not rival
notions; `runs_of_runsBefore_never` records that.

## What the number case then needs from its caller

The side condition is `extendsNumber` — digit, `.`, `e` or `E` — the bytes that
would let the parser keep going. A caller must show the byte after the number is
none of those. In the JSON grammar that is always available: a number is
followed by `,` `]` `}`, whitespace, or end of input. `parseValue`'s array and
object cases discharge it from the printer's own output, which emits exactly
those.

## What is proved here

All of it, and all kernel-clean (the axiom audit finds only `propext` /
`Classical.choice` / `Quot.sound`):

* `runsBefore_number (n : Decimal) :`
  `RunsBefore number (printNumber n).toUTF8 n extendsNumber`
  — **every** `Decimal`, integer and fractional, both signs, with
  **propositional** equality on `Decimal` (no `Equiv` needed: numbers have no
  `TreeMap`). Both `mantissa` and `exponent` come back exactly.
* `runsBefore_number_exp_zero` / `runsBefore_number_exp_nonzero` — the two
  branches of `printNumber`'s dispatch on `exponent == 0`.
* `digitsToNat_toString`, `digitsToNat_ofList` — the digits↔`Nat` arithmetic,
  built on core's `Nat.ofDigitChars_ten_toDigits` rather than re-derived (with
  `ofDigitChars_append` / `ofDigitChars_replicate_zero`, now `Parse.Bytes.Decimal`).
* `padList_*` — the printer's zero padding: it preserves the value, and it
  guarantees at least one integer digit, so a bare `.5` is never emitted.
* `runsBefore_intDigits` / `runsBefore_intDigits_ofList` — RFC 8259's `int`
  production, for a printed `Nat` and for an arbitrary valid integer part.
* `runsBefore_takeWhile` / `takeWhile1` / `takeWhileAux_run` and the
  `RunsBefore` framework — the greedy-scanner theory — were written here and
  are now `Parse.RoundTrip.Greedy`; the decimal-digit facts about `toString`
  (`toDigits_range`, `toString_bytes_mem`, `toDigits_head_ne_zero`, …) are
  `Parse.Bytes.Decimal`. What stays is what mentions JSON's lexical layer
  (`isDigit`, `isDigit1to9`, `digitVal`, `digitsToNat`, `number`).

The top-level round trip — `parse (printD (Json.num n)) = .ok (Json.num n)` for
every `n` — is in `NumberRT.lean`, which joins this file to `Integer.lean`'s
`parse_of_runsBefore`.

## A note on searching for core lemmas

An earlier pass of this file recorded the fractional case as blocked, on the
grounds that Lean 4.33 has no theory for `String.take`/`String.drop` (which
return a `String.Slice`). **That was wrong, and the mistake is worth recording.**
`Init/Data/String/TakeDrop.lean` is indeed 583 lines with zero theorems — but it
is the *definitions* file. The lemmas live in
`Init/Data/String/Lemmas/TakeDrop.lean`, a different file in a `Lemmas/`
subdirectory, and `String.toList_copy_take` / `toList_copy_drop` are exactly
what was needed, both `@[simp]`. Checking one file and concluding "core does not
have this" cost a full round of work. When a core lemma seems absent, grep the
whole `Init/Data/<T>/` tree — including `Lemmas/` — before writing it down as a
wall.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser

/-! ## Digits: bridging `digitsToNat` to `Nat.ofDigitChars`

JSON's `digitsToNat : Array UInt8 → Nat` folds `digitVal` over UTF-8 **bytes**; core's
`Nat.ofDigitChars` folds over **`Char`s** and comes with the inverse theorem
`Nat.ofDigitChars_ten_toDigits : ofDigitChars 10 (toDigits 10 n) 0 = n` already
proved. Rather than re-deriving that (the standing rule: never reimplement what
already exists at a reputable level), this section builds the bridge.

The bridge is easy in one direction only because the digits are **ASCII**:
`String.utf8EncodeChar c = [UInt8.ofNat c.toNat]` exactly when `c.toNat ≤ 127`,
so a string of digits encodes to one byte per digit and the two folds line up
term by term. The grammar-free half of this — the byte facts about `toString n`,
and the same fold written as `acc * 10 + (b - '0')` — is `Parse.Bytes.Decimal`;
what remains here is the bridge through JSON's own `digitVal`. -/

/-! ### The two folds, aligned

`digitsToNat` is `Array.foldl (fun acc b => acc * 10 + digitVal b) 0`;
`Nat.ofDigitChars 10` is `List.foldl (fun acc c => 10 * acc + (c.toNat - 48))`.
Same shape, so the alignment is a `List.foldl` induction once the byte list is
known to be the char list mapped through `UInt8.ofNat ∘ Char.toNat`. -/

/-- For an ASCII digit character, the byte's `digitVal` is the char's digit
value. The single point where the two representations meet. -/
theorem digitVal_ofNat {c : Char} (h1 : 48 ≤ c.toNat) (h2 : c.toNat ≤ 57) :
    digitVal (UInt8.ofNat c.toNat) = c.toNat - 48 := by
  have hlt : c.toNat < 256 := by omega
  show ((UInt8.ofNat c.toNat) - 0x30).toNat = _
  rw [UInt8.toNat_sub, UInt8.toNat_ofNat_of_lt' hlt]
  show (2 ^ 8 - (48 : UInt8).toNat + c.toNat) % 2 ^ 8 = c.toNat - 48
  rw [show (48 : UInt8).toNat = 48 from rfl]
  have hmod : (2 ^ 8 - 48 + c.toNat) % 2 ^ 8 = c.toNat - 48 := by
    rw [show 2 ^ 8 - 48 + c.toNat = 2 ^ 8 + (c.toNat - 48) by omega]
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  exact hmod

/-- **The bridge.** Folding `digitsToNat`'s step over the bytes of an ASCII
digit list agrees with `Nat.ofDigitChars 10` over the characters. Stated with an
explicit accumulator so the induction goes through. -/
theorem foldl_digitVal_eq_ofDigitChars :
    ∀ (l : List Char), (∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57) → ∀ (init : Nat),
      (l.map (fun c => UInt8.ofNat c.toNat)).foldl
        (fun acc b => acc * 10 + digitVal b) init
      = Nat.ofDigitChars 10 l init := by
  intro l
  induction l with
  | nil => intro _ init; simp [Nat.ofDigitChars]
  | cons a t ih =>
    intro hall init
    obtain ⟨ha1, ha2⟩ := hall a (by simp)
    rw [List.map_cons, List.foldl_cons, Nat.ofDigitChars_cons,
        digitVal_ofNat ha1 ha2, ih (fun c hc => hall c (by simp [hc]))]
    congr 1
    show init * 10 + (a.toNat - 48) = 10 * init + (a.toNat - '0'.toNat)
    rw [show ('0' : Char).toNat = 48 from rfl]
    omega

/-- **`digitsToNat` inverts `Nat.toDigits 10`, through the UTF-8 encoding.**
The key arithmetic fact of the whole file: what the printer wrote as decimal
digits, the parser reads back as the same `Nat`. -/
theorem digitsToNat_toString (n : Nat) :
    digitsToNat (toString n).toUTF8.data = n := by
  have hrepr : (toString n) = String.ofList (Nat.toDigits 10 n) := rfl
  have hdig : ∀ c ∈ Nat.toDigits 10 n, 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    fun c hc => toDigits_range hc
  have hascii : ∀ c ∈ Nat.toDigits 10 n, c.toNat ≤ 127 :=
    fun c hc => by have := hdig c hc; omega
  show Array.foldl (fun acc b => acc * 10 + digitVal b) 0 (toString n).toUTF8.data = n
  rw [← Array.foldl_toList, hrepr,
      toUTF8_data_ofList_ascii (Nat.toDigits 10 n) hascii,
      foldl_digitVal_eq_ofDigitChars (Nat.toDigits 10 n) hdig 0,
      Nat.ofDigitChars_ten_toDigits]


/-! ## `intDigits` — the integer part

```
intDigits = "0" / ( digit1-9 *DIGIT )
```

The printer emits `toString k` for a `Nat` `k`, and `Nat.toDigits 10` produces
exactly one of those two shapes: `['0']` when `k = 0`, and a leading nonzero
digit followed by more digits otherwise. So the two alternatives of `intDigits`
line up with the two cases of `Nat.toDigits_eq_if`, and no leading-zero case
ever arises — which is precisely the RFC's `int` production. -/

/-- **Every byte of `(toString k).toUTF8` is a decimal digit byte.** What
`runsBefore_takeWhile` needs about the printer's output. -/
theorem toString_bytes_isDigit (k : Nat) :
    ∀ i, ∀ hi : i < (toString k).toUTF8.size, isDigit (toString k).toUTF8[i] = true := by
  intro i hi
  obtain ⟨h1, h2⟩ := toString_bytes_digit k _ (Array.getElem_mem_toList hi)
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  exact ⟨h1, h2⟩


/-! ### `intDigits` — the integer part

```
int = "0" / ( digit1-9 *DIGIT )
```

The printer emits `toString k` for a `Nat` `k`, and `Nat.toDigits 10` produces
exactly one of those two shapes: `['0']` when `k = 0`, and a **nonzero** leading
digit followed by more digits otherwise. So `intDigits`' two alternatives line
up with the two cases, and no leading-zero string ever arises — which is exactly
RFC 8259's `int` production, and why `printNumber`'s output is accepted by a
strict reader.

The leading-digit fact is the only nontrivial piece, and it is not about JSON:
`Parse.toString_head_range` (`Parse.Bytes.Decimal`), with
`toDigits_head_ne_zero` beneath it. -/

/-- The first byte of the printed decimal of a positive `Nat` satisfies
`isDigit1to9`: it is a digit, and it is not `'0'`. -/
theorem toString_head_isDigit1to9 (k : Nat) (hk : 0 < k)
    (h0 : 0 < (toString k).toUTF8.size) : isDigit1to9 (toString k).toUTF8[0] = true := by
  obtain ⟨h1, h2⟩ := toString_head_range k hk h0
  simp only [isDigit1to9, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  exact ⟨h1, h2⟩

/-- **`intDigits` runs the printed decimal of a `Nat`**, provided the byte after
it is not a digit.

The `"0"` alternative fires exactly when `k = 0`; otherwise the leading digit is
nonzero (RFC 8259's `digit1-9`) and `takeWhile isDigit` picks up the rest. The
`isDigit` side condition is inherited from that `takeWhile` and is the reason
this is a `RunsBefore` and not a `Runs` — see the module header. -/
theorem runsBefore_intDigits (k : Nat) :
    RunsBefore intDigits (toString k).toUTF8 (toString k).toUTF8.data isDigit := by
  have hpos := toString_size_pos k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- `k = 0`: the `"0"` alternative matches.
    subst hk
    refine runsBefore_of_runs ?_
    refine runs_congr toString_zero_bytes.symm ?_
    refine runs_orElse_left ?_
    exact runs_map (fun b => (#[b] : Array UInt8))
      (runs_satisfy (pred := (· == 0x30)) (e := "'0'") (b := 0x30) (by decide))
  · -- `k > 0`: the leading digit is nonzero, then `takeWhile isDigit`.
    have hsplit := toString_split k hpos
    have hd1 := toString_head_isDigit1to9 k hk hpos
    -- The tail: every byte is a digit (it is a sub-run of the printed decimal).
    have htail : ∀ i, ∀ hi : i < ((toString k).toUTF8.extract 1 (toString k).toUTF8.size).size,
        isDigit ((toString k).toUTF8.extract 1 (toString k).toUTF8.size)[i] = true := by
      intro i hi
      rw [ByteArray.getElem_extract]
      exact toString_bytes_isDigit k (1 + i) (by
        simp only [ByteArray.size_extract] at hi; omega)
    refine runsBefore_orElse_right ?_ ?_
    · -- The `digit1-9 *DIGIT` branch.
      -- `satisfy` is not greedy, so its side condition is `fun _ => false`:
      -- vacuously satisfied, so both obligations of `runsBefore_bind` are
      -- trivial. Only the `takeWhile` contributes a real lookahead condition,
      -- and that is the `isDigit` which propagates outward.
      have hstep : RunsBefore
          (Parser.bind (Parser.satisfy isDigit1to9 "digit 1-9")
            (fun d => Parser.map (fun rest => #[d] ++ ByteArray.data rest)
              (Parser.takeWhile isDigit)))
          (ByteArray.mk #[(toString k).toUTF8[0]]
            ++ (toString k).toUTF8.extract 1 (toString k).toUTF8.size)
          (#[(toString k).toUTF8[0]]
            ++ ((toString k).toUTF8.extract 1 (toString k).toUTF8.size).data) isDigit :=
        runsBefore_bind (bad1 := fun _ => false)
          (runsBefore_of_runs (runs_satisfy (pred := isDigit1to9) (e := "digit 1-9")
            (b := (toString k).toUTF8[0]) hd1))
          (runsBefore_map _ (runsBefore_takeWhile isDigit
            ((toString k).toUTF8.extract 1 (toString k).toUTF8.size) htail))
          (fun _ _ => rfl) (fun _ _ _ => rfl)
      refine runsBefore_cast _ ?_
      refine runsBefore_congr hsplit.symm ?_
      -- The value also has to be recognised as the whole byte array.
      have hval : (#[(toString k).toUTF8[0]]
          ++ ((toString k).toUTF8.extract 1 (toString k).toUTF8.size).data)
          = (toString k).toUTF8.data := by
        have := congrArg ByteArray.data hsplit.symm
        simpa using this
      rw [← hval]
      exact hstep
    · -- The `"0"` alternative fails: the leading byte is not `'0'`.
      intro c hs hle
      refine map_fails _ (satisfy_fails hs hpos hle ?_)
      -- `isDigit1to9 b` implies `b ≠ 0x30`.
      have := hd1
      simp only [isDigit1to9, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [beq_eq_false_iff_ne]
      intro hc
      rw [hc] at this
      exact absurd this.1 (by decide)


/-! ## `number` — putting it together

`number` is

```
optional '-'  >>=  intDigits  >>=  optional ('.' *> takeWhile1 isDigit)
              >>=  optional (('e'/'E') *> optional sign *> takeWhile1 isDigit)
              >>=  assemble
```

and `printNumber` emits, for `⟨m, e⟩`:

* `e = 0` — `toString m`: an optional `-` then the decimal of `m.natAbs`,
  **no** `.` and **no** `e`;
* `e ≠ 0` — an optional `-`, then `intPart`, then `.`, then `fracPart`, where
  `intPart ++ fracPart` is the (possibly zero-left-padded) decimal of
  `m.natAbs` and `fracPart.length = e`. Still **no** `e`.

So the exponent `optional` always takes its `none` branch. That is why
`maxExponent` never fires on printer output, and why the round trip is exact
rather than up to normalisation.

The side condition needed from the caller is `isDigit`: whatever byte follows
the number must not be a digit. In the JSON grammar it is `,` `]` `}`,
whitespace or end of input, so the condition is always available where it is
used. -/

/-! ### The exponent-zero case

`printNumber ⟨m, 0⟩ = toString m`, which is `toString m.natAbs` for `m ≥ 0` and
`"-" ++ toString m.natAbs` for `m < 0`. The `.` and `e` optionals both take the
`none` branch (the printer emits neither), so the parser assembles
`⟨±digitsToNat (toString m.natAbs), 0⟩`, which `digitsToNat_toString` identifies
with `⟨m, 0⟩`. -/

/-- `toString (m : Int)` is the decimal of `m.natAbs`, with a `-` when negative.
Both cases hold by `rfl` on `Int.repr`'s two constructors. -/
theorem toString_int_eq (m : Int) :
    (toString m).toUTF8 = (if m < 0 then "-".toUTF8 else ByteArray.empty)
      ++ (toString m.natAbs).toUTF8 := by
  match m with
  | .ofNat k =>
    have hnn : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
    simp only [hnn, ite_false]
    show (toString k).toUTF8 = ByteArray.empty ++ (toString k).toUTF8
    exact (ba_empty_append _).symm
  | .negSucc k =>
    rw [ite_eq_left (by omega)]
    show ("-" ++ toString (k + 1)).toUTF8 = "-".toUTF8 ++ (toString (k + 1)).toUTF8
    rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray,
        String.toUTF8_eq_toByteArray, String.toByteArray_append]

/-- The optional leading `-` when the number **is** negative: the `some`
branch, consuming one byte. -/
theorem runsBefore_optMinus_neg :
    RunsBefore (Parser.optional (Parser.satisfy (· == 0x2D) "'-'"))
      "-".toUTF8 (some 0x2D) (fun _ => false) :=
  runsBefore_of_runs (runs_congr (by rfl)
    (runs_optional_some (runs_satisfy (pred := (· == 0x2D)) (e := "'-'")
      (b := 0x2D) (by decide))))

/-- The optional leading `-` when the number is **not** negative: the `none`
branch, consuming nothing.

The side condition is `(· == 0x2D)`: the byte at the cursor must not be a `-`.
That is exactly what the digits that follow guarantee, and it is why this is a
`RunsBefore`. Without it the statement would be false — a cursor sitting on a
`-` would consume it. -/
theorem runsBefore_optMinus_nonneg :
    RunsBefore (Parser.optional (Parser.satisfy (· == 0x2D) "'-'"))
      ByteArray.empty none (· == 0x2D) := by
  intro c _ hle hb
  have hfail : ∃ er, (Parser.satisfy (· == 0x2D) "'-'").run c = .err er := by
    refine satisfy_fails_at (fun x hx => hb x ?_)
    show c.input[c.pos + ByteArray.empty.size]? = some x
    rw [show c.pos + ByteArray.empty.size = c.pos from rfl]
    exact hx
  obtain ⟨er, her⟩ := hfail
  rw [Parser.run_optional_of_err her]
  exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos]; rfl))


/-- The fractional `optional` takes its `none` branch when the next byte is not
a `.`. -/
theorem runsBefore_optFrac_none :
    RunsBefore (Parser.optional (Parser.cast rfl
      (Parser.seqRight (Parser.satisfy (· == 0x2E) "'.'")
        (Parser.takeWhile1 isDigit "digit after '.'"))))
      ByteArray.empty none (· == 0x2E) :=
  runsBefore_optional_none_at (fun _c hb =>
    cast_fails _ (bind_fails_left _ (satisfy_fails_at (fun x hx => hb x hx))))

/-- The exponent `optional` takes its `none` branch when the next byte is not
`e` or `E`. `printNumber` never emits either, so this branch always fires on
printer output — which is why `maxExponent` is never reached and the round trip
is exact. -/
theorem runsBefore_optExp_none :
    RunsBefore (Parser.optional (Parser.cast rfl
      (Parser.bind
        (Parser.seqRight (Parser.satisfy (fun b => b == 0x65 || b == 0x45) "'e'")
          (Parser.optional (Parser.satisfy (fun b => b == 0x2B || b == 0x2D) "sign")))
        (fun sign => Parser.map (fun ds => (sign, ds))
          (Parser.takeWhile1 isDigit "digit in exponent")))))
      ByteArray.empty none (fun b => b == 0x65 || b == 0x45) := by
  -- Abstract the body of the `optional` so unfolding cannot reach inside it:
  -- only the head `satisfy` matters, and `optional_none_of_fails` needs
  -- nothing else.
  refine runsBefore_optional_none_at (fun c hb => ?_)
  exact cast_fails _ (bind_fails_left _ (bind_fails_left _
    (satisfy_fails_at (fun x hx => hb x hx))))


/-! ### The exponent-zero case, assembled

`printNumber ⟨m, 0⟩ = toString m`. The parser reads an optional `-`, the integer
digits, no fraction, no exponent, and assembles
`⟨± digitsToNat (toString m.natAbs), 0⟩`. `digitsToNat_toString` closes it.

The side condition collected from the pieces is: the byte after the number must
be neither a digit (which would extend the integer part), nor `.` (which would
start a fraction), nor `e`/`E` (which would start an exponent). Those are
exactly the bytes that would let the parser keep going, and in the JSON grammar
none of them can follow — a number is terminated by `,` `]` `}`, whitespace, or
end of input. -/

/-- The predicate collecting every byte that would extend a printed number.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[expose] def extendsNumber (b : UInt8) : Bool :=
  isDigit b || b == 0x2E || b == 0x65 || b == 0x45


/-- The first byte of a printed decimal is a digit — the fact all three
`head`-obligations of the bind chain reduce to. -/
theorem toString_head_isDigit (k : Nat) :
    ∀ x : UInt8, (toString k).toUTF8[0]? = some x → isDigit x = true := by
  intro x hx
  have hpos := toString_size_pos k
  have heq : (toString k).toUTF8[0]? = some ((toString k).toUTF8[0]'hpos) := by simp
  rw [heq] at hx
  have hxe : x = (toString k).toUTF8[0]'hpos := (Option.some.inj hx).symm
  subst hxe
  exact toString_bytes_isDigit k 0 hpos

/-- A digit byte is not `-`. -/
theorem not_minus_of_isDigit {x : UInt8} (h : isDigit x = true) : (x == 0x2D) = false := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [beq_eq_false_iff_ne]
  intro hc
  rw [hc] at h
  exact absurd h.1 (by decide)

/-- **`number` runs `printNumber ⟨m, 0⟩`**, provided the byte after it does not
extend the number.

The four `optional`/`intDigits` components chain by `runsBefore_bind`; each
`head` obligation is discharged by `toString_head_isDigit` (the next component
starts with a digit), and each `empty` obligation by `extendsNumber` implying
the individual conditions. -/
theorem runsBefore_number_exp_zero (m : Int) :
    RunsBefore number (printNumber ⟨m, 0⟩).toUTF8 ⟨m, 0⟩ extendsNumber := by
  -- The printed form, and the empty-padded shape the bind chain produces.
  have hprint : (printNumber ⟨m, 0⟩).toUTF8
      = (if m < 0 then "-".toUTF8 else ByteArray.empty) ++ (toString m.natAbs).toUTF8 := by
    show (if (0 : Nat) == 0 then toString m else _).toUTF8 = _
    rw [ite_eq_left (by rfl)]
    exact toString_int_eq m
  have hbytes : (if m < 0 then "-".toUTF8 else ByteArray.empty)
      ++ ((toString m.natAbs).toUTF8
          ++ (ByteArray.empty ++ (ByteArray.empty ++ ByteArray.empty)))
      = (printNumber ⟨m, 0⟩).toUTF8 := by
    rw [ba_append_empty, ba_append_empty, ba_append_empty, hprint]
  -- The assembled mantissa is `m`.
  have hdig := digitsToNat_toString m.natAbs
  refine runsBefore_congr hbytes ?_
  refine runsBefore_cast _ ?_
  -- Chain the four components. The parser after the sign is left implicit —
  -- restating it is both unreadable and brittle, and `refine` infers it.
  by_cases hneg : m < 0
  · rw [ite_eq_left hneg]
    refine runsBefore_bind (bad1 := fun _ => false) runsBefore_optMinus_neg ?tail
      (fun _ _ => rfl) (fun hz => absurd hz (by
        simp only [ByteArray.size_append]
        have := toString_size_pos m.natAbs
        omega))
    case tail =>
      refine runsBefore_bind (bad1 := isDigit) (runsBefore_intDigits m.natAbs) ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.1)
      refine runsBefore_bind (bad1 := (· == 0x2E)) runsBefore_optFrac_none ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.2)
      refine runsBefore_bind (bad1 := fun b => b == 0x65 || b == 0x45)
        runsBefore_optExp_none ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          simp only [Bool.or_eq_false_iff]
          exact ⟨hx.1.2, hx.2⟩)
      -- The `none` branch of the exponent match is a plain `pure`; its value is
      -- the assembled mantissa, which `digitsToNat_toString` identifies with `m`.
      -- The `none` branch of the exponent match is a plain `pure`. Its value is
      -- the assembled mantissa: `digitsToNat_toString` identifies the digits
      -- with `m.natAbs`, and the sign is `some '-'` in this branch, so the
      -- negation recovers `m`.
      refine runsBefore_of_runs ?_
      have hmant : -(Int.ofNat (digitsToNat ((toString m.natAbs).toUTF8.data ++ #[]))) = m := by
        rw [Array.append_empty, hdig]
        have h2 : (Int.ofNat (-m).natAbs) = -m := Int.natAbs_of_nonneg (by omega)
        rw [Int.natAbs_neg] at h2
        omega
      show Runs (Parser.pure (⟨-(Int.ofNat (digitsToNat
        ((toString m.natAbs).toUTF8.data ++ #[]))), _⟩ : Decimal)) _ _
      rw [hmant]
      exact runs_pure _
  · rw [ite_eq_right hneg]
    refine runsBefore_bind (bad1 := (· == 0x2D)) runsBefore_optMinus_nonneg ?tail
      (fun x hx => not_minus_of_isDigit (toString_head_isDigit m.natAbs x (by
        rw [← hx]
        exact (ba_getElem?_append_left _ _ 0 (toString_size_pos m.natAbs)).symm)))
      (fun hz => absurd hz (by
        simp only [ByteArray.size_append]
        have := toString_size_pos m.natAbs
        omega))
    case tail =>
      refine runsBefore_bind (bad1 := isDigit) (runsBefore_intDigits m.natAbs) ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.1)
      refine runsBefore_bind (bad1 := (· == 0x2E)) runsBefore_optFrac_none ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.2)
      refine runsBefore_bind (bad1 := fun b => b == 0x65 || b == 0x45)
        runsBefore_optExp_none ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          simp only [Bool.or_eq_false_iff]
          exact ⟨hx.1.2, hx.2⟩)
      -- The `none` branch of the exponent match is a plain `pure`; its value is
      -- the assembled mantissa, which `digitsToNat_toString` identifies with `m`.
      -- The `none` branch of the exponent match is a plain `pure`. Its value is
      -- the assembled mantissa: `digitsToNat_toString` identifies the digits
      -- with `m.natAbs`, which is `m` itself since `m ≥ 0` in this branch.
      refine runsBefore_of_runs ?_
      have hmant : (Int.ofNat (digitsToNat ((toString m.natAbs).toUTF8.data ++ #[]))) = m := by
        rw [Array.append_empty, hdig]
        exact Int.natAbs_of_nonneg (Int.not_lt.mp hneg)
      show Runs (Parser.pure (⟨Int.ofNat (digitsToNat
        ((toString m.natAbs).toUTF8.data ++ #[])), _⟩ : Decimal)) _ _
      rw [hmant]
      exact runs_pure _


/-! ## The `exponent ≠ 0` case — the fractional form

`printNumber ⟨m, e⟩` for `e ≠ 0` emits `[-] intPart "." fracPart`, where the two
parts are `String.take`/`String.drop` of a possibly zero-padded decimal. The
parser reads them back and computes `± digitsToNat (intPart ++ fracPart)` with
`exponent := fracPart.size`, so the round trip needs exactly two facts about the
split — that it recombines, and that the fraction has width `e`.

Both are available in core, in `Init/Data/String/Lemmas/TakeDrop.lean`
(`String.toList_copy_take` / `toList_copy_drop`, all `@[simp]`). Note this is a
*different file* from `Init/Data/String/TakeDrop.lean`, which holds only the
definitions and has no theorems at all — a distinction that is easy to miss, and
an earlier pass of this file missed it and recorded a blocker that did not exist. -/

/-- `digitsToNat` over any all-digit char list, not just a printed `Nat`. The
padded and split strings of the fractional branch are of this shape. -/
theorem digitsToNat_ofList (l : List Char)
    (h : ∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    digitsToNat (String.ofList l).toUTF8.data = Nat.ofDigitChars 10 l 0 := by
  have hascii : ∀ c ∈ l, c.toNat ≤ 127 := fun c hc => by have := h c hc; omega
  show Array.foldl (fun acc b => acc * 10 + digitVal b) 0 (String.ofList l).toUTF8.data = _
  rw [← Array.foldl_toList, toUTF8_data_ofList_ascii l hascii,
      foldl_digitVal_eq_ofDigitChars l h 0]

/-- The split recombines: `take n ++ drop n` is the original char list. -/
theorem take_drop_toList (s : String) (n : Nat) :
    (s.take n).toString.toList ++ (s.drop n).toString.toList = s.toList := by simp

/-- The taken part has exactly the requested width, when there is enough. -/
theorem take_toList_length (s : String) (n : Nat) (h : n ≤ s.toList.length) :
    (s.take n).toString.toList.length = n := by simp [h]

/-- The dropped part has the complementary width. -/
theorem drop_toList_length (s : String) (n : Nat) :
    (s.drop n).toString.toList.length = s.toList.length - n := by simp

/-! ### The padded decimal

`printNumber`'s fractional branch left-pads the decimal with zeros when it is
too short to have `e` fractional digits. `padList` is that padded digit list,
stated on `List Char` so the arithmetic is about lists rather than strings. -/

/-- The digit list `printNumber` actually splits: `toString k`, left-padded with
zeros to at least `e + 1` digits. -/
def padList (k e : Nat) : List Char :=
  if (Nat.toDigits 10 k).length ≤ e then
    List.replicate (e + 1 - (Nat.toDigits 10 k).length) '0' ++ Nat.toDigits 10 k
  else Nat.toDigits 10 k

/-- Padding introduces only `'0'`, so the whole list stays digits. -/
theorem padList_digits (k e : Nat) : ∀ c ∈ padList k e, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  intro c hc
  unfold padList at hc
  split at hc
  · rcases List.mem_append.mp hc with h | h
    · rw [List.eq_of_mem_replicate h]; exact ⟨by decide, by decide⟩
    · exact toDigits_range h
  · exact toDigits_range hc

/-- **Padding does not change the value.** The leading zeros are absorbed by
`ofDigitChars_replicate_zero`, so the padded list still denotes `k`. -/
theorem padList_value (k e : Nat) : Nat.ofDigitChars 10 (padList k e) 0 = k := by
  unfold padList
  split
  · rw [ofDigitChars_replicate_zero]; exact Nat.ofDigitChars_ten_toDigits
  · exact Nat.ofDigitChars_ten_toDigits

/-- **There is always at least one integer digit.** The padded list is strictly
longer than `e`, so the cut point `length - e` is at least `1` and the printer
can never emit a bare `.5` with an empty integer part — which would not reparse.
This is the load-bearing fact behind the fractional round trip, and it is why
the padding pads to `e + 1` rather than to `e`. -/
theorem padList_length_gt (k e : Nat) : e < (padList k e).length := by
  unfold padList
  split
  · rename_i h; simp only [List.length_append, List.length_replicate]; omega
  · rename_i h; omega

/-- The padded *string* `printNumber` builds is `String.ofList` of `padList`. -/
theorem padded_string_eq (k e : Nat) :
    (if (toString k).length ≤ e then
        String.ofList (List.replicate (e + 1 - (toString k).length) '0') ++ toString k
      else toString k)
    = String.ofList (padList k e) := by
  have hlen : (toString k).length = (Nat.toDigits 10 k).length := by
    show (String.ofList (Nat.toDigits 10 k)).length = _
    simp
  unfold padList
  rw [hlen]
  split
  · show _ = String.ofList (List.replicate _ '0' ++ Nat.toDigits 10 k)
    rw [String.ofList_append]
    rfl
  · rfl

/-- **The shape of a printed fractional number.** With `e ≠ 0`, `printNumber`
emits sign, integer part, `.`, fraction — the two parts being the `take`/`drop`
split of the padded decimal at `length - e`. -/
theorem printNumber_frac_eq (m : Int) (e : Nat) (he : e ≠ 0) :
    printNumber ⟨m, e⟩ =
      (if m < 0 then "-" else "")
      ++ ((String.ofList (padList m.natAbs e)).take ((padList m.natAbs e).length - e)).toString
      ++ "."
      ++ ((String.ofList (padList m.natAbs e)).drop ((padList m.natAbs e).length - e)).toString := by
  show (if (e == 0) = true then _ else _) = _
  rw [ite_eq_right (by simp [he])]
  show (_ : String) = _
  simp only []
  have hp := padded_string_eq m.natAbs e
  have hlen : (String.ofList (padList m.natAbs e)).length = (padList m.natAbs e).length := by simp
  rw [hp, hlen]
  rfl

/-- `Nat.toDigits` never returns the empty list. -/
theorem toDigits_length_pos (k : Nat) : 0 < (Nat.toDigits 10 k).length := by
  cases hh : Nat.toDigits 10 k with
  | nil => exact absurd (Nat.toDigits_ne_nil (b:=10) (n:=k)) (by simp [hh])
  | cons a t => simp

/-- **In the padding branch the integer part is exactly `"0"`.** The padding
targets `e + 1` digits, so the cut lands after precisely one character, and that
character is one of the zeros just prepended. This is the `0.001` shape, and it
is the RFC `int` production's first alternative — so no leading-zero violation
arises even though the padded list begins with zeros. -/
theorem padList_intPart_pad (k e : Nat) (h : (Nat.toDigits 10 k).length ≤ e) :
    (padList k e).take ((padList k e).length - e) = ['0'] := by
  unfold padList
  rw [ite_eq_left h]
  simp only [List.length_append, List.length_replicate]
  have hd := toDigits_length_pos k
  have hc : e + 1 - (Nat.toDigits 10 k).length + (Nat.toDigits 10 k).length - e = 1 := by omega
  rw [hc]
  cases hn : e + 1 - (Nat.toDigits 10 k).length with
  | zero => omega
  | succ m => rw [List.replicate_succ, List.cons_append]; simp

/-- Outside the padding branch, no padding happened. -/
theorem padList_nopad (k e : Nat) (h : ¬ ((Nat.toDigits 10 k).length ≤ e)) :
    padList k e = Nat.toDigits 10 k := by
  unfold padList; rw [ite_eq_right h]

/-- The fraction has width exactly `e` — the exponent the parser recovers. -/
theorem padList_frac_length (k e : Nat) :
    ((padList k e).drop ((padList k e).length - e)).length = e := by
  rw [List.length_drop]
  have := padList_length_gt k e
  omega

/-- The integer part is nonempty (a restatement of `padList_length_gt` in the
form the `takeWhile1` side of the parser needs). -/
theorem padList_intPart_length_pos (k e : Nat) :
    0 < ((padList k e).take ((padList k e).length - e)).length := by
  rw [List.length_take]
  have := padList_length_gt k e
  omega

/-- The split recombines to the padded list, so the parser's
`digitsToNat (intPart ++ fracPart)` sees the undivided decimal — value `k`. -/
theorem padList_split_value (k e : Nat) :
    Nat.ofDigitChars 10
      (((padList k e).take ((padList k e).length - e))
        ++ ((padList k e).drop ((padList k e).length - e))) 0 = k := by
  rw [List.take_append_drop]
  exact padList_value k e

/-! ### The integer part of a fractional number satisfies RFC `int`

The RFC forbids leading zeros (`0123` is not valid JSON), so the integer part
the printer emits must be either exactly `"0"` or start with a nonzero digit.
Both hold, for a slightly subtle reason: `k = 0` *always* takes the padding
branch when `e ≠ 0` (since `toDigits 10 0 = ['0']` has length `1 ≤ e`), so the
non-padding branch only ever sees `k > 0`, whose leading digit is nonzero. -/

/-- A char list in the shape RFC 8259's `int` production accepts.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ValidInt (l : List Char) : Prop :=
  l = ['0'] ∨ (∃ d t, l = d :: t ∧ d ≠ '0' ∧ ∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- In the padding branch the integer part is literally `"0"`. -/
theorem validInt_pad (k e : Nat) (h : (Nat.toDigits 10 k).length ≤ e) :
    ValidInt ((padList k e).take ((padList k e).length - e)) :=
  Or.inl (padList_intPart_pad k e h)

/-- Outside the padding branch `k > 0`, so the integer part inherits
`toDigits`' nonzero leading digit. -/
theorem validInt_nopad (k e : Nat) (h : ¬ ((Nat.toDigits 10 k).length ≤ e)) (he : e ≠ 0) :
    ValidInt ((padList k e).take ((padList k e).length - e)) := by
  right
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exfalso; apply h
      have : Nat.toDigits 10 0 = ['0'] := by decide
      rw [this]; simp; omega
    · exact hk
  obtain ⟨d, t, hdt, hne⟩ := toDigits_head_ne_zero k hk
  rw [padList_nopad k e h, hdt]
  have hlen : 0 < (d :: t).length - e := by rw [← hdt]; omega
  cases hn : (d :: t).length - e with
  | zero => omega
  | succ m =>
    refine ⟨d, t.take m, by simp, hne, ?_⟩
    intro c hc
    apply toDigits_range (n := k)
    rw [hdt]
    rcases List.mem_cons.mp hc with h1 | h1
    · subst h1; simp
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_take h1)

/-- The integer part is valid in every case. -/
theorem validInt_padList (k e : Nat) (he : e ≠ 0) :
    ValidInt ((padList k e).take ((padList k e).length - e)) := by
  by_cases h : (Nat.toDigits 10 k).length ≤ e
  · exact validInt_pad k e h
  · exact validInt_nopad k e h he

/-! ### Byte-level access to an ASCII string

`toUTF8_data_ofList_ascii` says the bytes *are* the mapped chars;
`ofList_bytes_size` / `ofList_bytes_getElem` (`Parse.Bytes.Utf8`) turn that into
the size and indexing facts the parser lemmas actually use, and this states the
one that mentions JSON's `isDigit`. -/

/-- Every byte of an all-digit string is a digit byte. -/
theorem ofList_bytes_isDigit (l : List Char)
    (hd : ∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57)
    (i : Nat) (hi : i < (String.ofList l).toUTF8.size) :
    isDigit ((String.ofList l).toUTF8[i]) = true := by
  have hasc : ∀ c ∈ l, c.toNat ≤ 127 := fun c hc => by have := hd c hc; omega
  rw [ofList_bytes_getElem l hasc i hi]
  have hlt : i < l.length := by rw [ofList_bytes_size l hasc] at hi; exact hi
  obtain ⟨h1, h2⟩ := hd (l[i]'hlt) (List.getElem_mem hlt)
  have hround : (UInt8.ofNat (l[i]'hlt).toNat).toNat = (l[i]'hlt).toNat := by
    simp [Nat.mod_eq_of_lt (by omega : (l[i]'hlt).toNat < 256)]
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · show (48 : UInt8) ≤ UInt8.ofNat _
    rw [UInt8.le_iff_toNat_le]
    rw [hround]
    exact h1
  · show UInt8.ofNat _ ≤ (57 : UInt8)
    rw [UInt8.le_iff_toNat_le]
    rw [hround]
    exact h2

/-! ### `intDigits` over an arbitrary valid integer part

`runsBefore_intDigits` above is stated for `toString k`. The fractional case
needs the same fact for the *integer part of a split*, which is not of that
shape, so here it is generalized to any `ValidInt` char list. -/

/-- Splitting any nonempty byte array into its head byte and the rest. -/
theorem ba_split (bs : ByteArray) (h0 : 0 < bs.size) :
    bs = ByteArray.mk #[bs[0]] ++ bs.extract 1 bs.size := by
  refine ByteArray.ext_getElem ?_ (fun i hi hi' => ?_)
  · simp only [ByteArray.size_append, ByteArray.size_extract]
    show bs.size = 1 + (min bs.size bs.size - 1); omega
  · by_cases hi0 : i = 0
    · subst hi0
      rw [ByteArray.getElem_append_left (a := ByteArray.mk #[bs[0]]) (by show 0 < 1; omega)]; rfl
    · rw [ByteArray.getElem_append_right (a := ByteArray.mk #[bs[0]]) (by show 1 ≤ i; omega)]
      rw [ByteArray.getElem_extract]; congr 1; show i = 1 + (i - 1); omega

/-- A char list whose head is a nonzero digit starts with a `digit1-9` byte. -/
theorem head_isDigit1to9_ofList (l : List Char) (d : Char) (t : List Char)
    (hdt : l = d :: t) (hne : d ≠ '0')
    (hdig : ∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57)
    (hasc : ∀ c ∈ l, c.toNat ≤ 127)
    (hpos : 0 < (String.ofList l).toUTF8.size) :
    isDigit1to9 ((String.ofList l).toUTF8[0]) = true := by
  have hsz : (String.ofList l).toUTF8.size = l.length := ofList_bytes_size l hasc
  rw [ofList_bytes_getElem l hasc 0 hpos]
  have hlt : 0 < l.length := by rw [hsz] at hpos; exact hpos
  have hl0 : l[0]'hlt = d := by subst hdt; simp
  obtain ⟨h1, h2⟩ := hdig d (by rw [hdt]; simp)
  have hdne : d.toNat ≠ 48 := fun hc => hne (Char.toNat_inj.mp (by rw [hc]; rfl))
  have hround : (UInt8.ofNat d.toNat).toNat = d.toNat := by
    simp [Nat.mod_eq_of_lt (by omega : d.toNat < 256)]
  simp only [hl0, isDigit1to9, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · show (49:UInt8) ≤ _
    rw [UInt8.le_iff_toNat_le, hround]; show 49 ≤ d.toNat; omega
  · show _ ≤ (57:UInt8)
    rw [UInt8.le_iff_toNat_le, hround]; show d.toNat ≤ 57; omega

/-- **`intDigits` runs any valid integer part.** The generalization of
`runsBefore_intDigits` from `toString k` to an arbitrary `ValidInt` list. -/
theorem runsBefore_intDigits_ofList (l : List Char) (hv : ValidInt l) :
    RunsBefore intDigits (String.ofList l).toUTF8 (String.ofList l).toUTF8.data isDigit := by
  rcases hv with h | ⟨d, t, hdt, hne, hdig⟩
  · subst h
    refine runsBefore_of_runs ?_
    refine runs_congr (show (String.ofList ['0']).toUTF8 = ByteArray.mk #[0x30] from rfl).symm ?_
    exact runs_orElse_left (runs_map (fun b => (#[b] : Array UInt8))
      (runs_satisfy (pred := (· == 0x30)) (e := "'0'") (b := 0x30) (by decide)))
  · have hasc : ∀ c ∈ l, c.toNat ≤ 127 := fun c hc => by have := hdig c hc; omega
    have hsz : (String.ofList l).toUTF8.size = l.length := ofList_bytes_size l hasc
    have hpos : 0 < (String.ofList l).toUTF8.size := by rw [hsz, hdt]; simp
    have hsplit := ba_split _ hpos
    have hhead := head_isDigit1to9_ofList l d t hdt hne hdig hasc hpos
    have htail : ∀ i, ∀ hi : i <
        ((String.ofList l).toUTF8.extract 1 (String.ofList l).toUTF8.size).size,
        isDigit ((String.ofList l).toUTF8.extract 1 (String.ofList l).toUTF8.size)[i] = true := by
      intro i hi
      rw [ByteArray.getElem_extract]
      exact ofList_bytes_isDigit l hdig (1+i) (by
        simp only [ByteArray.size_extract] at hi; omega)
    refine runsBefore_orElse_right ?_ ?_
    · have hstep : RunsBefore
          (Parser.bind (Parser.satisfy isDigit1to9 "digit 1-9")
            (fun dd => Parser.map (fun rest => #[dd] ++ ByteArray.data rest)
              (Parser.takeWhile isDigit)))
          (ByteArray.mk #[(String.ofList l).toUTF8[0]]
            ++ (String.ofList l).toUTF8.extract 1 (String.ofList l).toUTF8.size)
          (#[(String.ofList l).toUTF8[0]]
            ++ ((String.ofList l).toUTF8.extract 1 (String.ofList l).toUTF8.size).data) isDigit :=
        runsBefore_bind (bad1 := fun _ => false)
          (runsBefore_of_runs (runs_satisfy (pred := isDigit1to9) (e := "digit 1-9")
            (b := (String.ofList l).toUTF8[0]) hhead))
          (runsBefore_map _ (runsBefore_takeWhile isDigit _ htail))
          (fun _ _ => rfl) (fun _ _ _ => rfl)
      refine runsBefore_cast _ ?_
      refine runsBefore_congr hsplit.symm ?_
      have hval : (#[(String.ofList l).toUTF8[0]]
          ++ ((String.ofList l).toUTF8.extract 1 (String.ofList l).toUTF8.size).data)
          = (String.ofList l).toUTF8.data := by
        have := congrArg ByteArray.data hsplit.symm
        simpa using this
      rw [← hval]
      exact hstep
    · intro c hs hle
      refine map_fails _ (satisfy_fails hs hpos hle ?_)
      have hh := hhead
      simp only [isDigit1to9, Bool.and_eq_true, decide_eq_true_eq] at hh
      simp only [beq_eq_false_iff_ne]
      intro hc
      rw [hc] at hh
      exact absurd hh.1 (by decide)

/-- **The fraction optional takes its `some` branch.** `'.'` followed by at
least one digit — the shape `printNumber` emits whenever `e ≠ 0`, which by
`padList_frac_length` always has exactly `e ≥ 1` digits. -/
theorem runsBefore_optFrac_some (fl : List Char)
    (hdig : ∀ c ∈ fl, 48 ≤ c.toNat ∧ c.toNat ≤ 57) (hne : fl ≠ []) :
    RunsBefore
      (Parser.optional (Parser.cast rfl
        (Parser.seqRight (Parser.satisfy (· == 0x2E) "'.'")
          (Parser.takeWhile1 isDigit "digit after '.'"))))
      (ByteArray.mk #[0x2E] ++ (String.ofList fl).toUTF8)
      (some (String.ofList fl).toUTF8) isDigit := by
  refine runsBefore_optional_some ?_
  refine runsBefore_cast _ ?_
  have hasc : ∀ c ∈ fl, c.toNat ≤ 127 := fun c hc => by have := hdig c hc; omega
  have hsz : (String.ofList fl).toUTF8.size = fl.length := ofList_bytes_size fl hasc
  have hpos : 0 < (String.ofList fl).toUTF8.size := by
    rw [hsz]; cases fl with | nil => exact absurd rfl hne | cons a t => simp
  exact runsBefore_bind (bad1 := fun _ => false)
    (runsBefore_of_runs (runs_satisfy (pred := (· == 0x2E)) (e := "'.'") (b := 0x2E) (by decide)))
    (runsBefore_takeWhile1 isDigit "digit after '.'" _ hpos
      (fun k hk => ofList_bytes_isDigit fl hdig k hk))
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- **The bytes of a printed fractional number**, grouped the way the parser's
bind chain consumes them: sign, integer digits, then `'.'` with the fraction. -/
theorem printNumber_frac_bytes (m : Int) (e : Nat) (he : e ≠ 0) :
    (printNumber ⟨m, e⟩).toUTF8
      = (if m < 0 then "-" else "").toUTF8
        ++ (String.ofList ((padList m.natAbs e).take ((padList m.natAbs e).length - e))).toUTF8
        ++ (ByteArray.mk #[0x2E]
            ++ (String.ofList ((padList m.natAbs e).drop
                  ((padList m.natAbs e).length - e))).toUTF8) := by
  rw [printNumber_frac_eq m e he, toUTF8_append, toUTF8_append, toUTF8_append]
  have h1 : ((String.ofList (padList m.natAbs e)).take ((padList m.natAbs e).length - e)).toString
      = String.ofList ((padList m.natAbs e).take ((padList m.natAbs e).length - e)) := by
    apply String.ext; simp
  have h2 : ((String.ofList (padList m.natAbs e)).drop ((padList m.natAbs e).length - e)).toString
      = String.ofList ((padList m.natAbs e).drop ((padList m.natAbs e).length - e)) := by
    apply String.ext; simp
  rw [h1, h2]
  show _ = _ ++ _ ++ ((".").toUTF8 ++ _)
  rw [ByteArray.append_assoc]

/-- **The split recombines to the right value, at the byte level.** What the
parser computes as `digitsToNat (intPart ++ fracPart)` is exactly `k` — the
zero padding washed out by `padList_value`. -/
theorem padList_bytes_value (k e : Nat) :
    digitsToNat ((String.ofList ((padList k e).take ((padList k e).length - e))).toUTF8.data
      ++ (String.ofList ((padList k e).drop ((padList k e).length - e))).toUTF8.data) = k := by
  have hdig := padList_digits k e
  have hasc : ∀ c ∈ padList k e, c.toNat ≤ 127 := fun c hc => by have := hdig c hc; omega
  have hi : ∀ c ∈ (padList k e).take ((padList k e).length - e), c.toNat ≤ 127 :=
    fun c hc => hasc c (List.mem_of_mem_take hc)
  have hf : ∀ c ∈ (padList k e).drop ((padList k e).length - e), c.toNat ≤ 127 :=
    fun c hc => hasc c (List.mem_of_mem_drop hc)
  have hcat : (String.ofList ((padList k e).take ((padList k e).length - e))).toUTF8.data
      ++ (String.ofList ((padList k e).drop ((padList k e).length - e))).toUTF8.data
      = (String.ofList (padList k e)).toUTF8.data := by
    apply Array.ext'
    rw [Array.toList_append,
        toUTF8_data_ofList_ascii _ hi, toUTF8_data_ofList_ascii _ hf,
        toUTF8_data_ofList_ascii _ hasc, ← List.map_append, List.take_append_drop]
  rw [hcat]
  show digitsToNat (String.ofList (padList k e)).toUTF8.data = k
  rw [digitsToNat_ofList _ (padList_digits k e)]
  exact padList_value k e

/-- **The fraction is exactly `e` bytes** — so the parser's `scale` is the
exponent the printer started from, and the exponent round-trips too. -/
theorem padList_frac_bytes_size (k e : Nat) :
    (String.ofList ((padList k e).drop ((padList k e).length - e))).toUTF8.size = e := by
  have hdig := padList_digits k e
  have hf : ∀ c ∈ (padList k e).drop ((padList k e).length - e), c.toNat ≤ 127 :=
    fun c hc => by have := hdig c (List.mem_of_mem_drop hc); omega
  rw [ofList_bytes_size _ hf]
  exact padList_frac_length k e

/-- The byte after the integer part is `\'.\'`, which is not a digit — so the
greedy `takeWhile` in `intDigits` stops exactly where the printer put the dot. -/
theorem dot_head_getElem? (rest : ByteArray) :
    (ByteArray.mk #[46] ++ rest)[0]? = some (46 : UInt8) := by
  rw [ba_getElem?_append_left _ _ 0 (by show 0 < 1; omega)]
  rfl

theorem dot_not_digit {rest : ByteArray} {x : UInt8}
    (hx : (ByteArray.mk #[46] ++ rest)[0]? = some x) : isDigit x = false := by
  rw [dot_head_getElem? rest] at hx
  have hxe := Option.some.inj hx
  subst hxe
  decide

/-- **`number` runs `printNumber ⟨m, e⟩` for `e ≠ 0`** — the fractional case.

The printer emits `[-] intPart "." fracPart`; the parser reads the sign, the
integer digits, the `some` branch of the fraction optional, and the `none`
branch of the exponent optional, then assembles
`⟨± digitsToNat (intPart ++ fracPart), fracPart.size⟩`.
`padList_bytes_value` identifies the mantissa and `padList_frac_bytes_size` the
exponent, so **both fields round-trip exactly** — the equality is propositional
on `Decimal`, not up to normalisation. -/
theorem runsBefore_number_exp_nonzero (m : Int) (e : Nat) (he : e ≠ 0) :
    RunsBefore number (printNumber ⟨m, e⟩).toUTF8 ⟨m, e⟩ extendsNumber := by
  have hdig := padList_digits m.natAbs e
  have hfdig : ∀ c ∈ (padList m.natAbs e).drop ((padList m.natAbs e).length - e),
      48 ≤ c.toNat ∧ c.toNat ≤ 57 := fun c hc => hdig c (List.mem_of_mem_drop hc)
  have hfne : (padList m.natAbs e).drop ((padList m.natAbs e).length - e) ≠ [] := by
    intro hcon
    have h := padList_frac_length m.natAbs e
    rw [hcon] at h; simp at h; omega
  have hsz := padList_frac_bytes_size m.natAbs e
  have hval := padList_bytes_value m.natAbs e
  have hb := printNumber_frac_bytes m e he
  by_cases hnn : m < 0
  · rw [ite_eq_left hnn] at hb
    have hbytes : ("-".toUTF8)
        ++ ((String.ofList ((padList m.natAbs e).take ((padList m.natAbs e).length - e))).toUTF8
          ++ ((ByteArray.mk #[0x2E]
              ++ (String.ofList ((padList m.natAbs e).drop
                    ((padList m.natAbs e).length - e))).toUTF8)
            ++ ByteArray.empty))
        = (printNumber ⟨m, e⟩).toUTF8 := by
      rw [ba_append_empty, hb, ← ByteArray.append_assoc]
    refine runsBefore_congr hbytes ?_
    refine runsBefore_cast _ ?_
    refine runsBefore_bind (bad1 := fun _ => false) runsBefore_optMinus_neg ?tail
      (fun _ _ => rfl) (fun hz => absurd hz (by
        simp only [ByteArray.size_append]
        have hp := padList_intPart_length_pos m.natAbs e
        have hasc : ∀ c ∈ (padList m.natAbs e).take ((padList m.natAbs e).length - e),
            c.toNat ≤ 127 := fun c hc => by
          have := hdig c (List.mem_of_mem_take hc); omega
        rw [ofList_bytes_size _ hasc]
        omega))
    case tail =>
      refine runsBefore_bind (bad1 := isDigit)
        (runsBefore_intDigits_ofList _ (validInt_padList m.natAbs e he)) ?_
        (fun x hx => by
          rw [ba_getElem?_append_left _ _ 0 (by
                simp only [ByteArray.size_append]
                show 0 < 1 + _; omega),
              dot_head_getElem?] at hx
          have hxe := Option.some.inj hx
          subst hxe
          decide) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.1)
      refine runsBefore_bind (bad1 := isDigit)
        (runsBefore_optFrac_some _ hfdig hfne) ?_
        (fun _ hx => absurd hx (by simp)) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.1)
      refine runsBefore_bind (bad1 := fun b => b == 0x65 || b == 0x45)
        (bs1 := ByteArray.empty) (bs2 := ByteArray.empty)
        runsBefore_optExp_none ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          simp only [Bool.or_eq_false_iff]
          exact ⟨hx.1.2, hx.2⟩)
      -- The `none` branch of the exponent match: a plain `pure` whose mantissa
      -- is the recombined digits and whose exponent is the fraction width.
      refine runsBefore_of_runs ?_
      simp only [Option.map_some, Option.getD_some]
      have hm : -(Int.ofNat (digitsToNat
          ((String.ofList ((padList m.natAbs e).take ((padList m.natAbs e).length - e))).toUTF8.data
            ++ (String.ofList ((padList m.natAbs e).drop
                  ((padList m.natAbs e).length - e))).toUTF8.data))) = m := by
        rw [hval]
        have h2 : (Int.ofNat (-m).natAbs) = -m := Int.natAbs_of_nonneg (by omega)
        rw [Int.natAbs_neg] at h2
        omega
      show Runs (Parser.pure (⟨-(Int.ofNat (digitsToNat _)), _⟩ : Decimal)) _ _
      rw [hm]
      show Runs (Parser.pure (⟨m, ByteArray.size _⟩ : Decimal)) _ _
      rw [hsz]
      exact runs_pure _
  · rw [ite_eq_right hnn] at hb
    have hbytes : ByteArray.empty
        ++ ((String.ofList ((padList m.natAbs e).take ((padList m.natAbs e).length - e))).toUTF8
          ++ ((ByteArray.mk #[0x2E]
              ++ (String.ofList ((padList m.natAbs e).drop
                    ((padList m.natAbs e).length - e))).toUTF8)
            ++ ByteArray.empty))
        = (printNumber ⟨m, e⟩).toUTF8 := by
      rw [ba_append_empty, ba_empty_append, hb]
      show _ = ("").toUTF8 ++ _ ++ _
      rw [show ("").toUTF8 = ByteArray.empty from rfl, ba_empty_append,
          ← ByteArray.append_assoc]
    refine runsBefore_congr hbytes ?_
    refine runsBefore_cast _ ?_
    refine runsBefore_bind (bad1 := (· == 0x2D)) runsBefore_optMinus_nonneg ?tail
      (fun x hx => not_minus_of_isDigit (by
        have hasc : ∀ c ∈ (padList m.natAbs e).take ((padList m.natAbs e).length - e),
            c.toNat ≤ 127 := fun c hc => by
          have := hdig c (List.mem_of_mem_take hc); omega
        have hp : 0 < (String.ofList ((padList m.natAbs e).take
            ((padList m.natAbs e).length - e))).toUTF8.size := by
          rw [ofList_bytes_size _ hasc]
          exact padList_intPart_length_pos m.natAbs e
        have hg : (String.ofList ((padList m.natAbs e).take
            ((padList m.natAbs e).length - e))).toUTF8[0]? = some x := by
          rw [← hx]
          exact (ba_getElem?_append_left _ _ 0 hp).symm
        have heq : (String.ofList ((padList m.natAbs e).take
            ((padList m.natAbs e).length - e))).toUTF8[0]?
            = some ((String.ofList ((padList m.natAbs e).take
                ((padList m.natAbs e).length - e))).toUTF8[0]'hp) := by simp
        rw [heq] at hg
        have hxe := (Option.some.inj hg).symm
        subst hxe
        exact ofList_bytes_isDigit _ (fun c hc =>
          hdig c (List.mem_of_mem_take hc)) 0 hp))
      (fun hz => absurd hz (by
        simp only [ByteArray.size_append]
        have hp := padList_intPart_length_pos m.natAbs e
        have hasc : ∀ c ∈ (padList m.natAbs e).take ((padList m.natAbs e).length - e),
            c.toNat ≤ 127 := fun c hc => by
          have := hdig c (List.mem_of_mem_take hc); omega
        rw [ofList_bytes_size _ hasc]
        omega))
    case tail =>
      refine runsBefore_bind (bad1 := isDigit)
        (runsBefore_intDigits_ofList _ (validInt_padList m.natAbs e he)) ?_
        (fun x hx => by
          rw [ba_getElem?_append_left _ _ 0 (by
                simp only [ByteArray.size_append]
                show 0 < 1 + _; omega),
              dot_head_getElem?] at hx
          have hxe := Option.some.inj hx
          subst hxe
          decide) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.1)
      refine runsBefore_bind (bad1 := isDigit)
        (runsBefore_optFrac_some _ hfdig hfne) ?_
        (fun _ hx => absurd hx (by simp)) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          exact hx.1.1.1)
      refine runsBefore_bind (bad1 := fun b => b == 0x65 || b == 0x45)
        (bs1 := ByteArray.empty) (bs2 := ByteArray.empty)
        runsBefore_optExp_none ?_
        (fun _ hx => by simp at hx) (fun _ x hx => by
          simp only [extendsNumber, Bool.or_eq_false_iff] at hx
          simp only [Bool.or_eq_false_iff]
          exact ⟨hx.1.2, hx.2⟩)
      -- The `none` branch of the exponent match: a plain `pure` whose mantissa
      -- is the recombined digits and whose exponent is the fraction width.
      refine runsBefore_of_runs ?_
      simp only [Option.map_some, Option.getD_some]
      have hm : Int.ofNat (digitsToNat
          ((String.ofList ((padList m.natAbs e).take ((padList m.natAbs e).length - e))).toUTF8.data
            ++ (String.ofList ((padList m.natAbs e).drop
                  ((padList m.natAbs e).length - e))).toUTF8.data)) = m := by
        rw [hval]
        exact Int.natAbs_of_nonneg (Int.not_lt.mp hnn)
      show Runs (Parser.pure (⟨Int.ofNat (digitsToNat _), _⟩ : Decimal)) _ _
      rw [hm]
      show Runs (Parser.pure (⟨m, ByteArray.size _⟩ : Decimal)) _ _
      rw [hsz]
      exact runs_pure _

/-- The `exponent = 0` head fact, proved here so the general lemma below does
not have to import `Integer.lean` (which imports this file). -/
theorem printNumber_int_head_local (m : Int)
    (hpos : 0 < (printNumber ⟨m, 0⟩).toUTF8.size) :
    (printNumber ⟨m, 0⟩).toUTF8[0]'hpos = 0x2D
      ∨ isDigit ((printNumber ⟨m, 0⟩).toUTF8[0]'hpos) = true := by
  have hstr : printNumber ⟨m, 0⟩ = toString m := by simp only [printNumber]; rfl
  have hsplit := toString_int_eq m
  have hmag := toString_size_pos m.natAbs
  by_cases hneg : m < 0
  · left
    have h0 : (printNumber ⟨m, 0⟩).toUTF8[0]? = some 0x2D := by
      rw [hstr, hsplit, ite_eq_left hneg, ba_getElem?_append_left _ _ 0 (by decide)]
      rfl
    exact ba_getElem_of_getElem? h0 hpos
  · right
    obtain ⟨x, hx, hd⟩ : ∃ x, (printNumber ⟨m, 0⟩).toUTF8[0]? = some x ∧ isDigit x = true := by
      refine ⟨(toString m.natAbs).toUTF8[0]'hmag, ?_, ?_⟩
      · rw [hstr, hsplit, ite_eq_right hneg, ba_empty_append]
        simp
      · exact toString_head_isDigit m.natAbs _ (by simp)
    rw [ba_getElem_of_getElem? hx hpos]
    exact hd

/-! ## The general number case

Both branches assembled. `printNumber` dispatches on `exponent == 0`, and each
side is now proved, so the round trip holds for **every** `Decimal`. -/

/-- **`number` runs `printNumber n` for every `n`.** -/
theorem runsBefore_number (n : Decimal) :
    RunsBefore number (printNumber n).toUTF8 n extendsNumber := by
  obtain ⟨m, e⟩ := n
  by_cases he : e = 0
  · subst he; exact runsBefore_number_exp_zero m
  · exact runsBefore_number_exp_nonzero m e he

/-- A printed number is nonempty, in both branches. -/
theorem printNumber_size_pos (n : Decimal) : 0 < (printNumber n).toUTF8.size := by
  obtain ⟨m, e⟩ := n
  by_cases he : e = 0
  · subst he
    have hstr : printNumber ⟨m, 0⟩ = toString m := by simp only [printNumber]; rfl
    rw [hstr, toString_int_eq m, ByteArray.size_append]
    have := toString_size_pos m.natAbs
    omega
  · rw [printNumber_frac_bytes m e he]
    simp only [ByteArray.size_append]
    have hdig := padList_digits m.natAbs e
    have hasc : ∀ c ∈ (padList m.natAbs e).take ((padList m.natAbs e).length - e),
        c.toNat ≤ 127 := fun c hc => by have := hdig c (List.mem_of_mem_take hc); omega
    rw [ofList_bytes_size _ hasc]
    have := padList_intPart_length_pos m.natAbs e
    omega

/-- **The first byte of any printed number is `-` or a digit.** In the
fractional branch the integer part is nonempty (`padList_length_gt`), so its
leading byte is a digit; the sign only prepends `-`. -/
theorem printNumber_head (n : Decimal) (hpos : 0 < (printNumber n).toUTF8.size) :
    (printNumber n).toUTF8[0]'hpos = 0x2D
      ∨ isDigit ((printNumber n).toUTF8[0]'hpos) = true := by
  obtain ⟨m, e⟩ := n
  by_cases he : e = 0
  · subst he; exact printNumber_int_head_local m hpos
  · have hb := printNumber_frac_bytes m e he
    have hdig := padList_digits m.natAbs e
    have hasc : ∀ c ∈ (padList m.natAbs e).take ((padList m.natAbs e).length - e),
        c.toNat ≤ 127 := fun c hc => by have := hdig c (List.mem_of_mem_take hc); omega
    have hip : 0 < (String.ofList ((padList m.natAbs e).take
        ((padList m.natAbs e).length - e))).toUTF8.size := by
      rw [ofList_bytes_size _ hasc]
      exact padList_intPart_length_pos m.natAbs e
    by_cases hneg : m < 0
    · left
      have h0 : (printNumber ⟨m, e⟩).toUTF8[0]? = some 0x2D := by
        rw [hb, ite_eq_left hneg]
        rw [ba_getElem?_append_left _ _ 0 (by
              simp only [ByteArray.size_append]
              show 0 < 1 + _; omega)]
        rw [ba_getElem?_append_left _ _ 0 (by decide)]
        rfl
      exact ba_getElem_of_getElem? h0 hpos
    · right
      obtain ⟨x, hx, hd⟩ : ∃ x, (printNumber ⟨m, e⟩).toUTF8[0]? = some x
          ∧ isDigit x = true := by
        refine ⟨(String.ofList ((padList m.natAbs e).take
          ((padList m.natAbs e).length - e))).toUTF8[0]'hip, ?_, ?_⟩
        · rw [hb, ite_eq_right hneg]
          rw [show ("" : String).toUTF8 = ByteArray.empty from rfl, ba_empty_append]
          rw [ba_getElem?_append_left _ _ 0 hip]
          simp
        · exact ofList_bytes_isDigit _ (fun c hc =>
            hdig c (List.mem_of_mem_take hc)) 0 hip
      rw [ba_getElem_of_getElem? hx hpos]
      exact hd

/-- The first byte of a printed number is not whitespace. -/
theorem printNumber_head_not_ws (n : Decimal)
    (hpos : 0 < (printNumber n).toUTF8.size) :
    isWs ((printNumber n).toUTF8[0]'hpos) = false := by
  rcases printNumber_head n hpos with hz | hd
  · rw [hz]; decide
  · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
    rw [show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl] at hd
    simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc => ?_⟩, fun hc => ?_⟩
    · rw [hc, show (0x20 : UInt8).toNat = 32 from rfl] at hd; omega
    · rw [hc, show (0x09 : UInt8).toNat = 9 from rfl] at hd; omega
    · rw [hc, show (0x0A : UInt8).toNat = 10 from rfl] at hd; omega
    · rw [hc, show (0x0D : UInt8).toNat = 13 from rfl] at hd; omega

/-! ## Axioms

Everything proved in this file is kernel-checked: no `sorry`, and no
`native_decide` (which would move a claim from kernel-checked to
compiler-trusted).

The axiom audit is done by a tool outside this package that computes each
declaration's axioms from the bodies. The `#print axioms` lines that stood here
went when this file became a `module`: inside a module they read Lean's
exported axiom summary, a cache that can under-report (Lean 4.33's
`exportedAxiomsExt` is inexact on cyclic dependencies, so an imported
theorem's `#print axioms` can say it uses none). -/

end Rfc8259
