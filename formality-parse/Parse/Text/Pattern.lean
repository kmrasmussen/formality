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
# `Parse.Text.Pattern` — regular patterns over characters, matched totally

## Why this exists

Lean 4.33 has no regular-expression engine — not in `Init`, `Std` or `Lean`.
The first program that needed one was a port of a housing-listing classifier's
heuristics for social-media posts: ~60 Python regular expressions tuned
against real posts. Re-deriving each one
as a hand-written scanner would produce 60 small parsers that each *merely
happen* to agree with the expression they replace — the exact compromise this
project exists to refuse. So the engine is built once, here, at the lowest
layer, and the heuristics are written as patterns.

## The design, and the two properties that make it worth having

**1. Total, by construction.** No `partial def`. The matcher is a
continuation-passing backtracker (Harper's "proof-directed debugging" shape)
recursing on the pattern, with exactly one non-structural recursion: a `star`
iteration, which is only taken when the body **consumed at least one
character**. So the measure `(pattern size, characters left)` decreases at every
call and the kernel checks it (`termination_by`). The classic divergence —
`(a*)*` on a string that does not match — is not a slow path here; it is a
path that does not exist, because an iteration that consumed nothing is not
iterated.

**2. It means what its semantics says.** `Den p i j` is a declarative meaning
— "the characters `i … j` of the input match `p`" — written as a recursive
proposition with no reference to the matcher. `run_isSome_iff` proves the
matcher finds a match exactly when the semantics admits one:

```
(run s p i k).isSome ↔ ∃ j, Den s p i j ∧ (k j).isSome
```

for every pattern, every start and every continuation. That is soundness and
completeness at once, quantified over all inputs.

## Which match: the backtracking order is Python's, and is NOT proved

`Den` says *which spans match*. A heuristic also needs *which match is
reported* when several do — `re.search` returns the leftmost start and, at that
start, the end its backtracking order reaches first: the earlier alternative
before the later, a greedy quantifier's longest attempt before its shorter.
`run` tries alternatives and iterations in exactly that order, so its first
success is Python's `re` result. That is a statement about agreement with
CPython's `sre` engine — another program — and it is checked differentially
(a differential oracle runs both over real posts), not proved. Stated, not
assumed.

## What is not here

* **Unbounded lookbehind.** Only a single-character class may be looked behind
  (`Assert.notAfter`/`after`), which is every use in the heuristics and what
  Python itself restricts lookbehind toward (fixed width).
* **Backreferences and captures.** A pattern says where a match is; a caller
  that needs a sub-span's value re-reads that span with a typed parser. That is
  deliberate: a capture is a string the caller would then convert by hand.
* **Unicode character properties.** `\w` and `\b` need to know which characters
  are letters, and nothing in this tree carries the Unicode database (see
  `Parse.Text.Fold`). `Cls.word` is exact on Latin-1 (`isWordChar_latin1_is_cpython`) and an approximation
  above it, stated at `isWordChar`.
-/

namespace Parse.Text

/-! ## Character classes -/

/-- A letter or digit outside ASCII, approximately: Latin-1 letters exactly
(`U+00C0`–`U+00FF` minus `×` and `÷`), then whole blocks that are
overwhelmingly letters (Latin Extended through Greek, Cyrillic, … up to the
General Punctuation block at `U+2000`; Hiragana through CJK; Hangul). Symbols,
punctuation and emoji (`U+2000`–`U+303F`, `U+1F000`+) are not letters.

This is the honest limit of what can be said without the Unicode Character
Database: exact where Danish text lives, a documented approximation elsewhere.
Python's `\w` uses the database, so a post in, say, Thai can classify a word
boundary differently; the differential oracle would show it.
`@[expose]`d: part of what a pattern *means* (`Den` is stated through it), not
of how one is matched. -/
@[expose] def isUnicodeLetterApprox (c : Char) : Bool :=
  let n := c.toNat
  -- Latin-1's non-letter "alphanumerics": ª ² ³ µ ¹ º ¼ ½ ¾. Python's `\w` is
  -- `str.isalnum()`, and these are numeric or letters to it. Missing them made
  -- `m²\b` fail on "81 m² …" — see `isWordChar_latin1_is_cpython`.
  [0xAA, 0xB2, 0xB3, 0xB5, 0xB9, 0xBA, 0xBC, 0xBD, 0xBE].contains n
  || (0xC0 ≤ n && n ≤ 0xFF && n != 0xD7 && n != 0xF7)
  || (0x100 ≤ n && n < 0x2000)
  || (0x3040 ≤ n && n < 0xA000)
  || (0xAC00 ≤ n && n < 0xD7A4)

/-- Python's `\w`: letters, digits and the underscore. `@[expose]`d: part of what a pattern *means* (`Den` is stated through it), not
of how one is matched. -/
@[expose] def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || isUnicodeLetterApprox c

/-- The Latin-1 code points (`0x80`–`0xFF`) that CPython 3.13's `re` treats
as `\w`, as printed by `[hex(i) for i in range(0x80, 0x100) if
re.match(r'\w', chr(i))]`. `@[expose]`d: data — CPython's table, the reference
`isWordChar_latin1_is_cpython` is checked against. -/
@[expose] def cpythonLatin1Word : List Nat :=
  [0xaa, 0xb2, 0xb3, 0xb5, 0xb9, 0xba, 0xbc, 0xbd, 0xbe] ++
  ((List.range 0x40).map (· + 0xC0)).filter (fun n => n != 0xD7 && n != 0xF7)

/-- **On Latin-1, `\w` is exactly CPython's.** The module header claimed
"exact on Latin-1" before this was a theorem, and it was false: `²` (U+00B2)
was not a word character, so the heuristics' `m²\b` never matched and every
"81 m²" in a real post lost its size. Found by the differential oracle
against the Python original (8 of 31 real posts).

TheoDD-comment-required: regression theorem added — this one; it fails under
the mutation that drops the `ª ² ³ …` list (checked). -/
theorem isWordChar_latin1_is_cpython :
    ∀ n, n < 0x80 → (isWordChar (Char.ofNat (0x80 + n)) = true ↔ (0x80 + n) ∈ cpythonLatin1Word) := by
  decide

/-- Python's `\s`: ASCII whitespace, plus the separators a pasted post carries
(no-break space `U+00A0`, the `U+2000`–`U+200A` spaces, line/paragraph
separators, narrow and medium spaces, ideographic space).
`@[expose]`d: part of what a pattern *means* (`Den` is stated through it), not
of how one is matched. -/
@[expose] def isSpaceChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x20 || (0x09 ≤ n && n ≤ 0x0D) || n == 0x1C || n == 0x1D || n == 0x1E || n == 0x1F
  || n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A)
  || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- A set of characters. Data rather than a function, so a pattern can be
compared, printed, and embedded in compiled code by the `rx%` elaborator. -/
inductive Cls where
  /-- Any character except a newline — Python's `.` without `re.S`. -/
  | dot
  | char (c : Char)
  | range (lo hi : Char)
  /-- `\d`: an ASCII digit. -/
  | digit
  /-- `\w`: see `isWordChar`. -/
  | word
  /-- `\s`: see `isSpaceChar`. -/
  | space
  | union (a b : Cls)
  | compl (a : Cls)
  deriving Repr, DecidableEq, Inhabited

/-- Membership. `@[expose]`d: part of what a pattern *means* (`Den` is stated through it), not
of how one is matched. -/
@[expose] def Cls.test : Cls → Char → Bool
  | .dot, c => c != '\n'
  | .char d, c => c == d
  | .range lo hi, c => lo ≤ c && c ≤ hi
  | .digit, c => c.isDigit
  | .word, c => isWordChar c
  | .space, c => isSpaceChar c
  | .union a b, c => a.test c || b.test c
  | .compl a, c => !a.test c

/-! ## Assertions — zero-width tests at a position -/

/-- The character before position `i`, if any. `@[expose]`d: part of what a pattern *means* (`Den` is stated through it), not
of how one is matched. -/
@[expose] def charBefore (s : Array Char) (i : Nat) : Option Char :=
  if i = 0 then none else s[i - 1]?

/-- A zero-width test of the input at a position. -/
inductive Assert where
  /-- `\b`: a word character on exactly one side. The edges of the input count
  as non-word, as in Python. -/
  | wordBoundary
  /-- `\B`. -/
  | notWordBoundary
  /-- `(?<![…])`: the previous character is NOT in the class (or there is none). -/
  | notAfter (c : Cls)
  /-- `(?<=[…])`: there is a previous character and it IS in the class. -/
  | after (c : Cls)
  /-- `^` (without `re.M`): the start of the input. -/
  | start
  /-- `$` (without `re.M`): the end of the input, or just before a newline
  that ends it — Python's `$` ("matches at the end of the string or just
  before the newline at the end of the string"). Until 2026-11-17 only the
  end, which is Python's `\Z`. -/
  | finish
  deriving Repr, DecidableEq, Inhabited

/-- Does the assertion hold at `i`? `@[expose]`d: part of what a pattern *means* (`Den` is stated through it), not
of how one is matched. -/
@[expose] def Assert.holds (s : Array Char) (i : Nat) : Assert → Bool
  | .wordBoundary =>
      ((charBefore s i).map isWordChar).getD false != (s[i]?.map isWordChar).getD false
  | .notWordBoundary =>
      ((charBefore s i).map isWordChar).getD false == (s[i]?.map isWordChar).getD false
  | .notAfter c => !((charBefore s i).map c.test).getD false
  | .after c => ((charBefore s i).map c.test).getD false
  | .start => i == 0
  | .finish => i == s.size || (i + 1 == s.size && s[i]? == some '\n')

/-- **Regression theorem: `$` is Python's** — it holds at the
end and just before a final newline, and not before a newline that does not
end the input. -/
theorem finish_python :
    Assert.holds #['a', '\n'] 2 .finish = true ∧ Assert.holds #['a', '\n'] 1 .finish = true ∧
      Assert.holds #['a', '\n', 'b'] 1 .finish = false ∧ Assert.holds #['a'] 0 .finish = false := by
  decide

/-! ## Patterns -/

/-- A regular pattern with lookaround.

`star p greedy` is the only repetition; `+`, `?` and `{m,n}` are sugar over
`seq`, `alt` and `star` (`Pat.plus`, `Pat.opt`, `Pat.repeat`), so the matcher
and its proof have one loop to account for. -/
inductive Pat where
  /-- Matches the empty string. -/
  | empty
  /-- One character from a class. -/
  | cls (c : Cls)
  | seq (p q : Pat)
  /-- Left first: Python's `|` tries the left alternative before the right. -/
  | alt (p q : Pat)
  /-- Zero or more `p`. Greedy (`*`) tries one more iteration before stopping;
  lazy (`*?`) the reverse. An iteration that consumes nothing is not taken. -/
  | star (p : Pat) (greedy : Bool)
  | assert (a : Assert)
  /-- Lookahead: `(?=p)` when `positive`, `(?!p)` otherwise. Zero-width. -/
  | look (positive : Bool) (p : Pat)
  deriving Repr, DecidableEq, Inhabited

namespace Pat

/-- A literal string. -/
def lit (s : String) : Pat := s.toList.foldr (fun c p => .seq (.cls (.char c)) p) .empty

/-- `p?` (greedy: try `p` first) or `p??` (lazy). -/
def opt (p : Pat) (greedy : Bool := true) : Pat := if greedy then .alt p .empty else .alt .empty p

/-- `p+`. -/
def plus (p : Pat) (greedy : Bool := true) : Pat := .seq p (.star p greedy)

/-- Up to `n` further optional copies, nested so that greedy order tries the
longest first: `(p(p(p)?)?)?`. -/
def upTo (p : Pat) (greedy : Bool) : Nat → Pat
  | 0 => .empty
  | n + 1 => opt (.seq p (upTo p greedy n)) greedy

/-- `n` copies of `p` in sequence. -/
def times (p : Pat) : Nat → Pat
  | 0 => .empty
  | n + 1 => .seq p (times p n)

/-- `p{lo,hi}` (`hi = none` for `p{lo,}`). -/
def «repeat» (p : Pat) (lo : Nat) (hi : Option Nat) (greedy : Bool := true) : Pat :=
  match hi with
  | some h => .seq (times p lo) (upTo p greedy (h - lo))
  | none => .seq (times p lo) (.star p greedy)

end Pat

/-! ## The matcher -/

/-- **The matcher.** Try to match `p` at position `i` of `s`; on success at end
`j`, hand `j` to the continuation `k`, and backtrack into `p` if `k` declines.

The result is the continuation's first success in Python's backtracking order.
With `k := some` it is the end of the match `re.match` would report at `i`. -/
def run (s : Array Char) : Pat → Nat → (Nat → Option Nat) → Option Nat
  | .empty, i, k => k i
  | .cls c, i, k => if h : i < s.size then (if c.test s[i] then k (i + 1) else none) else none
  | .seq p q, i, k => run s p i (fun j => run s q j k)
  | .alt p q, i, k => (run s p i k).orElse (fun _ => run s q i k)
  | .star p g, i, k =>
      let more := run s p i (fun j =>
        if h : i < j ∧ j ≤ s.size then run s (.star p g) j k else none)
      if g then more.orElse (fun _ => k i) else (k i).orElse (fun _ => more)
  | .assert a, i, k => if a.holds s i then k i else none
  | .look pos p, i, k => if (run s p i some).isSome == pos then k i else none
termination_by p i => (sizeOf p, s.size - i)

/-! ## The semantics -/

/-- Zero or more steps of `R`, each strictly advancing and staying within the
input. Star's meaning, with the same progress condition the matcher imposes —
which does not change the language: a step that consumed nothing returns to the
same position, so dropping it changes no `(i, j)` pair. -/
inductive StarRel (R : Nat → Nat → Prop) (n : Nat) : Nat → Nat → Prop where
  | refl (i : Nat) : StarRel R n i i
  | step {i m j : Nat} : R i m → i < m → m ≤ n → StarRel R n m j → StarRel R n i j

/-- **What a pattern means**: `Den s p i j` holds when characters `i … j` of `s`
match `p`. Declarative — it mentions no backtracking and no continuation.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Den (s : Array Char) : Pat → Nat → Nat → Prop
  | .empty, i, j => j = i
  | .cls c, i, j => ∃ h : i < s.size, c.test s[i] = true ∧ j = i + 1
  | .seq p q, i, j => ∃ m, Den s p i m ∧ Den s q m j
  | .alt p q, i, j => Den s p i j ∨ Den s q i j
  | .star p _, i, j => StarRel (Den s p) s.size i j
  | .assert a, i, j => j = i ∧ a.holds s i = true
  | .look pos p, i, j => j = i ∧ ((∃ m, Den s p i m) ↔ pos = true)

theorem StarRel.inv {R : Nat → Nat → Prop} {n i j : Nat} :
    StarRel R n i j ↔ j = i ∨ ∃ m, R i m ∧ i < m ∧ m ≤ n ∧ StarRel R n m j := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hr hlt hle hrest => exact Or.inr ⟨_, hr, hlt, hle, hrest⟩
  · rintro (rfl | ⟨m, hr, hlt, hle, hrest⟩)
    · exact .refl _
    · exact .step hr hlt hle hrest

private theorem orElse_isSome {a : Option Nat} {b : Unit → Option Nat} :
    (a.orElse b).isSome = true ↔ a.isSome = true ∨ (b ()).isSome = true := by
  cases a <;> simp [Option.orElse]

/-- **The matcher is sound and complete for the semantics.** For every pattern,
input, start and continuation: the matcher succeeds exactly when some span the
semantics admits is one the continuation accepts.

Quantified over every continuation, so it covers how `run` is actually used —
inside a sequence, where the continuation is the rest of the pattern — and not
only the top-level `k := some`. -/
theorem run_isSome_iff (s : Array Char) (p : Pat) (i : Nat) (k : Nat → Option Nat) :
    (run s p i k).isSome = true ↔ ∃ j, Den s p i j ∧ (k j).isSome = true := by
  induction p, i, k using run.induct s with
  | case1 i k => simp [run.eq_1, Den]
  | case2 c i k h ht => rw [run.eq_2]; simp [h, ht, Den]
  | case3 c i k h ht => rw [run.eq_2]; simp [h, ht, Den]
  | case4 c i k h => rw [run.eq_2]; simp [h, Den]
  | case5 p q i k ihq ihp =>
      rw [run.eq_3, ihp]
      simp only [Den]
      constructor
      · rintro ⟨m, hm, hq⟩
        obtain ⟨j, hj, hk⟩ := (ihq m).mp hq
        exact ⟨j, ⟨m, hm, hj⟩, hk⟩
      · rintro ⟨j, ⟨m, hm, hj⟩, hk⟩
        exact ⟨m, hm, (ihq m).mpr ⟨j, hj, hk⟩⟩
  | case6 p q i k ihp ihq =>
      rw [run.eq_4, orElse_isSome, ihp, ihq]
      simp only [Den]
      constructor
      · rintro (⟨j, hj, hk⟩ | ⟨j, hj, hk⟩)
        · exact ⟨j, Or.inl hj, hk⟩
        · exact ⟨j, Or.inr hj, hk⟩
      · rintro ⟨j, hj | hj, hk⟩
        · exact Or.inl ⟨j, hj, hk⟩
        · exact Or.inr ⟨j, hj, hk⟩
  | case7 p i k ihstar ihp =>
      rw [star_isSome_iff s p true i k ihstar ihp, run.eq_5]
      simp only [ite_true, orElse_isSome]
      exact Or.comm
  | case8 p g i k hg ihstar ihp =>
      rw [star_isSome_iff s p g i k ihstar ihp, run.eq_5]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, orElse_isSome]
  | case9 a i k ha => rw [run.eq_6]; simp [ha, Den]
  | case10 a i k ha => rw [run.eq_6]; simp [ha, Den]
  | case11 pos p i k hc ih =>
      rw [run.eq_7, ite_eq_left hc]
      have hl : (run s p i some).isSome = true ↔ ∃ m, Den s p i m := by rw [ih]; simp
      have hpos : (run s p i some).isSome = pos := by simpa using hc
      simp only [Den]
      constructor
      · intro hk
        refine ⟨i, ⟨rfl, ?_⟩, hk⟩
        rw [← hl, hpos]
      · rintro ⟨j, ⟨rfl, _⟩, hk⟩; exact hk
  | case12 pos p i k hc ih =>
      rw [run.eq_7, ite_eq_right hc]
      have hl : (run s p i some).isSome = true ↔ ∃ m, Den s p i m := by rw [ih]; simp
      simp only [Den, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj _
      apply hc
      obtain ⟨_, hiff⟩ := hj
      rw [← hl] at hiff
      cases hp : pos <;> cases hr : (run s p i some).isSome <;> simp_all
where
  /-- The star case, factored out: both orders reduce to "stop here, or take an
  advancing iteration and continue". -/
  star_isSome_iff (s : Array Char) (p : Pat) (g : Bool) (i : Nat) (k : Nat → Option Nat)
      (ihstar : ∀ j, i < j ∧ j ≤ s.size →
        ((run s (.star p g) j k).isSome = true ↔ ∃ j', Den s (.star p g) j j' ∧ (k j').isSome = true))
      (ihp : (run s p i (fun j => if h : i < j ∧ j ≤ s.size then run s (.star p g) j k else none)).isSome = true
        ↔ ∃ j, Den s p i j ∧
            ((fun j => if h : i < j ∧ j ≤ s.size then run s (.star p g) j k else none) j).isSome = true) :
      (∃ j, Den s (.star p g) i j ∧ (k j).isSome = true)
      ↔ (k i).isSome = true ∨
        (run s p i (fun j => if h : i < j ∧ j ≤ s.size then run s (.star p g) j k else none)).isSome = true := by
    rw [ihp]
    simp only [Den]
    constructor
    · rintro ⟨j, hj, hk⟩
      rcases StarRel.inv.mp hj with rfl | ⟨m, hm, hlt, hle, hrest⟩
      · exact Or.inl hk
      · refine Or.inr ⟨m, hm, ?_⟩
        rw [dite_eq_left ⟨hlt, hle⟩]
        exact (ihstar m ⟨hlt, hle⟩).mpr ⟨j, hrest, hk⟩
    · rintro (hk | ⟨m, hm, hk⟩)
      · exact ⟨i, .refl i, hk⟩
      · by_cases hc : i < m ∧ m ≤ s.size
        · rw [dite_eq_left hc] at hk
          obtain ⟨j, hj, hkj⟩ := (ihstar m hc).mp hk
          exact ⟨j, .step hm hc.1 hc.2 hj, hkj⟩
        · rw [dite_eq_right hc] at hk; simp at hk

/-- With a continuation that only ever returns what it is given (`some`), the
end `run` reports is an end the semantics admits — the reported span is real,
not merely "some span exists". -/
theorem run_some_den (s : Array Char) (p : Pat) (i : Nat) (k : Nat → Option Nat) (r : Nat)
    (h : run s p i k = some r) : ∃ j, Den s p i j ∧ k j = some r := by
  induction p, i, k using run.induct s generalizing r with
  | case1 i k => exact ⟨i, rfl, by simpa [run.eq_1] using h⟩
  | case2 c i k hi ht => rw [run.eq_2] at h; simp [hi, ht] at h; exact ⟨i + 1, ⟨hi, ht, rfl⟩, h⟩
  | case3 c i k hi ht => rw [run.eq_2] at h; simp [hi, ht] at h
  | case4 c i k hi => rw [run.eq_2] at h; simp [hi] at h
  | case5 p q i k ihq ihp =>
      rw [run.eq_3] at h
      obtain ⟨m, hm, hq⟩ := ihp r h
      obtain ⟨j, hj, hk⟩ := ihq m r hq
      exact ⟨j, ⟨m, hm, hj⟩, hk⟩
  | case6 p q i k ihp ihq =>
      rw [run.eq_4] at h
      cases hp : run s p i k with
      | some r' =>
        rw [hp] at h; simp [Option.orElse] at h; subst h
        obtain ⟨j, hj, hk⟩ := ihp r' hp
        exact ⟨j, Or.inl hj, hk⟩
      | none =>
        rw [hp] at h; simp [Option.orElse] at h
        obtain ⟨j, hj, hk⟩ := ihq r h
        exact ⟨j, Or.inr hj, hk⟩
  | case7 p i k ihstar ihp =>
      rw [run.eq_5] at h
      simp only [ite_true] at h
      cases hm : run s p i (fun j => if h : i < j ∧ j ≤ s.size then run s (.star p true) j k else none) with
      | some r' =>
        rw [hm] at h; simp [Option.orElse] at h; subst h
        obtain ⟨m, hm', hk⟩ := ihp r' hm
        dsimp only at hk
        by_cases hc : i < m ∧ m ≤ s.size
        · rw [dite_eq_left hc] at hk
          obtain ⟨j, hj, hkj⟩ := ihstar m hc r' hk
          exact ⟨j, .step hm' hc.1 hc.2 hj, hkj⟩
        · rw [dite_eq_right hc] at hk; cases hk
      | none =>
        rw [hm] at h; simp [Option.orElse] at h
        exact ⟨i, .refl i, h⟩
  | case8 p g i k hg ihstar ihp =>
      have hg' : g = false := by simpa using hg
      subst hg'
      rw [run.eq_5] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hk0 : k i with
      | some r' =>
        rw [hk0] at h; simp [Option.orElse] at h; subst h
        exact ⟨i, .refl i, hk0⟩
      | none =>
        rw [hk0] at h; simp [Option.orElse] at h
        obtain ⟨m, hm', hk⟩ := ihp r h
        dsimp only at hk
        by_cases hc : i < m ∧ m ≤ s.size
        · rw [dite_eq_left hc] at hk
          obtain ⟨j, hj, hkj⟩ := ihstar m hc r hk
          exact ⟨j, .step hm' hc.1 hc.2 hj, hkj⟩
        · rw [dite_eq_right hc] at hk; cases hk
  | case9 a i k ha => rw [run.eq_6] at h; simp [ha] at h; exact ⟨i, ⟨rfl, ha⟩, h⟩
  | case10 a i k ha => rw [run.eq_6] at h; simp [ha] at h
  | case11 pos p i k hc _ =>
      rw [run.eq_7, ite_eq_left hc] at h
      refine ⟨i, ⟨rfl, ?_⟩, h⟩
      have hl : (run s p i some).isSome = true ↔ ∃ m, Den s p i m := by
        rw [run_isSome_iff]; simp
      have hpos : (run s p i some).isSome = pos := by simpa using hc
      rw [← hl, hpos]
  | case12 pos p i k hc _ => rw [run.eq_7, ite_eq_right hc] at h; cases h

/-! ## Searching -/

/-- The first match starting at or after `from`: `(start, end)`, leftmost start
first and, at that start, the end `run` reaches first — Python's `re.search`
with `pos = from`. Bounded by the input's length, so total by structural
recursion on the fuel. -/
def searchFrom (s : Array Char) (p : Pat) (start : Nat) : Option (Nat × Nat) :=
  go start (s.size + 1 - start)
where
  go (i : Nat) : Nat → Option (Nat × Nat)
    | 0 => none
    | fuel + 1 =>
      match run s p i some with
      | some j => some (i, j)
      | none => go (i + 1) fuel

/-- Python's `re.search`: the first match anywhere. -/
def search (s : Array Char) (p : Pat) : Option (Nat × Nat) := searchFrom s p 0

/-- Does `p` occur anywhere in `s`? -/
def occurs (s : Array Char) (p : Pat) : Bool := (search s p).isSome

/-- Python's `re.finditer`: successive non-overlapping matches, each search
resuming where the last match ended (one past it, for an empty match). -/
def findAll (s : Array Char) (p : Pat) : List (Nat × Nat) :=
  go 0 (s.size + 1)
where
  go (i : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | fuel + 1 =>
      match searchFrom s p i with
      | none => []
      | some (a, b) => (a, b) :: go (if b > a then b else b + 1) fuel

/-- Python's `re.match` at a position: a match that STARTS at `i`. -/
def matchAt (s : Array Char) (p : Pat) (i : Nat) : Option Nat := run s p i some

/-- **`search` reports only real matches**: the span it returns is one the
semantics admits. The search order (leftmost, then backtracking priority) is
Python's by construction and checked differentially; this is the part that is
proved. -/
theorem searchFrom_sound (s : Array Char) (p : Pat) (start a b : Nat)
    (h : searchFrom s p start = some (a, b)) : Den s p a b := by
  unfold searchFrom at h
  suffices ∀ fuel i, searchFrom.go s p i fuel = some (a, b) → Den s p a b from this _ _ h
  intro fuel
  induction fuel with
  | zero => intro i h; simp [searchFrom.go] at h
  | succ n ih =>
    intro i h
    unfold searchFrom.go at h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨j', hj', hk⟩ := run_some_den s p a some b hj
      cases hk
      exact hj'
    · exact ih _ h

/-- Every span `findAll` reports is a real match. -/
theorem findAll_sound (s : Array Char) (p : Pat) :
    ∀ ab ∈ findAll s p, Den s p ab.1 ab.2 := by
  unfold findAll
  suffices ∀ fuel i, ∀ ab ∈ findAll.go s p i fuel, Den s p ab.1 ab.2 from this _ _
  intro fuel
  induction fuel with
  | zero => intro i ab h; simp [findAll.go] at h
  | succ n ih =>
    intro i ab h
    unfold findAll.go at h
    split at h
    · simp at h
    · rename_i a b hs
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact searchFrom_sound s p i a b hs
      · exact ih _ ab h

end Parse.Text
