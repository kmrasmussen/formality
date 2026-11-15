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
# `Parse.Text.Fold` — case folding that knows `Æ` is `æ`

## The defect this exists for

**Lean 4.33's `Char.toLower` and `String.toLower` are ASCII-only.** Measured,
not assumed:

```
#eval "VÆRELSE ØSTERBRO Å".toLower   -- "vÆrelse Østerbro Å"
```

`Init/Data/Char/Basic.lean:156` maps `A`–`Z` and returns every other character
unchanged, and nothing in `Init`, `Std` or `Lean` carries Unicode case data (no
`CaseFolding.txt`, no `UnicodeData.txt`; grepped across the toolchain source on
2026-10-11).

That is invisible in English and fatal in Danish. A keyword matcher that
lower-cases its input with `String.toLower` and then looks for `"værelse"`
finds it in `"Værelse udlejes"` and **silently misses it** in `"VÆRELSE
UDLEJES"` — a shouted title, which is exactly how housing posts announce
themselves. The miss is in the permissive direction: no error, the post is just
classified as something else. Python's `re.I`, which the Facebook-post parser
this was written for is ported from, folds `Æ` correctly, so the two
implementations would disagree on precisely the posts that matter most.

## What this covers, and what it does not

`foldChar` lower-cases **Basic Latin and the Latin-1 Supplement**: `A`–`Z`, and
`U+00C0`–`U+00DE` except `×` (`U+00D7`), each of which has its lowercase form
exactly `0x20` above it. That is every letter Danish, Norwegian, Swedish,
German, French, Spanish and Portuguese write, and it is the whole of the claim.

Outside that range it is the identity — stated as a theorem
(`foldChar_of_ge`), so nobody can read more into it. Full Unicode case folding
(Greek, Cyrillic, Latin Extended-A's irregular pairs, `ẞ`) needs the Unicode
Character Database's tables, which nothing in this tree has. When a consumer
needs them, the honest fix is a generated table module here, with the same
theorems quantified over it — not a second hand-written range in an app.
-/

namespace Parse.Text

/-- Is the code point `n` an uppercase letter this module folds? `A`–`Z`
(`0x41`–`0x5A`), or a Latin-1 Supplement capital (`À`–`Þ`, `0xC0`–`0xDE`,
skipping the multiplication sign `×` at `0xD7`). Stated on the code point so
every fact about it is arithmetic. -/
def isFoldableUpperNat (n : Nat) : Bool :=
  (0x41 ≤ n && n ≤ 0x5A) || (0xC0 ≤ n && n ≤ 0xDE && n != 0xD7)

/-- Is `c` an uppercase letter this module folds? -/
def isFoldableUpper (c : Char) : Bool := isFoldableUpperNat c.toNat

/-- Lower-case one character: ASCII and Latin-1 Supplement capitals map to their
lowercase forms (`+0x20` in both blocks); everything else is unchanged. -/
def foldChar (c : Char) : Char :=
  if isFoldableUpper c then Char.ofNat (c.toNat + 0x20) else c

/-- Lower-case a character list by `foldChar`. The list form is what proofs and
`decide` work with; `fold` is the same map over a `String`. -/
def foldChars (cs : List Char) : List Char := cs.map foldChar

/-- Lower-case a string by `foldChar`. -/
def fold (s : String) : String := String.ofList (foldChars s.toList)

/-! ## What it does -/

/-- **Danish, which is what `String.toLower` gets wrong.** -/
theorem foldChar_danish :
    foldChar 'Æ' = 'æ' ∧ foldChar 'Ø' = 'ø' ∧ foldChar 'Å' = 'å' := by decide

/-- The rest of the Latin-1 capitals a European post uses, by sample. -/
theorem foldChar_latin1_samples :
    foldChar 'É' = 'é' ∧ foldChar 'Ü' = 'ü' ∧ foldChar 'Ñ' = 'ñ' ∧ foldChar 'Þ' = 'þ'
      ∧ foldChar 'À' = 'à' := by decide

/-- `×` is in the middle of the capitals and is not a letter; it stays. Mutation
checked: dropping the `!= 0xD7` test maps it to `÷`. -/
theorem foldChar_times : foldChar '×' = '×' := by decide

/-- And `Char.toLower` really does miss them — the counterexample, kept as a
theorem so the reason for this module cannot silently stop being true. If a
future Lean folds `Æ`, this fails and the module can be retired. -/
theorem toLower_misses_danish :
    'Æ'.toLower = 'Æ' ∧ 'Ø'.toLower = 'Ø' ∧ 'Å'.toLower = 'Å' := by
  decide

set_option maxRecDepth 8192 in
/-- The 256 code points of Basic Latin and Latin-1, checked one by one: below
`0x80` folding agrees with `Char.toLower`, and folding is idempotent. A finite
statement, so the kernel decides it rather than a proof arguing it. -/
private theorem latin1_table :
    ∀ n, n < 256 →
      (n < 128 → foldChar (Char.ofNat n) = (Char.ofNat n).toLower) ∧
      foldChar (foldChar (Char.ofNat n)) = foldChar (Char.ofNat n) := by
  decide

/-- **On ASCII, `foldChar` IS `Char.toLower`.** So switching a caller from
`toLower` to `foldChar` changes nothing for English text: the only characters
whose treatment changes are the ones `toLower` got wrong. -/
theorem foldChar_ascii (c : Char) (h : c.toNat < 128) : foldChar c = c.toLower := by
  have := (latin1_table c.toNat (by omega)).1 h
  rwa [Char.ofNat_toNat] at this

/-- **Outside Basic Latin and Latin-1, it is the identity** — the honest
statement of its scope. -/
theorem foldChar_of_ge (c : Char) (h : 0x100 ≤ c.toNat) : foldChar c = c := by
  have : isFoldableUpper c = false := by
    simp only [isFoldableUpper, isFoldableUpperNat, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [foldChar, this]

/-- **Folding twice is folding once.** What makes it safe to fold an input that
may already have been folded (a stored, normalised text), and what a keyword
list written in lowercase relies on: a lowercase pattern is its own fold. -/
theorem foldChar_idem (c : Char) : foldChar (foldChar c) = foldChar c := by
  by_cases h : c.toNat < 256
  · have := (latin1_table c.toNat h).2
    rwa [Char.ofNat_toNat] at this
  · rw [foldChar_of_ge c (by omega), foldChar_of_ge c (by omega)]

/-- The same, for character lists. -/
theorem foldChars_idem (cs : List Char) : foldChars (foldChars cs) = foldChars cs := by
  simp [foldChars, List.map_map, Function.comp_def, foldChar_idem]

/-- And for strings. -/
theorem fold_idem (s : String) : fold (fold s) = fold s := by
  simp [fold, String.toList_ofList, foldChars_idem]

/-- A worked example, over characters. -/
example : foldChars "VÆRELSE PÅ ØSTERBRO".toList = "værelse på østerbro".toList := by decide

end Parse.Text
