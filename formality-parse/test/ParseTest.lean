-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
import Parse.Text.RegexElab
public import Parse.Text.Fold
public import Parse.Text.Pattern

public section

open Parse Check

/-! # The test suite

Behavioural coverage for every module, complementing the `#guard` vectors
compiled into the modules themselves. Both are compiler-checked (a `#guard`
runs compiled code; kernel-checked vectors are theorems); the difference is that these can report *why* a
case failed and can assert the rejection *position*, which is what stops a test
passing for the wrong reason.

The JSON suites left with formality-rfc8259 (`rfc8259test`, slice S1 of the
parse split, FP-q4qxw1zn); the query-codec and `text/event-stream` suites with
formality-url and formality-event-stream (S4, S5, FP-tgrhhk4z).
-/

/-! ## `Parse.Text` — patterns, against CPython's `re` as the oracle

Every expected span below was produced by CPython 3.13's `re.finditer(p, s,
re.I)` on the same pattern and string (the command is in
`formality-parse/NOTES.md`, "Parse.Text"). They pin what `run_isSome_iff`
cannot: WHICH match is reported — leftmost start, then Python's backtracking
priority (lazy before greedy, left alternative first) — and the empty-match
stepping of `finditer`. -/

def folded (s : String) : Array Char := (Parse.Text.foldChars s.toList).toArray

def spans (p : Parse.Text.Pat) (s : String) : String :=
  toString (Parse.Text.findAll (folded s) p)

def textSuite : CheckM Unit := do
  checkEq "text: alternation, \\b, case fold of UDLEJES"
    (spans (rx% "udlejes|til\\s+leje|for\\s+rent|\\bledig\\b|available\\s+(?:from|now|for|immediately|\\d)")
      "Værelse UDLEJES nu, ledig fra 1/11. Available from now")
    "[(8, 15), (20, 25), (36, 50)]"
  checkEq "text: negative lookahead forces Python's backtrack into måneders?"
    (spans (rx% "(?:depositum|deposit)\\s*(?:of|på|:)?\\s*(\\d|tre|three)\\s*(?:måneders?|months?)(?!\\s*(?:husleje\\s+)?forud)")
      "Depositum 3 måneders forud")
    "[(0, 19)]"
  checkEq "text: lazy bounded repetition" (spans (rx% "a{1,3}?b") "xaaab") "[(1, 5)]"
  checkEq "text: greedy bounded repetition, then resume" (spans (rx% "a{1,3}") "aaaaa") "[(0, 3), (3, 5)]"
  checkEq "text: single-character lookbehind" (spans (rx% "(?<![\\d.,])\\d{4}") "12.3456 7890") "[(8, 12)]"
  checkEq "text: word boundary inside a word does not hold" (spans (rx% "\\bel\\b") "Hotel el og vand") "[(6, 8)]"
  checkEq "text: [A-ZÆØÅ] under re.I matches a folded Å"
    (spans (rx% "[A-ZÆØÅ][a-zæøå]+,") "i am ÅSE, hi") "[(5, 9)]"
  checkEq "text: empty matches step one past themselves, as finditer does"
    (spans (rx% "x*") "abc") "[(0, 0), (1, 1), (2, 2), (3, 3)]"
  checkEq "text: left alternative first, then the optional greedy"
    (spans (rx% "(?:ab|a)(?:bc|c)?") "abc") "[(0, 3)]"
  checkEq "text: the LEFT alternative wins even when the right is longer"
    (spans (rx% "(?:a|ab)c?") "abc") "[(0, 1)]"
  checkEq "text: greedy star takes the longest, then an empty match may follow"
    (spans (rx% "a*") "aab") "[(0, 2), (2, 2), (3, 3)]"
  checkEq "text: lazy star extends only as far as the continuation needs"
    (spans (rx% "a*?b") "aab") "[(0, 3)]"

/-- The whole suite, through the shared harness.

Until 2026-10-11 this ran each section through `ParseHarness.run`, which
printed `  RFC 8259 (JSON): N checks passed` per section and no total. The CI
gate grepped for `N passed` and found none, so it reported `parsetest ?` — a
suite with a hundred-odd assertions, and the gate could not tell it from one
with none. `Check.main` reports the total to the gate as a typed
`Check.Outcome`, and runs the same negative control `ParseHarness` contributed
to `Check` in the first place. -/
def main : IO UInt32 :=
  Check.main "formality-parse"
    [ ("Parse.Text (patterns vs CPython re)", textSuite) ]
