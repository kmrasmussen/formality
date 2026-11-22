-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Text.Fold
public import Parse.Text.Pattern
-- `import all`: the regression theorems below are the kernel evaluating
-- `foldChar` and the reader on closed input, which needs their bodies.
import all Parse.Text.Fold
import all Parse.Text.Pattern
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
# `Parse.Text.Regex` — Python regular-expression syntax, read into a `Pat`

The heuristics this was written for are Python regular expressions, tuned on
real posts. Porting them by hand-translating each into `Pat` constructors would
put a human transcription between the reference and the port — sixty chances
to drop a `\b` or swap a lazy quantifier for a greedy one, each invisible until
the differential oracle happens to hit it. So the port pastes the expression
**verbatim** and this module reads it; `rx%` (in `Parse.Text.RegexElab`) runs
the reader at ELABORATION time, so a malformed or unsupported expression is a
compile error naming the construct, never a runtime failure.

## The subset, and what is refused

Supported: literals, `.`, `\d \w \s \D \W \S \b \B \n \t \r`, escaped
punctuation, classes `[…]` with ranges, negation and escapes, groups `(…)`,
`(?:…)`, `(?P<name>…)` (the name an ASCII identifier, as Python requires
an identifier; names are dropped — see `Parse.Text.Pattern`, no captures), lookahead `(?=…)` `(?!…)`, single-character lookbehind `(?<=…)`
`(?<!…)`, quantifiers `* + ? {n} {n,} {n,m}` each optionally lazy, `|`, and
the anchors `^ $`.

Refused, with a message: backreferences, multi-character lookbehind, inline
flags, possessive quantifiers, conditionals, a group name that is empty or
not an ASCII identifier, and a `{n,m}` whose upper bound exceeds `maxRepeat`
(bounded repetition is unrolled, so its size is real).

## Case-insensitivity is a property of the INPUT here

Python's `re.I` compares case-insensitively. Here the caller folds the input
once (`Parse.Text.foldChars`) and the reader folds the pattern
(`ignoreCase := true`): literals through `foldChar`, ranges through
`foldRange` (the image of the range under `foldChar`), so `[A-ZÆØÅ]` becomes
`[a-zæøå]` (with the capitals kept, which folded input never holds). Folding is length-preserving, so a position in
the folded input is the same position in the original — which is what lets a
caller report spans of the text the person wrote.
-/

namespace Parse.Text.Regex

open Parse.Text

/-- The largest `m` accepted in `{n,m}`: repetition is unrolled into nested
alternatives, so a large bound is a large pattern. The heuristics use at most
`{0,120}`. -/
def maxRepeat : Nat := 200

/-- The capitals `foldChar` lowers, as code-point intervals: `A-Z`, `À-Ö`,
`Ø-Þ` (`isFoldableUpperNat`; `×`, U+00D7, is not a letter and is skipped). -/
def upperBlocks : List (Nat × Nat) := [(0x41, 0x5A), (0xC0, 0xD6), (0xD8, 0xDE)]

/-- A range read case-insensitively, against FOLDED input: the image of
`[lo-hi]` under `foldChar`. That is the range itself (its non-capitals fold
to themselves; its capitals can no longer occur in folded input) together
with the lowered part of each capital block it overlaps. So a folded
character matches exactly when some character of `[lo-hi]` folds to it
(`foldRange_iff_sample`), which is Python's `re.I` on these blocks: `[À-Þ]`
admits `×` and refuses `÷`, `[0-Z]` admits `a`.

The previous rule folded only a range whose both ends were capitals, into
`[foldChar lo-foldChar hi]`: `[À-Þ]` became `[à-þ]`, which admits `÷`
(U+00F7) and refuses `×`; `[A-Þ]` became `[a-þ]`, refusing `[`; `[0-Z]` was
left alone, refusing `A`. -/
def foldRange (lo hi : Char) : Cls :=
  upperBlocks.foldl (fun acc ab =>
    let a := max ab.1 lo.toNat
    let b := min ab.2 hi.toNat
    if a ≤ b then .union acc (.range (Char.ofNat (a + 0x20)) (Char.ofNat (b + 0x20))) else acc)
    (.range lo hi)

/-- Fold a class item when reading case-insensitively: a character by
`foldChar`, a range by `foldRange`. -/
def foldCls (ic : Bool) : Cls → Cls
  | .char c => if ic then .char (foldChar c) else .char c
  | .range lo hi => if ic then foldRange lo hi else .range lo hi
  | c => c

/-- Read a `(?P<name>` group's name, up to and including `>`, returning what
follows. Python requires a name that is an identifier ("missing group name"
for `(?P<>…)`, "bad character in group name" otherwise); here an ASCII
identifier — a letter or `_`, then letters, digits or `_`. Python also
accepts a non-ASCII identifier, which is refused here with a message: a
narrowing at compile time, not a different reading (`(?P<>a)`
was accepted). -/
def groupName (cs : List Char) : Except String (List Char) :=
  let name := cs.takeWhile (· != '>')
  match cs.drop name.length, name with
  | [], _ => .error "unterminated group name (?P<…"
  | _, [] => .error "missing group name in (?P<>…)"
  | _ :: rest, c :: more =>
    if (c.isAlpha || c == '_') && more.all (fun d => d.isAlphanum || d == '_') then .ok rest
    else .error s!"bad character in group name '{String.ofList name}' (an ASCII identifier is required)"

/-- The parser state: remaining characters. Every function takes `fuel`, which
bounds the recursion depth and makes the reader total by structural recursion;
`parse` supplies more fuel than any input of its length can use. -/
abbrev St := List Char

/-- Read a decimal number. -/
def readNat (cs : St) : Option (Nat × St) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else some (ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0, cs.drop ds.length)

/-- A backslash escape OUTSIDE a class. -/
def escape (ic : Bool) : Char → Pat
  | 'd' => .cls .digit
  | 'D' => .cls (.compl .digit)
  | 'w' => .cls .word
  | 'W' => .cls (.compl .word)
  | 's' => .cls .space
  | 'S' => .cls (.compl .space)
  | 'b' => .assert .wordBoundary
  | 'B' => .assert .notWordBoundary
  | 'n' => .cls (.char '\n')
  | 't' => .cls (.char '\t')
  | 'r' => .cls (.char '\r')
  | c => .cls (foldCls ic (.char c))

/-- A backslash escape INSIDE a class (no `\b`: in Python it means backspace
there, which no heuristic uses, so it is refused rather than guessed). -/
def classEscape (ic : Bool) : Char → Except String Cls
  | 'd' => .ok .digit
  | 'w' => .ok .word
  | 's' => .ok .space
  | 'D' => .ok (.compl .digit)
  | 'W' => .ok (.compl .word)
  | 'S' => .ok (.compl .space)
  | 'n' => .ok (.char '\n')
  | 't' => .ok (.char '\t')
  | 'r' => .ok (.char '\r')
  | 'b' => .error "\\b inside a character class (backspace) is not supported"
  | c => .ok (foldCls ic (.char c))

/-- Read a class body after `[` (and after `^` if negated), up to `]`. A `]`
or `-` first is literal, as in Python. -/
def classBody (ic : Bool) : Nat → St → Bool → Except String (Option Cls × St)
  | 0, _, _ => .error "regex too deeply nested"
  | _ + 1, [], _ => .error "unterminated character class"
  | fuel + 1, c :: rest, first =>
    if c == ']' && !first then .ok (none, rest)
    else
      let item : Except String (Cls × St) :=
        if c == '\\' then
          match rest with
          | e :: rest' => (classEscape ic e).map (·, rest')
          | [] => .error "trailing backslash in class"
        else
          match rest with
          | '-' :: hi :: rest' =>
            if hi == ']' then .ok (foldCls ic (.char c), '-' :: hi :: rest')
            else if hi == '\\' then .error "escaped range end not supported"
            else .ok (foldCls ic (.range c hi), rest')
          | _ => .ok (foldCls ic (.char c), rest)
      match item with
      | .error e => .error e
      | .ok (cls, rest') =>
        match classBody ic fuel rest' false with
        | .error e => .error e
        | .ok (none, r) => .ok (some cls, r)
        | .ok (some more, r) => .ok (some (.union cls more), r)

/-- Apply a quantifier, if one follows. -/
def quantify (atom : Pat) (cs : St) : Except String (Pat × St) :=
  let lazy? (rest : St) : Bool × St :=
    match rest with
    | '?' :: r => (false, r)
    | r => (true, r)
  match cs with
  | '*' :: r => let (g, r) := lazy? r; .ok (.star atom g, r)
  | '+' :: r => let (g, r) := lazy? r; .ok (Pat.plus atom g, r)
  | '?' :: r => let (g, r) := lazy? r; .ok (Pat.opt atom g, r)
  | '{' :: r =>
    match readNat r with
    | none => Except.ok (Pat.seq atom (.cls (.char '{')), r)
    | some (lo, '}' :: r) =>
        let (g, r) := lazy? r
        if lo > maxRepeat then .error s!"repetition {lo} exceeds maxRepeat" else
        .ok (Pat.repeat atom lo (some lo) g, r)
    | some (lo, ',' :: '}' :: r) =>
        let (g, r) := lazy? r
        if lo > maxRepeat then .error s!"repetition {lo} exceeds maxRepeat" else
        .ok (Pat.repeat atom lo none g, r)
    | some (lo, ',' :: r) =>
      match readNat r with
      | some (hi, '}' :: r) =>
        let (g, r) := lazy? r
        if hi > maxRepeat then .error s!"repetition bound {hi} exceeds maxRepeat ({maxRepeat})"
        else if hi < lo then .error s!"repetition bounds {lo},{hi} have hi < lo"
        else .ok (Pat.repeat atom lo (some hi) g, r)
      | _ => .error "malformed {n,m}"
    | some _ => .error "malformed {n}"
  | r => .ok (atom, r)

mutual
/-- `alt := seqn ('|' seqn)*`. Stops at `)` or end. -/
def alt (ic : Bool) : Nat → St → Except String (Pat × St)
  | 0, _ => .error "regex too deeply nested"
  | fuel + 1, cs =>
    match seqn ic fuel cs with
    | .error e => .error e
    | .ok (p, '|' :: rest) =>
      match alt ic fuel rest with
      | .error e => .error e
      | .ok (q, r) => .ok (.alt p q, r)
    | .ok (p, r) => .ok (p, r)

/-- `seqn := (atom quant?)*`. Stops at `|`, `)` or end. -/
def seqn (ic : Bool) : Nat → St → Except String (Pat × St)
  | 0, _ => .error "regex too deeply nested"
  | _ + 1, [] => .ok (.empty, [])
  | fuel + 1, c :: rest =>
    if c == '|' || c == ')' then .ok (.empty, c :: rest)
    else
      match atom ic fuel (c :: rest) with
      | .error e => .error e
      | .ok (a, r) =>
        match quantify a r with
        | .error e => .error e
        | .ok (aq, r) =>
          match seqn ic fuel r with
          | .error e => .error e
          | .ok (.empty, r) => .ok (aq, r)
          | .ok (more, r) => .ok (.seq aq more, r)

/-- One atom. -/
def atom (ic : Bool) : Nat → St → Except String (Pat × St)
  | 0, _ => .error "regex too deeply nested"
  | _ + 1, [] => .error "expected an atom"
  | fuel + 1, c :: rest =>
    match c with
    | '\\' =>
      match rest with
      | e :: r =>
        if e.isDigit && e != '0' then .error "backreferences are not supported"
        else .ok (escape ic e, r)
      | [] => .error "trailing backslash"
    | '.' => .ok (.cls .dot, rest)
    | '^' => .ok (.assert .start, rest)
    | '$' => .ok (.assert .finish, rest)
    | '[' =>
      let (neg, body) := match rest with
        | '^' :: r => (true, r)
        | r => (false, r)
      match classBody ic fuel body true with
      | .error e => .error e
      | .ok (none, _) => .error "empty character class"
      | .ok (some cl, r) => .ok (.cls (if neg then .compl cl else cl), r)
    | '(' =>
      let group (kind : Pat → Except String Pat) (body : St) : Except String (Pat × St) :=
        match alt ic fuel body with
        | .error e => .error e
        | .ok (p, ')' :: r) => (kind p).map (·, r)
        | .ok _ => .error "unbalanced parenthesis"
      let lookbehind (pos : Bool) (p : Pat) : Except String Pat :=
        match p with
        | .cls cl => .ok (.assert (if pos then .after cl else .notAfter cl))
        | _ => .error "only a single-character lookbehind is supported"
      match rest with
      | '?' :: ':' :: r => group .ok r
      | '?' :: '=' :: r => group (fun p => .ok (.look true p)) r
      | '?' :: '!' :: r => group (fun p => .ok (.look false p)) r
      | '?' :: '<' :: '=' :: r => group (lookbehind true) r
      | '?' :: '<' :: '!' :: r => group (lookbehind false) r
      | '?' :: 'P' :: '<' :: r =>
        match groupName r with
        | .error e => .error e
        | .ok r => group .ok r
      | '?' :: _ => .error "unsupported group syntax (?…)"
      | r => group .ok r
    | ')' => .error "unbalanced parenthesis"
    | '*' | '+' | '?' => .error s!"nothing to repeat before '{c}'"
    | c => .ok (.cls (foldCls ic (.char c)), rest)
end

/-- **Read a regular expression.** `ignoreCase` folds the pattern; the caller
must fold the input with `Parse.Text.foldChars` to match. -/
def parse (src : String) (ignoreCase : Bool := true) : Except String Pat :=
  let cs := src.toList
  match alt ignoreCase (4 * cs.length + 8) cs with
  | .error e => .error e
  | .ok (p, []) => .ok p
  | .ok (_, r) => .error s!"unexpected '{String.ofList (r.take 10)}'"

/-- **Regression theorem: a range read case-insensitively
matches exactly the folds of its members.** Stated through `parse`, so it is
about what the reader produces, not about a helper it might stop calling.
For the ranges the bug hunt and its review found wrong — `[À-Þ]` (admitted
`÷`, refused `×`), `[A-Þ]` (refused `[`), `[0-Z]` (refused `A`) — and every
character below U+0100 (above it `foldChar` is the identity and none of these
classes reaches): the class admits `foldChar c` exactly when some member of
the range folds to it, which is Python's `re.I` on these blocks. Decided by
the kernel over that domain; the general statement (every range) is not
proved here. -/
theorem parse_range_folds :
    [('À', 'Þ'), ('A', 'Þ'), ('0', 'Z')].all (fun r =>
      match parse (String.ofList ['[', r.1, '-', r.2, ']']) with
      | .ok (.cls cl) =>
        (List.range 0x100).all fun n =>
          cl.test (foldChar (Char.ofNat n)) ==
            ((List.range (r.2.toNat + 1 - r.1.toNat)).any fun k =>
              foldChar (Char.ofNat (r.1.toNat + k)) == foldChar (Char.ofNat n))
      | _ => false) = true := by
  decide +kernel

/-- **Regression theorem: an empty group name is refused**, as
Python refuses it ("missing group name"); so is a name that is not an
identifier. A well-formed name is still read. -/
theorem parse_groupName :
    (parse "(?P<>a)").toBool = false ∧ (parse "(?P<1a>a)").toBool = false ∧
      (parse "(?P<a").toBool = false ∧ (parse "(?P<_a1>a)").toBool = true := by
  decide +kernel

end Parse.Text.Regex
