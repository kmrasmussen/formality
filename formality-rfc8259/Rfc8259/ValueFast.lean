-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.Value

public section

/-!
# RFC 8259 — `JsonValue`'s parser, the implementation that runs

`JsonValue.parse` (`Rfc8259/Value.lean`) is the **specification**: a
combinator parser written to be read against the RFC, about which the grammar,
soundness, completeness and round-trip theorems are stated. It is not what an
executable runs. This module is: `Fast.parse`, a direct walk over the input's
bytes, and `Rfc8259/ValueFastEq.lean` proves

```
theorem JsonValue.parse_eq_fast : @JsonValue.parse = @Fast.parse
```

and registers it `@[csimp]`, so the compiler replaces every call of the
specification with this implementation — **with the value *and* the error
equal**, on every input and at every depth. Nothing proved about
`JsonValue.parse` needs restating; it is a theorem about the code that runs
because the two are the same function. (The `rao107/rfc4648` architecture
named in `Rfc8259.lean`: specification, implementation, bridge.)

## Where the specification spends its time, and what this does instead

The specification was measured at 7.5× the time of `Lean.Json.parse`
(`test/Rfc8259Bench.lean`). Its costs,
and the replacement for each:

| the specification | here |
|---|---|
| `orElse` backtracks: a `{` is tried as `true`, `false`, `null`, a string and a number before the object branch | one test of the first byte selects the branch |
| `stringChar` returns an `Array UInt8` per character, folded with `++` | a run of unescaped bytes is one `ByteArray.extract` |
| a `Result` and a closure per combinator step | plain recursion returning a `Step` |
| `ws` through `skipMany (satisfy …)` | `skipWs`, an index loop |

What is **not** re-implemented, deliberately: `number`, `literal` and an
escape sequence (`stringChar` at a `\`) are the specification's own parsers,
run at the cursor the dispatch chose. They are a small share of the time on
the documents measured, and calling them means their equality with
the specification is `rfl` rather than a proof. Replacing them is the next
step if a profile shows numbers dominate.

## The errors are the specification's too

`Fast.parse` returns the specification's `Parse.Error` exactly — position,
expectation, context. That fixes some choices that would otherwise look odd:
a failure inside an array element is reported at the **comma** before it,
because the specification's `many` backtracks to there and its `]` then fails
(`[1,2,x]` fails at byte 4, not 5). Better positions are a change to the
specification first, and then to this.
-/

namespace Rfc8259.JsonValue.Fast
open Parse

open Parse.Parser

/-- The outcome of one step of the fast parser: a value and the offset just
after it, or the offset the specification reports a failure at. The error's
expectation is not carried: inside a value it is always overwritten by
`parseValue`'s label, and `parse` restores it. -/
inductive Step (α : Type) where
  | ok (a : α) (pos : Nat)
  | err (pos : Nat)

/-- A cursor at `i` into `b`, clamped to the input so that no proof is needed
at the call. Every call below passes an `i ≤ b.size`. -/
@[inline] def cursorAt (b : ByteArray) (i : Nat) : Cursor :=
  if h : i ≤ b.size then ⟨b, i, h⟩ else ⟨b, b.size, Nat.le_refl _⟩

/-- A specification parser's result, as a `Step`. -/
@[inline] def Step.ofResult {α : Type} : Result α → Step α
  | .ok a c => .ok a c.pos
  | .err e => .err e.pos

/-- Is the byte at `i` exactly `x`? `false` at the end of the input. -/
@[inline] def byteIs (b : ByteArray) (i : Nat) (x : UInt8) : Bool :=
  if h : i < b.size then b[i] == x else false

/-- `ws`: the offset of the first byte at or after `i` that is not JSON
whitespace. -/
def skipWs (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if isWs b[i] then skipWs b (i + 1) else i
  else i
termination_by b.size - i

/-- A string's body, from `i`. `acc` holds the bytes of the part already
closed by an escape; `run` is where the open run of unescaped bytes started.
At the closing quote the bytes are `acc` and that run, decoded once by
`String.fromUTF8?` — the specification's decoder. An escape is read by the
specification's `stringChar`. -/
def strBody (b : ByteArray) (acc : ByteArray) (run i : Nat) : Step String :=
  if h : i < b.size then
    let c := b[i]
    if c == 0x22 then
      match String.fromUTF8? (acc ++ b.extract run i) with
      | some s => .ok s (i + 1)
      | none => .err (i + 1)
    else if c == 0x5C then
      match stringChar.run (cursorAt b i) with
      | .ok bytes rest =>
        if b.size - rest.pos < b.size - i then
          strBody b (acc ++ b.extract run i ++ ⟨bytes⟩) rest.pos rest.pos
        else .err i
      | .err _ => .err i
    else if isUnescaped c then strBody b acc run (i + 1)
    else .err i
  else .err i
termination_by b.size - i

/-- A quoted string at `i`. -/
@[inline] def str (b : ByteArray) (i : Nat) : Step String :=
  if byteIs b i 0x22 then strBody b ByteArray.empty (i + 1) (i + 1) else .err i

mutual

/-- A value at `i`, nesting budget `d`: `parseValue d`. -/
def value (b : ByteArray) : Nat → Nat → Step JsonValue
  | 0, i => .err i
  | d + 1, i =>
    if h : i < b.size then
      let c := b[i]
      if c == 0x7B then object b d i
      else if c == 0x5B then array b d i
      else if c == 0x22 then
        match str b i with
        | .ok s j => .ok (.str s) j
        | .err p => .err p
      else if c == 0x2D || isDigit c then
        match number.run (cursorAt b i) with
        | .ok n r => .ok (.num n) r.pos
        | .err e => .err e.pos
      else if c == 0x74 || c == 0x66 || c == 0x6E then
        Step.ofResult (literal.run (cursorAt b i))
      else .err i
    else .err i
  termination_by d _ => (4 * d, 0)

/-- An array whose `[` is at `i`: `parseArray d`. -/
def array (b : ByteArray) (d : Nat) (i : Nat) : Step JsonValue :=
  let j := skipWs b (i + 1)
  if byteIs b j 0x5D then .ok (.arr []) (j + 1)
  else match value b d j with
    | .ok first k => arrayRest b d first #[] (skipWs b k)
    | .err p => .err p
  termination_by (4 * d + 2, 0)

/-- The elements after the first, from `k`; then the `]`. -/
def arrayRest (b : ByteArray) (d : Nat) (first : JsonValue) (acc : Array JsonValue)
    (k : Nat) : Step JsonValue :=
  let k' := skipWs b k
  if byteIs b k' 0x2C then
    match value b d (skipWs b (k' + 1)) with
    | .ok v m =>
      if b.size - m < b.size - k then arrayRest b d first (acc.push v) m
      else .err k'
    | .err _ => .err k'
  else if byteIs b k' 0x5D then .ok (.arr (first :: acc.toList)) (k' + 1)
  else .err k'
  termination_by (4 * d + 1, b.size - k)

/-- `member d` at `i`: a name, `:`, a value. -/
def member (b : ByteArray) (d : Nat) (i : Nat) : Step (String × JsonValue) :=
  match str b i with
  | .ok key j =>
    let j := skipWs b j
    if byteIs b j 0x3A then
      match value b d (skipWs b (j + 1)) with
      | .ok v m => .ok (key, v) m
      | .err p => .err p
    else .err j
  | .err p => .err p
  termination_by (4 * d + 1, 0)

/-- An object whose `{` is at `i`: `parseObject d`. -/
def object (b : ByteArray) (d : Nat) (i : Nat) : Step JsonValue :=
  let j := skipWs b (i + 1)
  if byteIs b j 0x7D then .ok (.obj []) (j + 1)
  else match member b d j with
    | .ok first k => objectRest b d first #[] (skipWs b k)
    | .err p => .err p
  termination_by (4 * d + 3, 0)

/-- The members after the first, from `k`; then the `}`. -/
def objectRest (b : ByteArray) (d : Nat) (first : String × JsonValue)
    (acc : Array (String × JsonValue)) (k : Nat) : Step JsonValue :=
  let k' := skipWs b k
  if byteIs b k' 0x2C then
    match member b d (skipWs b (k' + 1)) with
    | .ok v m =>
      if b.size - m < b.size - k then objectRest b d first (acc.push v) m
      else .err k'
    | .err _ => .err k'
  else if byteIs b k' 0x7D then .ok (.obj (first :: acc.toList)) (k' + 1)
  else .err k'
  termination_by (4 * d + 2, b.size - k)

end

/-- **Parse a complete JSON text**: `JsonValue.parse`, value and error alike
(`JsonValue.parse_eq_fast`). -/
def parse (s : String) (maxDepth : Nat := defaultMaxDepth) : Except Parse.Error JsonValue :=
  let b := s.toUTF8
  let i := skipWs b 0
  match maxDepth with
  | 0 => .error { pos := i, expected := "nesting depth within the configured limit" }
  | d + 1 =>
    match value b (d + 1) i with
    | .ok v k =>
      let k' := skipWs b k
      if k' = b.size then .ok v else .error { pos := k', expected := "end of input" }
    | .err p => .error { pos := p, expected := "a JSON value" }

/-! ## The printer

`JsonValue.print?` is the specification: `mapM` over the members, then
`String.intercalate`, with `printString` building one `String` per character
(`String.join (s.toList.map escapeChar)`). Here one accumulator is threaded
through the whole value, and a character that needs no escape is pushed onto
it. `Rfc8259/ValueFastEq.lean` proves `emit d j acc = (print? d j).map (acc ++ ·)`
and registers `print? = print?Fast` as `@[csimp]`. -/

/-- Does `escapeChar` change `c`? Exactly `"`, `\` and the C0 controls.
`@[expose]`d: RFC data — this is §7's set of characters that MUST be escaped,
the standard's normative content (a client decides through it that the
members of an RFC 7638 JWK thumbprint need no escaping). -/
@[inline, expose] def needsEscape (c : Char) : Bool := c == '"' || c == '\\' || c.toNat < 0x20

/-- `s`, escaped as `printString` escapes it, appended to `acc`. -/
@[inline] def escapeInto (acc : String) (s : String) : String :=
  s.foldl (fun acc c => if needsEscape c then acc ++ escapeChar c else acc.push c) acc

/-- `printString s`, appended to `acc`. -/
@[inline] def emitString (acc : String) (s : String) : String :=
  (escapeInto (acc.push '"') s).push '"'

mutual

/-- `print? d j`, appended to `acc`. -/
def emit : Nat → JsonValue → String → Option String
  | 0, _, _ => none
  | _ + 1, .null, acc => some (acc ++ "null")
  | _ + 1, .bool true, acc => some (acc ++ "true")
  | _ + 1, .bool false, acc => some (acc ++ "false")
  | _ + 1, .num n, acc => some (acc ++ printNumber n)
  | _ + 1, .str s, acc => some (emitString acc s)
  | _ + 1, .arr [], acc => some (acc ++ "[]")
  | d + 1, .arr (x :: xs), acc =>
    match emit d x (acc.push '[') with
    | some a => emitItems d xs a
    | none => none
  | _ + 1, .obj [], acc => some (acc ++ "{}")
  | d + 1, .obj ((k, v) :: ms), acc =>
    match emit d v ((emitString (acc.push '{') k).push ':') with
    | some a => emitMembers d ms a
    | none => none

/-- The items after the first, each after a `,`; then `]`. -/
def emitItems (d : Nat) : List JsonValue → String → Option String
  | [], acc => some (acc.push ']')
  | x :: xs, acc =>
    match emit d x (acc.push ',') with
    | some a => emitItems d xs a
    | none => none

/-- The members after the first, each after a `,`; then `}`. -/
def emitMembers (d : Nat) : List (String × JsonValue) → String → Option String
  | [], acc => some (acc.push '}')
  | (k, v) :: ms, acc =>
    match emit d v ((emitString (acc.push ',') k).push ':') with
    | some a => emitMembers d ms a
    | none => none

end

/-- **Serialize at nesting budget `d`**: `JsonValue.print? d`
(`JsonValue.print?_eq_fast`). -/
def print? (d : Nat) (j : JsonValue) : Option String := emit d j ""

/-- **Serialize** at the default depth: `JsonValue.print`
(`JsonValue.print_eq_fast`). -/
def print (j : JsonValue) : Option String := emit defaultMaxDepth j ""

end Rfc8259.JsonValue.Fast
