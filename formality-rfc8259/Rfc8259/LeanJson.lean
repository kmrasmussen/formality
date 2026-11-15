-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Lexical
public import Lean.Data.Json
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.Lexical

public section

/-!
# The `Lean.Json`-valued parser and printer

The parser every unmigrated caller runs (`Rfc8259.parse : String → … →
Except Parse.Error Lean.Json`) and the printer they print with (`print?`,
`print`, `printD`), under the names they have always had. Split out of
`LeanBridge.lean` on 2026-11-11 (FP-nkahmgsx) so that the `Lean.Json` round-trip
theory (`Equiv`, `ScalarRT`, `Integer`, `NumberRT`, `Array`, `Object`,
`Generator`) imports **only the tokens** (`Lexical`) and this group — not
`JsonValue`. A change to `Value.lean` therefore no longer rebuilds that theory.

This module states nothing about `JsonValue` or `ListJson`; the theorems that
relate them to this group (`ListJson.parse_eq`, `JsonValue.toLean_parse`) are
`LeanBridge.lean`'s, and the grammar theorems about this group are *derived*
from `JsonValue`'s through them (`LeanGrammar.lean`).

`Lean.Json` is not meant for use outside Lean (Sebastian Ullrich, on the
upstream issue), and a module importing it at run time makes an executable call
`lean_initialize()` at start-up (`studies/json-without-lean`). It is
transitional: nothing in `Lexical`, `Value`, `ListJson` or the grammar theory
imports it.
-/


namespace Rfc8259
open Parse

open Lean (Json JsonNumber)
open Parse.Parser  -- scoped `>>==`, `*>>`, `<<*`, `<$$>`

/-! ## Numbers and values -/

/-- A `Decimal` as `Lean.JsonNumber`: the same two fields. -/
@[simp] def Decimal.toLean (n : Decimal) : JsonNumber := ⟨n.mantissa, n.exponent⟩

/-- A `Lean.JsonNumber` as a `Decimal`: the same two fields. -/
@[simp] def Decimal.ofLean (n : JsonNumber) : Decimal := ⟨n.mantissa, n.exponent⟩

theorem Decimal.toLean_ofLean (n : JsonNumber) : (Decimal.ofLean n).toLean = n := (rfl)
theorem Decimal.ofLean_toLean (n : Decimal) : Decimal.ofLean n.toLean = n := (rfl)

/-! ## Literals (§3) -/

/-- `false` / `null` / `true` — the three literal names, spelled in lowercase
only. -/
def literal : Parser true Json :=
  Parser.orElse ((Parser.bytes1 "true".toUTF8).map (fun _ => Json.bool true))
    (Parser.orElse ((Parser.bytes1 "false".toUTF8).map (fun _ => Json.bool false))
      ((Parser.bytes1 "null".toUTF8).map (fun _ => Json.null)))

/-! ### The measure, and why it is a single `Nat`

The group is not *structurally* recursive: `parseArray d` calls `parseValue d`
at the same depth, so only the `parseValue (d + 1) → parseArray d` edge shrinks
`d`. Lean therefore compiles it by well-founded recursion, and the measure it
infers unaided is lexicographic — `(d, 0, 0, 0, 0, 0)` for `parseValue`,
`(d, 1, 0, 0, 0, 0)` for `parseArray`, and so on — built on `WellFounded.fix`,
which **does not reduce** in the kernel (its `Acc` proof is not a closed
constructor term). With that measure no kernel evaluation of `parse` gets past
`parseValue`, so every concrete fact about the parser has to be proved
symbolically or about a lookalike — which is what `Literals.lean` once did.

Each function below instead declares a `Nat` measure, `4 * d` plus a rank
that strictly decreases along every same-depth call:

| function | measure | calls at the same `d` |
|---|---|---|
| `parseObject d` | `4d + 3` | `member d`, `memberTail d` |
| `parseArray d`, `memberTail d` | `4d + 2` | `parseValue d`, `arrayTail d`; `member d` |
| `arrayTail d`, `member d` | `4d + 1` | `parseValue d` |
| `parseValue d` | `4d` | — (only `parseArray`/`parseObject` at `d - 1`) |

A `Nat`-valued measure makes Lean compile the group through
`WellFounded.Nat.fix`, which *does* reduce on closed terms — the same route the
`termination_by c.remaining` combinators of `Parse.Core` take. So the kernel
evaluates the real `parse` (`decide +kernel` in `Rfc8259/KernelChecked.lean`).

Nothing about the code that runs changes: the compiler compiles a well-founded
definition from its recursive equations, not from the fixpoint, and the
equation lemmas (`parseValue.eq_1`, …) state the same equations as before.
-/

mutual

/-- A JSON value at nesting budget `depth`.

Non-consuming by index because `depth = 0` fails without reading — the honest
index, since a parser that can fail immediately has not consumed anything. -/
def parseValue : Nat → Parser false Json
  | 0 => Parser.fail "nesting depth within the configured limit"
  | d + 1 =>
      Parser.label
        (Parser.orElse (Parser.weaken literal)
        (Parser.orElse (Parser.weaken ((fun s => Json.str s) <$$> jsonString))
        (Parser.orElse (Parser.weaken ((fun n => Json.num n.toLean) <$$> number))
        (Parser.orElse (parseArray d) (parseObject d)))))
        "a JSON value"
  termination_by d => 4 * d

/-- `array = begin-array [ value *( value-separator value ) ] end-array` (§5).

Written with an explicit element loop rather than `sepBy` because the element
parser is `parseValue d`, whose index is `false` — `sepBy` requires a consuming
element parser, and `parseValue` cannot promise that at the type level even
though every *successful* parse does consume. The loop's termination comes from
`manyAux`'s cursor measure via `arrayTail`. -/
def parseArray : Nat → Parser false Json
  | d =>
      Parser.weaken <|
        Parser.bytes1 "[".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
            Parser.pure (Json.arr #[]))
          (parseValue d >>== fun first =>
           ws *>> Parser.many (arrayTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
           Parser.pure (Json.arr (#[first] ++ rest)))
  termination_by d => 4 * d + 2

/-- `, value` — one more array element. Consuming, because the comma is
mandatory; that is what makes `many` terminate here. -/
def arrayTail : Nat → Parser true Json
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> parseValue d
  termination_by d => 4 * d + 1

/-- `object = begin-object [ member *( value-separator member ) ] end-object`
(§4). Duplicate names are **not** rejected: RFC 8259 §4 says behaviour is
unpredictable, and `Std.TreeMap.Raw.insert` gives last-wins, matching
`Lean.Json`. Recorded as a deliberate divergence-from-nothing rather than a
silent choice. A reader that must *see* a repeated name — to refuse it, as
RFC 7515 §10.12 allows — uses `ListJson.parse` (`Rfc8259/ListJson.lean`),
which keeps the member list and is proved to be this parser before the fold
(`ListJson.parse_eq`). -/
def parseObject : Nat → Parser false Json
  | d =>
      Parser.weaken <|
        Parser.bytes1 "{".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
            Parser.pure (Json.obj ∅))
          (member d >>== fun first =>
           ws *>> Parser.many (memberTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
           Parser.pure (Json.obj
             ((#[first] ++ rest).foldl
               (fun m (kv : String × Json) => m.insert kv.1 kv.2)
               (∅ : Std.TreeMap.Raw String Json))))
  termination_by d => 4 * d + 3

/-- `member = string name-separator value` (§4). -/
def member : Nat → Parser true (String × Json)
  | d =>
      Parser.cast rfl <|
        jsonString >>== fun k =>
        ws *>> Parser.bytes1 ":".toUTF8 *>> ws *>>
        parseValue d >>== fun v =>
        Parser.pure (k, v)
  termination_by d => 4 * d + 1

/-- `, member` — one more object member. Consuming for the same reason as
`arrayTail`. -/
def memberTail : Nat → Parser true (String × Json)
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> member d
  termination_by d => 4 * d + 2

end

/-! ## The entry point -/

/-- Parse a complete JSON text (§2): optional whitespace, one value, optional
whitespace, then **end of input**.

Requiring end-of-input is not pedantry. A parser that succeeds having read only
a prefix has silently ignored an attacker-controlled tail — which is how
`{"a":1} {"evil":2}` becomes two different documents to two different readers. -/
def parse (s : String) (maxDepth : Nat := defaultMaxDepth) : Except Parse.Error Json :=
  Parser.parseCompleteStr (ws *>> parseValue maxDepth <<* ws) s

/-! ## Printing `Lean.Json`

The token printers (`printString`, `printNumber`) are `Lexical`'s, shared with
`JsonValue.print?`; only the container walk is `Lean.Json`'s. Object keys come
out in `Std.TreeMap` order. -/


/-- Serialize a `Json` value, with an explicit `depth` budget.

**Why fuel rather than structural recursion on `Json`.** The obvious definition
recurses directly on the value, and Lean rejects it, for a reason worth
recording. Two goals come back:

```
⊢ sizeOf elems.toList ≤ sizeOf elems + 1        -- the array case, routine
⊢ sizeOf kv.snd < 1 + sizeOf kvs                -- the object case, not routine
```

`Json.obj` holds a `Std.TreeMap.Raw String Json`, and a `TreeMap.Raw` is not a
constructor argument Lean's structural-recursion checker can see through: there
is no lemma saying a value *stored in* the map is smaller than the map. This is
exactly why `Lean.Json.render` is a `partial def` — it is a real limitation of
nesting an inductive inside a container type, not an oversight.

So printing takes the same `depth : Nat` the parser takes, and for the same
reason: it is the parameter the recursion structurally decreases on, which
keeps this an ordinary `def` whose equations the kernel can use.

Exceeding the budget yields `none`. That is not a cosmetic failure mode — it is
what keeps the round-trip law honest, since a value too deep to print is a value
the parser would also have refused to build.
Hidden: stated by the equations below (`print?_null`, …, `print?_obj`,
`print_eq`, `printD_eq`); clients cite those (NOTES.md, "What is exposed,
and why"). -/
def print? : Nat → Json → Option String
  | 0, _ => none
  | _ + 1, .null => some "null"
  | _ + 1, .bool true => some "true"
  | _ + 1, .bool false => some "false"
  | _ + 1, .num n => some (printNumber (.ofLean n))
  | _ + 1, .str s => some (printString s)
  | d + 1, .arr elems => do
      let parts ← elems.toList.mapM (print? d)
      some ("[" ++ String.intercalate "," parts ++ "]")
  | d + 1, .obj kvs => do
      let parts ← kvs.toList.mapM (fun kv => do
        let v ← print? d kv.2
        some (printString kv.1 ++ ":" ++ v))
      some ("{" ++ String.intercalate "," parts ++ "}")

/-- Serialize at the default depth. `none` only for values nested deeper than
`defaultMaxDepth`, which `parse` cannot produce.
Hidden: stated by the equations below (`print?_null`, …, `print?_obj`,
`print_eq`, `printD_eq`); clients cite those (NOTES.md, "What is exposed,
and why"). -/
def print (j : Json) : Option String := print? defaultMaxDepth j

/-- Serialize, falling back to `"null"` on depth exhaustion. For call sites that
want a `String` and have already bounded their input — note that it *lies* about
over-deep values, which is why `print?` is the honest one.
Hidden: stated by the equations below (`print?_null`, …, `print?_obj`,
`print_eq`, `printD_eq`); clients cite those (NOTES.md, "What is exposed,
and why"). -/
def printD (j : Json) : String := (print j).getD "null"

/-! ### The printer's equations

The specification of the `Lean.Json` printer, one equation per constructor and
one per entry point: what a client cites instead of reducing the body. An
object's members come out in its `Std.TreeMap`'s order (`kvs.toList`). -/

theorem print?_zero (j : Json) : print? 0 j = none := by cases j <;> rfl
theorem print?_null (d : Nat) : print? (d + 1) Json.null = some "null" := (rfl)
theorem print?_true (d : Nat) : print? (d + 1) (Json.bool true) = some "true" := (rfl)
theorem print?_false (d : Nat) : print? (d + 1) (Json.bool false) = some "false" := (rfl)
theorem print?_num (d : Nat) (n : JsonNumber) :
    print? (d + 1) (Json.num n) = some (printNumber (.ofLean n)) := (rfl)
theorem print?_str (d : Nat) (s : String) :
    print? (d + 1) (Json.str s) = some (printString s) := (rfl)
/-- An array prints its elements in order, comma-separated, inside brackets —
`none` if any element is too deep. -/
theorem print?_arr (d : Nat) (elems : Array Json) :
    print? (d + 1) (Json.arr elems) = (do
      let parts ← elems.toList.mapM (print? d)
      some ("[" ++ String.intercalate "," parts ++ "]")) := (rfl)
/-- An object prints its members in its map's order, each as its name's string
literal, `:`, and its value — `none` if any value is too deep. -/
theorem print?_obj (d : Nat) (kvs : Std.TreeMap.Raw String Json compare) :
    print? (d + 1) (Json.obj kvs) = (do
      let parts ← kvs.toList.mapM (fun kv => do
        let v ← print? d kv.2
        some (printString kv.1 ++ ":" ++ v))
      some ("{" ++ String.intercalate "," parts ++ "}")) := (rfl)
theorem print_eq (j : Json) : print j = print? defaultMaxDepth j := (rfl)
theorem printD_eq (j : Json) : printD j = (print j).getD "null" := (rfl)

end Rfc8259
