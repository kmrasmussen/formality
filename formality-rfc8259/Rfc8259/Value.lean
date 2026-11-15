-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Lexical
public import Parse.Distinct
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.Lexical

public section

/-!
# RFC 8259 — `JsonValue`, the stack's JSON value: type, parser, printer

**No `Lean*` module is imported here, at any phase.** An executable whose
run-time closure reaches only this module (and `Lexical`, `Parse.Core`) has no
`lean_initialize()` in its start-up and links no libLean — measured, not
assumed: `test/SlimJson.lean` and NOTES.md, "A Lean-free JSON value"
(FP-3zqf1b9n, under goal FP-vpemghft).

## The type

| | `JsonValue` (here) | `ListJson` (as written) | `Lean.Json` (bridge) |
|---|---|---|---|
| object | member **list**, document order, repeats kept | the same | `TreeMap`, sorted, repeats collapsed last-wins |
| array | `List` | `List` | `Array` |
| number | `Decimal` (exact) | `Decimal` **and its spelling** | `JsonNumber` (exact) |
| string | `String` | `String` | `String` |

Three decisions, each Kasper's (FP-1y3bafv6), assumed here at the study's
recommended defaults while he is away and recorded as assumptions in NOTES.md:

1. **Home: formality-parse**, beside the parser that produces it.
2. **Numbers are exact decimals** (`Decimal`, `Rfc8259/Lexical.lean`), with no
   `Float` in the value. A number's spelling (`1E+03` vs `1000`) is not part of
   the value; `ListJson` keeps it for the readers that need it (JOSE).
3. **Objects are member lists in document order**, not maps. That is what makes
   the round-trip law **propositional** — `print j = some out → parse out = .ok
   j` (`JsonValue.parse_print`, `Rfc8259/ValueRoundTrip.lean`) — where over
   `Lean.Json` it is false (606 counterexamples; `Rfc8259/Equiv.lean`).

Repeated names are **representable and kept**: the parser does not refuse
`{"a":1,"a":2}`, and the round trip needs no side condition about them.
Whether a *decoder* refuses them (the I-JSON rule) is decision point 4, not
taken; `duplicateName?` is here so that a reader that must refuse can.

## One parser, three views

`JsonValue.parseValue` is `Rfc8259.parseValue`'s mutual group, line for line,
on the same leaves (`ws`, the three literals, `jsonString`, `number`), with the
same error strings and the same `Nat` termination measures, keeping the member
list. `ListJson.toValue` forgets a `ListJson`'s spellings, and
`JsonValue.parse_eq_listJson` (`Rfc8259/ListJson.lean`) proves

```
JsonValue.parse s d = (ListJson.parse s d).map ListJson.toValue
```

so every grammar and denotation theorem about `ListJson.parse` is a theorem
about this parser (`Rfc8259/ValueGrammar.lean`).

## Lookups are linear

Members are a list, so `lookup` walks it. Request bodies and protocol objects
are small; an object large enough for that to matter wants an indexed *view*
with a theorem relating it to the list, not a map in the value.
-/

namespace Rfc8259
open Parse

open Parse.Parser

/-- **A JSON value** (RFC 8259 §3): what a JSON text denotes, with no `Lean*`
dependency. Objects keep their members in document order, repeated names
included; numbers are exact decimals. -/
inductive JsonValue where
  | null
  | bool (b : Bool)
  | num (n : Decimal)
  | str (s : String)
  | arr (items : List JsonValue)
  | obj (members : List (String × JsonValue))
  deriving Inhabited

namespace JsonValue

/-! ## Decidable equality

Written out, because Lean 4.35's `deriving DecidableEq` does not handle a
nested inductive (`List JsonValue`, `List (String × JsonValue)`). Structural
recursion through the lists, one function per nesting. -/

mutual
/-- Decidable equality of values.
`@[expose]`d: decidable equality is a function of the type, so exposing it
hides nothing; `decide` on closed values goes through it. -/
@[expose] def decEq : (a b : JsonValue) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool a, .bool b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by injection e))
  | .num a, .num b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by injection e))
  | .str a, .str b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by injection e))
  | .arr a, .arr b =>
    match decEqItems a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (by injection e))
  | .obj a, .obj b =>
    match decEqMembers a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (by injection e))
  | .null, .bool _ | .null, .num _ | .null, .str _
  | .null, .arr _ | .null, .obj _ | .bool _, .null
  | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _
  | .bool _, .obj _ | .num _, .null | .num _, .bool _
  | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _
  | .str _, .arr _ | .str _, .obj _ | .arr _, .null
  | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _
  | .arr _, .obj _ | .obj _, .null | .obj _, .bool _
  | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ => isFalse (fun e => nomatch e)

/-- Decidable equality of item lists.
`@[expose]`d: decidable equality is a function of the type, so exposing it
hides nothing; `decide` on closed values goes through it. -/
@[expose] def decEqItems : (a b : List JsonValue) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => nomatch e)
  | x :: xs, y :: ys =>
    match decEq x y, decEqItems xs ys with
    | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
    | isFalse h, _ => isFalse (fun e => h (List.cons.inj e).1)
    | _, isFalse h => isFalse (fun e => h (List.cons.inj e).2)

/-- Decidable equality of member lists.
`@[expose]`d: decidable equality is a function of the type, so exposing it
hides nothing; `decide` on closed values goes through it. -/
@[expose] def decEqMembers : (a b : List (String × JsonValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => nomatch e)
  | (k, x) :: xs, (l, y) :: ys =>
    if hk : k = l then
      match decEq x y, decEqMembers xs ys with
      | isTrue h₁, isTrue h₂ => isTrue (hk ▸ h₁ ▸ h₂ ▸ rfl)
      | isFalse h, _ => isFalse (fun e => h (Prod.mk.inj (List.cons.inj e).1).2)
      | _, isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hk (Prod.mk.inj (List.cons.inj e).1).1)
end

instance : DecidableEq JsonValue := decEq

/-! ## `Repr`

Written out too: `deriving Repr` on a nested inductive compiles to a
`partial def`, an opaque constant that the gate's trust surface counts
(measured 2026-11-11: `instReprJsonValue.repr`). This one is structural. -/

mutual
/-- The constructor form, `JsonValue.obj [("a", JsonValue.null)]`. -/
def reprValue : JsonValue → Std.Format
  | .null => "JsonValue.null"
  | .bool b => "JsonValue.bool " ++ repr b
  | .num n => "JsonValue.num " ++ reprArg n
  | .str s => "JsonValue.str " ++ repr s
  | .arr items => "JsonValue.arr " ++ Std.Format.bracket "[" (reprItems items) "]"
  | .obj ms => "JsonValue.obj " ++ Std.Format.bracket "[" (reprMembers ms) "]"

/-- Items, comma-separated. -/
def reprItems : List JsonValue → Std.Format
  | [] => .nil
  | [x] => reprValue x
  | x :: xs => reprValue x ++ "," ++ .line ++ reprItems xs

/-- Members as `(name, value)` pairs, comma-separated. -/
def reprMembers : List (String × JsonValue) → Std.Format
  | [] => .nil
  | [(k, v)] => "(" ++ repr k ++ ", " ++ reprValue v ++ ")"
  | (k, v) :: ms => "(" ++ repr k ++ ", " ++ reprValue v ++ ")," ++ .line ++ reprMembers ms
end

instance : Repr JsonValue := ⟨fun v _ => reprValue v⟩

/-! ## The parser -/

/-- `false` / `null` / `true`, as `Rfc8259.literal`. -/
def literal : Parser true JsonValue :=
  Parser.orElse ((Parser.bytes1 "true".toUTF8).map (fun _ => JsonValue.bool true))
    (Parser.orElse ((Parser.bytes1 "false".toUTF8).map (fun _ => JsonValue.bool false))
      ((Parser.bytes1 "null".toUTF8).map (fun _ => JsonValue.null)))

mutual

/-- A JSON value at nesting budget `depth` (§3). The measure is `Rfc8259`'s:
`4 * depth` plus a rank that strictly decreases along every same-depth call,
so the group compiles through `WellFounded.Nat.fix` and the kernel can
evaluate it. -/
def parseValue : Nat → Parser false JsonValue
  | 0 => Parser.fail "nesting depth within the configured limit"
  | d + 1 =>
      Parser.label
        (Parser.orElse (Parser.weaken literal)
        (Parser.orElse (Parser.weaken ((fun s => JsonValue.str s) <$$> jsonString))
        (Parser.orElse (Parser.weaken ((fun n => JsonValue.num n) <$$> number))
        (Parser.orElse (parseArray d) (parseObject d)))))
        "a JSON value"
  termination_by d => 4 * d

/-- `array = begin-array [ value *( value-separator value ) ] end-array` (§5). -/
def parseArray : Nat → Parser false JsonValue
  | d =>
      Parser.weaken <|
        Parser.bytes1 "[".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
            Parser.pure (JsonValue.arr []))
          (parseValue d >>== fun first =>
           ws *>> Parser.many (arrayTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
           Parser.pure (JsonValue.arr (first :: rest.toList)))
  termination_by d => 4 * d + 2

/-- `, value` — one more array element. Consuming, because the comma is
mandatory; that is what makes `many` terminate. -/
def arrayTail : Nat → Parser true JsonValue
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> parseValue d
  termination_by d => 4 * d + 1

/-- `object = begin-object [ member *( value-separator member ) ] end-object`
(§4). **The members are kept, in document order, repeats included.** -/
def parseObject : Nat → Parser false JsonValue
  | d =>
      Parser.weaken <|
        Parser.bytes1 "{".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
            Parser.pure (JsonValue.obj []))
          (member d >>== fun first =>
           ws *>> Parser.many (memberTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
           Parser.pure (JsonValue.obj (first :: rest.toList)))
  termination_by d => 4 * d + 3

/-- `member = string name-separator value` (§4). -/
def member : Nat → Parser true (String × JsonValue)
  | d =>
      Parser.cast rfl <|
        jsonString >>== fun k =>
        ws *>> Parser.bytes1 ":".toUTF8 *>> ws *>>
        parseValue d >>== fun v =>
        Parser.pure (k, v)
  termination_by d => 4 * d + 1

/-- `, member` — one more object member. -/
def memberTail : Nat → Parser true (String × JsonValue)
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> member d
  termination_by d => 4 * d + 2

end

/-- **Parse a complete JSON text** (§2): optional whitespace, one value,
optional whitespace, then end of input. A text with anything after its value
(`{"a":1} {"evil":2}`) is refused, not read as its first value. Nesting deeper
than `maxDepth` is refused with a `Parse.Error`, never a stack overflow.

This is the **specification**. Compiled code runs `JsonValue.Fast.parse`
instead, wherever `Rfc8259/ValueFastEq.lean` is imported (the umbrella
`Rfc8259` imports it): `@[csimp] parse_eq_fast` proves the two equal,
error included. -/
def parse (s : String) (maxDepth : Nat := defaultMaxDepth) : Except Parse.Error JsonValue :=
  Parser.parseCompleteStr (ws *>> parseValue maxDepth <<* ws) s

/-! ## The printer

Compact output: no insignificant whitespace, members **in the order the value
holds them** (so a parsed object prints in document order), strings by
`printString`'s fixed escaping rule, numbers by `printNumber` (no exponent
form, no `Float`).

**Why a depth budget rather than structural recursion.** `JsonValue` would
admit structural recursion, but the budget is what states the round trip
exactly: `print? d j` succeeds precisely when `j` nests at most `d` deep,
which is precisely when `parseValue d` can read it back. A value too deep to
print is one the parser would have refused to build; `none` says so instead of
emitting a text the reader rejects. -/

/-- Serialize at nesting budget `depth`; `none` when the value nests deeper.
Stated by its equations (`print?_zero`, `print?_null`, …, `print?_arr`,
`print?_obj`, in `Rfc8259/ValueRoundTrip.lean`).
PENDING exposure (value computation, not interface): formality-aws's
`PostPolicy` proofs (`Condition.print?_toJson`, `Condition.print?_arr`,
`policyJson_text`) simp with this body; each should cite the equations
(NOTES.md, "What is exposed, and why"). -/
@[expose] def print? : Nat → JsonValue → Option String
  | 0, _ => none
  | _ + 1, .null => some "null"
  | _ + 1, .bool true => some "true"
  | _ + 1, .bool false => some "false"
  | _ + 1, .num n => some (printNumber n)
  | _ + 1, .str s => some (printString s)
  | d + 1, .arr items => do
      let parts ← items.mapM (print? d)
      some ("[" ++ String.intercalate "," parts ++ "]")
  | d + 1, .obj members => do
      let parts ← members.mapM (fun kv => do
        let v ← print? d kv.2
        some (printString kv.1 ++ ":" ++ v))
      some ("{" ++ String.intercalate "," parts ++ "}")

/-- **Serialize** at the default depth, `parse`'s. `none` only for a value
nested deeper than `defaultMaxDepth` — which `parse` cannot produce, and
would refuse.
Stated by `print_eq` (`Rfc8259/ValueRoundTrip.lean`).
PENDING exposure (value computation, not interface): formality-webauthn's
`Store.Core.strsColumn_print` and formality-auth-passkey's
`FactorClaims.encode_print` unfold it, as does formality-aws's
`policyJson_text`; they should cite `print_eq_some_printD` / `print_eq`
(NOTES.md, "What is exposed, and why"). -/
@[expose] def print (j : JsonValue) : Option String := print? defaultMaxDepth j

/-- Serialize, falling back to `"null"` for a value nested deeper than
`defaultMaxDepth` — `Rfc8259.printD`'s contract, for an emitter that wants a
`String` and builds values of bounded depth (a token's claims, a metadata
document). It *lies* about an over-deep value, which is why `print` is the
honest one; an emitter that cannot bound its depth uses `print`.
Stated by `printD_eq` (`Rfc8259/ValueRoundTrip.lean`).
PENDING exposure (value computation, not interface): formality-webauthn's
`Store.Core.strsColumn_print` and formality-auth-passkey's
`FactorClaims.encode_print` unfold it, as does formality-aws's
`policyJson_text`, and formality-oauth-as's `AccessTokenLegacy`
(`accessHeader_text`, `answerSigningInput_legacy`) and formality-oidc-op's
`IdClaims.payload_parse` simp with it; they
should cite `print_eq_some_printD` / `printD_eq` (NOTES.md, "What is exposed,
and why"). -/
@[expose] def printD (j : JsonValue) : String := (print j).getD "null"

/-! ## Members -/

/-- An object's member names in document order, repeats included; `[]` for
anything that is not an object.
PENDING exposure (value computation, not interface): formality-webauthn's
`ClientData.ofJson_names_distinct` relies on it definitionally; it should cite
`duplicateName?_eq` and `names_obj`. -/
@[expose] def names : JsonValue → List String
  | .obj ms => ms.map (·.1)
  | _ => []

/-- An object's names are its members' names, in order. -/
@[simp] theorem names_obj (ms : List (String × JsonValue)) :
    (JsonValue.obj ms).names = ms.map (·.1) := (rfl)

/-- **A member name the object repeats**, if any (the first, in document
order); `none` exactly when its names are pairwise distinct. The detector is
the package's one, `Parse.firstRepeated` (`Parse/Distinct.lean`), so its
theorem `firstRepeated_eq_none_iff` is this function's.
PENDING exposure (value computation, not interface): formality-webauthn's
`ClientData.ofJson_names_distinct` relies on it definitionally; it should cite
`duplicateName?_eq` and `names_obj`. -/
@[expose] def duplicateName? (v : JsonValue) : Option String :=
  Parse.firstRepeated v.names

/-- `duplicateName?` is the package's repeat detector on the names: its
specification is `Parse.firstRepeated`'s (`firstRepeated_eq_none_iff`). -/
theorem duplicateName?_eq (v : JsonValue) : v.duplicateName? = Parse.firstRepeated v.names := (rfl)

/-- The value of the **first** member named `key`; `none` for a missing name
or a value that is not an object. On an object whose names are distinct
(`duplicateName? = none`) it is also the last, so first-wins and last-wins
readers agree; on one with repeats, which to read is the caller's decision,
not this function's to hide.
PENDING exposure (value computation, not interface): ndugueo-project's
`Api/Compat.lean`, formality-mcp's `ClientListing.lean` and formality-oauth-as's
`Wire.lean` unfold it; the
`lookup_*` equations below state it. -/
@[expose] def lookup (v : JsonValue) (key : String) : Option JsonValue :=
  match v with
  | .obj ms => (ms.find? (·.1 == key)).map (·.2)
  | _ => none

/-! `names` and `lookup` are hidden procedures; these are their equations, one
per constructor, for a client that computes with them (formality-jose's
`lookup_eq_parse`). -/

@[simp] theorem lookup_obj (ms : List (String × JsonValue)) (key : String) :
    (JsonValue.obj ms).lookup key = (ms.find? (·.1 == key)).map (·.2) := (rfl)
@[simp] theorem lookup_null (key : String) : JsonValue.null.lookup key = none := (rfl)
@[simp] theorem lookup_bool (b : Bool) (key : String) : (JsonValue.bool b).lookup key = none := (rfl)
@[simp] theorem lookup_num (n : Decimal) (key : String) : (JsonValue.num n).lookup key = none := (rfl)
@[simp] theorem lookup_str (t : String) (key : String) : (JsonValue.str t).lookup key = none := (rfl)
@[simp] theorem lookup_arr (xs : List JsonValue) (key : String) :
    (JsonValue.arr xs).lookup key = none := (rfl)

@[simp] theorem names_null : JsonValue.null.names = [] := (rfl)
@[simp] theorem names_bool (b : Bool) : (JsonValue.bool b).names = [] := (rfl)
@[simp] theorem names_num (n : Decimal) : (JsonValue.num n).names = [] := (rfl)
@[simp] theorem names_str (t : String) : (JsonValue.str t).names = [] := (rfl)
@[simp] theorem names_arr (xs : List JsonValue) : (JsonValue.arr xs).names = [] := (rfl)

/-! ## Depth

**The convention: a scalar has depth `1`**, and a container one more than its
deepest element (`1` when empty) — so `depth` counts the levels of a document,
`[[1]]` being 3. It is the parser's count: `parseValue d` spends one unit of
its budget on every value it reads, scalars included (`parseValue 0` fails
before looking at the input), so `parseValue d` reads exactly the values with
`depth v ≤ d` — refusal of the deeper ones is `Rfc8259/Depth.lean`'s
`parseValue_depth_le`, acceptance of the shallower ones the round trip's
`print?_isSome_of_depth_le` and `parse_print?` (`Rfc8259/ValueRoundTrip.lean`).
With a scalar at `0` the same theorem would read `depth v < d`, an off-by-one
waiting to be written. -/

mutual
/-- Nesting depth: a scalar is `1`, a container one more than its deepest
element (`1` when empty). `parse s d` returns only values with `depth ≤ d`
(`parse_depth_le`), and `print? d j` succeeds when `depth j ≤ d`
(`print?_isSome_of_depth_le`).
`@[expose]`d: specification vocabulary — the measure `parse`'s and `print?`'s
bounds are stated in; its body is its meaning. -/
@[expose] def depth : JsonValue → Nat
  | .null | .bool _ | .num _ | .str _ => 1
  | .arr items => depthItems items + 1
  | .obj ms => depthMembers ms + 1

/-- The deepest item; `0` for none. `@[expose]`d with `depth`. -/
@[expose] def depthItems : List JsonValue → Nat
  | [] => 0
  | x :: xs => max (depth x) (depthItems xs)

/-- The deepest member value; `0` for none. `@[expose]`d with `depth`. -/
@[expose] def depthMembers : List (String × JsonValue) → Nat
  | [] => 0
  | (_, v) :: ms => max (depth v) (depthMembers ms)
end

end JsonValue
end Rfc8259
