-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Rfc8259.Lexical
public import Rfc8259.ListJson
public import Rfc8259.Value
-- `Rfc8259.parse`, the `Lean.Json` view the first suite drives and the second
-- compares against.
public import Rfc8259.LeanJson
import Rfc8259.LeanBridge
public import Rfc8259.Bounded

public section

open Parse Check

/-! # formality-rfc8259's suite

Behavioural coverage for the JSON parser and printers, complementing the
`#guard` vectors compiled into the modules and the kernel-checked vectors
(`Rfc8259/KernelChecked.lean`): these can report *why* a case failed and
assert the rejection *position*. Moved from formality-parse's `parsetest`
with the package (slice S1 of the parse split, FP-q4qxw1zn), unchanged.

The corpus-driven conformance run is `lake exe conformance`, because
JSONTestSuite is a separate repository and is deliberately not vendored here.
-/

def jsonSuite : CheckM Unit := do
  let p (s : String) := Rfc8259.parse s
  -- RFC 8259 §13 examples and the shapes around them
  checkAccepted "json: empty object" (p "{}")
  checkAccepted "json: empty array" (p "[]")
  checkAccepted "json: nested" (p "{\"a\":[1,2,3],\"b\":null}")
  checkAccepted "json: all literals" (p "[true,false,null]")
  checkAccepted "json: surrogate pair" (p "\"\\uD83D\\uDE00\"")
  checkAccepted "json: leading/trailing ws" (p "  [ 1 , 2 ]  ")
  checkAccepted "json: escapes" (p "\"\\n\\t\\\"\\\\\\/\"")
  checkAccepted "json: exponent" (p "[1e3,1E+3,1e-3,-1.5e-3]")
  -- Numbers: the rejections RFC 8259 §6 requires
  checkRejected "json: leading zero" (p "01")
  checkRejected "json: negative leading zero" (p "-01")
  checkRejected "json: bare fraction" (p ".5")
  checkRejected "json: trailing point" (p "5.")
  checkRejected "json: unary plus" (p "+1")
  checkRejected "json: NaN" (p "NaN")
  checkRejected "json: Infinity" (p "Infinity")
  checkRejected "json: hex" (p "0x1F")
  checkRejected "json: exponent out of range" (p "[123123e100000]")
  -- Strings: §7
  checkRejected "json: lone high surrogate" (p "\"\\uD800\"")
  checkRejected "json: lone low surrogate" (p "\"\\uDC00\"")
  checkRejected "json: raw control char" (p "\"a\u0001b\"")
  checkRejected "json: unterminated string" (p "\"abc")
  checkRejected "json: single quotes" (p "'a'")
  -- Structure
  checkRejected "json: trailing comma in array" (p "[1,]")
  checkRejected "json: trailing comma in object" (p "{\"a\":1,}")
  checkRejected "json: unquoted key" (p "{a:1}")
  checkRejected "json: missing comma" (p "[1 2]")
  checkRejected "json: trailing document" (p "{\"a\":1} {\"b\":2}")
  checkRejected "json: unbalanced bracket" (p "[1,2,3]]")
  checkRejected "json: empty input" (p "")
  -- The depth bound is exact, and is a rejection rather than a crash
  checkAccepted "json: depth at limit" (Rfc8259.parse "[[[[[]]]]]" 5)
  checkRejected "json: depth over limit" (Rfc8259.parse "[[[[[]]]]]" 4)
  checkRejected "json: depth zero rejects everything" (Rfc8259.parse "null" 0)
  -- Round-trip on the values the printer can produce
  let roundTrips (name s : String) : CheckM Unit :=
    match Rfc8259.parse s with
    | .error _ => check s!"json rt: {name} (parse failed)" false
    | .ok v =>
      match Rfc8259.print v with
      | none => check s!"json rt: {name} (print failed)" false
      | some out =>
        match Rfc8259.parse out with
        | .error _ => check s!"json rt: {name} (reparse failed)" false
        | .ok v2 => check s!"json rt: {name}" (v == v2)
  roundTrips "object" "{\"a\":[1,2,3],\"b\":null}"
  roundTrips "nested arrays" "[[[[1]]]]"
  roundTrips "escapes" "\"a\\nb\\\"c\""
  roundTrips "numbers" "[0,-1,1.5,1e3,1e-3]"
  roundTrips "unicode" "\"\\uD83D\\uDE00 caf\\u00e9\""

/-- Which containers `nest` stacks. -/
inductive NestKind where
  | array | object | mixed

/-- `n` containers around `1`, so a text of depth `n + 1`: arrays (`[[1]]`),
objects (`{"a":{"a":1}}`), or alternating — an array in a member's value at
every other level (`[{"a":[1]}]`). -/
def nest (k : NestKind) (n : Nat) : String := Id.run do
  let isArray (i : Nat) : Bool :=
    match k with
    | .array => true
    | .object => false
    | .mixed => i % 2 == 0
  let mut opens := ""
  let mut closes := ""
  for i in [0:n] do
    opens := opens ++ (if isArray i then "[" else "{\"a\":")
    closes := (if isArray i then "]" else "}") ++ closes
  return opens ++ "1" ++ closes

/-- The stack's own value (`JsonValue`, Lean-free): the same verdicts as the
`Lean.Json` view on every case above (they are one parser, by
`JsonValue.toLean_parse`; this checks the compiled code agrees), and the
round trip with `==` on the value — order and repeated names included, which
the `Lean.Json` view cannot express. -/
def jsonValueSuite : CheckM Unit := do
  let p (s : String) := Rfc8259.JsonValue.parse s
  let agree (s : String) : CheckM Unit :=
    check s!"json value: same verdict as the Lean.Json view on {s.quote}"
      ((p s).toOption.isSome == (Rfc8259.parse s).toOption.isSome)
  for s in ["{}", "[]", "{\"a\":[1,2,3],\"b\":null}", "[true,false,null]",
            "\"\\uD83D\\uDE00\"", "  [ 1 , 2 ]  ", "[1e3,1E+3,1e-3,-1.5e-3]", "01", "-01",
            ".5", "5.", "+1", "NaN", "[123123e100000]", "\"\\uD800\"", "\"a\u0001b\"",
            "[1,]", "{\"a\":1,}", "{a:1}", "{\"a\":1} {\"b\":2}", ""] do
    agree s
  checkEq "json value: members kept in document order, repeats kept"
    ((p "{\"b\":1,\"a\":2,\"b\":3}").toOption.map Rfc8259.JsonValue.names) (some ["b", "a", "b"])
  check "json value: a number is its exact decimal"
    ((p "-1.50").toOption == some (.num ⟨-150, 2⟩))
  checkRejected "json value: depth over limit" (Rfc8259.JsonValue.parse "[[[[[]]]]]" 4)
  checkAccepted "json value: depth at limit" (Rfc8259.JsonValue.parse "[[[[[]]]]]" 5)
  -- The default bound, exactly (`parse_depth_le_default`, Rfc8259/Depth.lean):
  -- depth `defaultMaxDepth` reads and is that deep, one more is refused. Both
  -- container kinds, and an array directly in a member's value — the case
  -- `depthSpec`'s counter gets wrong — at every other level.
  let depthOf (s : String) : Option Nat := (p s).toOption.map Rfc8259.JsonValue.depth
  checkEq "json value: arrays at depth defaultMaxDepth read, and are that deep"
    (depthOf (nest .array (Rfc8259.defaultMaxDepth - 1))) (some Rfc8259.defaultMaxDepth)
  checkRejected "json value: arrays at depth defaultMaxDepth + 1 refused"
    (p (nest .array Rfc8259.defaultMaxDepth))
  checkEq "json value: objects at depth defaultMaxDepth read, and are that deep"
    (depthOf (nest .object (Rfc8259.defaultMaxDepth - 1))) (some Rfc8259.defaultMaxDepth)
  checkRejected "json value: objects at depth defaultMaxDepth + 1 refused"
    (p (nest .object Rfc8259.defaultMaxDepth))
  checkEq "json value: arrays in members at depth defaultMaxDepth read, and are that deep"
    (depthOf (nest .mixed (Rfc8259.defaultMaxDepth - 1))) (some Rfc8259.defaultMaxDepth)
  checkRejected "json value: arrays in members at depth defaultMaxDepth + 1 refused"
    (p (nest .mixed Rfc8259.defaultMaxDepth))
  check "json value: the member-list view refuses the same text"
    (Rfc8259.ListJson.parse (nest .mixed Rfc8259.defaultMaxDepth) matches .error _)
  let roundTrips (name s : String) : CheckM Unit :=
    match p s with
    | .error _ => check s!"json value rt: {name} (parse failed)" false
    | .ok v =>
      match Rfc8259.JsonValue.print v with
      | none => check s!"json value rt: {name} (print failed)" false
      | some out => check s!"json value rt: {name}" ((p out).toOption == some v)
  roundTrips "object" "{\"a\":[1,2,3],\"b\":null}"
  roundTrips "repeated names, out of order" "{\"z\":1,\"a\":{\"z\":2,\"z\":3},\"z\":4}"
  roundTrips "objects in objects" "{\"a\":{\"b\":{\"c\":{}}}}"
  roundTrips "escapes in names and values" "{\"q\\\"\\n\":\"a\\u0001b\"}"
  roundTrips "numbers" "[0,-1,1.5,1e3,1e-3,-0.000]"
  roundTrips "unicode" "\"\\uD83D\\uDE00 caf\\u00e9\""

open Rfc8259.JsonValue in
/-- The compiled printer (the fast twin, by `@[csimp]`) on every C0 control
character: what `print?_noControl` states, observed on the code that runs. -/
def lineSafeSuite : CheckM Unit := do
  let ctl := String.ofList ((List.range 0x20).map Char.ofNat)
  let v : Bounded 3 := .obj [("k" ++ ctl, .arr [.str ctl, .num ⟨-15, 3⟩])]
  let t := (v.weaken (by decide)).print
  check "line safety: a member name and a string holding every control character print with none"
    (t.toList.all (fun c => c.toNat ≥ 0x20))
  check "line safety: …and the text reads back"
    ((parse t).toOption == some v.val)
  check "bounded: lookup reads one level down"
    (((Bounded.parse "{\"a\":{\"b\":[1]}}" 4).toOption.bind (·.lookup "a")).map (·.val)
      == some (.obj [("b", .arr [.num ⟨1, 0⟩])]))

def main : IO UInt32 :=
  Check.main "formality-rfc8259"
    [ ("RFC 8259 (JSON)", jsonSuite), ("RFC 8259 (JsonValue)", jsonValueSuite),
      ("line safety and bounds", lineSafeSuite) ]
