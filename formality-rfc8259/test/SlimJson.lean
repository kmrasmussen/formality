-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.ValueFastEq
import Check

/-!
# `slimjson` — the Lean-free JSON value, in an executable that links no libLean

The claim that a JSON consumer need not link libLean, as something that
runs. This root imports `Rfc8259.ValueFastEq` and formality-core's `Check`
(the suites' report channel, itself Lean-free) and nothing else —
`ValueFastEq` so that `JsonValue.parse` compiles to the fast parser
(`@[csimp] parse_eq_fast`) — so its run-time closure is `ValueFastEq`, `ValueFast`,
`Value`, `Lexical`, `Parse.Theory`, `Parse.Core`, `Parse.Distinct`, `Check`
and `Init`: no `Lean*` module. Its emitted C therefore calls
`lean_initialize_runtime_module()`, not
`lean_initialize()`, and the link drops libLean.

It also checks, at run time, the facts the theorems state: a document parses
to the expected `JsonValue` (members in order, a repeat kept, exact
decimals), prints, and the printed text parses back to the same value.
Exits non-zero on any failure.
-/

open Rfc8259

def doc : String :=
  " {\"name\" : \"slim\", \"n\" : [1, -2.50, 1E+03], \"ok\" : true, \"n\" : null,\n" ++
  "   \"nested\" : {\"q\\\"\" : \"line\\nbreak \\uD834\\uDD1E\"}} "

def expected : JsonValue :=
  .obj [("name", .str "slim"),
        ("n", .arr [.num ⟨1, 0⟩, .num ⟨-250, 2⟩, .num ⟨1000, 0⟩]),
        ("ok", .bool true),
        ("n", .null),
        ("nested", .obj [("q\"", .str ("line\nbreak " ++ String.singleton (Char.ofNat 0x1D11E)))])]

/-- The suite's state: checks passed, and the labels of those that failed. -/
structure Tally where
  passed : Nat := 0
  failed : Array String := #[]

def check (t : IO.Ref Tally) (label : String) (ok : Bool) : IO Unit := do
  IO.println s!"  {if ok then "ok  " else "FAIL"} {label}"
  t.modify fun s => if ok then { s with passed := s.passed + 1 } else { s with failed := s.failed.push label }

def main : IO UInt32 := do
  let t ← IO.mkRef ({} : Tally)
  match JsonValue.parse doc with
  | .error e => check t s!"the document parses (expected {e.expected} at {e.pos})" false
  | .ok v =>
    check t "the document parses to the expected value" (v == expected)
    check t "the repeated name is kept" (v.duplicateName? == some "n")
    match JsonValue.print v with
    | none => check t "the value prints" false
    | some out =>
      IO.println s!"  printed: {out}"
      check t "the printed text parses back to the same value"
        (match JsonValue.parse out with | .ok w => w == v | .error _ => false)
  check t "trailing input is refused"
    (match JsonValue.parse "{\"a\":1} {\"b\":2}" with | .ok _ => false | .error _ => true)
  check t "nesting beyond the bound is refused, not overflowed"
    (match JsonValue.parse (String.ofList (List.replicate 10000 '[')) with
     | .ok _ => false | .error _ => true)
  let r ← t.get
  -- Reported through formality-core's `Check` (itself Lean-free at run time),
  -- like every suite in this package.
  Check.reportCounts "slimjson" r.passed r.failed.size r.failed
