-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.NoControl
import Spec

/-!
# Line safety as a policy, with a printer it rejects

`JsonValue.print?_noControl` (`Rfc8259/NoControl.lean`) is a fact about
`print?`. Stated as a property of *printers* — whatever a printer writes holds
no character below U+0020 — it has a plausible wrong implementation, and this
file exhibits it: the printer whose escape writes a line feed raw. A plain
file, as `DepthSpec.lean` is, so the counter is not part of the library.
-/

namespace Rfc8259
namespace JsonValue

/-! ## Teeth: the printer that writes a raw line feed -/

namespace Slip

/-- `escapeChar` with one slip: a line feed is written as itself. -/
def escapeChar (c : Char) : String :=
  if c == '\n' then "\n" else Rfc8259.escapeChar c

/-- `printString` over the slipped escape. -/
def printString (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- `print?` over the slipped `printString`, otherwise unchanged. -/
def print? : Nat → JsonValue → Option String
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

end Slip

/-- The slipped printer writes `"a⏎b"` with the line feed raw. -/
theorem slip_print?_lf : Slip.print? 1 (.str "a\nb") = some "\"a\nb\"" := by decide

/-- **The line-safety policy** (FP-pvvnqsjs): whatever a printer writes holds
no character below U+0020 — the property a line-framed transport (MCP stdio,
an event-stream `data:` line) puts the text on one line by. The
implementation is `print?` (so `print`, `printD`, `jsonText`); the counter is
the printer whose escape writes a line feed raw — the slip of someone who
reads §7 as "escape the quote and the backslash" and lets the reader cope. -/
def lineSafeSpec : Formality.Spec (Nat → JsonValue → Option String) where
  prop p := ∀ d j s, p d j = some s → NoControl s
  impl := print?
  satisfies := fun _ _ _ h => print?_noControl h
  counter := Slip.print?
  rejects := by
    intro h
    have := h 1 (.str "a\nb") _ slip_print?_lf
    revert this
    decide

end JsonValue
end Rfc8259
