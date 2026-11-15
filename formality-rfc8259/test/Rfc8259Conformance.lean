-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259
-- The differential oracle is `Lean.Json.parse`, so the bridge by name
-- (FP-5rptb5z3: the umbrella no longer re-exports it).
import Rfc8259.LeanBridge
import Rfc8259.Theory
open Parse

/-- The corpus is not vendored (separate repository, separate licence), so it is
passed in. That makes an *absent* corpus the likely failure mode rather than an
unlikely one -- and a run over zero files reports "0 pass, 0 FAIL", which is
indistinguishable from success. This gate would then stay green against a
totally broken parser. So the runner fails closed: no path, no directory, or
implausibly few cases is an error, not a pass.

The bound is 250 rather than the corpus's 318: files that are not valid UTF-8
are skipped (they test a different axis), which leaves 293 countable cases in
the upstream corpus today. The number only has to be high enough that an empty
or truncated checkout cannot slip through. -/
def minCases : Nat := 250

/-- JSONTestSuite conformance + differential oracle against `Lean.Json`.

Pass the path to `test_parsing/`. Exits non-zero if any must-accept case is
rejected, any must-reject case is accepted, or the corpus is missing. -/
def main (args : List String) : IO UInt32 := do
  let some dirArg := args.head? | do
    IO.eprintln "conformance: no corpus path given (expected the JSONTestSuite test_parsing/ directory)"
    return 1
  let dir : System.FilePath := dirArg
  unless (← dir.isDir) do
    IO.eprintln s!"conformance: {dir} is not a directory"
    return 1
  let mut yPass := 0; let mut yFail : Array String := #[]
  let mut nPass := 0; let mut nFail : Array String := #[]
  let mut iAcc := 0; let mut iRej := 0
  let mut agree := 0; let mut disagree : Array String := #[]
  for entry in (← dir.readDir) do
    let name := entry.fileName
    let bytes ← IO.FS.readBinFile entry.path
    -- only feed valid UTF-8 to both; invalid-UTF-8 files are a separate axis
    let some s := String.fromUTF8? bytes | continue
    -- The stack's own value is the verdict; the differential compares its
    -- `Lean.Json` view (`JsonValue.toLean`, the bridge) with Lean's parser.
    let value := (Rfc8259.JsonValue.parse s).toOption
    let ours := value.map Rfc8259.JsonValue.toLean
    -- The bridge's own parser must agree with that view (a theorem,
    -- `JsonValue.toLean_parse`; checked here on the compiled code too).
    if (Rfc8259.parse s).toOption != ours then
      disagree := disagree.push s!"{name}: Rfc8259.parse and JsonValue.parse disagree"
    let theirs := (Lean.Json.parse s).toOption
    -- differential oracle: same input, same type, compare outcomes
    match ours, theirs with
    | some a, some b => if a == b then agree := agree + 1
                        else disagree := disagree.push s!"{name}: value differs"
    | none, none => agree := agree + 1
    | some _, none => disagree := disagree.push s!"{name}: we accept, Lean rejects"
    | none, some _ => disagree := disagree.push s!"{name}: we reject, Lean accepts"
    if name.startsWith "y_" then
      if ours.isSome then yPass := yPass + 1 else yFail := yFail.push name
    else if name.startsWith "n_" then
      if ours.isNone then nPass := nPass + 1 else nFail := nFail.push name
    else if name.startsWith "i_" then
      if ours.isSome then iAcc := iAcc + 1 else iRej := iRej + 1
  IO.println s!"must-accept (y_): {yPass} pass, {yFail.size} FAIL"
  for f in yFail do IO.println s!"    FAIL {f}"
  IO.println s!"must-reject (n_): {nPass} pass, {nFail.size} FAIL"
  for f in nFail do IO.println s!"    FAIL {f}"
  IO.println s!"impl-defined (i_): {iAcc} accepted, {iRej} rejected (either is conformant)"
  IO.println s!"differential vs Lean.Json: {agree} agree, {disagree.size} differ"
  for d in disagree do IO.println s!"    DIFF {d}"
  let seen := yPass + yFail.size + nPass + nFail.size + iAcc + iRej
  if seen < minCases then
    IO.eprintln s!"conformance: only {seen} cases found in {dir}, expected at least {minCases} -- refusing to report success on an empty or partial corpus"
    return 1
  if yFail.size > 0 || nFail.size > 0 then return 1
  return 0
