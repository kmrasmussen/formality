-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpProgramDriveChecks

public section

/-! `mcp-program-drive`: `McpProgramDriveChecks.drive`, every case printed.
Exit 0 only if the run held (`Tally.ok`). -/

def main : IO UInt32 := do
  let (tp, tw) ← ProgramDrive.drive IO.println
  IO.println s!"mcp-program-drive: program route {tp.same} same, {tp.known} KNOWN, {tp.differ} differ; Worker admission {tw.same} same, {tw.known} KNOWN, {tw.differ} differ"
  return if tp.ok && tw.ok then 0 else 1
