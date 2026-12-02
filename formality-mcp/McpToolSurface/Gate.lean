-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpToolSurface
public import Check

public section
@[expose] section
/-!
# `Mcp.ToolSurface.Gate` — the surface gate's `main`

The executable side of `McpToolSurface`: read the ledger, judge today's surface
against it, and report the counts through the suite harness (`Check.reportCounts`). Its own module
(2026-11-17) so that importing the surface's types and judgement
does not import the harness: an executable that imports `Check` is a suite,
and links Lean as a shared library (formality-core's `suiteLink`), which a
service must not. The gate executables import this module; everything else
imports `McpToolSurface`.

**Staleness is not judged here** (2026-11-21): the generated file is a build
output — the gate's declared-artefact freshness test (`//checks:<pkg>.fresh-…`)
compares or refuses any copy, and is its one judge. `check` reads only the
ledger and today's surface; `write` is the generator.
-/

open ApiCompat
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

namespace Mcp.ToolSurface.Gate

def usage (exe : String) : String := String.intercalate "\n"
  [ s!"usage: {exe} [check]            refuse a surface that breaks a released one's clients (the gate runs this)"
  , s!"       {exe} write              write today's surface file from the dispatched tool list (the generator)"
  , s!"       {exe} release NAME       record today's surface as released, named by the deployed commit (refused if it breaks one)"
  , s!"       {exe} retire NAME WHY    take a release out of the protected set: no client can still hold its list"
  , s!"       {exe} backfill-hints NAME HOW"
  , s!"                                record today's annotations for a release whose annotations were not recorded,"
  , s!"                                refused unless every one of its tools is served today with the same recorded"
  , s!"                                arguments and result; HOW is the evidence that its annotations were today's"
  , s!"       {exe} print              today's surface" ]

def readLedger (path : System.FilePath) : IO (Except String Ledger) := do
  unless ← path.pathExists do return .error s!"{path} does not exist"
  match JsonValue.parse (← IO.FS.readFile path) with
  | .error e => return .error s!"{path}: {e}"
  | .ok j => return (Ledger.ofJson j).mapError (s!"{path}: " ++ ·)

/-- **The gate**, for one server's tool surface. `surfacePath` is the
generated file, `ledgerPath` the ledger, both relative to the package
directory the gate runs suites in. -/
def main (exe : String) (now : Surface) (surfacePath ledgerPath : System.FilePath)
    (args : List String) : IO UInt32 := do
  let fail (m : String) : IO UInt32 := do IO.eprintln s!"{exe}: {m}"; return 1
  match args with
  | [] | ["check"] =>
    let mut passed := 0
    let mut failures : Array String := #[]
    if now.roundTrips then passed := passed + 1
    else failures := failures.push "today's surface does not re-render to the same bytes"
    let names := now.names
    if names.eraseDups.length == names.length then passed := passed + 1
    else failures := failures.push s!"two tools share a name: {names}"
    match ← readLedger ledgerPath with
    | .error e => failures := failures.push e
    | .ok l =>
      passed := passed + 1
      let ps := problems l now
      for r in l.unretired do
        if (breaks r.surface now).isEmpty then passed := passed + 1
      failures := failures ++ (ps.map describeProblem).toArray
      if ps.isEmpty then
        IO.println s!"{exe}: {now.tools.length} tool(s) ({", ".intercalate names}); serves the clients of \
          {l.unretired.length} unretired release(s) of {l.releases.length} recorded"
        if let some latest := l.unretired.getLast? then
          for n in notes latest.surface now do IO.println s!"  note (since {latest.name}): {n}"
    Check.reportCounts exe passed failures.size failures
  | ["write"] =>
    IO.FS.writeFile surfacePath (render now.toJson)
    IO.println s!"{exe}: wrote {surfacePath}"
    return 0
  | ["print"] => IO.print (render now.toJson); return 0
  | ["release", name] =>
    let l ← if ← ledgerPath.pathExists then
        match ← readLedger ledgerPath with
        | .ok l => pure l
        | .error e => return ← fail e
      else pure ⟨[]⟩
    if l.releases.any (·.name == name) then return ← fail s!"a release named '{name}' is recorded already"
    let ps := problems l now
    unless ps.isEmpty do
      for p in ps do IO.eprintln s!"{exe}: {describeProblem p}"
      return ← fail "refusing: today's surface breaks the clients above; retire their release (with the reason) first"
    let l' : Ledger := { l with releases := l.releases ++ [{ name, surface := now }] }
    IO.FS.writeFile ledgerPath (render l'.toJson)
    IO.println s!"{exe}: recorded '{name}' in {ledgerPath}"
    return 0
  | ["retire", name, why] =>
    if why.trimAscii.isEmpty then return ← fail "a retirement needs its reason"
    match ← readLedger ledgerPath with
    | .error e => fail e
    | .ok l =>
      unless l.releases.any (·.name == name) do return ← fail s!"no release named '{name}'"
      let l' := { l with releases := l.releases.map fun (r : Release) =>
        if r.name == name then { r with retired := some why } else r }
      IO.FS.writeFile ledgerPath (render l'.toJson)
      IO.println s!"{exe}: retired '{name}'"
      return 0
  | ["backfill-hints", name, how] =>
    if how.trimAscii.isEmpty then return ← fail "a backfill needs its evidence"
    match ← readLedger ledgerPath with
    | .error e => fail e
    | .ok l =>
      let some r := l.find? name | return ← fail s!"no release named '{name}'"
      match backfillHints now r how with
      | .error e => fail e
      | .ok r' =>
        let l' := { l with releases := l.releases.map fun (x : Release) => if x.name == name then r' else x }
        IO.FS.writeFile ledgerPath (render l'.toJson)
        IO.println s!"{exe}: recorded today's annotations for '{name}'"
        return 0
  | _ => IO.eprintln (usage exe); return 2

end Mcp.ToolSurface.Gate
