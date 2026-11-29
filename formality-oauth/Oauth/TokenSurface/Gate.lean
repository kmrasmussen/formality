-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.TokenSurface
public import Check

public section
@[expose] section
/-!
# `Oauth.TokenSurface.Gate` — the surface gate's `main`

The executable side of `Oauth.TokenSurface`: read the ledger, judge today's surface
against it, and report the counts through the suite harness (`Check.reportCounts`). Its own module so that importing the surface's types and judgement
does not import the harness: an executable that imports `Check` is a suite,
and links Lean as a shared library (formality-core's `suiteLink`), which a
service must not. The gate executables import this module; everything else
imports `Oauth.TokenSurface`.

**Staleness is not judged here**: the generated file
is a build output — the declaration's freshness test compares or refuses any copy, and is its one judge. `check` reads only the ledger and today's surface; `write`
is the generator.
-/

open Rfc8259 (JsonValue)

namespace Oauth.TokenSurface.Gate

def usage (exe : String) : String := String.intercalate "\n"
  [ s!"usage: {exe} [check]            refuse a declaration its reader disagrees with, or a reader that refuses a released release's tokens"
  , s!"       {exe} write              write today's surface file (the generator; the build runs it)"
  , s!"       {exe} release NAME       record today's surface as released, named by the deployed commit"
  , s!"       {exe} retire NAME WHY    take a release out of the protected set (e.g. every token it minted has expired)"
  , s!"       {exe} backfill NAME WHICH HOW   record a release that predates the files, from the named surface WHICH, saying HOW it was established"
  , s!"       {exe} print [WHICH]      today's surface, or a named one" ]

def readLedger (path : System.FilePath) : IO (Except String Ledger) := do
  unless ← path.pathExists do return .error s!"{path} does not exist"
  match JsonValue.parse (← IO.FS.readFile path) with
  | .error e => return .error s!"{path}: {e}"
  | .ok j => return (Ledger.ofJson j).mapError (s!"{path}: " ++ ·)

/-- **The gate**, for one package's token surface. `selfChecks` are the
named checks of the recorded halves against the code (each `true` to pass);
`named` are further surfaces the code can state — a release's that predates
the files, from readers the package keeps (`backfill`). -/
def main (exe : String) (now : Surface) (selfChecks : List (String × Bool))
    (named : List (String × Surface)) (surfacePath ledgerPath : System.FilePath)
    (args : List String) : IO UInt32 := do
  let fail (m : String) : IO UInt32 := do IO.eprintln s!"{exe}: {m}"; return 1
  match args with
  | [] | ["check"] =>
    let mut passed := 0
    let mut failures : Array String := #[]
    for (what, ok) in selfChecks do
      if ok then passed := passed + 1 else failures := failures.push s!"the recorded surface disagrees with the code: {what}"
    if now.ids.eraseDups.length == now.ids.length then passed := passed + 1
    else failures := failures.push s!"two formats share an id: {now.ids}"
    let self := breaks now now []
    if self.isEmpty then passed := passed + 1
    else failures := failures ++ (self.map fun b => s!"today's verifier refuses today's tokens: {b.describe}").toArray
    match ← readLedger ledgerPath with
    | .error e => failures := failures.push e
    | .ok l =>
      passed := passed + 1
      let ps := problems l now
      for r in l.unretired do
        if (breaks r.surface now []).isEmpty then passed := passed + 1
      failures := failures ++ (ps.map describeProblem).toArray
      if ps.isEmpty then
        IO.println s!"{exe}: {now.formats.length} format(s) ({", ".intercalate now.ids}); reads the tokens of \
          {l.unretired.length} unretired release(s) of {l.releases.length} recorded"
        if let some latest := l.unretired.getLast? then
          for n in notes latest.surface now do IO.println s!"  note (since {latest.name}): {n}"
    Check.reportCounts exe passed failures.size failures
  | ["write"] =>
    IO.FS.writeFile surfacePath (render now.toJson)
    IO.println s!"{exe}: wrote {surfacePath}"
    return 0
  | ["print"] => IO.print (render now.toJson); return 0
  | ["print", which] =>
    match named.lookup which with
    | some s => IO.print (render s.toJson); return 0
    | none => fail s!"no surface named '{which}' (known: {named.map (·.1)})"
  | ["backfill", name, which, how] =>
    let some s := named.lookup which | return ← fail s!"no surface named '{which}' (known: {named.map (·.1)})"
    if how.trimAscii.isEmpty then return ← fail "a backfill needs to say how it was established"
    let l ← if ← ledgerPath.pathExists then
        match ← readLedger ledgerPath with
        | .ok l => pure l
        | .error e => return ← fail e
      else pure ⟨[]⟩
    if l.releases.any (·.name == name) then return ← fail s!"a release named '{name}' is recorded already"
    IO.FS.writeFile ledgerPath (render ({ l with releases := l.releases ++ [{ name, surface := s, how := some how }] } : Ledger).toJson)
    IO.println s!"{exe}: recorded '{name}' (surface '{which}', after the fact) in {ledgerPath}"
    return 0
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
      return ← fail "refusing: today's verifier refuses the tokens above; retire their release (with the reason) first"
    IO.FS.writeFile ledgerPath (render ({ l with releases := l.releases ++ [{ name, surface := now }] } : Ledger).toJson)
    IO.println s!"{exe}: recorded '{name}' in {ledgerPath}"
    return 0
  | ["retire", name, why] =>
    if why.trimAscii.isEmpty then return ← fail "a retirement needs its reason"
    match ← readLedger ledgerPath with
    | .error e => fail e
    | .ok l =>
      unless l.releases.any (·.name == name) do return ← fail s!"no release named '{name}'"
      let l' : Ledger := { l with releases := l.releases.map fun (r : Release) =>
        if r.name == name then { r with retired := some why } else r }
      IO.FS.writeFile ledgerPath (render l'.toJson)
      IO.println s!"{exe}: retired '{name}'"
      return 0
  | _ => IO.eprintln (usage exe); return 2

end Oauth.TokenSurface.Gate
