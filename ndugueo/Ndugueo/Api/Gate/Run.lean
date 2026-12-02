-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Api.Gate
public import Check

public section
@[expose] section
/-!
# `Ndugueo.Api.Gate.Run` — the API surface gate's commands

`check`, `update`, `retire` and `main` for `Ndugueo.Api.Gate`'s snapshot, the
three-line executable an application lists as a suite. Their own module
(2026-11-17): they report through the suite harness
(`Check.reportCounts`), and an executable that imports `Check` is a suite,
linked against Lean's shared library (formality-core's `suiteLink`). The
snapshot types stay in `Ndugueo.Api.Gate`, which services and a deploy permit
import without becoming suites.

**`check` does not read today's surface file** (`current`,
2026-11-21). The file is a build output: `write` is its generator, and the
declaration's freshness test (`//checks:<pkg>.fresh-…`, the build system's own)
is its one judge — comparing, or refusing any copy. An
application that keeps such a file declares it (`Facts.generates`); an
undeclared one is checked by nobody, which is the declaration's absence, not
this gate's.
-/

open Rfc8259 (JsonValue)

open ApiCompat

namespace Ndugueo.Api.Gate

private def usage (app : String) : String :=
  s!"usage: {app}-api-surface [check | write | print | identity | update [--break \"<reason>\"] | retire <identity-prefix> \"<reason>\"]"

/-- Compare and report through `Check`, so the build gate reads a typed count. -/
def check (app : String) (cur : Surface) (dups : List String) (hexSha256 : ByteArray → String)
    (path : System.FilePath) (ads : List AdapterDecl := []) :
    IO UInt32 := do
  let label := s!"{app} api-surface"
  let mut passed := 0
  let mut failures : Array String := #[]
  if dups.isEmpty then passed := passed + 1
  else failures := failures ++ (dups.map fun d =>
    s!"dead route: {d} is declared more than once; the dispatcher serves only the first").toArray
  -- A bodyless route's input is read from the query, where every value is
  -- one string: a field of another kind fails on every request.
  let qp := cur.endpoints.flatMap Endpoint.queryProblems
  if qp.isEmpty then passed := passed + 1 else failures := failures ++ qp.toArray
  -- The current surface must survive its own rendering, or the snapshot it
  -- would be written as is not this surface.
  if cur.roundTrips then passed := passed + 1
  else failures := failures.push "the current surface does not re-render to the same bytes"
  match ← readSnapshot path with
  | .error e =>
      IO.println s!"{label}: {e}"
      IO.println s!"  record the released surface with: lake exe {app}-api-surface update"
      return ← Check.reportCounts label passed (failures.size + 1) (failures.push e)
  | .ok snap =>
  let bad := integrity hexSha256 snap
  if bad.isEmpty then passed := passed + 1 else failures := failures ++ bad.toArray
  let badAdapters := adapterProblems snap ads
  if badAdapters.isEmpty then passed := passed + 1 else failures := failures ++ badAdapters.toArray
  let curId := cur.identity hexSha256
  for r in snap.released do
    IO.println s!"{label}: released {r.identity}"
  IO.println s!"{label}: current  {curId}"
  -- Notes against the latest release only: they inform a reviewer, and the
  -- latest is what a reviewer compares with.
  if let some latest := snap.latest? then
    for f in (compareRelease ads latest cur).filter (!·.isBreaking) do
      IO.println s!"  note: {f.render}"
  let mut nBreaks := 0
  -- One check per endpoint of every unretired release: it still serves that
  -- release's clients, or it does not.
  for r in snap.released do
    let breaks := (compareRelease ads r cur).filter (·.isBreaking)
    for f in breaks do
      IO.eprintln s!"  BREAKING (clients of {r.short}): {f.render}"
    for o in r.surface.endpoints do
      if breaks.any (·.endpoint == o.label) then pure () else passed := passed + 1
    failures := failures ++ (breaks.map fun f => s!"[clients of {r.short}] {f.render}").toArray
    nBreaks := nBreaks + breaks.length
  if nBreaks == 0 && !(snap.released.any (·.identity == curId)) then
    IO.println s!"{label}: compatible with every released surface; `lake exe {app}-api-surface update` records it"
  if nBreaks > 0 then
    IO.eprintln s!"{label}: {nBreaks} breaking change(s). If intended, record them — retiring the releases they break — with:"
    IO.eprintln s!"  lake exe {app}-api-surface update --break \"<what old clients lose, and why that is acceptable>\""
  Check.reportCounts label passed failures.size failures

def update (app : String) (cur : Surface) (hexSha256 : ByteArray → String)
    (path : System.FilePath) (breakReason : Option String) (ads : List AdapterDecl := []) :
    IO UInt32 := do
  let curId := cur.identity hexSha256
  unless cur.roundTrips do
    IO.eprintln s!"{app}: refusing: the current surface does not re-render to the same bytes"
    return 1
  match ← readSnapshot path with
  | .error e =>
      if ← path.pathExists then
        IO.eprintln s!"refusing to overwrite an unreadable snapshot: {e}"
        return 1
      writeSnapshot path { released := [{ identity := curId, surface := cur }],
                           lineage := [{ src := none, dst := curId, kind := .initial }] }
      IO.println s!"recorded the initial surface {curId} in {path}"
      return 0
  | .ok snap =>
    let some latest := snap.latest?
      | IO.eprintln "refusing: the snapshot records no release"; return 1
    if latest.identity == curId then
      IO.println s!"the latest release is already {curId}; nothing to record"
      return 0
    let badAdapters := adapterProblems snap ads
    unless badAdapters.isEmpty do
      for b in badAdapters do IO.eprintln s!"  {b}"
      IO.eprintln "refusing: fix or delete the adapters above first"
      return 1
    let broken := breaksAgainst snap cur ads
    -- Unbroken releases stay protected. A surface equal to an older release
    -- is released again: it moves last rather than appearing twice.
    let keep := snap.released.filter fun r =>
      !broken.any (·.1.identity == r.identity) && r.identity != curId
    -- The protected releases that are protected only THROUGH adapters.
    let adapted := adaptedLines { snap with released := keep } cur ads
    let adaptedEdge : List Edge :=
      if adapted.isEmpty then [] else [{ src := some latest.identity, dst := curId, kind := .adapted adapted }]
    match broken, breakReason with
    | [], some _ =>
        IO.eprintln "refusing `--break`: the change breaks no released surface, so there is nothing to excuse"
        return 1
    | [], none =>
        let edge : Edge := match adaptedEdge with
          | [e] => e
          | _ => { src := some latest.identity, dst := curId, kind := .compatible }
        writeSnapshot path { released := keep ++ [{ identity := curId, surface := cur }],
                             lineage := snap.lineage ++ [edge] }
        for l in adapted do IO.println s!"  adapted: {l}"
        unless adapted.isEmpty do
          IO.println "  NOTE: the server does not yet apply adapters at runtime; these clients are certified servable, not served"
        IO.println s!"recorded {if adapted.isEmpty then "a compatible" else "an ADAPTED"} change {latest.identity} → {curId} \
({keep.length + 1} release(s) now protected)"
        return 0
    | _, none =>
        for (r, fs) in broken do
          for f in fs do IO.eprintln s!"  BREAKING (clients of {r.short}): {f.render}"
        IO.eprintln s!"refusing: the change breaks {broken.length} released surface(s). Record it deliberately with --break \"<reason>\"."
        return 1
    | _, some r =>
        if r.trimAscii.isEmpty then
          IO.eprintln "refusing: `--break` needs a reason a reviewer can read"
          return 1
        let retirements := broken.map fun (rel, _) =>
          ({ src := some rel.identity, dst := curId, kind := .retired r } : Edge)
        writeSnapshot path { released := keep ++ [{ identity := curId, surface := cur }],
                             lineage := snap.lineage ++ adaptedEdge ++
                               [{ src := some latest.identity, dst := curId, kind := .breaking r }] ++
                               retirements }
        for (rel, fs) in broken do
          for f in fs do IO.println s!"  recorded as broken (clients of {rel.short}): {f.render}"
          IO.println s!"  retired {rel.identity}"
        IO.println s!"recorded a BREAKING change {latest.identity} → {curId}"
        return 0

/-- Retire one release explicitly: no live client holds it any more. The
latest release cannot be retired — it is the one being served. -/
def retire (app : String) (path : System.FilePath) (prefix_ reason : String) : IO UInt32 := do
  if reason.trimAscii.isEmpty then
    IO.eprintln s!"{app}: refusing: a retirement needs a reason a reviewer can read"
    return 1
  match ← readSnapshot path with
  | .error e => IO.eprintln e; return 1
  | .ok snap =>
    match snap.released.filter (·.identity.startsWith prefix_), snap.latest? with
    | [r], some latest =>
        if r.identity == latest.identity then
          IO.eprintln "refusing: the latest release is the one being served; it cannot be retired"
          return 1
        writeSnapshot path { released := snap.released.filter (·.identity != r.identity),
                             lineage := snap.lineage ++
                               [{ src := some r.identity, dst := latest.identity, kind := .retired reason }] }
        IO.println s!"retired {r.identity}"
        return 0
    | [], _ => IO.eprintln s!"no released surface starts with `{prefix_}`"; return 1
    | _, _ => IO.eprintln s!"`{prefix_}` names more than one release; give more of the identity"; return 1

/-- The whole command line. -/
@[no_expose] def main {Env : Type} (app : String) (routes : List (AnyRoute Env))
    (hexSha256 : ByteArray → String) (path : System.FilePath) (args : List String)
    (adapters : List AdapterDecl := []) (current : Option System.FilePath := none) : IO UInt32 := do
  let cur := Surface.ofRoutes routes
  match args with
  | [] | ["check"] => check app cur (duplicateKeys routes) hexSha256 path adapters
  | ["write"] =>
      match current with
      | none =>
        IO.eprintln s!"{app}: this application keeps no file of today's surface (no `current` path)"
        return 2
      | some cp =>
        IO.FS.writeFile cp (renderCurrent cur)
        IO.println s!"wrote {cp}"
        return 0
  | ["print"] =>
      IO.println (jsonPretty cur.canonical)
      IO.println s!"identity: {cur.identity hexSha256}"
      return 0
  | ["identity"] =>
      IO.println (cur.identity hexSha256)
      return 0
  | ["update"] => update app cur hexSha256 path none adapters
  | ["update", "--break", r] => update app cur hexSha256 path (some r) adapters
  | ["retire", p, r] => retire app path p r
  | _ =>
      IO.eprintln (usage app)
      return 2

end Ndugueo.Api.Gate
