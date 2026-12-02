-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Api.Diff
public import Ndugueo.Api.Canonical

public section
@[expose] section

/-
  Ndugueo.Api.Gate — "a breaking API change is a refused build, not a broken
  client".

  An application commits its RELEASED surfaces as `api-surface.json` and ships a
  three-line executable:

  ```lean
  import Ndugueo.Api.Gate.Run
  def main (args : List String) : IO UInt32 :=
    Ndugueo.Api.Gate.main "my-app" MyApp.routes hexSha256 "api-surface.json" args
  ```

  listed as a suite in the manifest, so the project's build gate runs it on
  every gate run.

  | command | what it does |
  |---|---|
  | `check` (default) | compares today's routes with EVERY released surface not yet retired; **fails on any breaking finding**, naming the release, endpoint and JSON path; passes additive changes with notes |
  | `update` | records today's surface as released — **refused if it breaks any unretired release** |
  | `update --break "<why>"` | records a breaking change: every release it breaks is RETIRED, with the reason, in the lineage — the reviewable act |
  | `retire <identity-prefix> "<why>"` | retires one release explicitly (no live client holds it) |
  | `write` | regenerate today's surface file, for an application that keeps one (`current`) |
  | `print` | the canonical surface and its identity |
  | `identity` | the identity alone, for a client build to embed |

  ## Why every released surface, and not only the last

  Response compatibility does not compose (`Teeth.response_not_compose`): a
  change can be compatible with the last release and still break a client that
  holds the one before. So the snapshot keeps every release a client may still
  hold, and the gate checks today's routes against each of them. A release
  leaves the list only by an explicit act — `retire`, or `update --break` —
  and that act is recorded with its reason.

  ## Why an intentional break is a FLAG with a REASON, and not an edit

  The failure mode being designed against is "the gate was red, so somebody
  regenerated the snapshot". If `update` silently accepted breaks, the snapshot
  would be a ratchet nobody reads. Instead a break needs `--break` and a
  sentence, which lands in `lineage` — so the diff a reviewer sees contains,
  in one place, the new surface AND the statement that old clients will
  break and why. A hand edit to the snapshot is caught too: every stored
  `identity` must be the digest of its stored surface, and `check` recomputes
  them.

  ## The lineage is the seed of the version DAG

  Each `update` appends an edge `{from, to, edge, reason?}` between identities;
  each retirement an edge from the retired release to the release current when
  it was retired. The long-term design — a version DAG — puts a
  PROOF or an ADAPTER on each edge; the record already names both ends by
  content.

  Ndugueo does not compute SHA-256 itself (the API core links no C); the caller
  passes `formality-crypto`'s, hex-encoded.
-/

open Rfc8259 (JsonValue)

open ApiCompat

namespace Ndugueo.Api.Gate

namespace Key
def identity : String := "identity"
def released : String := "released"
def lineage : String := "lineage"
def src : String := "from"
def dst : String := "to"
def edge : String := "edge"
def reason : String := "reason"
def initial : String := "initial"
def compatible : String := "compatible"
def breaking : String := "breaking"
def retired : String := "retired"
def adapted : String := "adapted"
def adapters : String := "adapters"
end Key

/-- What an edge of the lineage says. A breaking edge and a retirement CARRY
their reason, so one recorded without a reason is not a value of this type —
rather than a string field someone may leave empty. -/
inductive EdgeKind where
  | initial
  | compatible
  /-- `from` → `to` broke clients of `from`. -/
  | breaking (reason : String)
  /-- `from` was retired while `to` was current: its clients are no longer
  protected. -/
  | retired (reason : String)
  /-- `from` → `to` breaks some release's clients, and EVERY such break is
  served through a certified adapter (`ApiCompat.Adapter`): no release is
  retired. Carries one line per adapter — which release, which endpoint, and
  what it declares it loses — so a reviewer reads the losses in the diff.
  The adapters themselves are code, not data: `check` re-certifies them
  against today's surface on every run, so a recorded edge is never trusted
  as a proof. -/
  | adapted (adapters : List String)

def EdgeKind.name : EdgeKind → String
  | .initial => Key.initial
  | .compatible => Key.compatible
  | .breaking _ => Key.breaking
  | .retired _ => Key.retired
  | .adapted _ => Key.adapted

def EdgeKind.reason? : EdgeKind → Option String
  | .breaking r | .retired r => some r
  | _ => none

/-- One recorded step of the release history. -/
structure Edge where
  /-- The identity the step starts from; `none` for the first release. -/
  src : Option String
  dst : String
  kind : EdgeKind

def Edge.toJson (e : Edge) : JsonValue :=
  sortedObj ([(Key.src, match e.src with | some s => .str s | none => .null),
               (Key.dst, .str e.dst), (Key.edge, .str e.kind.name)] ++
              (e.kind.reason?.toList.map fun r => (Key.reason, .str r)) ++
              (match e.kind with
               | .adapted ls => [(Key.adapters, .arr (ls.map .str))]
               | _ => []))

def Edge.ofJson (j : JsonValue) : Except String Edge := do
  let src ← match ← getField j Key.src with
    | .null => pure none
    | .str s => pure (some s)
    | _ => throw "lineage `from` must be a string or null"
  let dst ← match ← getField j Key.dst with
    | .str s => pure s
    | _ => throw "lineage `to` must be a string"
  let name ← match ← getField j Key.edge with
    | .str s => pure s
    | _ => throw "lineage `edge` must be a string"
  let reason : Except String String := match getField j Key.reason with
    | .ok (.str r) => if r.trimAscii.isEmpty then .error s!"a `{name}` edge with an empty reason"
                      else .ok r
    | _ => .error s!"a `{name}` edge without a reason"
  let adapters : Except String (List String) := match getField j Key.adapters with
    | .ok (.arr xs) =>
      match xs.mapM (fun | .str a => some a | _ => none) with
      | some (a :: as) => .ok (a :: as)
      | some [] => .error s!"an `{Key.adapted}` edge that lists no adapter"
      | none => .error s!"`{Key.adapters}` must be strings"
    | _ => .error s!"an `{Key.adapted}` edge without `{Key.adapters}`"
  let kind ← if name == Key.initial then pure EdgeKind.initial
    else if name == Key.compatible then pure .compatible
    else if name == Key.breaking then .breaking <$> reason
    else if name == Key.retired then .retired <$> reason
    else if name == Key.adapted then .adapted <$> adapters
    else throw s!"unknown lineage edge `{name}`"
  return { src, dst, kind }

/-- One released surface, under its identity. -/
structure Release where
  identity : String
  surface : Surface

def Release.toJson (r : Release) : JsonValue :=
  match r.surface.canonical with
  | .obj kvs => sortedObj ((kvs.filter (·.1 != Key.identity)) ++ [(Key.identity, .str r.identity)])
  | j => j

def Release.ofJson (j : JsonValue) : Except String Release := do
  let surface ← Surface.ofJson j
  let identity ← match ← getField j Key.identity with
    | .str s => pure s
    | _ => throw "`identity` must be a string"
  return { identity, surface }

def Release.short (r : Release) : String := (r.identity.take 8).toString

/-- The committed file: every release not yet retired (oldest first, the
latest last), and the lineage. -/
structure Snapshot where
  released : List Release
  lineage : List Edge

def Snapshot.latest? (s : Snapshot) : Option Release := s.released.getLast?

def Snapshot.toJson (s : Snapshot) : JsonValue :=
  sortedObj [(Key.released, .arr (s.released.map Release.toJson)),
              (Key.lineage, .arr (s.lineage.map Edge.toJson))]

def Snapshot.ofJson (j : JsonValue) : Except String Snapshot := do
  let released ← match ← getField j Key.released with
    | .arr xs => xs.mapM Release.ofJson
    | _ => throw "`released` must be an array"
  let lineage ← match ← getField j Key.lineage with
    | .arr xs => xs.mapM Edge.ofJson
    | _ => throw "`lineage` must be an array"
  return { released, lineage }

/-- Read and parse a snapshot, through the verified JSON parser. -/
def readSnapshot (path : System.FilePath) : IO (Except String Snapshot) := do
  unless ← path.pathExists do
    return .error s!"no released surface at {path}"
  let text ← IO.FS.readFile path
  match Rfc8259.JsonValue.parse text with
  | .error e => return .error s!"{path} is not JSON: {e}"
  | .ok j => return Snapshot.ofJson j

def writeSnapshot (path : System.FilePath) (s : Snapshot) : IO Unit :=
  IO.FS.writeFile path (jsonPretty s.toJson ++ "\n")

/-- Everything wrong with a snapshot as a record, before it is compared. -/
def integrity (hexSha256 : ByteArray → String) (s : Snapshot) : List String :=
  (s.released.flatMap fun r =>
    (if r.surface.identity hexSha256 == r.identity then []
     else [s!"release {r.identity} is not the digest of its stored surface \
({r.surface.identity hexSha256}) — the snapshot was edited by hand; regenerate it with `update`"]) ++
    (if r.surface.roundTrips then []
     else [s!"release {r.identity} does not re-render to the same bytes"])) ++
  (match s.latest?, s.lineage.getLast? with
   | none, _ => ["no release is recorded"]
   | some _, none => ["the lineage is empty"]
   | some r, some e =>
     if e.dst == r.identity then [] else
       [s!"the lineage ends at {e.dst}, not at the latest release {r.identity}"]) ++
  (let ids := s.released.map (·.identity)
   if ids.eraseDups.length == ids.length then [] else ["a release is recorded twice"])

/-- `(method, path)` keys declared more than once. The dispatcher serves the
first (`findRoute`), so every later one is dead code that still looks like a
route — and the surface, being the dispatcher's view
(`Ndugueo.Api.mem_ofRoutes_iff`), silently does not contain it. The gate says
so instead. -/
def duplicateKeys {Env : Type} (routes : List (AnyRoute Env)) : List String :=
  let labels := routes.map fun r => s!"{r.method.httpName} {r.path}"
  (labels.filter fun l => labels.count l > 1).eraseDups

/-! ## Adapters an application declares -/

/-- **One adapter, as an application declares it**: the clients of the release
whose identity starts with `release` reach today's `method path` through `up`
(their requests are rewritten before the new server reads them) and `down`
(today's responses are rewritten before they read them).

The gate certifies it against today's surface on every run
(`ApiCompat.Certified.check`), so a declaration that stops fitting after a
later change is a red build naming the problem, not a stale promise.

FRAMEWORK GAP: the dispatcher does not yet APPLY adapters. A certified
adapter proves the old clients CAN be served — that the rewrite exists and is
right — not that they are: until the server learns which release a client
holds and runs `up`/`down` around the route, those clients still break at
deploy. The gate says so when it records an adapted change. -/
structure AdapterDecl where
  release : String
  method : Method
  path : String
  up : Adapt := .keep
  down : Adapt := .keep

def AdapterDecl.label (d : AdapterDecl) : String :=
  s!"{d.method.httpName} {d.path} for clients of {d.release}"

/-- Does declaration `d` serve release `r`'s clients at endpoint `o`? -/
def AdapterDecl.serves (d : AdapterDecl) (r : Release) (o : Endpoint) : Bool :=
  r.identity.startsWith d.release && d.method == o.method && d.path == o.path

/-- The `(up, down)` pair serving release `r`'s clients at endpoint `o`. -/
def adapterFor (ds : List AdapterDecl) (r : Release) (o : Endpoint) : Option (Adapt × Adapt) :=
  (ds.find? (·.serves r o)).map fun d => (d.up, d.down)

/-- Every declaration must name exactly one unretired release, by at least 8
characters of its identity, and an endpoint that release has; and no two may
serve the same clients at the same endpoint. An adapter that serves nobody is
dead code that looks live — the same reason the gate refuses a shadowed route. -/
def adapterProblems (s : Snapshot) (ds : List AdapterDecl) : List String :=
  (ds.flatMap fun (d : AdapterDecl) =>
    if d.release.length < 8 then
      [s!"adapter {d.label}: give at least 8 characters of the release's identity"]
    else match s.released.filter (·.identity.startsWith d.release) with
    | [r] =>
      match r.surface.endpoints.filter (fun e => d.serves r e) with
      | [_] => []
      | _ => [s!"adapter {d.label}: release {r.short} has no such endpoint"]
    | [] => [s!"adapter {d.label}: no unretired release starts with `{d.release}` (retired, or never released); delete the adapter"]
    | _ => [s!"adapter {d.label}: `{d.release}` names more than one release"]) ++
  (s.released.flatMap fun r => r.surface.endpoints.filterMap fun e =>
    if (ds.filter (·.serves r e)).length > 1 then
      some s!"two adapters serve the clients of {r.short} at {e.label}"
    else none)

/-- Today's surface compared with release `r`, through the adapters declared for
its clients. -/
def compareRelease (ads : List AdapterDecl) (r : Release) (cur : Surface) : List Finding :=
  r.surface.compareWith (adapterFor ads r) cur

/-- The breaking findings of `cur` against each release it breaks, adapters
applied. -/
def breaksAgainst (s : Snapshot) (cur : Surface) (ads : List AdapterDecl := []) :
    List (Release × List Finding) :=
  s.released.filterMap fun r =>
    match (compareRelease ads r cur).filter (·.isBreaking) with
    | [] => none
    | fs => some (r, fs)

/-- The releases `cur` would break WITHOUT their adapters, with what each
adapter of theirs declares — the lines an `adapted` edge records. -/
def adaptedLines (s : Snapshot) (cur : Surface) (ads : List AdapterDecl) : List String :=
  s.released.flatMap fun r =>
    if ((r.surface.compare cur).any (·.isBreaking)) then
      let fs := compareRelease ads r cur
      r.surface.endpoints.flatMap fun o =>
        if (adapterFor ads r o).isSome then
          [s!"clients of {r.short}: {o.label} through an adapter" ++
            String.join ((fs.filter fun f => f.endpoint == o.label && !f.isBreaking &&
                f.message != servedThroughAdapter).map
              fun f => s!"; {f.path}: {f.message}")]
        else []
    else []

/-- **Today's surface, as a file** (`current`): the canonical rendering,
pretty-printed. A deploy permit compares the surfaces two
commits serve — the snapshot does not say them, because a compatible change
may sit unrecorded until the next `update` — and reads each as the BUILD
OUTPUT of that commit's generate target (`write`), not as a copy in the tree. -/
def renderCurrent (cur : Surface) : String := jsonPretty cur.canonical ++ "\n"

/-! The commands (`check`, `update`, `retire`, `main`) are in `Ndugueo.Api.Gate.Run`:
they report through the suite harness, which only suites import. -/

end Ndugueo.Api.Gate
