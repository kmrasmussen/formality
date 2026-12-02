-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Report
public import Ndugueo.Api.Surface

public section
@[expose] section

/-
  Ndugueo.Api.Diff — compare a released surface with today's, endpoint by
  endpoint, and say exactly where an old client breaks.

  Each request and response is compared by formality-api-compat
  (`ApiCompat.Report`: `compareWire`, `compareWireVia`), where every BREAKING
  finding about a shape is a `Problem` from the proved-sound checker, put into
  words for its direction. What is compared here is what is Ndugueo's: the
  endpoints of a route table, their kind, body format, reads and query input.

  ## The other breaking findings, and the rule each one encodes

  | finding | rule | why it is not a theorem |
  |---|---|---|
  | endpoint removed | an old client calls it | definitional |
  | kind changed (api ↔ page) | an old client expects a value, or a document | definitional |
  | body format changed | an old client sends JSON / a form | definitional |
  | a read newly required | an old client does not send that header or cookie | a set inclusion; see `readsCovered` |
  | events added to a response | an old client of a plain answer does not read `text/event-stream` | definitional (`compareEvents`) |
  | an unmodelled schema changed | nothing can be said about it | the schema is outside the model — refused, not guessed |

  A change to the event SHAPE is not in this table: it is judged by the model's
  checker in the response direction (`compareEvents` → `compareWireAt
  .response`), at `response.events`, so it is sound with `problems_sound` like
  every response change.
-/

open Rfc8259 (JsonValue)

open Rfc8259 (jsonText)

open ApiCompat

namespace Ndugueo.Api

/-! ## Comparing endpoints -/

/-- **Who reads an endpoint's request.** A body: the server's closed-world
validator, then its decoder (`Reader.server`). The query of a bodyless method
(`Method.bodyless`): the derived decoder ALONE (`decodeQueryInput`
validates nothing and ignores unknown parameters) — which is exactly what
`Reader.client` models. So removing an optional query parameter is
compatible (old clients' value is ignored), where removing an optional body
field is not (the closed-world server refuses it). -/
def Endpoint.requestReader (e : Endpoint) : Reader :=
  if e.method.bodyless then .client else .server

/-- Is this shape something a query value can decode as? A query value is
always ONE string (`queryToJson_values_are_strings`): a string, an
enumeration, or an `Option` of one. -/
def queryFieldOk : Shape → Bool
  | .str _ => true
  | .oneOf as => as.toList.all fun
    | .str _ | .null => true
    | _ => false
  | _ => false

/-- **A bodyless endpoint whose input can never be decoded from a query.** Its
input is read from the query string, where every value is a string and nothing
nests; a field of any other kind fails on every request. Found at the gate
rather than by the first user. -/
def Endpoint.queryProblems (e : Endpoint) : List String :=
  if !e.method.bodyless then [] else
  match e.request with
  | .shape (.obj fs _) => fs.toList.filterMap fun (n, _, s) =>
      if queryFieldOk s then none
      else some s!"{e.label}: query parameter `{n}` is {s.head}, but a query value is always one string (declare it a string and parse it in the handler)"
  | .shape s => [s!"{e.label}: the input of a bodyless method is read from the query, so it must be a structure, not {s.head}"]
  | .unmodelled why _ => [s!"{e.label}: the query input is outside the model ({why})"]

/-- An old client sends what the old route REQUIRED. A newly required read is
covered only by an old required read in the same place whose names the new
one still accepts. -/
def readsCovered (old : List ReadDecl) (n : ReadDecl) : Bool :=
  !n.required || old.any fun o => o.required && o.place == n.place && o.names.all (n.names.contains ·)

def compareReads (ep : String) (old new : List ReadDecl) : List Finding :=
  (new.filter (!readsCovered old ·)).map (fun n =>
    breaking ep s!"request.reads.{n.label}" "newly required (old clients do not send it; breaks old clients)") ++
  (new.filter (fun n => !old.any (fun o => o.place == n.place && o.names == n.names))).filterMap (fun n =>
    if readsCovered old n && !n.required then some (note ep s!"request.reads.{n.label}" "added, optional") else none) ++
  (old.filter (fun o => !new.any (fun n => n.place == o.place && n.names == o.names))).map (fun o =>
    note ep s!"request.reads.{o.label}" "no longer read")

/-- Where an events finding's path begins: the response's own root
(`Direction.root`, one spelling of the word) and the change's subject. -/
def eventsPath : String := Direction.response.root ++ ".events"

/-- **The events a response may be preceded by, compared**. An
event is written by the server and read by an old client, so the direction is
the response's — `problemsFor .client new old`, rooted at `response.events`
so a finding about an event cannot be mistaken for one about the answer
(`compareWireAt`).

The endpoint-level changes are not shape evolution and are said here: an
endpoint that used to answer plainly and may now stream first is breaking (an
old client of this endpoint reads `application/json`, not
`text/event-stream`), and one that stops streaming is a note (every old client
reads the plain answer it always got).

`unrecorded` is the third state a record can be in, and it is a NOTE, never a
break: a surface written before the member existed cannot say whether its
endpoints streamed, so today's events are not judged against it — and the note
says so, which is what a reviewer needs to decide to re-record the release
(`update`). Reading it as `.none` instead would report every such endpoint as
newly streaming and refuse the build, on a change no client can observe. -/
def compareEvents (ep : String) (old new : Events) : List Finding :=
  match old, new with
  | .none, .none => []
  | .some o, .some n => compareWireAt .response eventsPath ep o n
  | .none, .some _ =>
    [breaking ep eventsPath
      "the response may now be preceded by `text/event-stream` events, which an old client of this endpoint does not read (breaks old clients)"]
  | .some _, .none =>
    [note ep eventsPath "no longer preceded by events (an old client reads the plain answer as before)"]
  -- A record from before the member says nothing either way. Silent when
  -- today says the answer is sent alone (nothing is gained); a note when
  -- today streams, because a reviewer must know the release is not protected
  -- for the events until it is re-recorded.
  | .unrecorded, .unrecorded | .unrecorded, .none | .none, .unrecorded => []
  | .unrecorded, .some _ | .some _, .unrecorded =>
    [note ep eventsPath
      "a record written before the events member cannot say whether this endpoint streamed, so the events are not judged against it (re-record the release to judge them)"]

def compareEndpoint (old new : Endpoint) : List Finding :=
  let ep := old.label
  if old.kind != new.kind then
    [breaking ep "kind" s!"changed from {old.kind.name} to {new.kind.name} (breaks old clients)"]
  else if old.body != new.body then
    [breaking ep "request.body" s!"format changed from {old.body.name} to {new.body.name} (old clients send {old.body.name}; breaks old clients)"]
  else
    compareReads ep old.reads new.reads ++
    compareWire .request ep old.request new.request new.requestReader ++
    (match old.response, new.response with
     | some o, some n => compareWire .response ep o n
     | _, _ => []) ++
    compareEvents ep old.events new.events

/-- **The report.** Every endpoint of the released surface, checked against
today's; every endpoint added since, noted. -/
def Surface.compare (old new : Surface) : List Finding :=
  (old.endpoints.flatMap fun o =>
    match new.endpoints.find? (·.key == o.key) with
    | none => [breaking o.label "endpoint" "removed (old clients call it; breaks old clients)"]
    | some n => compareEndpoint o n) ++
  (new.endpoints.filter (fun n => !old.endpoints.any (·.key == n.key))).map fun n =>
    note n.label "endpoint" "added"

/-! ## Comparing through an adapter

An endpoint whose old release is served through an adapter is compared by
`compareWireVia` (`ApiCompat.Report`) on its request and response; kind, body
format and reads are compared as without one. -/

/-- An endpoint compared through its adapters: as `compareEndpoint`, with the
request read through `up` and the response through `down`. Kind, body format
and reads are not adaptable — an adapter rewrites values, not transport. -/
def compareEndpointVia (old new : Endpoint) (up down : Adapt) : List Finding :=
  let ep := old.label
  if old.kind != new.kind then
    [breaking ep "kind" s!"changed from {old.kind.name} to {new.kind.name} (breaks old clients)"]
  else if old.body != new.body then
    [breaking ep "request.body" s!"format changed from {old.body.name} to {new.body.name} (old clients send {old.body.name}; breaks old clients)"]
  else
    compareReads ep old.reads new.reads ++
    compareWireVia .request ep new.requestReader up old.request new.request ++
    (match old.response, new.response with
     | some o, some n => compareWireVia .response ep .client down o n
     | _, _ => []) ++
    -- Events are not adaptable: an adapter rewrites the values of the
    -- exchange it is declared for, and this one is the answer's
    -- (`compareEndpointVia`'s docstring).
    compareEvents ep old.events new.events

/-- **The report, with adapters.** `adapterFor o` is the `(up, down)` pair
serving the old endpoint `o`'s clients, if one is declared. -/
def Surface.compareWith (adapterFor : Endpoint → Option (Adapt × Adapt)) (old new : Surface) :
    List Finding :=
  (old.endpoints.flatMap fun o =>
    match new.endpoints.find? (·.key == o.key) with
    | none => [breaking o.label "endpoint" "removed (old clients call it; breaks old clients)"]
    | some n => match adapterFor o with
      | some (up, down) => compareEndpointVia o n up down
      | none => compareEndpoint o n) ++
  (new.endpoints.filter (fun n => !old.endpoints.any (·.key == n.key))).map fun n =>
    note n.label "endpoint" "added"

/-- With no adapter, the report is slice 1's. -/
theorem compareWith_none (old new : Surface) : old.compareWith (fun _ => none) new = old.compare new := rfl

end Ndugueo.Api
