-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Api.Surface

public section
@[expose] section

/-
  Ndugueo.Api.Canonical — the surface as canonical JSON, and back.

  The rendering is the identity: `Surface.canonicalBytes` is what a client
  bundle embeds the SHA-256 of, and what `api-surface.json` stores (pretty-
  printed, for review). Every object is written with its keys in ascending order
  (`sortedObj` — the order `Lean.Json.compress` wrote until, so
  the canonical bytes and every stored identity are unchanged), and the surface's endpoints,
  fields, enumeration cases and reads are sorted where order carries no meaning
  — so two route tables that dispatch alike render to the same bytes
  (`Ndugueo.Api.ofRoutes_eq_of_dispatch_eq` is the statement about the
  surface; the rendering is a function of it).

  A request or response is rendered by formality-api-compat (`Wire.toJson`,
  `Wire.ofJson`, with the shape's keys); this module renders what is Ndugueo's
  around them — the endpoint, its reads, the surface — with the same rules.

  Reading back (`Surface.ofJson`) is what lets a committed snapshot be compared
  against today's routes. Its agreement with the rendering is CHECKED, not
  proved: the gate re-renders what it read and refuses the snapshot unless the
  bytes are identical (`Gate`), and the suite does the same over generated
  shapes. A proof would have to reason through the reader's fuel and the
  printer; the check catches the same defect on every run.
-/

open Rfc8259 (JsonValue)

open Rfc8259 (jsonText)

open ApiCompat

namespace Ndugueo.Api

def formatTag : String := "ndugueo-api-surface/1"

namespace Key
def format : String := "format"
def endpoints : String := "endpoints"
def method : String := "method"
def path : String := "path"
def kind : String := "kind"
def body : String := "body"
def reads : String := "reads"
def request : String := "request"
def response : String := "response"
def events : String := "events"
def place : String := "in"
def names : String := "names"
end Key

def ReadDecl.toJson (d : ReadDecl) : JsonValue :=
  sortedObj [(Key.place, .str d.place.name), (Key.names, .arr (d.names.map .str)),
              (Key.required, .bool d.required)]

/-- **An endpoint's canonical JSON.** The `events` member says, for every
endpoint a NEW record writes, whether the answer may be preceded by events —
`.some` as the event's wire, `.none` as `null` (the spelling `response` uses
for a page). `.unrecorded` is written as NO member: that is what a record from
before looks like, and writing it back unchanged is what keeps
every released identity valid (`Gate.integrity` re-renders and re-digests each
stored surface). The reader agrees — absent is `unrecorded`, `null` is
`.none` — and the gate re-renders every surface it reads
(`Surface.roundTrips`), so a writer and a reader that disagreed here would be
refused rather than trusted. -/
def Endpoint.toJson (e : Endpoint) : JsonValue :=
  sortedObj
    ([ (Key.method, .str e.method.name), (Key.path, .str e.path)
     , (Key.kind, .str e.kind.name), (Key.body, .str e.body.name)
     , (Key.reads, .arr (e.reads.map ReadDecl.toJson))
     , (Key.request, e.request.toJson)
     , (Key.response, match e.response with | none => .null | some w => w.toJson) ]
     ++ (match e.events with
         | .unrecorded => []
         | .none => [(Key.events, .null)]
         | .some w => [(Key.events, w.toJson)]))

/-- **The canonical form.** -/
def Surface.canonical (s : Surface) : JsonValue :=
  sortedObj [(Key.format, .str formatTag), (Key.endpoints, .arr (s.endpoints.map Endpoint.toJson))]

/-- The bytes a client's build hashes. Compact, so whitespace is not part of
the identity. -/
def Surface.canonicalBytes (s : Surface) : ByteArray := (jsonText s.canonical).toUTF8

/-- The identity, given a hex SHA-256. -/
def Surface.identity (hexSha256 : ByteArray → String) (s : Surface) : String :=
  hexSha256 s.canonicalBytes

/-! ## Reading it back -/

def _root_.Ndugueo.Method.ofName? (n : String) : Option Method :=
  [Method.get, .put, .post, .delete, .options, .head, .patch].find? (·.name == n)

def _root_.Ndugueo.Kind.ofName? (n : String) : Option Kind :=
  [Kind.page, .api, .eventStream].find? (·.name == n)

def _root_.Ndugueo.BodyFormat.ofName? (n : String) : Option BodyFormat :=
  [BodyFormat.json, .form, .raw].find? (·.name == n)

private def need {α} (what : String) : Option α → Except String α
  | some a => .ok a
  | none => .error s!"missing or invalid {what}"

private def strField (j : JsonValue) (k : String) : Except String String :=
  match getField j k with
  | .ok (.str s) => .ok s
  | _ => .error s!"expected a string at `{k}`"

private def arrField (j : JsonValue) (k : String) : Except String (List JsonValue) :=
  match getField j k with
  | .ok (.arr xs) => .ok xs
  | _ => .error s!"expected an array at `{k}`"

@[no_expose] def ReadDecl.ofJson (j : JsonValue) : Except String ReadDecl := do
  let place ← need "read place" (ReadPlace.ofName? (← strField j Key.place))
  let names ← (← arrField j Key.names).mapM fun n => match n with
    | .str s => .ok s
    | _ => .error "a read name that is not a string"
  let required ← match getField j Key.required with
    | .ok (.bool b) => .ok b
    | _ => .error "expected a boolean at `required`"
  .ok { place, names, required }

@[no_expose] def Endpoint.ofJson (fuel : Nat) (j : JsonValue) : Except String Endpoint := do
  let method ← need "method" (Method.ofName? (← strField j Key.method))
  let path ← strField j Key.path
  let kind ← need "kind" (Kind.ofName? (← strField j Key.kind))
  let body ← need "body" (BodyFormat.ofName? (← strField j Key.body))
  let reads ← (← arrField j Key.reads).mapM ReadDecl.ofJson
  let request ← Wire.ofJson fuel (← getField j Key.request)
  let response ← match ← getField j Key.response with
    | .null => pure none
    | w => some <$> Wire.ofJson fuel w
  -- No `events` member: a record written before the member existed
  -- (`.unrecorded`, never "no events"). `null` is `.none`: the answer is sent
  -- alone, recorded. The earlier fields have proved `j` is an object, so an
  -- error here can only be absence.
  let events ← match getField j Key.events with
    | .error _ => pure .unrecorded
    | .ok .null => pure .none
    | .ok w => .some <$> Wire.ofJson fuel w
  .ok { method, path, kind, body, reads, request, response, events }

/-- Read a canonical surface. The fuel for nested shapes is the compact text's
length, which bounds every nesting depth the text can encode. -/
@[no_expose] def Surface.ofJson (j : JsonValue) : Except String Surface := do
  let fmt ← strField j Key.format
  unless fmt == formatTag do
    throw s!"unknown surface format `{fmt}` (this build reads `{formatTag}`)"
  let fuel := (jsonText j).length
  let eps ← (← arrField j Key.endpoints).mapM (Endpoint.ofJson fuel)
  .ok ⟨eps⟩

/-- Does reading back the rendering reproduce it, byte for byte? The gate
refuses a surface for which it does not. -/
def Surface.roundTrips (s : Surface) : Bool :=
  match Surface.ofJson s.canonical with
  | .ok s' => jsonText s'.canonical == jsonText s.canonical
  | .error _ => false

end Ndugueo.Api
