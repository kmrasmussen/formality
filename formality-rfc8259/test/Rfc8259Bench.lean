-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259
-- Measured against `Lean.Json`, so the bridge by name (the umbrella does not
-- re-export it).
import Rfc8259.LeanBridge
import Rfc8259.Theory
import Rfc8259.Pretty
open Parse

def mkDoc (n : Nat) : String :=
  "[" ++ String.intercalate "," ((List.range n).map (fun i =>
    "{\"id\":" ++ toString i ++ ",\"name\":\"item-" ++ toString i ++
    "\",\"tags\":[\"a\",\"b\"],\"ok\":true,\"score\":1.5}")) ++ "]"

/-- The specification's code: `JsonValue.parse`'s body, which the compiler
would otherwise replace with `Fast.parse` (`@[csimp] parse_eq_fast`). -/
def specParse (s : String) : Except Parse.Error Rfc8259.JsonValue :=
  Parser.parseCompleteStr (Parser.seqLeft
    (Parser.seqRight Rfc8259.ws (Rfc8259.JsonValue.parseValue Rfc8259.defaultMaxDepth))
    Rfc8259.ws) s

/-- A document shaped like an OpenAPI document: `n` paths, each an object of
operations nesting six or seven levels deep, with short and long strings —
the shape on which the specification's pretty printer is quadratic. -/
def apiDoc (n : Nat) : Rfc8259.JsonValue :=
  let str (s : String) := Rfc8259.JsonValue.str s
  let schema (i : Nat) : Rfc8259.JsonValue := .obj [
    ("type", str "object"),
    ("properties", .obj [
      ("id", .obj [("type", str "integer"), ("format", str "int64")]),
      ("name", .obj [("type", str "string"),
        ("description", str ("the name of item " ++ toString i ++
          ", as the client wrote it; any string of at most 200 characters"))]),
      ("tags", .obj [("type", str "array"), ("items", .obj [("type", str "string")])])]),
    ("required", .arr [str "id", str "name"]),
    ("additionalProperties", .bool false)]
  .obj [("openapi", str "3.1.0"),
        ("info", .obj [("title", str "bench"), ("version", str "1")]),
        ("paths", .obj ((List.range n).map fun i =>
          ("/items/" ++ toString i, .obj [
            ("get", .obj [
              ("operationId", str ("getItem" ++ toString i)),
              ("responses", .obj [
                ("200", .obj [("description", str "OK"),
                  ("content", .obj [("application/json", .obj [("schema", schema i)])])]),
                ("404", .obj [("description", str "no such item")])])])])))]

/-- `timeIt`, with the repetition's index passed in: a body that depends on it
cannot be floated out of the loop or shared with an equal expression nearby
(the compiler did both to the pretty printer's first measurements here). -/
def timeItN (label : String) (reps : Nat) (f : Nat → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mut ok := true
  for i in [0:reps] do ok := ok && f i
  let t1 ← IO.monoMsNow
  IO.println s!"  {label}: {t1-t0} ms / {reps} reps  (ok={ok})"

def timeIt (label : String) (reps : Nat) (f : Unit → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mut ok := true
  for _ in [0:reps] do ok := ok && f ()
  let t1 ← IO.monoMsNow
  IO.println s!"  {label}: {t1-t0} ms / {reps} reps  (ok={ok})"

/-- A request body of the size a service actually receives (~250 bytes): the
case to optimise first. Many repetitions, so the total is in
milliseconds rather than at the timer's resolution. -/
def smallDoc : String :=
  "{\"grant_type\":\"authorization_code\",\"code\":\"SplxlOBeZQQYbYS6WxSbIA\"," ++
  "\"redirect_uri\":\"https://client.example.com/cb\",\"client_id\":\"s6BhdRkqt3\"," ++
  "\"scope\":[\"openid\",\"profile\",\"email\"],\"max_age\":3600,\"prompt\":null}"

def main : IO Unit := do
  -- Depends on a run-time value, so the compiler cannot hoist a parse of it
  -- out of the timing loop as a closed term.
  let t ← IO.monoMsNow
  let smallDoc := if t == 0 then "" else smallDoc
  IO.println s!"small document: {smallDoc.length} bytes, 20000 reps"
  timeIt "spec      " 20000 (fun _ => (specParse smallDoc).isOk)
  timeIt "JsonValue " 20000 (fun _ => (Rfc8259.JsonValue.parse smallDoc).isOk)
  timeIt "Parse.Json" 20000 (fun _ => (Rfc8259.parse smallDoc).isOk)
  timeIt "Lean.Json " 20000 (fun _ => (Lean.Json.parse smallDoc).toOption.isSome)
  if let .ok v := Rfc8259.JsonValue.parse smallDoc then
    timeIt "print JsonValue " 20000 (fun _ => (Rfc8259.JsonValue.print v).isSome)
  if let .ok j := Lean.Json.parse smallDoc then
    timeIt "Lean.Json.compress" 20000 (fun _ => (j.compress).length > 0)
  for n in [100, 1000] do
    let doc := mkDoc n
    IO.println s!"document: {n} objects, {doc.length} bytes"
    timeIt "spec      " 20 (fun _ => (specParse doc).isOk)
    timeIt "JsonValue " 20 (fun _ => (Rfc8259.JsonValue.parse doc).isOk)
    timeIt "Parse.Json" 20 (fun _ => (Rfc8259.parse doc).isOk)
    timeIt "Lean.Json " 20 (fun _ => (Lean.Json.parse doc).toOption.isSome)
    -- Printers, on the value each parser produced.
    if let .ok v := Rfc8259.JsonValue.parse doc then
      timeIt "print JsonValue " 20 (fun _ => (Rfc8259.JsonValue.print v).isSome)
    if let .ok j := Lean.Json.parse doc then
      timeIt "print Rfc8259   " 20 (fun _ => (Rfc8259.print j).isSome)
      timeIt "Lean.Json.compress" 20 (fun _ => (j.compress).length > 0)
  -- string-heavy: exercises the per-character Array UInt8 path
  let strs := "[" ++ String.intercalate "," ((List.range 2000).map (fun i =>
    "\"the quick brown fox jumps over the lazy dog " ++ toString i ++ "\"")) ++ "]"
  IO.println s!"string-heavy: {strs.length} bytes"
  timeIt "spec      " 20 (fun _ => (specParse strs).isOk)
  timeIt "JsonValue " 20 (fun _ => (Rfc8259.JsonValue.parse strs).isOk)
  timeIt "Parse.Json" 20 (fun _ => (Rfc8259.parse strs).isOk)
  timeIt "Lean.Json " 20 (fun _ => (Lean.Json.parse strs).toOption.isSome)
  -- The pretty printer: the specification's code
  -- (`prettyAt "" 0`, which no csimp replaces) against what runs
  -- (`pretty`, compiled to `Fast.pretty`), and the compact printer for scale.
  -- The equality is checked at run time too: the theorem is about the
  -- definitions, this about the compiled code.
  for n in [10, 100] do
    let v := if t == 0 then Rfc8259.JsonValue.null else apiDoc n
    let text := Rfc8259.JsonValue.pretty v
    IO.println s!"OpenAPI-shaped document: {n} paths, {text.length} characters pretty"
    IO.println s!"  spec and fast agree: {Rfc8259.JsonValue.prettyAt "" 0 v == text}"
    let pick (i : Nat) := if i == 1000000 then Rfc8259.JsonValue.null else v
    timeItN "pretty spec (prettyAt) " 20 (fun i => (Rfc8259.JsonValue.prettyAt "" 0 (pick i)).length > 0)
    timeItN "pretty (Fast.pretty)   " 20 (fun i => (Rfc8259.JsonValue.pretty (pick i)).length > 0)
    timeItN "print (compact)        " 20 (fun i => (Rfc8259.JsonValue.print (pick i)).isSome)
