-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Read
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.ClientSchema` — the schemas a client reads at `tools/list`

A server's `tools/list` tells the client
each tool's `inputSchema` and, optionally, its `outputSchema`, as JSON Schema
2020-12 documents. The client reads each with formality-json-schema's
`Json.Schema.ofValue` — which refuses every 2020-12 keyword its validator
does not implement (and reads a name 2020-12 does not define as an
annotation), every other dialect, every `$ref` outside the document — into the
table `Mcp.Core.outgoing` checks every `tools/call` against
(`Mcp.Client`). This module is the reading; the checking is `Mcp.Client`'s.

## Two decisions about a schema the reader refuses

* **A tool whose schema the reader refuses is not callable.** It is recorded
  with a typed reason (`ToolRefusal`) and logged, and a `tools/call` naming it
  is refused by this client before a byte is sent. Fail closed: the client
  never calls a tool it cannot check. *The `tools/list` result itself is
  returned to the caller as the server sent it* — MCP asks a client to
  preserve the schemas it was given (the conformance suite's
  `json-schema-2020-12-preservation`, SEP-1613/SEP-2106: `$schema`, `$defs`,
  `allOf`, `if`/`then`/`else`, `$anchor` must survive), and a descriptor is
  information, not an action. What is dropped is the tool from the table of
  tools this client will call.
* **`format` is an annotation** (formality-json-schema; 2020-12 §7.2.1's
  default), so a schema using it reads, and `format` asserts nothing.

## `x-mcp-header`

MCP's Streamable HTTP transport lets a tool mark a property
`"x-mcp-header": "Region"` (the "Schema extension"); a client mirrors the
argument into `Mcp-Param-Region`. To the JSON Schema reader it is a name no
2020-12 vocabulary defines, so an annotation (2020-12 §6.5; formality-json-schema
since 2026-11-16): it reads, wherever it stands, and asserts nothing — the
property's own keywords say what its value may be. MCP's own constraints on
it (a statically reachable property, an HTTP token, unique) are the HTTP
channel's to apply, and are: `Mcp.Http.headerParams`, through
`McpHttpClient.filterTools`, excludes a tool that breaks them from
`tools/list` before this table reads it. On another channel the annotation
mirrors nothing. (Until 2026-11-16 the reader refused every unknown name, so
this module stripped `x-mcp-header` where MCP lets it stand and let the
reader refuse it elsewhere; that strip (stripMirrors) is gone with the
need for it.)

## Repeated names

~~The schema read is the one `Lean.Json` kept~~ — closed: the
client is on formality-rfc8259's `JsonValue` end to end, so what the reader is
handed is what the server wrote. A response naming a member twice ANYWHERE —
a schema keyword included — is refused as a protocol violation before any of
it is read (`Mcp.Core.decodeResponse`, formality-json's `json-unique-names`),
so a schema the reader sees has no repeated keyword; `readTool` refuses a
descriptor that repeats a member on its own account as well, so the rule does
not rest on the caller.

## The honest wall

* ~~**Pagination**: tools past the first page are `notListed`~~ — closed
  2026-11-12: the table is `ToolTable.ofPages` of a whole
  listing (`Mcp.ClientListing`), every page's descriptors read here exactly
  as one page's are.
-/

open Rfc8259 (JsonValue)

namespace Mcp

/-- **Why this client will not call a tool.** -/
inductive ToolRefusal where
  /-- The last `tools/list` this client read does not name it. -/
  | notListed
  /-- The descriptor is not a tool as MCP defines one (a `name` string, an
  `inputSchema`). -/
  | malformed (why : String)
  /-- More than one descriptor of the last `tools/list` has this name (MCP:
  "Tool names SHOULD be unique within a server"); which schema the server
  checks is not knowable, so neither is used. -/
  | ambiguous
  /-- formality-json-schema refused the tool's `inputSchema`. -/
  | inputSchema (e : _root_.Json.Schema.SchemaError)
  /-- …or its `outputSchema`. -/
  | outputSchema (e : _root_.Json.Schema.SchemaError)
  deriving DecidableEq, Repr

def ToolRefusal.describe : ToolRefusal → String
  | .notListed => "not in the server's tools/list"
  | .malformed w => s!"malformed descriptor: {w}"
  | .ambiguous => "named by more than one descriptor of tools/list"
  | .inputSchema e => s!"inputSchema refused: {e}"
  | .outputSchema e => s!"outputSchema refused: {e}"

instance : ToString ToolRefusal := ⟨ToolRefusal.describe⟩

/-- **A tool as this client read it**: its name and its schemas, each a
`Json.Schema` the validator enforces whole. -/
structure ReadTool where
  name : String
  input : _root_.Json.Schema
  output : Option _root_.Json.Schema

/-- **The tools this client will call**, from the last `tools/list` it read,
and the ones it will not, each with its reason. Empty until a `tools/list`
is read. -/
structure ToolTable where
  read : List ReadTool := []
  refused : List (String × ToolRefusal) := []
  /-- Has a `tools/list` been read at all? -/
  listed : Bool := false

namespace ToolTable

/-- **The tool a `tools/call` naming `name` is checked against**, or why
there is none. A name the table read is callable; a name it refused carries
its refusal; any other is `notListed`. -/
def find (t : ToolTable) (name : String) : Except ToolRefusal ReadTool :=
  match t.read.find? (·.name == name) with
  | some r => .ok r
  | none =>
    match t.refused.lookup name with
    | some why => .error why
    | none => .error .notListed

/-- Does the table say anything about `name`? -/
def knows (t : ToolTable) (name : String) : Bool :=
  t.read.any (·.name == name) || (t.refused.lookup name).isSome

end ToolTable

/-! ## Reading a descriptor -/

/-- **Read one `tools/list` descriptor**: its name, its `inputSchema` and its
`outputSchema`, each by
`Json.Schema.ofValue`. A descriptor naming one of its own members twice is
`malformed`: which `inputSchema` the server meant is not knowable. -/
def readTool (d : JsonValue) : Except (Option String × ToolRefusal) ReadTool :=
  match d.lookup "name" with
  | some (.str name) =>
    match d.duplicateName? with
    | some k => .error (some name, .malformed s!"the descriptor names {k} more than once")
    | none =>
    match d.lookup "inputSchema" with
    | none => .error (some name, .malformed "no inputSchema")
    | some i =>
      match _root_.Json.Schema.ofValue i with
      | .error e => .error (some name, .inputSchema e)
      | .ok input =>
        match d.lookup "outputSchema" with
        | none => .ok { name, input, output := none }
        | some o =>
          match _root_.Json.Schema.ofValue o with
          | .error e => .error (some name, .outputSchema e)
          | .ok output => .ok { name, input, output := some output }
  | _ => .error (none, .malformed "no name string")

/-- The descriptors of a `tools/list` result: its `tools` array, or none. -/
def descriptorsOf (result : JsonValue) : List JsonValue :=
  match result.lookup "tools" with
  | some (.arr a) => a
  | _ => []

/-- A tool read, kept unless its name is `twice`'s. -/
def keepRead (twice : String → Bool) : Except (Option String × ToolRefusal) ReadTool → Option ReadTool
  | .ok r => if twice r.name then none else some r
  | .error _ => none

/-- The names a list of descriptors gives — of every one that names itself,
read or refused: what `ofDescriptors` counts to find a name given twice. -/
def namesOf (ds : List JsonValue) : List String :=
  (ds.map readTool).filterMap fun
    | .ok r => some r.name
    | .error (n, _) => n

/-- **The table a list of descriptors gives**: every descriptor read; a name
twice, refused as `ambiguous` — both, wherever in the list they stand. -/
def ToolTable.ofDescriptors (ds : List JsonValue) : ToolTable :=
  let rs := ds.map readTool
  let twice (n : String) : Bool := (namesOf ds).count n > 1
  { read := rs.filterMap (keepRead twice)
    refused := (rs.filterMap fun
      | .ok r => if twice r.name then some (r.name, .ambiguous) else none
      | .error (some n, why) => some (n, if twice n then .ambiguous else why)
      -- no name to call it by; kept so that it is logged
      | .error (none, why) => some ("", why))
    listed := true }

/-- **The table one `tools/list` result gives**: its descriptors' table; a
result without a `tools` array, no tool. A listing of several pages is
`ToolTable.ofPages` (`Mcp.ClientListing`), the same table of all their
descriptors. -/
def ToolTable.ofList (result : JsonValue) : ToolTable :=
  ToolTable.ofDescriptors (descriptorsOf result)

/-! ## The schema a call is checked against is the one the server published -/

/-- **What `readTool` read, it read from the descriptor**: the `inputSchema`
of a tool it returns is formality-json-schema's reading of the descriptor's
own `inputSchema`, as the server wrote it, and its
`outputSchema`, when there is one, of the descriptor's. -/
theorem readTool_schemas {d : JsonValue} {r : ReadTool} (h : readTool d = .ok r) :
    d.lookup "name" = some (.str r.name) ∧ d.duplicateName? = none ∧
    (∃ i, d.lookup "inputSchema" = some i ∧
      _root_.Json.Schema.ofValue i = .ok r.input) ∧
    (∀ out, r.output = some out →
      ∃ o, d.lookup "outputSchema" = some o ∧ _root_.Json.Schema.ofValue o = .ok out) := by
  unfold readTool at h
  split at h
  · rename_i name hn
    split at h
    · cases h
    · rename_i hd
      split at h
      · cases h
      · rename_i i hi
        split at h
        · cases h
        · rename_i input hin
          split at h
          · cases h
            exact ⟨hn, hd, ⟨i, hi, hin⟩, fun out ho => by cases ho⟩
          · rename_i o ho
            split at h
            · cases h
            · rename_i output hout
              cases h
              exact ⟨hn, hd, ⟨i, hi, hin⟩, fun out hoo => by cases hoo; exact ⟨o, ho, hout⟩⟩
  · cases h

/-- **Every tool the table will call was read from one of the descriptors it
was given** — so the schema `Mcp.Core.outgoing` checks a call against is the
reader's reading of what the server published, never a default or a
pass-through. -/
theorem ToolTable.ofDescriptors_read {ds : List JsonValue} {r : ReadTool}
    (h : r ∈ (ToolTable.ofDescriptors ds).read) : ∃ d ∈ ds, readTool d = .ok r := by
  simp only [ToolTable.ofDescriptors, List.mem_filterMap, List.mem_map] at h
  obtain ⟨x, ⟨d, hm, hd⟩, hx⟩ := h
  subst hd
  refine ⟨d, hm, ?_⟩
  cases hrd : readTool d with
  | error e => rw [hrd] at hx; simp [keepRead] at hx
  | ok r' =>
    rw [hrd] at hx
    simp only [keepRead] at hx
    split at hx
    · simp at hx
    · simp at hx; rw [hx]

/-- **…of the `tools/list` result**: for one result, its `tools` array. -/
theorem ToolTable.ofList_read {res : JsonValue} {r : ReadTool}
    (h : r ∈ (ToolTable.ofList res).read) : ∃ d, readTool d = .ok r :=
  let ⟨d, _, hd⟩ := ToolTable.ofDescriptors_read h
  ⟨d, hd⟩

end Mcp
