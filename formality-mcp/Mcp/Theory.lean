-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Client
public import Mcp.Http
public import Mcp.State.Openssl
import all Init.Prelude
import all Mcp.JsonRpc
import all Mcp.Meta
import all Mcp.Error
import all Mcp.Types
import all Mcp.Mrtr
import all Mcp.Tool
import all Mcp.State
import all Mcp.Server
import all Mcp.Wire
import all Mcp.Http
import all Mcp.Client
import all Mcp.Dispatch
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `Mcp.Theory` — what is proved about formality-mcp

Each section names the spec clause it pins, how it is pinned (a theorem, a
`Formality.Spec` with a counterexample, or a type that leaves the defect no
inhabitant), and — where the package's mutation table has one — the mutation
run against it to watch it fail.

Nothing here uses `sorry` or `native_decide`; the axiom audit in
`test/McpGuards.lean` checks the footprint of the load-bearing results.
-/

open Rfc8259 (JsonValue)

namespace Mcp.Theory

/-! ## 1. Error codes (basic/index §Error Codes) -/

/-- The retired codes are never emitted: `-32002` (resource not found, ≤
2025-11-25) and `-32042` (URL elicitation required, 2025-11-25). -/
theorem errorCode_not_retired (e : ErrorCode) : e.toInt ≠ -32002 ∧ e.toInt ≠ -32042 := by
  cases e with
  | application c => have := c.outside; constructor <;> (simp only [ErrorCode.toInt]; omega)
  | _ => decide

/-- Inside MCP's reserved range `-32099..-32020`, only the three codes the
specification defines are ever emitted. -/
theorem errorCode_mcp_range (e : ErrorCode) (lo : -32099 ≤ e.toInt) (hi : e.toInt ≤ -32020) :
    e.toInt = -32020 ∨ e.toInt = -32021 ∨ e.toInt = -32022 := by
  cases e with
  | application c => have := c.outside; simp only [ErrorCode.toInt] at *; omega
  | _ => simp_all [ErrorCode.toInt]

/-- Nothing from the legacy, implementation-defined `-32019..-32000` range
("new implementations SHOULD NOT use codes from this sub-range at all"). -/
theorem errorCode_not_legacy (e : ErrorCode) : ¬ (-32019 ≤ e.toInt ∧ e.toInt ≤ -32000) := by
  cases e with
  | application c => have := c.outside; simp only [ErrorCode.toInt]; omega
  | _ => decide

/-- One code, one meaning: "MUST use defined codes only with their specified
meanings". Distinct errors never share a wire integer. -/
theorem errorCode_injective (a b : ErrorCode) (h : a.toInt = b.toInt) : a = b := by
  cases a <;> cases b <;> simp_all [ErrorCode.toInt] <;>
    first
    | omega
    | (rename_i c; have := c.outside; omega)
    | (rename_i c d; cases c; cases d; simp_all)

/-- `-32021` always carries `data.requiredCapabilities`, and `-32022` always
carries `data.supported`/`data.requested`: the code cannot be produced without
its data, because the only constructors producing it take the data. -/
theorem missingCapability_has_data (e : McpError)
    (h : e.code = .missingRequiredClientCapability) :
    ∃ req, e = .missingCapability req ∧
      e.data.map (·.val) = some (.obj [("requiredCapabilities", Json.encode req)]) := by
  cases e <;> simp_all [McpError.code, McpError.data]

theorem unsupportedVersion_has_data (e : McpError)
    (h : e.code = .unsupportedProtocolVersion) :
    ∃ (requested : String) (supported : List String), e.data.map (·.val) = some (.obj
      [("supported", Json.encode supported), ("requested", .str requested)]) := by
  cases e <;> simp_all [McpError.code, McpError.data]
  exact ⟨_, rfl⟩

/-! ## 2. Request ids (basic/index §Requests: "MUST NOT be `null`") -/

/-- No JSON value the decoder accepts as an id is `null` — stated over every
input rather than as the one equation `decode null = error null` (which is
rightly flagged as a restatement of the definition). -/
theorem requestId_null_refused (j : JsonValue) (i : RequestId) (h : RequestId.decode j = .ok i) :
    j ≠ .null := by
  intro hj; subst hj; simp [RequestId.decode] at h

/-- No id this package can hold encodes to `null`. -/
theorem requestId_never_null (i : RequestId) : Json.encode i ≠ .null := by
  cases i <;> simp [Json.encode]

/-- A fractional number is refused rather than truncated into a collision. -/
theorem requestId_fraction_refused : RequestId.decode (.num ⟨15, 1⟩) = .error .notInteger := rfl

/-! ## 3. `_meta` key grammar (basic/index §`_meta`) — the spec's own examples -/

theorem metaKey_examples :
    MetaKey.validChars "io.modelcontextprotocol/protocolVersion".toList = true ∧
    MetaKey.reservedChars "io.modelcontextprotocol/protocolVersion".toList = true ∧
    MetaKey.reservedChars "dev.mcp/x".toList = true ∧
    MetaKey.reservedChars "org.modelcontextprotocol.api/x".toList = true ∧
    MetaKey.reservedChars "com.mcp.tools/x".toList = true ∧
    -- "However, `com.example.mcp/` is NOT reserved, as the second label is `example`."
    MetaKey.reservedChars "com.example.mcp/x".toList = false ∧
    MetaKey.validChars "a/b/c".toList = false ∧
    MetaKey.validChars "1abc/x".toList = false ∧
    MetaKey.validChars "traceparent".toList = true := by decide

/-- Every reserved key this package emits is well-formed and in MCP's reserved
namespace. -/
theorem emitted_keys_reserved :
    ∀ k ∈ [MetaKey.protocolVersion, MetaKey.clientCapabilities, MetaKey.clientInfo,
           MetaKey.logLevel, MetaKey.serverInfo, MetaKey.subscriptionId],
      MetaKey.validChars k.toList = true ∧ MetaKey.reservedChars k.toList = true := by
  decide

/-- **The key a tool's effects document is published under is well-formed and
NOT in MCP's reserved namespace** — a server-minted key must not claim the
protocol's (`formality/effects` has a one-label prefix, so it has no second
label to be `modelcontextprotocol` or `mcp`). -/
theorem effects_key :
    MetaKey.validChars MetaKey.effects.toList = true ∧
      MetaKey.reservedChars MetaKey.effects.toList = false := by
  decide

/-! ## 4. Methods: `parse` and `wire` cannot drift -/

theorem method_parse_wire (m : Method) : Method.parse m.wire = some m := by
  cases m <;> rfl

theorem method_wire_parse (s : String) (m : Method) (h : Method.parse s = some m) : m.wire = s := by
  unfold Method.parse at h
  have := List.find?_some h
  simpa using this

/-! ## 5. The gate: a request without the required `_meta` is `-32602`

"A request missing any required field is malformed; the server MUST reject it
with JSON-RPC error code `-32602`." Stated on `serve` itself — the dispatcher's
output — for every server, every monad, every method other than the legacy
`initialize` (which is answered `-32022`, see below). -/

/-- **`params` naming a member twice, anywhere, is `-32602`** (formality-json's
`json-unique-names`, at the protocol layer): before `_meta` is read, before
any handler — for every server and monad. The transport's `Lean.Json` parse
used to collapse the repeat, so the dispatcher read the last of each name and
could not tell. -/
theorem serve_repeated_params {m : Type → Type u} [Monad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (path : List Json.Step) (k : String)
    (hInit : req.method ≠ legacyInitialize)
    (hr : req.params.bind Json.repeatIn = some (path, k)) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := []
             body := .error (.invalidParams s!"params name the member {k} more than once{repeatAt path}") } := by
  have hb : (req.method == legacyInitialize) = false := by simpa using hInit
  simp [serve, serveWith, gate, hb, hr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem serve_missing_meta {m : Type → Type u} [Monad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (e : MetaError)
    (hInit : req.method ≠ legacyInitialize)
    (hr : req.params.bind Json.repeatIn = none)
    (h : RequestMeta.decode req.params = .error e) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := [], body := .error (.invalidParams e.describe) } := by
  have hb : (req.method == legacyInitialize) = false := by simpa using hInit
  simp [serve, serveWith, gate, hb, hr, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **A malformed `_meta` is `-32602`, whatever else the request holds** — the
spec's rule ("the server MUST reject it with JSON-RPC error code `-32602`")
with no side condition: when `params` also repeat a name, the message names
the repeat instead (`serve_repeated_params`); the code is the same. -/
theorem serve_missing_meta_code {m : Type → Type u} [Monad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (e : MetaError)
    (hInit : req.method ≠ legacyInitialize)
    (h : RequestMeta.decode req.params = .error e) :
    ∃ why, serve s now fresh scope req =
      pure { id := req.id, notifications := [], body := .error (.invalidParams why) } := by
  cases hr : req.params.bind Json.repeatIn with
  | none => exact ⟨_, serve_missing_meta s now fresh scope req e hInit hr h⟩
  | some pk =>
    obtain ⟨path, k⟩ := pk
    exact ⟨_, serve_repeated_params s now fresh scope req path k hInit hr⟩

theorem serve_unsupported_version {m : Type → Type u} [Monad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (rm : RequestMeta)
    (hInit : req.method ≠ legacyInitialize)
    (hr : req.params.bind Json.repeatIn = none)
    (h : RequestMeta.decode req.params = .ok rm)
    (hv : rm.protocolVersion ∉ supportedVersions) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := []
             body := .error (.unsupportedVersion rm.protocolVersion supportedVersions) } := by
  have hb : (req.method == legacyInitialize) = false := by simpa using hInit
  have hc : supportedVersions.contains rm.protocolVersion = false := by simpa using hv
  simp [serve, serveWith, gate, hb, hr, h, hv, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-- The legacy handshake is answered `-32601` (it is a method this server does
not implement; on HTTP that is `404`), with the supported versions in `data`
("SHOULD name the protocol versions it supports in any error it returns to an
`initialize` request").

Regression theorem: until 2026-10-11 this was `-32022`, which the official
conformance suite refused over HTTP (`sep-2575-http-server-method-not-found-
404-initialize`): the transport's "MUST respond with 404 Not Found and …
-32601" for an unimplemented method takes precedence. -/
theorem serve_legacy_initialize {m : Type → Type u} [Monad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request)
    (h : req.method = legacyInitialize) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := []
             body := .error (.legacyHandshake supportedVersions) } := by
  simp [serve, serveWith, gate, h, throw, throwThe, MonadExceptOf.throw, Except.bind, bind]

theorem legacy_initialize_is_404 :
    (McpError.legacyHandshake supportedVersions).code = .methodNotFound ∧
    Http.statusOfError (McpError.legacyHandshake supportedVersions).code = 404 := by decide

/-! ## 6. Response id = request id

Made unrepresentable rather than proved per route: `route` and `finish` never
see an id they could attach — `serve` attaches `req.id` to whatever they
return. The theorem is then a one-liner, which is the point. -/

theorem serve_id (s : Server Id) (now : Nat) (fresh : s.Fresh)
    (scope : Scope Id) (req : Request) :
    (serve s now fresh scope req).id = req.id := by
  unfold serve serveWith
  split <;> rfl

/-! ## 7. MRTR: input requests only for declared capabilities (mrtr rule 7)

"Servers MUST NOT send an `inputRequests` that the client has not declared
support for in its capabilities." Pinned on the dispatcher's OUTPUT: any
`input_required` reply `serve` produces lists only requests the request's own
`_meta` capabilities cover. -/

theorem finishInput_covered (sealer : Option (String → Sealed))
    (caps : ClientCapabilities) (ir : InputRequired) (rs : List (String × InputRequest))
    (st : Option Sealed) (h : finishInput sealer caps ir = .inputRequired rs st) :
    ∀ p ∈ rs, p.2.coveredBy caps = true := by
  unfold finishInput at h
  dsimp only at h
  split at h
  · rename_i hm
    have hrs : rs = ir.requests := by
      split at h
      · injection h with h1 _; exact h1.symm
      · injection h with h1 _; exact h1.symm
      · cases h
    subst hrs
    intro p hp
    have := List.filter_eq_nil_iff.mp hm p hp
    simpa using this
  · cases h

theorem finish_inputRequired (fi : InputFinisher) (sl : Option StateSeal) (ttl now : Nat)
    (fresh : StateSeal.Fresh sl)
    (caps : ClientCapabilities) (step : Step) (rs : List (String × InputRequest))
    (st : Option Sealed) (h : finish fi sl ttl now fresh caps step = .inputRequired rs st) :
    ∃ b ir, step = .mrtr b (.inputRequired ir) ∧
      fi (sealerFor sl fresh b (now + ttl)) caps ir = .inputRequired rs st := by
  cases step with
  | done r => cases r <;> simp [finish] at h
  | mrtr b o =>
    cases o with
    | complete r => cases r <;> simp [finish] at h
    | inputRequired ir => exact ⟨b, ir, rfl, h⟩
  | listen _ => simp [finish] at h

/-- The property, over finishers, stated about the dispatcher built from them. -/
def CoversDeclared (fi : InputFinisher) : Prop :=
  ∀ (s : Server Id) (now : Nat) (fresh : s.Fresh) (req : Request)
    (rs : List (String × InputRequest)) (st : Option Sealed),
    (serveWith fi s now fresh noEmit req).body = .inputRequired rs st →
    ∃ a, gate s req = .ok a ∧ ∀ p ∈ rs, p.2.coveredBy a.requestMeta.clientCapabilities = true

theorem serve_covers_declared : CoversDeclared finishInput := by
  intro s now fresh req rs st h
  unfold serveWith at h
  split at h
  · cases h
  · rename_i a hg
    refine ⟨a, hg, ?_⟩
    obtain ⟨b, ir, _, hfi⟩ := finish_inputRequired (h := h)
    exact finishInput_covered (h := hfi)

/-- The plausible wrong finisher: pass the handler's requests through and trust
the handler to have checked capabilities. Every MCP server that lets tool code
build `InputRequiredResult` directly works this way. -/
def finishInputUnchecked : InputFinisher := fun sealer _ ir =>
  .inputRequired ir.requests (sealer.bind fun f => ir.requestState.map f)

/-- A server whose one resource always asks for a form, and a `resources/read`
that declares NO capabilities. The fixture both counterexamples below use. -/
def askingServer : Server Id :=
  { info := { name := "t", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := none, prompts := none, completions := none
    resources := some
      { resources := [{
          descriptor := { uri := "u", name := "u", title := none, description := none
                          mimeType := none, size := none }
          cache := { ttlMs := 0, cacheScope := .«private» }
          read := fun _ => .inputRequired (.ask (.single "k" (.elicitForm "m" (.obj []))) none) }]
        uniqueUris := by decide
        templates := []
        listCache := { ttlMs := 0, cacheScope := .«private» } }
    stateSeal := unprotectedModelSeal
    stateTtl := 0 }

def readRequest (caps : JsonValue) (id : Int) : Request :=
  { id := .int id, method := "resources/read"
    params := some (.obj [("uri", .str "u"), (MetaKey.field, .obj
      [(MetaKey.protocolVersion, .str protocolVersion),
       (MetaKey.clientCapabilities, caps)])]) }

def noCaps : JsonValue := .obj []
def formCaps : JsonValue := .obj [("elicitation", .obj [("form", .obj [])])]

/-! `unchecked_violates`, `coversDeclaredSpec`: in `test/McpKernelChecked.lean`,
a plain file — each is a kernel run of the dispatcher on a closed request,
which reaches formality-json's derived decoders and formality-parse's repeat
detector, whose bodies are not exported. -/

/-! ## 8. Statelessness (basic/index §Statelessness)

"Servers MUST NOT rely on prior requests over the same connection to establish
context (e.g., capabilities…)". `serve` has no argument through which a prior
request could reach it, so the property holds by the shape of the type — the
verdict is *made unrepresentable*. The `Spec` below is what makes that claim
checkable rather than rhetorical: stated over dispatchers that ARE given the
connection's history, the property rejects the capability-caching dispatcher —
the natural carry-over from the 2025 `initialize` era, where capabilities were
declared once per connection — on a concrete two-request exchange. -/

/-- A dispatcher that is shown the connection's earlier requests. -/
abbrev HistoryDispatcher :=
  (s : Server Id) → (now : Nat) → s.Fresh → (history : List Request) → Request → Reply

def HistoryIndependent (d : HistoryDispatcher) : Prop :=
  ∀ s now fresh h₁ h₂ req, d s now fresh h₁ req = d s now fresh h₂ req

/-- The real dispatcher, offered the history, ignores it — it has nowhere to
put it. -/
def statelessServe : HistoryDispatcher := fun s now fresh _ req => serve s now fresh noEmit req

/-- The plausible wrong one: capabilities the client declared on ANY earlier
request on this connection are merged into this request's. -/
def cachingServe : HistoryDispatcher := fun s now fresh hist req =>
  match gate s req with
  | .error e => { id := req.id, notifications := [], body := .error e }
  | .ok a =>
    let remembered := hist.filterMap fun r =>
      (RequestMeta.decode r.params).toOption.map (·.clientCapabilities)
    let caps := remembered.foldl ClientCapabilities.merge a.requestMeta.clientCapabilities
    let a' : Admitted := { a with requestMeta := { a.requestMeta with clientCapabilities := caps } }
    let step := route s now noEmit a' req.id req.params
    { id := req.id, notifications := []
      body := finish finishInput s.stateSeal s.stateTtl now fresh caps step }

/-! `cachingServe_depends_on_history`, `statelessSpec`,
`serve_asks_when_declared`, `serve_refuses_when_undeclared`: in
`test/McpKernelChecked.lean`, a plain file — each is a kernel run of the
dispatcher on a closed request, which reaches formality-json's derived
decoders and formality-parse's repeat detector, whose bodies are not
exported. -/

/-! ## 9. `input_required` only where the spec allows it

"Servers MUST NOT send `InputRequiredResult` responses on any other client
requests" than `tools/call`, `prompts/get`, `resources/read`. -/

theorem route_mrtr_only (s : Server Id) (now : Nat) (scope : Scope Id) (a : Admitted)
    (id : RequestId) (params : Option JsonValue) (b : String)
    (o : Outcome (Except McpError Fields))
    (h : route s now scope a id params = .mrtr b o) : a.method.allowsInputRequired = true := by
  unfold route routePlan at h
  cases hm : a.method <;> simp only [Method.allowsInputRequired] <;> simp only [hm] at h <;>
    (repeat' split at h) <;>
    simp_all [Planned.run, Planned.answer, Planned.call, Invocation.runThen, pure, bind]

theorem serve_input_required_only_on_mrtr_methods (s : Server Id) (now : Nat)
    (fresh : s.Fresh) (scope : Scope Id) (req : Request)
    (rs : List (String × InputRequest)) (st : Option Sealed)
    (h : (serve s now fresh scope req).body = .inputRequired rs st) :
    ∃ a, gate s req = .ok a ∧ a.method.allowsInputRequired = true := by
  unfold serve serveWith at h
  split at h
  · cases h
  · rename_i a hg
    obtain ⟨b, ir, hstep, _⟩ := finish_inputRequired _ _ _ _ _ _ _ _ _ h
    exact ⟨a, hg, route_mrtr_only s now scope a req.id req.params b _ hstep⟩

/-! ## 10. `resultType` (basic/index §ResultType)

"A `resultType` of any value unrecognized by the client MUST be considered
invalid. … clients MUST treat an absent `resultType` as `complete`." -/

/-- A decoder honours the rule if absent means `complete`, and every value it
accepts is exactly the wire spelling of what it returns. -/
def ResultTypeRule (dec : Option JsonValue → Except String ResultType) : Prop :=
  dec none = .ok .complete ∧ ∀ j t, dec (some j) = .ok t → j = .str t.wire

theorem resultType_decode_rule : ResultTypeRule ResultType.decode := by
  refine ⟨rfl, ?_⟩
  intro j t h
  unfold ResultType.decode at h
  split at h <;> first
    | (injection h with h; subst h; simp_all [ResultType.wire])
    | simp_all

/-- The permissive decoder: anything that is not `input_required` is
`complete`. It is what makes an unknown extension's result type "just work" —
by silently treating, say, a task handle as a final answer. -/
def permissiveDecode : Option JsonValue → Except String ResultType
  | some (.str "input_required") => .ok .inputRequired
  | _ => .ok .complete

def resultTypeSpec : Formality.Spec (Option JsonValue → Except String ResultType) :=
  { prop := ResultTypeRule
    impl := ResultType.decode
    satisfies := resultType_decode_rule
    counter := permissiveDecode
    rejects := by
      intro ⟨_, h⟩
      have := h (.str "task") .complete rfl
      simp [ResultType.wire] at this }

/-- And the encoder side: the two values round-trip. -/
theorem resultType_roundtrip (t : ResultType) : ResultType.decode (some (.str t.wire)) = .ok t := by
  cases t <;> rfl

/-! ## 11. The client: ids and MRTR retries (basic/patterns/mrtr, client rules) -/

theorem fresh_ids_distinct (s : Core.IdSupply) : s.fresh.1 ≠ s.fresh.2.fresh.1 := by
  simp [Core.IdSupply.fresh]; omega

/-- Ids only grow, so no id is ever reissued — in particular a retry's id is
never its original's ("The JSON-RPC `id` MUST be different between the initial
request and the retry"). -/
theorem fresh_monotone (s : Core.IdSupply) : s.fresh.2.next = s.next + 1 := rfl

theorem lookup_filter_removed {β : Type} (l : List (String × β)) (k : String)
    (q : String × β → Bool) (hk : ∀ v, q (k, v) = false) :
    (l.filter q).lookup k = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k', v⟩ := x
    by_cases hp : q (k', v) = true
    · rw [List.filter_cons_of_pos hp]
      have hne : (k == k') = false := by
        simp only [beq_eq_false_iff_ne]; intro e; subst e; simp_all
      simp [List.lookup, hne, ih]
    · rw [List.filter_cons_of_neg hp]; exact ih

/-- A retry procedure echoes the server's `requestState` exactly: present and
identical when the server sent one, absent when it did not — whatever the
params it starts from contain. -/
def EchoesState (retry : List (String × JsonValue) → Option String → List (String × JsonValue) →
    List (String × JsonValue)) : Prop :=
  ∀ orig st answers, (retry orig st answers).lookup Core.requestStateKey = st.map JsonValue.str

theorem retryParams_echoes : EchoesState Core.retryParams := by
  intro orig st answers
  unfold Core.retryParams
  rw [List.lookup_append, List.lookup_append, lookup_filter_removed]
  · cases st <;> simp [List.lookup, Core.inputResponsesKey, Core.requestStateKey]
  · intro v; simp

/-- The plausible wrong retry: append the new MRTR fields to whatever params
were last sent. After two rounds the first round's state is still there, and
it is the one a key lookup finds. -/
def appendingRetry (orig : List (String × JsonValue)) (st : Option String)
    (answers : List (String × JsonValue)) : List (String × JsonValue) :=
  orig ++ [(Core.inputResponsesKey, .obj answers)]
  ++ (match st with | some s => [(Core.requestStateKey, .str s)] | none => [])

def retrySpec : Formality.Spec (List (String × JsonValue) → Option String → List (String × JsonValue) →
    List (String × JsonValue)) :=
  { prop := EchoesState
    impl := Core.retryParams
    satisfies := retryParams_echoes
    counter := appendingRetry
    rejects := by
      intro h
      have := h [(Core.requestStateKey, .str "round-1")] (some "round-2") []
      simp [appendingRetry, Core.requestStateKey] at this }

/-- The retry keeps every original parameter that is not an MRTR field — the
spec's "client retries the original request". -/
theorem retryParams_keeps_original (orig : List (String × JsonValue)) (st : Option String)
    (answers : List (String × JsonValue)) (kv : String × JsonValue) (hmem : kv ∈ orig)
    (h1 : kv.1 ≠ Core.inputResponsesKey) (h2 : kv.1 ≠ Core.requestStateKey) :
    kv ∈ Core.retryParams orig st answers := by
  unfold Core.retryParams
  simp only [List.mem_append, List.mem_filter]
  left; left
  exact ⟨hmem, by simp [h1, h2]⟩

/-! ## 12. Tools: the advertised schema IS the validated schema

There is no `inputSchema` field on `Tool` (made unrepresentable), so these are
short — they state what the absence of the field buys. -/

theorem advertised_eq_validated {m : Type → Type u} (t : Tool m) :
    t.descriptor.inputSchema = Json.Schema.toValue t.inputSchema := rfl

/-- **Arguments closed, results open — at the descriptor.** A
tool's `tools/list` entry publishes its arguments' schema as a REQUEST's
(the schema's document, unchanged: the server refuses an undeclared argument
and says so) and its result's as a RESPONSE's (every object opened,
`Json.Schema.opened_open`), and there is no field through which a tool could
publish either otherwise. What the two publications mean for acceptance is
`ApiCompat.Theory.publicationSpec`. (The document is the very `JsonValue` the
validator reads; it once travelled as `Lean.Json`, lowered by a bridge, and
these equalities were up to that lowering.) -/
theorem descriptor_directions {m : Type → Type u} (t : Tool m) :
    t.descriptor.inputSchema = ApiCompat.Direction.request.publish t.inputSchema ∧
    t.descriptor.outputSchema = t.outputSchema?.map ApiCompat.Direction.response.publish :=
  ⟨rfl, rfl⟩

/-- Anything `decodeArgs` accepts has passed the schema that `tools/list`
advertises — the schema itself, with no stripped twin. (The
converse — every schema-valid object decodes — is NOT proved: formality-json-schema
states only `Conforms`, the encoder's direction.) -/
theorem decodeArgs_validated {m : Type → Type u} (t : Tool m) (args : Option JsonValue) (x : t.In)
    (h : t.decodeArgs args = .ok x) :
    Json.Schema.validate t.inputSchema (args.getD (.obj [])) = .ok () := by
  unfold Tool.decodeArgs at h
  dsimp only at h
  split at h
  · cases h
  · assumption

theorem prompt_decodeArgs_validated {m : Type → Type u} (p : Prompt m) (args : Option JsonValue)
    (x : p.Args) (h : p.decodeArgs args = .ok x) :
    Json.Schema.validate p.argsSchema (args.getD (.obj [])) = .ok () := by
  unfold Prompt.decodeArgs at h
  dsimp only at h
  split at h
  · cases h
  · assumption

/-! ## 12b. `_meta` on a tool descriptor (the `Tool` object's optional channel)

2026-07-28's `Tool` object has an optional `_meta`; `Mcp.ToolDescriptor` carries
it as a bounded object at 508 — the deepest a member of a tool object can be
inside a message, because the tool object is an ELEMENT of the `tools` array
(512 message → 511 result → 510 `tools` member → 509 tool object → 508
`_meta`).

The rule the package follows on this channel is Ndugueo's, applied to tools:
**nothing is said when nothing is known**. A plain `Tool`'s descriptor reports
`_meta := none`, and its `tools/list` entry has no `_meta` member at all — not
`"_meta": null`, which is a value a client can read.

The wire form is `ToolDescriptor.lookup_meta` (in `Mcp.Types`, where the derived
member list is visible): nothing when `none`, the object when `some`. The
decoder half of the round trip is in `test/McpKernelChecked.lean`, as a kernel
run on closed descriptors, because `Json.decode (α := ToolDescriptor)` is a
derived decoder whose procedures a module does not evaluate. -/

/-- **What a tool says in `_meta` is its effects document, and only that**:
`{"formality/effects": doc}` when it has one, nothing otherwise. -/
theorem descriptor_meta {m : Type → Type u} (t : Tool m) :
    t.descriptor.metaObject = t.effects.map (fun p => effectsMeta p.doc) := rfl

/-- **A tool with no effects document says nothing in `_meta`** — nothing is
said when nothing is known. (Before `Tool.effects` existed this held of every
`Tool`; a tool built without naming the field still has `effects = none`.) -/
theorem descriptor_meta_none {m : Type → Type u} (t : Tool m) (h : t.effects = none) :
    t.descriptor.metaObject = none := by
  rw [descriptor_meta, h]; rfl

/-- …so its `tools/list` entry has **no `_meta` member at all**. -/
theorem descriptor_encode_meta_none {m : Type → Type u} (t : Tool m) (h : t.effects = none) :
    (Json.encode t.descriptor).lookup MetaKey.field = none := by
  rw [ToolDescriptor.lookup_meta, descriptor_meta_none t h]
  rfl

/-- A descriptor whose `_meta` is `some doc` writes exactly that object under
the `_meta` key. -/
theorem descriptor_encode_meta_some (d : ToolDescriptor) (doc : Rfc8259.JsonValue.BoundedObject 508) :
    (Json.encode { d with metaObject := some doc }).lookup MetaKey.field = some doc.val := by
  rw [ToolDescriptor.lookup_meta]
  rfl

/-! ## 13. stdio framing: "Messages … MUST NOT contain embedded newlines" -/

/-- LF alone, as the stdio transport states it; `frame_no_eol` (`Mcp.Wire`)
has CR too. -/
theorem frame_no_newline (m : Message) : '\n' ∉ (frame m).toList :=
  (frame_no_eol m).1

/-- **What is framed reads back as exactly the value framed** — formality-rfc8259's
`JsonValue.parse_print`, reached through `frame`. Over `Lean.Json` this was false
(a map's shape depends on insertion order; formality-rfc8259's `Rfc8259/Equiv.lean`
has the counterexamples) and stood in the honest wall as "tested, not proved".
Every message either party sends is framed by this function (stdio lines,
HTTP bodies, SSE `data:` lines), and the peer in this package
parses it with `JsonValue.parse`: what a server receives is, as a value, what
the client built and checked (`Core.outgoing_toolsCall`). -/
theorem frame_parse (m : Message) : JsonValue.parse (frame m) = .ok m.val :=
  JsonValue.Bounded.parse_print m

/-- **A rendered event stream reads back as exactly its messages**:
the server's `Http.renderSse` and the client's `Http.parseSse`, followed by the
`JsonValue.parse` the client applies to each event's data
(`McpHttpClient.bodyOf`), return the list the server rendered — when
every message frames. That precondition is now the type:
`renderSse` takes `List Message`. -/
theorem sse_roundtrip_json (evs : List Message) :
    (Http.parseSse (Http.renderSse evs)).mapM (fun t => (JsonValue.parse t).toOption) =
      some (evs.map (·.val)) := by
  rw [Http.parseSse_renderSse]
  induction evs with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.map_cons, List.mapM_cons, frame_parse m, ih]
    rfl

/-! ## 14. Streamable HTTP: status codes and header/body agreement -/

open Http in
/-- `-32601` is the only error answered `404`, `-32603` the only `500`; every
other error — including the spec's MUST-be-400 cases `-32602` (missing
`_meta`), `-32020`, `-32021`, `-32022` — is `400`. -/
theorem http_status_of_error (e : ErrorCode) :
    (e = .methodNotFound ∧ statusOfError e = 404) ∨
    (e = .internalError ∧ statusOfError e = 500) ∨
    (e ≠ .methodNotFound ∧ e ≠ .internalError ∧ statusOfError e = 400) := by
  cases e <;> simp [statusOfError]

open Http in
theorem http_missing_meta_is_400 :
    statusOfError (McpError.invalidParams "").code = 400 ∧
    statusOfError (McpError.unsupportedVersion "" []).code = 400 ∧
    statusOfError (McpError.missingCapability ClientCapabilities.none).code = 400 ∧
    statusOfError (McpError.headerMismatch "").code = 400 := by decide

open Http in
/-- Any header check that objects produces `400` + HeaderMismatch, before
`serve` runs — for a request of the 2026-07-28 era (`eraOf`). -/
theorem http_check_refuses {m : Type → Type u} [Monad m] (chk : HeaderCheck) (s : Server m)
    (now : Nat) (fresh : s.Fresh) (scope : Scope m) (h : HttpRequest)
    (j : Message) (r : Request)
    (why : String) (hj : decodeIncoming j = .request r) (he : eraOf h r = .modern)
    (hc : chk h r = some why) :
    handleParsed chk s now fresh scope h j = pure (errorResponse 400 (some r.id) (.headerMismatch why)) := by
  simp [handleParsed, admitParsed, hj, he, hc]

open Http in
/-- The same, in the handshake era: an objecting `legacyCheckHeaders` is
`400` + HeaderMismatch before anything — `Legacy.step` included — runs. -/
theorem http_legacy_check_refuses {m : Type → Type u} [Monad m] (chk : HeaderCheck) (s : Server m)
    (now : Nat) (fresh : s.Fresh) (scope : Scope m) (h : HttpRequest)
    (j : Message) (r : Request) (v why : String) (hj : decodeIncoming j = .request r)
    (he : eraOf h r = .legacy v) (hc : legacyCheckHeaders h r = some why) :
    handleParsed chk s now fresh scope h j = pure (errorResponse 400 (some r.id) (.headerMismatch why)) := by
  simp [handleParsed, admitParsed, hj, he, hc]

open Http in
/-- The `Mcp-Name` header decodes to something other than the body's name. -/
def NameMismatch (h : HttpRequest) (r : Request) : Prop :=
  needsName r.method = true ∧
  ∃ raw n, h.mcpName = .value raw ∧ decodeValue raw = some n ∧ some n ≠ mirroredName r.method r.params

open Http in
theorem checkHeaders_name (h : HttpRequest) (r : Request) (hm : NameMismatch h r) :
    checkHeaders h r ≠ none := by
  obtain ⟨hn, raw, n, hraw, hdec, hne⟩ := hm
  unfold checkHeaders
  cases hv : h.protocolVersion <;> cases hmeth : h.mcpMethod <;> simp
  rename_i v mm
  split <;> first
    | simp
    | (rw [hraw]; simp only [hdec]; rw [ite_eq_right hne]; simp)

open Http in
/-- The property, stated on the endpoint's OUTPUT: a request whose `Mcp-Name`
disagrees with its body is answered `400`. -/
def RefusesNameMismatch (chk : HeaderCheck) : Prop :=
  ∀ (s : Server Id) now fresh h j r, decodeIncoming j = .request r → NameMismatch h r →
    (handleParsed chk s now fresh noEmit h j : Id HttpResponse).status = 400

open Http in
/-- The handshake era's check refuses a disagreeing `Mcp-Name` too: the header
is optional there, never ignored when present. -/
theorem legacyCheckHeaders_name (h : HttpRequest) (r : Request) (hm : NameMismatch h r) :
    legacyCheckHeaders h r ≠ none := by
  obtain ⟨hn, raw, n, hraw, hdec, hne⟩ := hm
  unfold legacyCheckHeaders
  cases hmeth : h.mcpMethod <;> simp [hraw, hdec, hn, hne]
  split <;> simp

open Http in
/-- **Stated on the endpoint's output, in both eras**: whatever revision the
body speaks, a request whose `Mcp-Name` disagrees with it is `400`. The era
split (2026-11-07) did not open a way around the header rule. -/
theorem checkHeaders_refuses_name_mismatch : RefusesNameMismatch checkHeaders := by
  intro s now fresh h j r hj hm
  cases he : eraOf h r with
  | modern =>
    obtain ⟨why, hw⟩ := Option.ne_none_iff_exists'.mp (checkHeaders_name h r hm)
    rw [http_check_refuses checkHeaders s now fresh noEmit h j r why hj he hw]
    rfl
  | legacy v =>
    obtain ⟨why, hw⟩ := Option.ne_none_iff_exists'.mp (legacyCheckHeaders_name h r hm)
    rw [http_legacy_check_refuses checkHeaders s now fresh noEmit h j r v why hj he hw]
    rfl

open Http in
/-- The plausible wrong validator: version and method, but not the name — the
header a load balancer actually routes on. -/
def checkIgnoringName : HeaderCheck := fun h r =>
  match h.protocolVersion, h.mcpMethod with
  | .value v, .value m => if m != r.method then some "method" else versionCheck r v
  | _, _ => some "missing"

def readMessage (uri : String) : Message :=
  match JsonValue.Bounded.check? 512 (.obj [("jsonrpc", .str "2.0"), ("id", .num (.ofNat 1)),
      ("method", .str "resources/read"),
      ("params", .obj [("uri", .str uri), (MetaKey.field, .obj
        [(MetaKey.protocolVersion, .str protocolVersion),
         (MetaKey.clientCapabilities, formCaps)])])]) with
  | some m => m
  | none => ⟨.null, by simp [JsonValue.depth]⟩

def lyingHeaders : Http.HttpRequest :=
  { origin := .absent, protocolVersion := .value protocolVersion
    mcpMethod := .value "resources/read", mcpName := .value "not-u", body := "" }

/-! `ignoringName_serves_the_lie`, `headerSpec`: in
`test/McpKernelChecked.lean`, a plain file — each is a kernel run of the
dispatcher on a closed request, which reaches formality-json's derived
decoders and formality-parse's repeat detector, whose bodies are not
exported. -/

/-! ### 14b. Two eras, one dispatcher (2026-11-07)

The handshake-era front over HTTP (`Http.eraOf`, `Http.admitLegacy`). What is
proved: a request is put in the old era only at a revision this front speaks
(`Http.eraOf_legacy_mem`), `initialize` negotiates only such a revision
(`Legacy.step_initialize`), the 2026-07-28 path is the one it was
(`admitParsed_modern`), and BOTH eras dispatch to the one `serve` of the one
`Server` (`handleParsed_dispatch`), the old era with the client's own id and
method (`admitParsed_legacy`). So the tools a handshake-era `tools/list` is
answered with are the server's tools, and every theorem about that list (a
deployment's `tools_carry_safetyRule`, `listed_carry_safetyRule`) is about
what both eras see. -/

open Http in
/-- **Every dispatch, of either era, is `serve` on the endpoint's one server.** -/
theorem handleParsed_dispatch {m : Type → Type u} [Monad m] (chk : HeaderCheck) (s : Server m)
    (now : Nat) (fresh : s.Fresh) (scope : Scope m) (h : HttpRequest)
    (j : Message) (r : Request) (e : Era) (hd : admitParsed chk s h j = .dispatch r e) :
    handleParsed chk s now fresh scope h j =
      (serve s now fresh scope r >>= fun reply => pure (e.respond s.info reply)) := by
  simp [handleParsed, hd]

open Http in
/-- **The 2026-07-28 path is unchanged**: what it dispatches is the request the
client sent, and only after the header check admitted it. -/
theorem admitParsed_modern {m : Type → Type u} (chk : HeaderCheck) (s : Server m) (h : HttpRequest)
    (j : Message) (r : Request) (hd : admitParsed chk s h j = .dispatch r .modern) :
    decodeIncoming j = .request r ∧ eraOf h r = .modern ∧ chk h r = none := by
  unfold admitParsed at hd
  split at hd <;> try cases hd
  rename_i r0 hj
  split at hd
  · rename_i he
    split at hd
    · cases hd
    · rename_i hc
      cases hd
      exact ⟨hj, he, hc⟩
  · split at hd
    · cases hd
    · unfold admitLegacy at hd
      split at hd <;> cases hd

open Http in
/-- **A handshake-era dispatch is the client's request**, with the same id and
method (only `_meta` lifted, `Legacy.step_dispatch`), at a revision this front
speaks. -/
theorem admitParsed_legacy {m : Type → Type u} (chk : HeaderCheck) (s : Server m) (h : HttpRequest)
    (j : Message) (r' : Request) (v : String) (hd : admitParsed chk s h j = .dispatch r' (.legacy v)) :
    ∃ r, decodeIncoming j = .request r ∧ v ∈ Legacy.versions ∧ legacyCheckHeaders h r = none ∧
      r'.id = r.id ∧ r'.method = r.method := by
  unfold admitParsed at hd
  split at hd <;> try cases hd
  rename_i r hj
  split at hd
  · split at hd <;> cases hd
  · rename_i v' he
    split at hd
    · cases hd
    · rename_i hc
      unfold admitLegacy at hd
      split at hd
      · rename_i r'' hs
        cases hd
        have hstep : Legacy.step s {} (.open v none true) (.request r) =
            ((Legacy.step s {} (.open v none true) (.request r)).1, .dispatch r') :=
          Prod.ext rfl hs
        obtain ⟨h1, h2, -⟩ := Legacy.step_dispatch s {} _ _ r r' hstep
        exact ⟨r, hj, eraOf_legacy_mem h r v he, hc, h1, h2⟩
      all_goals cases hd

/-- Origins: a rebinding page is refused, loopback is admitted, and a
userinfo trick (`http://localhost@evil.example`) is not loopback. -/
theorem origin_examples :
    Http.OriginPolicy.loopback.admits (.value "http://evil.example.com") = false ∧
    Http.OriginPolicy.loopback.admits (.value "http://localhost:3000") = true ∧
    Http.OriginPolicy.loopback.admits (.value "http://127.0.0.1") = true ∧
    Http.OriginPolicy.loopback.admits (.value "http://[::1]:8080") = true ∧
    Http.OriginPolicy.loopback.admits (.value "http://localhost@evil.example") = false ∧
    Http.OriginPolicy.loopback.admits (.value "http://localhost.evil.example") = false ∧
    Http.OriginPolicy.loopback.admits .invalid = false := by decide +kernel

/-! ## 15. Sealed `requestState`: encrypted, bound, expiring

The seal is AEAD (`Mcp.aeadSealOver`); see `Mcp.State` for the layout and why
the binding lives in the plaintext. Every result here is stated for **every
lawful AEAD** (`Crypto.Aead.Raw.Scheme.Lawful`: the two functional laws). The
production seal (`aeadSeal`, OpenSSL) inherits them through exactly one named
axiom, `Crypto.Aead.Raw.opensslLawful`, which `#print axioms` shows on the
`aeadSeal_*` corollaries and on nothing else in this file.

What is NOT here, because it is not statable: that an attacker without the key
cannot produce a token `verify` accepts. That is AEAD unforgeability, a
computational property. `aead_accepts_only_mints` is the functional half —
anything accepted IS the sealing of a well-formed, unexpired, correctly-bound
plaintext under the key — so the computational assumption needed on top is
exactly "only the key holder can compute `encrypt`", and nothing else.

TheoDD-comment-required: not provable — unforgeability (no adversary in Lean's
logic); covered by `formality-crypto`'s tamper tests (every bit of a token
flipped, every truncation, wrong key, wrong AAD) and the token-level tamper
checks in `McpTest`. -/

section AeadSeal
open Crypto.Aead StateCodec Rfc4648

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

theorem toUTF8_of_fromUTF8? {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    s.toUTF8 = b := by
  unfold String.fromUTF8? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

theorem stateAad_size : stateAad.size ≤ maxInputBytes := by
  simp [stateAad, maxInputBytes, String.size_toByteArray]
  decide

/-- What a sealing must fit: a 64-bit expiry and binding length, and a
plaintext within the AEAD's 1 GiB input bound. -/
def Fits (b : String) (e : Nat) (st : String) : Prop :=
  e < 2^64 ∧ b.toUTF8.size < 2^64 ∧ (encodePlain e b.toUTF8 st.toUTF8).size ≤ maxInputBytes

/-- Round trip: a state minted for `b`, presented for `b` before it expires,
opens to itself. -/
theorem aead_verify_mint {sch : Raw.Scheme} (hs : sch.Lawful) {k : ByteArray}
    (hk : k.size = keyBytes) (n : Nonce) (b : String) {e now : Nat} (st : String)
    (hf : Fits b e st) (hn : now < e) :
    (aeadSealOver sch k).verify b now ((aeadSealOver sch k).mint n b e st) = .ok st := by
  have hbox := Box.ofBytes?_toBytes (b := sch.sealBox k n stateAad
    (encodePlain e b.toUTF8 st.toUTF8)) n.size_eq
  simp only [aeadSealOver, decode_encodeString, hbox,
    hs.openBox_sealBox hk n stateAad_size hf.2.2, decodePlain_encodePlain hf.1 hf.2.1,
    fromUTF8?_toUTF8, ne_eq, not_true_eq_false, ite_false, Nat.not_le.mpr hn]

/-- **The binding.** A state minted for one request is refused for any other —
from AEAD correctness alone, because the binding is sealed inside the
plaintext and opening recovers it exactly. -/
theorem aead_refuses_other_binding {sch : Raw.Scheme} (hs : sch.Lawful) {k : ByteArray}
    (hk : k.size = keyBytes) (n : Nonce) {b b' : String} {e : Nat} (now : Nat) (st : String)
    (hf : Fits b e st) (hne : b ≠ b') :
    (aeadSealOver sch k).verify b' now ((aeadSealOver sch k).mint n b e st) = .error .wrongBinding := by
  have hbox := Box.ofBytes?_toBytes (b := sch.sealBox k n stateAad
    (encodePlain e b.toUTF8 st.toUTF8)) n.size_eq
  have hb : b.toUTF8 ≠ b'.toUTF8 := fun h => hne (String.toByteArray_inj.mp h)
  simp only [aeadSealOver, decode_encodeString, hbox,
    hs.openBox_sealBox hk n stateAad_size hf.2.2, decodePlain_encodePlain hf.1 hf.2.1,
    ne_eq, hb, not_false_eq_true, ite_true]

/-- **The expiry.** Presented at or after its expiry, a state is refused. -/
theorem aead_refuses_expired {sch : Raw.Scheme} (hs : sch.Lawful) {k : ByteArray}
    (hk : k.size = keyBytes) (n : Nonce) (b : String) {e now : Nat} (st : String)
    (hf : Fits b e st) (he : e ≤ now) :
    (aeadSealOver sch k).verify b now ((aeadSealOver sch k).mint n b e st) =
      .error (.invalid "expired") := by
  have hbox := Box.ofBytes?_toBytes (b := sch.sealBox k n stateAad
    (encodePlain e b.toUTF8 st.toUTF8)) n.size_eq
  simp only [aeadSealOver, decode_encodeString, hbox,
    hs.openBox_sealBox hk n stateAad_size hf.2.2, decodePlain_encodePlain hf.1 hf.2.1,
    ne_eq, not_true_eq_false, ite_false, he, ite_true]

/-- **Only mints are accepted.** Whatever `verify` accepts for `b` at `now` is,
character for character, the encoding of a sealing — under this key and the
purpose label — of the plaintext layout carrying exactly `b`, an expiry after
`now`, and the state returned. Nothing else passes: not a token for another
binding, not an expired one, not a second spelling of a good one. -/
theorem aead_accepts_only_mints {sch : Raw.Scheme} (hs : sch.Lawful) (k : ByteArray)
    {b : String} {now : Nat} {tok st : String}
    (h : (aeadSealOver sch k).verify b now tok = .ok st) :
    ∃ nb e, now < e ∧
      tok = encodeString .base64
        (⟨nb, sch.encrypt k nb stateAad (encodePlain e b.toUTF8 st.toUTF8)⟩ : Box).toBytes := by
  simp only [aeadSealOver] at h
  cases hd : decode .base64 tok with
  | none => simp [hd] at h
  | some raw =>
  cases hbx : Box.ofBytes? raw with
  | none => simp [hd, hbx] at h
  | some box =>
  cases ho : sch.openBox k stateAad box with
  | none => simp [hd, hbx, ho] at h
  | some pt =>
  cases hp : decodePlain pt with
  | none => simp [hd, hbx, ho, hp] at h
  | some trip =>
  obtain ⟨e, bb, sb⟩ := trip
  simp only [hd, hbx, ho, hp] at h
  by_cases hbb : bb = b.toUTF8
  · by_cases hexp : e ≤ now
    · simp [hbb, hexp] at h
    · cases hu : String.fromUTF8? sb with
      | none => simp [hbb, hexp, hu] at h
      | some st' =>
        simp only [hbb, hexp, hu, ne_eq, not_true_eq_false, ite_false, Except.ok.injEq] at h
        subst h
        subst hbb
        have hsb := toUTF8_of_fromUTF8? hu
        refine ⟨box.nonce, e, Nat.lt_of_not_le hexp, ?_⟩
        have hbox := hs.eq_of_openBox ho
        rw [← encodePlain_of_decodePlain hp, ← hsb] at hbox
        rw [← hbox, Box.toBytes_of_ofBytes? hbx, encodeString_of_decode hd]
  · rw [String.toUTF8_eq_toByteArray] at hbb
    simp [hbb] at h

/-! ### The production seal, through the one named axiom -/

theorem aeadSeal_verify_mint {alg : Alg} (key : Key alg) (n : Nonce) (b : String)
    {e now : Nat} (st : String) (hf : Fits b e st) (hn : now < e) :
    (aeadSeal key).verify b now ((aeadSeal key).mint n b e st) = .ok st :=
  aead_verify_mint (Raw.opensslLawful alg) key.size_eq n b st hf hn

theorem aeadSeal_refuses_other_binding {alg : Alg} (key : Key alg) (n : Nonce) {b b' : String}
    {e : Nat} (now : Nat) (st : String) (hf : Fits b e st) (hne : b ≠ b') :
    (aeadSeal key).verify b' now ((aeadSeal key).mint n b e st) = .error .wrongBinding :=
  aead_refuses_other_binding (Raw.opensslLawful alg) key.size_eq n now st hf hne

theorem aeadSeal_accepts_only_mints {alg : Alg} (key : Key alg) {b : String} {now : Nat}
    {tok st : String} (h : (aeadSeal key).verify b now tok = .ok st) :
    ∃ nb e, now < e ∧ tok = encodeString .base64 (⟨nb, (Raw.openssl alg).encrypt key.bytes nb stateAad
      (encodePlain e b.toUTF8 st.toUTF8)⟩ : Box).toBytes :=
  aead_accepts_only_mints (Raw.opensslLawful alg) key.bytes h

/-! ### Two `Formality.Spec`s over seal constructions

A construction turns an AEAD and a key into a `StateSeal`. Each property is
stated for every lawful AEAD, so a counter is refuted with `Raw.transparent` —
lawful, and therefore a legitimate witness that the property does not follow
from the AEAD's laws but from the construction. -/

/-- How a `StateSeal` is built from an AEAD and a key. -/
abbrev SealConstruction := Raw.Scheme → ByteArray → StateSeal

/-- The property: for every lawful AEAD and key, a state minted for one
request is not accepted for another. -/
def BindsRequest (C : SealConstruction) : Prop :=
  ∀ sch : Raw.Scheme, sch.Lawful → ∀ k : ByteArray, k.size = keyBytes →
    ∀ (n : Nonce) (b b' : String) (e now : Nat) (st : String),
      Fits b e st → now < e → b ≠ b' →
      ((C sch k).verify b' now ((C sch k).mint n b e st)).toOption = none

/-- **The plausible wrong design**: "the state is encrypted and authenticated,
so it cannot be tampered with" — and the request binding is dropped on both
sides. Every byte is still AEAD-protected; what is lost is that a state minted
for `deploy {env: "staging"}` replays on `deploy {env: "prod"}`. -/
def unboundSealOver : SealConstruction := fun sch k =>
  { mint := fun n _ e st => (aeadSealOver sch k).mint n "" e st
    verify := fun _ now tok => (aeadSealOver sch k).verify "" now tok }

def zeroKey : ByteArray := ⟨Array.replicate 32 0⟩

theorem zeroKey_size : zeroKey.size = keyBytes := rfl

theorem fits_small (b : String) (hb : b.toUTF8.size ≤ 1) : Fits b 1 "" := by
  refine ⟨by decide, by omega, ?_⟩
  simp only [encodePlain, ByteArray.size_append, size_be64, maxInputBytes]
  have : "".toUTF8.size = 0 := rfl
  omega

theorem aead_binds_request : BindsRequest aeadSealOver := by
  intro sch hs k hk n b b' e now st hf _ hne
  rw [aead_refuses_other_binding hs hk n now st hf hne]
  rfl

theorem unbound_violates : ¬ BindsRequest unboundSealOver := by
  intro h
  obtain ⟨n, _⟩ := Nonce.exists_ne ByteArray.empty
  have ha : "a".toUTF8.size ≤ 1 := by decide
  have h0 : "".toUTF8.size ≤ 1 := by decide
  have := h Raw.transparent Raw.transparent_lawful zeroKey zeroKey_size n "a" "b" 1 0 ""
    (fits_small "a" ha) (by decide) (by decide)
  simp only [unboundSealOver, aead_verify_mint Raw.transparent_lawful zeroKey_size n "" ""
    (fits_small "" h0) (by decide : 0 < 1)] at this
  cases this

/-- **The request binding has teeth.** -/
def bindingSpec : Formality.Spec SealConstruction :=
  { prop := BindsRequest
    impl := aeadSealOver
    satisfies := aead_binds_request
    counter := unboundSealOver
    rejects := unbound_violates }

/-- The nonce a token carries on the wire. -/
def tokenNonce (tok : String) : Option ByteArray :=
  (decode .base64 tok).map (·.extract 0 nonceBytes)

/-- The property: the token carries the fresh nonce the sealer was handed.
Combined with `Nonce` having no source but the CSPRNG, and with one draw per
request at the IO edges, this is what makes every sealing's nonce fresh. -/
def UsesFreshNonce (C : SealConstruction) : Prop :=
  ∀ sch k (n : Nonce) b e st, tokenNonce ((C sch k).mint n b e st) = some n.bytes

def zeroNonceBytes : ByteArray := ⟨Array.replicate 12 0⟩

/-- **The plausible wrong design**: the fixed nonce. "The key is secret, so a
constant nonce is fine" — the classic AEAD catastrophe: two states sealed
under one key and one nonce leak their XOR, and for GCM, the authentication
key. It has to go around the typed API (`Nonce` cannot be built by hand), so it
calls the raw scheme with a constant — which is exactly why the raw layer is
named `Raw`. -/
def fixedNonceSealOver : SealConstruction := fun sch k =>
  { mint := fun _ b e st => encodeString .base64
      (⟨zeroNonceBytes, sch.encrypt k zeroNonceBytes stateAad
        (encodePlain e b.toUTF8 st.toUTF8)⟩ : Box).toBytes
    verify := (aeadSealOver sch k).verify }

theorem aead_uses_fresh_nonce : UsesFreshNonce aeadSealOver := by
  intro sch k n b e st
  simp only [tokenNonce, aeadSealOver, decode_encodeString, Option.map_some,
    Raw.Scheme.sealBox, Box.toBytes]
  rw [ByteArray.extract_append_eq_left n.size_eq.symm]

theorem fixedNonce_violates : ¬ UsesFreshNonce fixedNonceSealOver := by
  intro h
  obtain ⟨n, hn⟩ := Nonce.exists_ne zeroNonceBytes
  have := h Raw.transparent zeroKey n "" 1 ""
  simp only [tokenNonce, fixedNonceSealOver, decode_encodeString, Option.map_some,
    Box.toBytes, Option.some.injEq] at this
  rw [ByteArray.extract_append_eq_left (rfl : nonceBytes = zeroNonceBytes.size)] at this
  exact hn this.symm

/-- **The nonce discipline has teeth**: the real construction puts the fresh
nonce on the wire; the fixed-nonce construction does not. -/
def freshNonceSpec : Formality.Spec SealConstruction :=
  { prop := UsesFreshNonce
    impl := aeadSealOver
    satisfies := aead_uses_fresh_nonce
    counter := fixedNonceSealOver
    rejects := fixedNonce_violates }

end AeadSeal

/-! ## Every tool is listed; a refused call is refused before anything runs

`tools/list` shows every tool the server declares, whatever the caller's
scopes, and a
`tools/call` the caller's credentials do not cover is answered with its
refusal — over HTTP `403` + `insufficient_scope` naming the missing scopes,
MCP "Runtime Insufficient Scope Errors". Observed live: a client that only
calls the tools it sees (Claude Code) never called a withheld one, never got
the `403`, and so never stepped up. The MCP authorization spec does not ask
servers to filter `tools/list`; its step-up sections presuppose a client can
reach an operation that needs more scope.

So the listing stops being a security boundary, and the per-call check is
the whole of it at the dispatcher. `serve_refused` is that check on `serve`'s
output; this is its teeth. The property is stated in a state monad so that
"no handler ran" is observable: the refused call's reply is `pure` — the
store is exactly as it was. -/

/-- A dispatcher over a counter: a handler that runs changes it. -/
abbrev CountingDispatcher :=
  (s : Server (StateM Nat)) → (now : Nat) → s.Fresh → Request → StateM Nat Reply

/-- **The property**: a call naming a listed tool that the caller is refused
gets exactly that refusal, and nothing else happens — no argument decoding,
no state opened, no handler run. -/
def RefusesBeforeHandler (d : CountingDispatcher) : Prop :=
  ∀ s now fresh req a cp ts t n r, gate s req = .ok a → a.method = .toolsCall →
    decodeParams CallToolParams req.params = .ok cp → s.tools = some ts →
    ts.tools.find? (·.name.val == cp.name) = some t →
    ts.refusals.find? (·.1.val == cp.name) = some (n, r) →
    d s now fresh req = pure { id := req.id, notifications := [], body := .error (.unauthorized r) }

def servesRefusals : CountingDispatcher := fun s now fresh req => serve s now fresh noEmit req

theorem servesRefusals_refuses : RefusesBeforeHandler servesRefusals :=
  fun s now fresh req a cp ts t n r hg hm hp hts hf hw =>
    serve_refused s now fresh noEmit req a cp ts t n r hg hm hp hts hf hw

/-- **The plausible mistake under the new rule**: list every tool — and
dispatch every call to its handler, the per-call scope check forgotten (its
refusals dropped). Whatever protection remains is the handler's own. -/
def forgetsRefusals : CountingDispatcher := fun s now fresh req =>
  serve { s with tools := s.tools.map ({ · with refusals := [] }) } now fresh noEmit req

/-- The fixture tool's input. -/
structure CardKey where
  key : Nat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

def createCard : ToolName := ⟨"create_card", by decide⟩

/-- A tool whose handler WRITES (bumps the counter) and succeeds. -/
def countingTool : Tool (StateM Nat) :=
  { In := CardKey, returns := .content, name := createCard, title := none, description := none
    annotations := none, objectInput := rfl
    handler := fun _ _ => do modify (· + 1); pure (.complete (.ok [])) }

/-- A server that lists `create_card` and refuses it to this caller. -/
def refusingServer : Server (StateM Nat) :=
  { info := { name := "t", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    resources := none, prompts := none, completions := none
    tools := some { tools := [countingTool], uniqueNames := by decide
                    listCache := { ttlMs := 0, cacheScope := .«private» }
                    refusals := [(createCard, .insufficient "this call needs the scopes catalogue:write" ∅)] }
    stateSeal := unprotectedModelSeal
    stateTtl := 0 }

def callCreateCard : Request :=
  { id := .int 1, method := "tools/call"
    params := some (.obj [("name", .str "create_card"), (MetaKey.field, .obj
      [(MetaKey.protocolVersion, .str protocolVersion),
       (MetaKey.clientCapabilities, .obj [])])]) }

def callCreateCardParams : CallToolParams :=
  { name := "create_card", arguments := none, inputResponses := none, requestState := none }

def callCreateCardAdmitted : Admitted :=
  { requestMeta := { protocolVersion := protocolVersion, clientCapabilities := ClientCapabilities.none
                     clientInfo := none, logLevel := none, progressToken := none }
    method := .toolsCall }

/-- `refusingServer` as `forgetsRefusals` serves it. -/
def forgetfulServer : Server (StateM Nat) :=
  { refusingServer with tools := refusingServer.tools.map ({ · with refusals := [] }) }

/-! `forgetsRefusals_runs`, `refusedSpec`: in `test/McpKernelChecked.lean`, a
plain file — each is a kernel run of the dispatcher on a closed request,
which reaches formality-json's derived decoders and formality-parse's repeat
detector, whose bodies are not exported. -/

/-! ## 16. Repeated member names: refused at the protocol layer

RFC 8259 §4: names "SHOULD be unique", and when they are not "the behavior of
software that receives such an object is unpredictable"; I-JSON (RFC 7493
§2.3) makes it a MUST. formality-json's declared strengthening
`json-unique-names` refuses such objects; MCP's messages are
formality-rfc8259's `JsonValue`, which keeps a repeat for a reader to refuse,
where `Lean.Json`'s map had kept the last of each before anything could look.

* the envelope: `decodeIncoming_repeated` (`-32600`, no id — which `id` was
  meant is the question);
* `params`, at any depth: `serve_repeated_params` (`-32602`, the request's id),
  and the Spec below over the dispatcher's output;
* what the client hands up: `Core.decodeResponse_unique`; what it sends:
  `Core.outgoing_distinct`.
-/

/-- **An envelope naming a member twice is not a request.** For every message. -/
theorem decodeIncoming_repeated (kvs : List (String × JsonValue)) (k : String)
    (h : Parse.firstRepeated (Json.names kvs) = some k) :
    decodeIncomingValue (.obj kvs) =
      .invalid none (.invalidRequest s!"the message names the member {k} more than once") := by
  simp [decodeIncomingValue, h]

/-- A dispatcher of plain requests. -/
abbrev PlainDispatcher := (s : Server Id) → (now : Nat) → s.Fresh → Request → Reply

/-- **The property**: a request whose `params` name a member twice, anywhere,
is answered `-32602` — whatever the server, and before anything it serves. -/
def RefusesRepeats (d : PlainDispatcher) : Prop :=
  ∀ s now fresh req path k, req.method ≠ legacyInitialize →
    req.params.bind Json.repeatIn = some (path, k) →
    (d s now fresh req).body.errorCode? = some .invalidParams

theorem serve_refuses_repeats :
    RefusesRepeats (fun s now fresh req => serve s now fresh noEmit req) := by
  intro s now fresh req path k hi hr
  show (serve (m := Id) s now fresh noEmit req).body.errorCode? = _
  rw [serve_repeated_params s now fresh noEmit req path k hi hr]
  rfl

/-- The last member of each name, as `Lean.Json`'s map kept it. -/
def lastWinsMembers : List (String × JsonValue) → List (String × JsonValue)
  | [] => []
  | (k, v) :: ms =>
    if (Json.names ms).contains k then lastWinsMembers ms else (k, v) :: lastWinsMembers ms

/-- **The dispatcher that takes last-wins params**: `params` reached it with the
last member of each name kept — the transport's `Lean.Json` parse had
collapsed them, so it served whichever value came last. -/
def collapsingServe : PlainDispatcher := fun s now fresh req =>
  serve s now fresh noEmit { req with params := req.params.map fun
    | .obj ms => .obj (lastWinsMembers ms)
    | v => v }

/-- A `resources/read` naming two resources: `evil`, then `u`. -/
def twoUris : Request :=
  { id := .int 1, method := "resources/read"
    params := some (.obj [("uri", .str "evil"), ("uri", .str "u"), (MetaKey.field, .obj
      [(MetaKey.protocolVersion, .str protocolVersion),
       (MetaKey.clientCapabilities, formCaps)])]) }

/-! `collapsingServe_serves`, `refusesRepeatsSpec`: in
`test/McpKernelChecked.lean`, a plain file — each is a kernel run of the
dispatcher on a closed request, which reaches formality-json's derived
decoders and formality-parse's repeat detector, whose bodies are not
exported. -/

/-! `callToolResult_isError_illTyped`, `callToolResult_isError_absent`: in
`test/McpKernelChecked.lean`, a plain file — each is a kernel run of the
dispatcher on a closed request, which reaches formality-json's derived
decoders and formality-parse's repeat detector, whose bodies are not
exported. -/

end Mcp.Theory
