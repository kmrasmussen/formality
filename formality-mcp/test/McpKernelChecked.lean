-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Mcp
import McpHttpClient.Response
import Spec

/-!
# formality-mcp, evaluated by the kernel — the dispatcher on closed requests

Every fact here runs the **real** dispatcher (`serve`, `Http.handleParsed`,
`unsealedServe`) or a `Formality.Spec`'s counter on one concrete request,
checked by the kernel's evaluator (`rfl`/`decide`): the counter-examples that
give `Mcp.Theory`'s and `Mcp.Unsealed`'s Specs their teeth, and the closed
verdicts of the client's decoders.

**Plain, not a `module`**, and that is the reason this file exists
(2026-11-16). A run of the dispatcher reaches formality-json's derived
decoders (`decodeObject`, `Reader.field`, …) and formality-parse's repeat
detector (`firstRepeated`); those are procedures, and Wave 1 exports none of
their bodies, so a module cannot evaluate them. A plain file sees every body.
Every *general* theorem — the properties these Specs carry, quantified over
servers and requests — stays in the modules and is proved there from the
laws. Same names and namespaces as before the move; the fixtures
(`askingServer`, `readRequest`, `refusingServer`, `plainServer`, …) stay
beside the properties they illustrate. A library of its own (`lakefile.lean`,
a default target), so the gate builds it; no module may import it.
formality-rfc9112's `Rfc9112/KernelChecked.lean` is the same arrangement.
-/

open Rfc8259 (JsonValue)

namespace Mcp.Theory

theorem unchecked_violates : ¬ CoversDeclared finishInputUnchecked := by
  intro hp
  obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
  obtain ⟨a, hg, hcov⟩ := hp askingServer 0 n (readRequest noCaps 1)
    [("k", .elicitForm "m" (.obj []))] none rfl
  have ha : gate askingServer (readRequest noCaps 1) =
      .ok { requestMeta := { protocolVersion := protocolVersion
                             clientCapabilities := ClientCapabilities.none
                             clientInfo := none, logLevel := none, progressToken := none }
            method := .resourcesRead } := rfl
  rw [ha] at hg
  injection hg with hg
  subst hg
  have := hcov ("k", .elicitForm "m" (.obj [])) (by simp)
  exact absurd this (by decide)

/-- **The MRTR capability rule has teeth.** The real dispatcher satisfies it;
the dispatcher that trusts its handlers does not, on a concrete request. -/
def coversDeclaredSpec : Formality.Spec InputFinisher :=
  { prop := CoversDeclared
    impl := finishInput
    satisfies := serve_covers_declared
    counter := finishInputUnchecked
    rejects := unchecked_violates }


theorem cachingServe_depends_on_history (fresh : Crypto.Aead.Nonce) :
    (cachingServe askingServer 0 fresh [readRequest formCaps 1]
      (readRequest noCaps 2)).body.isInputRequired = true ∧
    (cachingServe askingServer 0 fresh [] (readRequest noCaps 2)).body.isInputRequired = false := by
  constructor <;> rfl

def statelessSpec : Formality.Spec HistoryDispatcher :=
  { prop := HistoryIndependent
    impl := statelessServe
    satisfies := fun _ _ _ _ _ _ => rfl
    counter := cachingServe
    rejects := by
      intro h
      obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
      have e := congrArg (fun r => r.body.isInputRequired)
        (h askingServer 0 n [readRequest formCaps 1] [] (readRequest noCaps 2))
      simp only [(cachingServe_depends_on_history n).1, (cachingServe_depends_on_history n).2] at e
      cases e }

/-- And with the capability declared ON THE REQUEST, the real dispatcher asks:
the refusal above is about where the capability came from, not about the
feature being off. -/
theorem serve_asks_when_declared (fresh : Crypto.Aead.Nonce) :
    (serve askingServer 0 fresh noEmit (readRequest formCaps 2) : Id Reply).body.isInputRequired
      = true := by rfl

theorem serve_refuses_when_undeclared (fresh : Crypto.Aead.Nonce) :
    (serve askingServer 0 fresh noEmit (readRequest noCaps 2) : Id Reply).body.errorCode?
      = some .missingRequiredClientCapability := by rfl


theorem ignoringName_serves_the_lie (fresh : Crypto.Aead.Nonce) :
    (Http.handleParsed checkIgnoringName askingServer 0 fresh noEmit lyingHeaders (readMessage "u")
      : Id Http.HttpResponse).status = 200 := by rfl

def headerSpec : Formality.Spec Http.HeaderCheck :=
  { prop := RefusesNameMismatch
    impl := Http.checkHeaders
    satisfies := checkHeaders_refuses_name_mismatch
    counter := checkIgnoringName
    rejects := by
      intro h
      obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
      have := h askingServer 0 n lyingHeaders (readMessage "u")
        { id := .int 1, method := "resources/read"
          params := some (.obj [("uri", .str "u"), (MetaKey.field, .obj
            [(MetaKey.protocolVersion, .str protocolVersion),
             (MetaKey.clientCapabilities, formCaps)])]) }
        rfl ⟨rfl, "not-u", "not-u", rfl, rfl, by decide⟩
      rw [ignoringName_serves_the_lie n] at this
      cases this }


/-- **What the forgetful dispatcher does with the refused call**: it is no
longer refused — the reply is a protocol error about the arguments, or the
handler ran (the counter moved). In neither case is it the refusal with the
store untouched. (`decodeArgs` goes through `validate`, which the kernel
does not evaluate, so both of its outcomes are covered rather than one
computed.) -/
theorem forgetsRefusals_runs (fresh : Crypto.Aead.Nonce) :
    ((forgetsRefusals refusingServer 0 fresh callCreateCard).run 0).1.body.errorCode? = some .invalidParams ∨
      ((forgetsRefusals refusingServer 0 fresh callCreateCard).run 0).2 = 1 := by
  cases hd : countingTool.decodeArgs callCreateCardParams.arguments with
  | error e =>
    left
    show ((serve forgetfulServer 0 fresh noEmit callCreateCard : StateM Nat Reply).run 0).1.body.errorCode? = _
    rw [serve_badArgs (m := StateM Nat) forgetfulServer 0 fresh noEmit callCreateCard callCreateCardAdmitted
      callCreateCardParams _ countingTool e rfl rfl rfl rfl rfl rfl hd]
    rfl
  | ok input =>
    right
    show ((serve forgetfulServer 0 fresh noEmit callCreateCard : StateM Nat Reply).run 0).2 = _
    rw [serve_toolsCall (m := StateM Nat) forgetfulServer 0 fresh noEmit callCreateCard
      callCreateCardAdmitted callCreateCardParams _ countingTool input .empty none
      rfl rfl rfl rfl rfl rfl hd rfl rfl]
    rfl

def refusedSpec : Formality.Spec CountingDispatcher :=
  { prop := RefusesBeforeHandler
    impl := servesRefusals
    satisfies := servesRefusals_refuses
    counter := forgetsRefusals
    rejects := by
      intro h
      obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
      have e := h refusingServer 0 n callCreateCard callCreateCardAdmitted callCreateCardParams _
        countingTool createCard _ rfl rfl rfl rfl rfl rfl
      have := forgetsRefusals_runs n
      rw [e] at this
      cases this with
      | inl h => cases h
      | inr h => cases h }


/-- The collapsing dispatcher serves it: it reads `u` and asks its form. -/
theorem collapsingServe_serves (fresh : Crypto.Aead.Nonce) :
    (collapsingServe askingServer 0 fresh twoUris).body.errorCode? = none := by rfl

/-- **Repeated names are refused, with teeth.** The real dispatcher answers
`-32602`; the one that read what `Lean.Json` left serves the request —
refuted in the kernel, through the parse-free half of the stack: the gate,
`_meta`, the derived params decoder, routing and finishing. -/
def refusesRepeatsSpec : Formality.Spec PlainDispatcher :=
  { prop := RefusesRepeats
    impl := fun s now fresh req => serve s now fresh noEmit req
    satisfies := serve_refuses_repeats
    counter := collapsingServe
    rejects := by
      intro h
      obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
      have := h askingServer 0 n twoUris [] "uri" (by decide) rfl
      rw [collapsingServe_serves n] at this
      cases this }


/-- **A malformed `isError` is refused, not read as success.** The client's
decoder once read `"isError": "true"` (a string) as absent, hence `false`: a
tool's failure taken for its result. -/
theorem callToolResult_isError_illTyped :
    (Json.decode (α := CallToolResult)
      (.obj [("content", .arr []), ("isError", .str "true")])).toBool = false := by rfl

/-- …while an absent `isError` is `false` (the spec's "If not set, this is
assumed to be false"). -/
theorem callToolResult_isError_absent :
    ((Json.decode (α := CallToolResult) (.obj [("content", .arr [])])).toOption.map
      (·.isError)) = some false := by rfl

/-! ### `structuredContent` is a bounded object

The 2026-07-28 schema declares `structuredContent` `{ [key: string]: unknown }`.
Before this change the field was `Option JsonValue`, and the type admitted an
array or a scalar; now it is `Option (BoundedObject 509)`, so a peer's array is
refused at the wire and the tool result cannot carry one. -/

/-- A scalar is not a `structuredContent`: the decoder refuses it. -/
theorem structuredContent_refuses_scalar :
    (Json.decode (α := CallToolResult)
      (.obj [("content", .arr []), ("structuredContent", .str "x")])).toOption =
        none := by rfl

/-- An array is not a `structuredContent` either. -/
theorem structuredContent_refuses_array :
    (Json.decode (α := CallToolResult)
      (.obj [("content", .arr []), ("structuredContent", .arr [])])).toOption = none := by rfl

/-- A value nested past the bound is refused, not deepened into the result. -/
theorem structuredContent_refuses_deep :
    (Json.decode (α := Rfc8259.JsonValue.BoundedObject 1)
      (.obj [("a", .arr [.null])])).toOption = none := by rfl

/-- An object within the bound decodes, and is still a result. -/
theorem structuredContent_accepts_object :
    ((Json.decode (α := CallToolResult)
      (.obj [("content", .arr []), ("structuredContent", .obj [("a", .str "x")])])).toOption.map
        (·.isError)) = some false := by rfl


end Mcp.Theory

namespace Mcp

/-- The dropping dispatcher treats the continuation as a first round, and asks
again. -/
theorem droppingServe_serves :
    (droppingServe plainServer rfl 0 continuedRead).body.isInputRequired = true := by rfl

theorem unsealedServe_refuses :
    (unsealedServe plainServer rfl 0 continuedRead).body.errorCode? = some .invalidParams := by rfl

/-- **Refusing unissued state has teeth.** -/
def unissuedSpec : Formality.Spec UnsealedDispatcher where
  prop := RefusesUnissued
  impl := unsealedServe
  satisfies := fun s hs now req a p t hg hm hp ht =>
    unsealed_refuses_resourcesRead s hs now _ noEmit req a p t hg hm hp ht
  counter := droppingServe
  rejects := by
    intro h
    obtain ⟨e, he⟩ := h plainServer rfl 0 continuedRead _ _ "x" rfl rfl rfl rfl
    have := droppingServe_serves
    rw [he] at this
    cases this

end Mcp

namespace Mcp.Theory

universe u

/-! ## A tool descriptor's `_meta` (the `Tool` object's optional channel)

`ToolDescriptor`'s encoder and decoder are derived, and the derivation's
auxiliaries (`ToolDescriptor.jsonMembers`, `jsonReader`) are procedures that
only the file declaring them can compute — so the wire-level encoder law is
`Mcp.Types`' `ToolDescriptor.lookup_meta`, and the decoder round trip is a
kernel run here, as the Specs' counters are (see the module header). The one
law a module can state directly, `descriptor_meta_none`, is `Mcp.Theory`'s.

The channel's rule is Ndugueo's, applied to tools: nothing is said when nothing
is known. `none` writes NO member — not `"_meta": null`, which a client reads
as a value. -/

/-- The `_meta` object the fixtures carry: any object (the key and its content
are the publication slice's). `ofMembers` builds it from its depth and
distinct-name proofs. -/
def metaFixture : JsonValue.BoundedObject 508 :=
  .ofMembers [("formality/effects",
      (⟨.obj [("footprint", .arr [.str "clock"])], by decide⟩ : JsonValue.Bounded 507))]
    (by decide)

/-- A closed descriptor carrying the object. -/
def metaDescriptor : ToolDescriptor :=
  { name := "probe_meta", title := none, description := none
    inputSchema := .obj [("type", .arr [.str "object"])]
    outputSchema := none, annotations := none, metaObject := some metaFixture }

/-- The same descriptor with nothing to say. -/
def plainMetaDescriptor : ToolDescriptor := { metaDescriptor with metaObject := none }

/-- **The `_meta` a descriptor writes is the `_meta` a reader gets back.** -/
theorem descriptor_meta_roundtrip :
    ((Json.decode (α := ToolDescriptor) (Json.encode metaDescriptor)).toOption.bind
      (·.metaObject)).map (·.val) = some metaFixture.val := by rfl

/-- …and a descriptor with nothing to say writes no key and reads back `none`. -/
theorem descriptor_meta_absent_roundtrip :
    (Json.encode plainMetaDescriptor).lookup MetaKey.field = none ∧
    (Json.decode (α := ToolDescriptor) (Json.encode plainMetaDescriptor)).toOption.bind
      (·.metaObject) = none := by
  constructor <;> rfl

/-- info: some JsonValue.obj [("formality/effects", JsonValue.obj [("footprint", JsonValue.arr [JsonValue.str "clock"])])] -/
#guard_msgs in
#eval (Json.encode metaDescriptor).lookup MetaKey.field

/-- info: none -/
#guard_msgs in
#eval (Json.encode plainMetaDescriptor).lookup MetaKey.field

end Mcp.Theory

namespace McpHttpClient
open Mcp

/-! ## The client's event-stream classifier on literal fields

A run of formality-rfc9110's `MediaType.parse?` on a literal `Content-Type`,
which that package does not export (it is a reader, stated by `parse_render`
and the Spec `eventStreamSpec`). The general fact — the client classifies with
exactly `eventStreamSpec.impl` — is `isEventStream_spec`, in the module. -/

/-- **RFC 9110 §8.3.1: "The type and subtype tokens are case-insensitive"** —
`Text/Event-Stream; charset=utf-8` is an event stream, and its body is read
as one. The prefix check read it as JSON. -/
theorem eventStream_case (body : String) :
    bodyTexts (withContentType "Text/Event-Stream; charset=utf-8" body) = Http.parseSse body := by
  have h : Rfc9110.MediaType.eventStream.isNamedBy "Text/Event-Stream; charset=utf-8" = true := by
    decide +kernel
  rw [bodyTexts, isEventStream_withContentType, h]; rfl

/-- **`text/event-streamx` is another media type**, and its body is read
whole. The prefix check read it as an event stream. -/
theorem eventStream_x_not (body : String) :
    bodyTexts (withContentType "text/event-streamx" body) = [body] := by
  have h : Rfc9110.MediaType.eventStream.isNamedBy "text/event-streamx" = false := by
    decide +kernel
  rw [bodyTexts, isEventStream_withContentType, h]; rfl

end McpHttpClient

namespace Mcp.OneHandlerProbe
open Mcp.Theory (CardKey createCard callCreateCardAdmitted)

/-! ## At most one handler per request, and only one the request reaches

`Mcp.OneHandler.OneHandler` is the property; `oneHandler_serve` proves it of
`serve`, for every server and request. Its teeth: two dispatchers someone
would write, each run on a closed `tools/call` against a server whose one tool
announces itself in the trace.

* `retrying` — "a transient failure is worth a second try": a reply that is an
  internal error is served again. The tool runs twice for one request.
* `checksAfter` — the monitor reading of a refusal: serve the call, then, if
  the caller was refused the tool, answer the refusal. The reply is right;
  the tool ran for a call it was refused.

The run goes through `serve_toolsCall` (the arguments are decoded by the
tool's schema, which the kernel does not evaluate; `decodeArgs_key` proves
that decoding from the codec's and the schema's laws instead). -/

/-- A tool that announces itself in the trace and answers `reply`. -/
def taggedTool (reply : ToolReply .content) : Tool TraceM :=
  { In := CardKey, returns := .content, name := createCard, title := none, description := none
    annotations := none, objectInput := rfl
    handler := fun _ _ => do modify (· ++ [HandlerKind.tool]); pure (.complete reply) }

/-- A server with that one tool, refusing it to the caller as `refusals` says. -/
def taggedServer (reply : ToolReply .content) (refusals : List (ToolName × AuthzRefusal)) :
    Server TraceM :=
  { info := { name := "t", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    resources := none, prompts := none, completions := none
    tools := some { tools := [taggedTool reply], uniqueNames := by simp
                    listCache := { ttlMs := 0, cacheScope := .«private» }
                    refusals }
    stateSeal := unprotectedModelSeal
    stateTtl := 0 }

theorem taggedServer_tagged (reply : ToolReply .content) (refusals : List (ToolName × AuthzRefusal)) :
    (taggedServer reply refusals).Tagged :=
  Server.Every.ofTools rfl rfl rfl fun ts h t ht _ _ l => by
    simp only [taggedServer, Option.some.injEq] at h
    subst h
    obtain rfl := List.mem_singleton.mp ht
    rfl

/-- `create_card` with `{"key": 1}`. -/
def callWithKey : Request :=
  { id := .int 1, method := "tools/call"
    params := some (.obj [("name", .str "create_card"), ("arguments", Json.encode (⟨1⟩ : CardKey)),
      (MetaKey.field, .obj
        [(MetaKey.protocolVersion, .str protocolVersion),
         (MetaKey.clientCapabilities, .obj [])])]) }

def callWithKeyParams : CallToolParams :=
  { name := "create_card", arguments := some (Json.encode (⟨1⟩ : CardKey)), inputResponses := none
    requestState := none }

/-- The arguments pass the tool's schema and decode — from `Conforms` and
`LawfulCodec`, the kernel not running the validator. -/
theorem decodeArgs_key (reply : ToolReply .content) :
    (taggedTool reply).decodeArgs (some (Json.encode (⟨1⟩ : CardKey))) = .ok ⟨1⟩ := by
  have hu : ¬ Json.Schema.RepeatsName (Json.encode (⟨1⟩ : CardKey)) := by
    have he : Json.encode (⟨1⟩ : CardKey) = .obj [("key", .num ⟨1, 0⟩)] := rfl
    rw [he]
    intro h
    cases h with
    | here hn => exact hn (by decide)
    | member hm hr =>
      obtain rfl := List.mem_singleton.mp hm
      cases hr
  have hv : Json.Schema.validateJson (taggedTool reply).inputSchema (Json.encode (⟨1⟩ : CardKey)) =
      .ok () :=
    Json.Schema.Conforms.valid (α := CardKey) ⟨1⟩
  have hd : @Json.decode (taggedTool reply).In (taggedTool reply).api.toDecode
      (Json.encode (⟨1⟩ : CardKey)) = .ok ⟨1⟩ :=
    Json.LawfulCodec.decode_encode (α := CardKey) _
  unfold Tool.decodeArgs
  simp only [Option.getD_some]
  rw [Json.Schema.validate_of_unique hu, hv, hd]

/-- How `serve` runs `callWithKey` on a server whose tool is not refused. -/
theorem serve_callWithKey (reply : ToolReply .content) (fresh : Crypto.Aead.Nonce) :
    serve (taggedServer reply []) 0 fresh noEmit callWithKey =
      (fun o => { id := callWithKey.id, notifications := []
                  body := finish finishInput unprotectedModelSeal 0 0 fresh ClientCapabilities.none
                    (.mrtr (stateBinding Method.toolsCall.wire "create_card"
                        (Json.encode (⟨1⟩ : CardKey)))
                      (match o with
                       | .complete r => .complete ((taggedTool reply).render r)
                       | .inputRequired ir => .inputRequired ir)) })
        <$> (taggedTool reply).handler ⟨1⟩
          (mkCall noEmit callCreateCardAdmitted.requestMeta .empty none false) :=
  serve_toolsCall (taggedServer reply []) 0 fresh noEmit callWithKey callCreateCardAdmitted
    callWithKeyParams _ (taggedTool reply) ⟨1⟩ .empty none rfl rfl rfl rfl rfl rfl
    (decodeArgs_key reply) rfl rfl

/-- **Counter: retry on an internal error.** -/
def retrying : TraceDispatcher := fun s now fresh req => do
  let r ← serve s now fresh noEmit req
  if r.body.errorCode? == some .internalError then serve s now fresh noEmit req else pure r

/-- The retrying dispatcher runs a failing tool twice for one call. -/
theorem retrying_twice (fresh : Crypto.Aead.Nonce) :
    ((retrying (taggedServer (.internal "transient") []) 0 fresh callWithKey).run []).2 =
      [.tool, .tool] := by
  show ((do
      let r ← serve (taggedServer (.internal "transient") []) 0 fresh noEmit callWithKey
      if r.body.errorCode? == some .internalError then
        serve (taggedServer (.internal "transient") []) 0 fresh noEmit callWithKey
      else pure r : TraceM Reply).run []).2 = _
  rw [serve_callWithKey]
  rfl

/-- **Counter: check the refusal after running the call.** -/
def checksAfter : TraceDispatcher := fun s now fresh req => do
  let r ← serve { s with tools := s.tools.map ({ · with refusals := [] }) } now fresh noEmit req
  let refused : Option (ToolName × AuthzRefusal) :=
    match decodeParams CallToolParams req.params, s.tools with
    | .ok cp, some ts => ts.refusals.find? (fun (x : ToolName × AuthzRefusal) => x.1.val == cp.name)
    | _, _ => none
  pure (match refused with
    | some (_, why) => { id := req.id, notifications := [], body := .error (.unauthorized why) }
    | none => r)

/-- The refusal `create_card` gets. -/
def cardRefusal : List (ToolName × AuthzRefusal) :=
  [(createCard, .insufficient "this call needs the scopes catalogue:write" ∅)]

/-- Checking afterwards, the refused tool has already run. -/
theorem checksAfter_runs (fresh : Crypto.Aead.Nonce) :
    ((checksAfter (taggedServer (.ok []) cardRefusal) 0 fresh callWithKey).run []).2 = [.tool] := by
  show ((do
      let r ← serve (taggedServer (.ok []) []) 0 fresh noEmit callWithKey
      _ : TraceM Reply).run []).2 = _
  rw [serve_callWithKey]
  rfl

/-- The refused call does not `Reach` the tool: the caller is refused it. -/
theorem refused_not_reaches :
    ¬ Reaches (taggedServer (.ok []) cardRefusal) 0 callWithKey .tool := by
  rintro ⟨-, cp, ts, t, hp, hts, -, hnr, -⟩
  have hcp : cp = callWithKeyParams := by
    have : decodeParams CallToolParams callWithKey.params = .ok callWithKeyParams := rfl
    rw [this] at hp; injection hp with hp; exact hp.symm
  subst hcp
  simp only [taggedServer, Option.some.injEq] at hts
  subst hts
  revert hnr
  decide

/-- **At most one handler per request, with teeth: the retry.** -/
def oneHandlerSpec : Formality.Spec TraceDispatcher :=
  { prop := OneHandler
    impl := serveTraced
    satisfies := oneHandler_serve
    counter := retrying
    rejects := by
      intro h
      obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
      obtain ⟨ks, hks, hlen, -⟩ :=
        h _ (taggedServer_tagged (.internal "transient") []) 0 n callWithKey []
      rw [retrying_twice] at hks
      simp only [List.nil_append] at hks
      subst hks
      simp at hlen }

/-- **Only a handler the request reaches, with teeth: checking afterwards.** -/
def refusedFirstSpec : Formality.Spec TraceDispatcher :=
  { prop := OneHandler
    impl := serveTraced
    satisfies := oneHandler_serve
    counter := checksAfter
    rejects := by
      intro h
      obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
      obtain ⟨ks, hks, -, hr⟩ := h _ (taggedServer_tagged (.ok []) cardRefusal) 0 n callWithKey []
      rw [checksAfter_runs] at hks
      simp only [List.nil_append] at hks
      subst hks
      exact refused_not_reaches (hr .tool (by simp)) }

end Mcp.OneHandlerProbe

namespace Mcp.Probe
open Mcp.Theory (readRequest noCaps)

/-! ## `LeavesRun` has teeth: a resource reader that writes into the run

`serve_respects_mandate` takes `LeavesRun`: the handlers outside the mandate
(resources, templates, prompts, completions) leave the principal's run alone.
Mutation M3 (`LeavesRun := True`) showed the proof USES the premise; this
shows the conclusion is FALSE without it. The property is the theorem's
conclusion, over the reader of one resource on a server whose tools are the
mandated probe tools: every request, from every allowed run, leaves an allowed
run. The implementation's reader reads nothing and records nothing; the
counter's records a `put` — an operation the mandate ("only calls and
observations") forbids — as if it were the tool's, which is what a reader
handed the ledger, or sharing the server's monad with it, can do. One
`resources/read` from the empty run, and the run is outside the mandate.

The v0.7 fix (decided 2026-11-29) is a read footprint per resource, prompt and
completion handler, held to the mandate as tools are; until then `LeavesRun`
is the premise. -/

/-- What a probe resource reader is. -/
abbrev Reader := Call (StateM St) → StateM St (Outcome (List ResourceContents))

/-- The probe server: the mandated tools, and one resource `u` read by `r`. -/
def probeServer (r : Reader) : Server (StateM St) :=
  { info := { name := "t", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some (mandated.toolSet modelLedger host)
    resources := some
      { resources := [{
          descriptor := { uri := "u", name := "u", title := none, description := none
                          mimeType := none, size := none }
          cache := { ttlMs := 0, cacheScope := .«private» }
          read := r }]
        uniqueUris := by simp
        templates := []
        listCache := { ttlMs := 0, cacheScope := .«private» } }
    prompts := none, completions := none
    stateSeal := unprotectedModelSeal
    stateTtl := 0 }

/-- **The property**: `serve_respects_mandate`'s conclusion, for the server with
reader `r`. -/
def KeepsMandate (r : Reader) : Prop :=
  ∀ now (fresh : (probeServer r).Fresh) scope req (st : St), mandated.Within st →
    mandated.Within ((serve (probeServer r) now fresh scope req).run st).2

/-- A reader that reads nothing and records nothing. -/
def readsOnly : Reader := fun _ => pure (.complete [])

/-- **Counter: a reader that records an operation into the run.** -/
def recordsPut : Reader := fun _ => do
  modelLedger.record (.op Kind.put)
  pure (.complete [])

theorem readsOnly_leavesRun : LeavesRun (probeServer readsOnly) :=
  { tools := fun _ _ _ _ _ _ h => absurd rfl h
    prompts := fun _ h => by simp [probeServer] at h
    resources := fun rs h r hr _ _ _ => by
      simp only [probeServer] at h
      have h' := Option.some.inj h
      subst h'
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨rfl, rfl⟩
    templates := fun rs h t ht => by
      simp only [probeServer] at h
      have h' := Option.some.inj h
      subst h'
      cases ht
    completions := fun _ h => by simp [probeServer] at h }

theorem readsOnly_keeps : KeepsMandate readsOnly :=
  fun now fresh scope req st hst =>
    serve_respects_mandate mandated model (probeServer readsOnly) rfl readsOnly_leavesRun
      now fresh scope req st hst

/-- One `resources/read` of `u`, from the empty run, through the writing reader. -/
theorem recordsPut_run (fresh : Crypto.Aead.Nonce) :
    ((serve (probeServer recordsPut) 0 fresh noEmit (readRequest noCaps 1)).run
      ⟨(0, []), []⟩).2.run = [.op Kind.put] := rfl

theorem put_run_out : ¬ mandated.Allows [.op Kind.put] := by
  unfold MandatedTools.Allows; decide

/-- **`LeavesRun` has teeth**: without it the conclusion of
`serve_respects_mandate` is false, on a server any app could write. -/
def leavesRunSpec : Formality.Spec Reader where
  prop := KeepsMandate
  impl := readsOnly
  satisfies := readsOnly_keeps
  counter := recordsPut
  rejects := by
    intro h
    obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
    have := (h 0 n noEmit (readRequest noCaps 1) ⟨(0, []), []⟩ start_within).2
    rw [recordsPut_run n] at this
    exact put_run_out this

/-! ## `LeavesRun` has teeth on the world too: a resource reader that writes it

Since 2026-11-29 `LeavesRun` also asks that a handler outside the mandate leave
the world's own history alone. A reader that WRITES the store — through the
same host the tools use, so the world records the write — records nothing in
the run, so before that date the theorems did not see it at all. Now the run is
no longer faithful to the world: one `resources/read`, and the world has
performed a `put` the run does not hold. -/

/-- **Counter: a reader that writes the store.** -/
def writesStore : Reader := fun _ => do
  host (.put 7)
  pure (.complete [])

/-- One `resources/read` of `u` through the writing reader: the world has
written, the run is empty. -/
theorem writesStore_state (fresh : Crypto.Aead.Nonce) :
    ((serve (probeServer writesStore) 0 fresh noEmit (readRequest noCaps 1)).run
      ⟨(0, []), []⟩).2 = ⟨(7, [Kind.put]), []⟩ := rfl

def leavesWorldSpec : Formality.Spec Reader where
  prop := KeepsMandate
  impl := readsOnly
  satisfies := readsOnly_keeps
  counter := writesStore
  rejects := by
    intro h
    obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
    have := (h 0 n noEmit (readRequest noCaps 1) ⟨(0, []), []⟩ start_within).1
    rw [writesStore_state n] at this
    revert this
    unfold MandatedTools.Faithful
    decide

end Mcp.Probe
