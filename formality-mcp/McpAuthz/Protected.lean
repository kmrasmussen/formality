-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Core

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpAuthz.Protected` — a protected MCP server is built ONLY from authorized tools

Step 1 of the delegated-write chain.

**Not expert-reviewed.** Security-relevant code checked by the project's own
discipline (kernel-checked theorems, a `Formality.Spec`, a mutation seen
killed); no outside security review has read it.

## The gap it closes

`Mcp.Server m` accepts any `Mcp.Tool m`, and a tool's `handler` is any
function into `m`. `McpAuthz.AuthorizedTool` (a pure plan, compiled against
the PEP) was opt-in: a protected route took `… → Server IO`, so an app could
put one hand-written tool beside its authorized ones — a handler that writes
the database directly — and every theorem about the PEP would still be true
and say nothing about that tool. The delegated-write contract
(`McpDelegation.Sound`) is a property of the PEP; it is a property of the
SERVER only if nothing but the PEP can act on a protected server.

## The type

`ProtectedServer A` is the declaration of a protected server of app `A`:
what `server/discover` says (`info`, `instructions`, the cache hints), its
tools as `AuthorizedTool A` (a pure plan to a body of `A`'s effects, no
handler field), and refusals answered before any call is looked at. It holds
**no `Tool`, no handler, no PEP, no resource, prompt or completion handler** —
there is no field a hand-written effect could go in. A raw `Mcp.Tool` is not
an `AuthorizedTool` (pinned in `test/McpGuards.lean`).

`ProtectedServer.serverWith p exec scopes seal` is the ONE function from a
declaration to an `Mcp.Server`: every tool compiled against `exec`
(`AuthorizedTool.compile`, whose handler IS `exec` on the planned body,
`compile_handler`), the listing and its scope refusals `toolSetFor`'s,
and resources, prompts and completions ABSENT — so `resources/*`,
`prompts/*` and `completion/complete` are `-32601` on a protected server, and
the server advertises none of them (`Server.capabilities`).

The PEP is NOT the app's to choose. ndugueo-mcp's protected routes
(`McpHttp.protectedRoute`, `protectedRouteAt`, `protectedAdmittedRoutes`,
`McpProgram.protectedRoute`) take a `ProtectedServer` and the app's SQL
binding, and apply `serverWith` themselves, to the PEP they mint from the
caller's certificate (`bindingExecAdmittedFor`, `programExecCertifiedFor`) and the scopes
the admission saw. An app that wants a hand-written tool must mount a
VISIBLY different route (`McpHttp.handWrittenRouteAt`, `McpHttp.guardedRoute`,
`McpProgram.guardedRoute`), whose docstrings say no delegation theorem covers
it.

## The property, and its teeth

`PepOnlyServer build`: for every PEP `exec` and scopes, every tool of the
built server, on every input and call, either asks first with no effect at
all, or IS `exec` on some body of `A` — and the server has no resource,
prompt or completion handler. `serverWith_pepOnly` proves it of every
declaration. `protectedSpec`'s counter is the mistake the type exists to
refuse: the same server with one hand-written writing tool appended (a
direct insert, "it is only a convenience tool"). Run against a PEP that
refuses everything, the counter's tool still writes, which no tool that is
`exec` on a body can do. Kernel-evaluated.

## Scope, stated

* **Resources, prompts, completions** are absent on a protected server, not
  "read-only by type": a handler in `IO` cannot be typed read-only, and no
  deployment this has been used on serves one. A protected server that needs
  one needs its own PEP-checked shape first.
* **The host.** `exec` is minted by the route from the certificate over
  `PepOps` (Ndugueo's `ndugueoOps`, the native `connOps`); a host's answers
  to `write` are trusted to be the binding's transaction (relative to
  `Authz.Sql`'s `Faithful`). That assumption is the host's to discharge, not
  this type's.
* **Extra refusals** (`refusals`) can only narrow: a refused call runs
  nothing (`Mcp.serve_refused`). They carry RFC 9470 step-up
  (`Mcp.authnRefusals`), as a tool such as `send_message` needs.

TheoDD-comment-required: made unrepresentable — a protected route's server is
a `ProtectedServer A`, whose tools are `AuthorizedTool A` (no handler field)
and which has no resource/prompt/completion field; the defect (a raw writing
tool on a protected server) has no inhabitant. `protectedSpec` shows the
property the construction meets rejects the server with that tool.
-/

open Mcp

namespace McpAuthz

open Authz (App Body)

/-- **A protected MCP server of app `A`, as declared.** No handler of any
kind: its tools are `AuthorizedTool A` (a pure plan to a body of `A`'s
effects), and it has no resources, prompts or completions. The routes that
serve it compile it against the PEP they mint (`serverWith`). -/
structure ProtectedServer (A : App) where
  info : Implementation
  instructions : Option String
  discoverCache : CacheHint
  /-- The tools, every one an `AuthorizedTool`: a pure plan whose only effect
  is a body the PEP runs. -/
  tools : List (AuthorizedTool A)
  /-- Tool names are the dispatch key (`Mcp.ToolSet.uniqueNames`). -/
  unique : (tools.map (·.name.val)).Nodup
  listCache : CacheHint
  /-- Lifetime of sealed `requestState`, in seconds (MRTR rule 5). -/
  stateTtl : Nat
  /-- **Refusals answered before the scope check** (e.g. RFC 9470 step-up,
  `Mcp.authnRefusals`). A refusal runs nothing (`Mcp.serve_refused`), so this
  can only narrow what the server does. -/
  refusals : List (ToolName × AuthzRefusal) := []

namespace ProtectedServer

variable {A : App}

/-- **The tool set a caller holding `scopes` is served**: every declared tool
compiled against `exec` (`toolSetFor`), the declaration's refusals first. -/
def toolSet {m : Type → Type u} [Monad m] (p : ProtectedServer A) (exec : Exec A m)
    (scopes : Oauth.ScopeSet) : ToolSet m :=
  let ts := toolSetFor exec scopes p.tools p.unique p.listCache
  { ts with refusals := p.refusals ++ ts.refusals }

/-- **The one way a protected declaration becomes a server**: its tools
compiled against `exec`, NO resources, prompts or completions, no logging
(no compiled tool logs), the given seal. -/
def serverWith {m : Type → Type u} [Monad m] (p : ProtectedServer A) (exec : Exec A m)
    (scopes : Oauth.ScopeSet) (stateSeal : Option StateSeal) : Server m :=
  { info := p.info
    instructions := p.instructions
    discoverCache := p.discoverCache
    tools := some (p.toolSet exec scopes)
    resources := none
    prompts := none
    completions := none
    logging := false
    stateSeal
    stateTtl := p.stateTtl }

section
variable {m : Type → Type u} [Monad m] (p : ProtectedServer A) (exec : Exec A m)
  (scopes : Oauth.ScopeSet) (sealer : Option StateSeal)

theorem serverWith_tools : (p.serverWith exec scopes sealer).tools = some (p.toolSet exec scopes) := rfl

/-- **A protected server has no resource, prompt or completion handler** —
their methods are `-32601` and none is advertised. -/
theorem serverWith_noHandlers :
    (p.serverWith exec scopes sealer).resources = none ∧ (p.serverWith exec scopes sealer).prompts = none ∧
      (p.serverWith exec scopes sealer).completions = none := ⟨rfl, rfl, rfl⟩

theorem serverWith_stateSeal : (p.serverWith exec scopes sealer).stateSeal = sealer := rfl

/-- **Every listed tool is a declared authorized tool, compiled against
`exec`** — and every declared tool is listed. -/
theorem mem_toolSet (tool : Tool m) :
    tool ∈ (p.toolSet exec scopes).tools ↔ ∃ t ∈ p.tools, tool = t.compile exec :=
  mem_toolSetFor exec scopes p.tools p.unique p.listCache tool

theorem toolSet_refusals :
    (p.toolSet exec scopes).refusals = p.refusals ++ refusalsFor scopes p.tools := rfl

/-- The listed tool a call naming a declared tool reaches is that tool,
compiled against `exec`. -/
theorem toolSet_find (t : AuthorizedTool A) (ht : t ∈ p.tools) :
    (p.toolSet exec scopes).tools.find? (·.name.val == t.name.val) = some (t.compile exec) :=
  toolSetFor_find exec scopes p.tools p.unique p.listCache t ht

end

end ProtectedServer

/-! ## Nothing but the PEP acts on a protected server -/

variable {A : App}

/-- What a tool's handler does on one call, when it is the PEP: ask first
(no effect), or run `exec` on a body of `A` and render its result. -/
def ActsOnlyThroughPep {m : Type → Type u} [Monad m] (exec : Exec A m) (tool : Tool m) : Prop :=
  ∀ (i : tool.In) (call : Call m),
    (∃ ir, tool.handler i call = pure (.inputRequired ir)) ∨
      ∃ (ε : Effects.Footprint A.Kind) (body : Body A ε (ToolReply tool.returns)),
        tool.handler i call = (fun r => Outcome.complete (replyOf r)) <$> exec body

/-- A server builder, as an implementation: a PEP and the caller's scopes in,
a server over the model store out. -/
abbrev ServerBuilder (A : App) :=
  Exec A (StateM (Authz.Store A)) → Oauth.ScopeSet → Server (StateM (Authz.Store A))

/-- **The property**: for every PEP and every caller, every tool of the built
server acts only through that PEP, and the server has no resource, prompt or
completion handler. -/
def PepOnlyServer (b : ServerBuilder A) : Prop :=
  ∀ exec scopes,
    (∀ ts ∈ (b exec scopes).tools, ∀ tool ∈ ts.tools, ActsOnlyThroughPep exec tool) ∧
      (b exec scopes).resources = none ∧ (b exec scopes).prompts = none ∧ (b exec scopes).completions = none

/-- A compiled authorized tool acts only through the PEP it was compiled
against — for every tool, input and call (`compile_handler`). -/
theorem compile_actsOnlyThroughPep {m : Type → Type u} [Monad m] (exec : Exec A m) (t : AuthorizedTool A) :
    ActsOnlyThroughPep exec (t.compile exec) := by
  intro i call
  cases hp : t.plan i ⟨call.inputResponses, call.state⟩ with
  | inputRequired ir =>
    refine .inl ⟨ir, ?_⟩
    dsimp only [AuthorizedTool.compile]
    rw [hp]
  | complete body =>
    refine .inr ⟨t.footprint, body, ?_⟩
    dsimp only [AuthorizedTool.compile]
    rw [hp]

/-- **Every protected server meets it** — whatever the declaration, PEP,
scopes and seal. -/
theorem serverWith_pepOnly (p : ProtectedServer A) (sealer : Option StateSeal) :
    PepOnlyServer (fun exec scopes => p.serverWith exec scopes sealer) := by
  intro exec scopes
  refine ⟨?_, rfl, rfl, rfl⟩
  intro ts hts tool htool
  cases hts
  obtain ⟨t, -, rfl⟩ := (p.mem_toolSet exec scopes tool).mp htool
  exact compile_actsOnlyThroughPep exec t

/-! ### Teeth: a protected server with one hand-written tool -/

/-- The fixture's protected server: the fixture app's `send_message`
(no confirmation step, so the counterexample evaluates in the kernel). -/
def fixtureProtected : ProtectedServer Authz.roomie :=
  { info := { name := "fixture", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := [fixtureTool]
    unique := by decide
    listCache := { ttlMs := 0, cacheScope := .«private» }
    stateTtl := 300 }

/-- **The hand-written tool** an app adds "for convenience": it inserts the
message itself, with no grant, no budget and no consent — and nothing in
`Mcp.Tool` stops it. -/
def rawSend : Tool (StateM (Authz.Store Authz.roomie)) :=
  { In := FixtureIn, returns := .content, name := ⟨"raw_send", by decide⟩
    title := none, description := none, annotations := none, objectInput := rfl
    handler := fun i _ => do
      if h : i.listing < Formality.idBound then
        modify fun s => s.commit [⟨id% 1, 0, ⟨i.listing, h⟩, id% 10, id% 20, "hi", 0, by decide, by decide⟩]
      pure (.complete (.ok [])) }

/-- **The counter**: the fixture's protected server, with `rawSend` beside
the authorized tool. -/
def withRawTool : ServerBuilder Authz.roomie := fun exec scopes =>
  let s := fixtureProtected.serverWith exec scopes none
  let ts : ToolSet (StateM (Authz.Store Authz.roomie)) :=
    { tools := (fixtureProtected.toolSet exec scopes).tools ++ [rawSend]
      uniqueNames := by show ["send_message", "raw_send"].Nodup; decide
      listCache := fixtureProtected.listCache }
  { s with tools := some ts }

/-- **"Only the PEP acts on a protected server" has teeth.** Every protected
declaration meets it (`serverWith_pepOnly`); the same server with one
hand-written writing tool does not: against the PEP that refuses everything,
`raw_send` still inserts a message, which no tool that is the PEP on a body
can do. Kernel-evaluated. -/
def protectedSpec : Formality.Spec (ServerBuilder Authz.roomie) where
  prop := PepOnlyServer
  impl := fun exec scopes => fixtureProtected.serverWith exec scopes none
  satisfies := serverWith_pepOnly fixtureProtected none
  counter := withRawTool
  rejects := by
    intro h
    have hraw := (h refuseAll ∅).1 _ rfl rawSend (List.mem_append_right _ (List.mem_singleton_self _))
    rcases hraw ⟨7⟩ fixtureCall with ⟨ir, hir⟩ | ⟨ε, body, hb⟩
    · -- `raw_send` completes; it never asks
      have := congrArg (fun f => match (f fixtureStore).1 with
        | Outcome.complete _ => true | Outcome.inputRequired _ => false) hir
      exact Bool.noConfusion this
    · -- under the refusing PEP a body changes nothing; `raw_send` adds a message
      have h1 := congrArg (fun f => ((f fixtureStore).2.data.messages.length)) hb
      have h2 : ((((fun r => Outcome.complete (replyOf r)) <$> refuseAll body :
          StateM (Authz.Store Authz.roomie) _) fixtureStore).2.data.messages.length) = 0 := rfl
      exact absurd (h1.trans h2) (by decide)

end McpAuthz
