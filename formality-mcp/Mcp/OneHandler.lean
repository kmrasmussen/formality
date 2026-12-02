-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.OneHandler` — every request runs at most one handler, and only one it was admitted to

## The sentence

> Whatever request `serve` is handed, it changes the world through AT MOST ONE
> of the server's own handlers — a tool's, a prompt's, a resource's (or a
> resource template's) or the completion handler — and through none when the
> request is refused or malformed. The handler is of the method the gate
> admitted: a request that is not a `tools/call` runs no tool handler, and a
> `tools/call` runs one only when its params decoded, the tool is listed, the
> caller is not refused it, its arguments passed the tool's schema, and its
> state opened.

## How it is carried

Mostly by the TYPE of routing (`Mcp.Server`, "At most one handler per
request"): `routePlan` is pure, and returns a `Planned` — ONE `Invocation`
(`none`, or one handler applied to its input and `Call`) and a pure
continuation. `route` runs the plan. So "two handlers for one request" has no
inhabitant to rule out, and what is left to prove is which invocation the plan
names:

* `serve_eq_plan` — `serve` IS its plan's one invocation, mapped by a pure
  function: everything `serve` does to the world, that invocation does.
* `servePlan_offers` — the invocation is one of THIS server's handlers.
* `servePlan_kind` — of the method the gate admitted (`HandlerKind.method`).
* `servePlan_passes` — a handler runs only for a request every one of whose
  checks passed (`Passes`): for a tool, the converse of `serve_toolsCall` —
  listed, NOT refused, arguments through the schema, state opened
  (`servePlan_tool`); for a prompt, a resource or a completion, the same of
  its method. A refused or malformed request runs no handler.
* `serve_every` — hence any property of actions that `pure` has and `map`
  keeps, and that every handler of the server has, `serve` has, for EVERY
  request. `serve_preserves` is its state-monad reading: an invariant every
  handler keeps, every request keeps — tools, resources, prompts and
  completions alike (formerly stated for tools-only servers, `Mcp.Mandated`).

## Teeth

`OneHandler` is the property over dispatchers, observed in a trace monad
(`TraceM`) whose handlers each append their family's tag (`Server.Tagged`):
every request appends at most one tag, and only a tag its request `Reaches`.
`oneHandler_serve` proves it of `serve`. The counters — a dispatcher that
retries a handler whose result was an internal error, and one that runs a tool
and checks the caller's refusal afterwards — are run on closed requests in
`test/McpKernelChecked.lean` (`oneHandlerSpec`, `refusedFirstSpec`): a plain
file, because the run reaches formality-json's derived decoders, whose bodies
modules cannot see.

## The honest wall

* **What a handler does is the handler's.** "At most one handler" says nothing
  about what that handler does to the world; `serve_every` moves a property
  the handlers have to the endpoint, and stops there.
* **Every `Call`.** `Server.Every` asks a handler's property for every `Call`
  it could be handed, not only for the `mkCall` of a real scope. A handler that
  reports progress through its `Call` meets a premise quantified over every
  `Call` only if its property survives any `progress` action — the scope's
  `emit`, which is the transport's.
* **The gate's own effects.** There are none: `gate` is pure, and so is
  everything outside the invocation (`Planned.cont`).
-/

universe u

open Rfc8259 (JsonValue)

namespace Mcp

variable {m : Type → Type u}

/-! ## The dispatcher's plan -/

/-- **The whole of one request, as a plan**: the gate, then the route's plan,
then the reply. `serveWith` runs it (`serveWith_eq_plan`). -/
def servePlan [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request) : Planned m Reply :=
  match gate s req with
  | .error e => .answer { id := req.id, notifications := [], body := .error e }
  | .ok a => (routePlan s now scope a req.id req.params).map fun step =>
      { id := req.id
        notifications := match step with
          | .listen sid => [listenAck sid]
          | _ => []
        body := finish fi s.stateSeal s.stateTtl now fresh a.requestMeta.clientCapabilities step }

theorem serveWith_eq_plan [Monad m] [LawfulMonad m] (fi : InputFinisher) (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) :
    serveWith fi s now fresh scope req = (servePlan fi s now fresh scope req).run := by
  unfold serveWith servePlan
  cases gate s req with
  | error e => rfl
  | ok a =>
    dsimp only
    rw [Planned.run_map, map_eq_pure_bind]
    rfl

/-- **`serve` is its plan's one invocation, then a pure function of its result.** -/
theorem serve_eq_plan [Monad m] [LawfulMonad m] (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request) :
    serve s now fresh scope req =
      (servePlan finishInput s now fresh scope req).cont <$>
        (servePlan finishInput s now fresh scope req).invocation.run :=
  (serveWith_eq_plan finishInput s now fresh scope req).trans (Planned.run_eq _)

/-! ## The invocation is the server's, of the admitted method, after every check

Each fact below is a consequence of one lemma, `routePlan_good`, proved by
following `routePlan` branch by branch: every leaf is `.answer` (no handler)
or one handler of the server, reached only past every check of its method. -/

/-- **An invocation of one of THIS server's handlers.** -/
def Server.Offers (s : Server m) {α : Type} : Invocation m α → Prop
  | .none => True
  | .tool t _ _ => ∃ ts, s.tools = some ts ∧ t ∈ ts.tools
  | .prompt p _ _ => ∃ ps, s.prompts = some ps ∧ p ∈ ps.prompts
  | .resource r _ => ∃ rs, s.resources = some rs ∧ r ∈ rs.resources
  | .template t _ _ _ => ∃ rs, s.resources = some rs ∧ t ∈ rs.templates
  | .completion c _ _ _ => s.completions = some c

/-- What a template lookup finds is one of the templates. -/
theorem mem_of_findSome?_template {rs : List (ResourceTemplate m)} {uri : List Char}
    {t : ResourceTemplate m} {vars : List (String × String)}
    (h : rs.findSome? (fun t => (UriTemplate.match t.parts uri).map (t, ·)) = some (t, vars)) :
    t ∈ rs := by
  obtain ⟨t', ht', he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, -, hp⟩ := Option.map_eq_some_iff.mp he
  cases hp
  exact ht'

/-- **Every check a `tools/call` passes before its tool's handler runs** — the
premises of `serve_toolsCall`, at the request's own params. -/
def ToolCallPasses (s : Server m) (now : Nat) (params : Option JsonValue) : Prop :=
  ∃ cp ts t, decodeParams CallToolParams params = .ok cp ∧ s.tools = some ts ∧
    ts.tools.find? (·.name.val == cp.name) = some t ∧
    ts.refusals.find? (·.1.val == cp.name) = none ∧
    (∃ input, t.decodeArgs cp.arguments = .ok input) ∧
    (∃ rs, InputResponses.decode cp.inputResponses = .ok rs) ∧
    ∃ st, openState s.stateSeal
      (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) now
      cp.requestState = .ok st

/-- **Every check a `prompts/get` passes before its prompt's handler runs.** -/
def PromptGetPasses (s : Server m) (now : Nat) (params : Option JsonValue) : Prop :=
  ∃ gp ps pr, decodeParams GetPromptParams params = .ok gp ∧ s.prompts = some ps ∧
    ps.prompts.find? (·.name == gp.name) = some pr ∧
    (∃ args, pr.decodeArgs gp.arguments = .ok args) ∧
    (∃ rs, InputResponses.decode gp.inputResponses = .ok rs) ∧
    ∃ st, openState s.stateSeal
      (stateBinding Method.promptsGet.wire gp.name (gp.arguments.getD (.obj []))) now
      gp.requestState = .ok st

/-- **Every check a `resources/read` passes before a reader runs.** (Which
reader — the listed resource of that URI, else the first template matching
it — is `routePlan`'s; `servePlan_offers` says it is the server's.) -/
def ResourceReadPasses (s : Server m) (now : Nat) (params : Option JsonValue) : Prop :=
  ∃ rp rs, decodeParams ReadResourceParams params = .ok rp ∧ s.resources = some rs ∧
    (∃ ins, InputResponses.decode rp.inputResponses = .ok ins) ∧
    ∃ st, openState s.stateSeal (stateBinding Method.resourcesRead.wire rp.uri .null) now
      rp.requestState = .ok st

/-- **What a completion request passes before the completion handler runs.** -/
def CompletionPasses (s : Server m) (params : Option JsonValue) : Prop :=
  s.completions.isSome ∧ ∃ cp, decodeParams CompleteParams params = .ok cp

/-- **Every check a request of family `k` passes before a handler of that
family runs**, at the request's own params. -/
def Passes (s : Server m) (now : Nat) (params : Option JsonValue) : HandlerKind → Prop
  | .tool => ToolCallPasses s now params
  | .prompt => PromptGetPasses s now params
  | .resource => ResourceReadPasses s now params
  | .completion => CompletionPasses s params

/-- **A well-placed invocation** for a request of method `meth`: one of the
server's handlers, of `meth`'s family, past every check of `meth`. -/
def Good (s : Server m) (now : Nat) (params : Option JsonValue) (meth : Method) {α : Type}
    (i : Invocation m α) : Prop :=
  s.Offers i ∧ ∀ k, i.kind = some k → k.method = meth ∧ Passes s now params k

section Leaves
variable {s : Server m} {now : Nat} {params : Option JsonValue}

theorem good_none {meth : Method} : Good s now params meth (Invocation.none : Invocation m Unit) :=
  ⟨trivial, fun _ h => by simp [Invocation.kind] at h⟩

theorem good_tool {ts : ToolSet m} {t : Tool m} {i : t.In} {c : Call m}
    (hts : s.tools = some ts) (ht : t ∈ ts.tools) (hp : ToolCallPasses s now params) :
    Good s now params .toolsCall (Invocation.tool t i c) :=
  ⟨⟨ts, hts, ht⟩, fun k h => by simp only [Invocation.kind, Option.some.injEq] at h; subst h; exact ⟨rfl, hp⟩⟩

theorem good_prompt {ps : PromptSet m} {p : Prompt m} {a : p.Args} {c : Call m}
    (hps : s.prompts = some ps) (hp : p ∈ ps.prompts) (hpass : PromptGetPasses s now params) :
    Good s now params .promptsGet (Invocation.prompt p a c) :=
  ⟨⟨ps, hps, hp⟩, fun k h => by simp only [Invocation.kind, Option.some.injEq] at h; subst h; exact ⟨rfl, hpass⟩⟩

theorem good_resource {rs : ResourceSet m} {r : Resource m} {c : Call m}
    (hrs : s.resources = some rs) (hr : r ∈ rs.resources) (hpass : ResourceReadPasses s now params) :
    Good s now params .resourcesRead (Invocation.resource r c) :=
  ⟨⟨rs, hrs, hr⟩, fun k h => by simp only [Invocation.kind, Option.some.injEq] at h; subst h; exact ⟨rfl, hpass⟩⟩

theorem good_template {rs : ResourceSet m} {t : ResourceTemplate m} {uri : String}
    {vars : List (String × String)} {c : Call m}
    (hrs : s.resources = some rs) (ht : t ∈ rs.templates) (hpass : ResourceReadPasses s now params) :
    Good s now params .resourcesRead (Invocation.template t uri vars c) :=
  ⟨⟨rs, hrs, ht⟩, fun k h => by simp only [Invocation.kind, Option.some.injEq] at h; subst h; exact ⟨rfl, hpass⟩⟩

theorem good_completion {c : Completions m} {ref : JsonValue} {arg v : String}
    (hc : s.completions = some c) (hpass : CompletionPasses s params) :
    Good s now params .completionComplete (Invocation.completion c ref arg v) :=
  ⟨hc, fun k h => by simp only [Invocation.kind, Option.some.injEq] at h; subst h; exact ⟨rfl, hpass⟩⟩

end Leaves

/-- **Every leaf of `routePlan` is well placed.** Branch by branch, each
discriminant taken apart by `cases` (not `split`: the goal is the whole
routing function, and `split` asks `whnf` of it). -/
theorem routePlan_good [Monad m] (s : Server m) (now : Nat) (scope : Scope m) (a : Admitted)
    (id : RequestId) (params : Option JsonValue) :
    Good s now params a.method (routePlan s now scope a id params).invocation := by
  unfold routePlan
  cases hm : a.method
  case discover => exact good_none
  case toolsList => exact good_none
  case resourcesList => exact good_none
  case resourcesTemplatesList => exact good_none
  case promptsList => exact good_none
  case subscriptionsListen => exact good_none
  case completionComplete =>
    cases hc : s.completions with
    | none => exact good_none
    | some c =>
      cases hp : decodeParams CompleteParams params with
      | error e => exact good_none
      | ok cp => exact good_completion hc ⟨by rw [hc]; rfl, cp, hp⟩
  case toolsCall =>
    cases hp : decodeParams CallToolParams params with
    | error e => exact good_none
    | ok cp =>
      try dsimp only
      cases hts : s.tools with
      | none => exact good_none
      | some ts =>
        try dsimp only
        cases hf : ts.tools.find? (·.name.val == cp.name) with
        | none => exact good_none
        | some t =>
          try dsimp only
          cases hr : ts.refusals.find? (·.1.val == cp.name) with
          | some r =>
            obtain ⟨n, r⟩ := r
            exact good_none
          | none =>
            try dsimp only
            cases hd : t.decodeArgs cp.arguments with
            | error e => exact good_none
            | ok input =>
              cases hi : InputResponses.decode cp.inputResponses with
              | error e => exact good_none
              | ok rs =>
                cases ho : openState s.stateSeal
                    (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) now
                    cp.requestState with
                | error e => exact good_none
                | ok st =>
                  exact good_tool hts (List.mem_of_find?_eq_some hf)
                    ⟨cp, ts, t, hp, hts, hf, hr, ⟨input, hd⟩, ⟨rs, hi⟩, ⟨st, ho⟩⟩
  case promptsGet =>
    cases hp : decodeParams GetPromptParams params with
    | error e => exact good_none
    | ok gp =>
      try dsimp only
      cases hps : s.prompts with
      | none => exact good_none
      | some ps =>
        try dsimp only
        cases hf : ps.prompts.find? (·.name == gp.name) with
        | none => exact good_none
        | some pr =>
          try dsimp only
          cases hd : pr.decodeArgs gp.arguments with
          | error e => exact good_none
          | ok args =>
            cases hi : InputResponses.decode gp.inputResponses with
            | error e => exact good_none
            | ok rs =>
              cases ho : openState s.stateSeal
                  (stateBinding Method.promptsGet.wire gp.name (gp.arguments.getD (.obj []))) now
                  gp.requestState with
              | error e => exact good_none
              | ok st =>
                exact good_prompt hps (List.mem_of_find?_eq_some hf)
                  ⟨gp, ps, pr, hp, hps, hf, ⟨args, hd⟩, ⟨rs, hi⟩, ⟨st, ho⟩⟩
  case resourcesRead =>
    cases hp : decodeParams ReadResourceParams params with
    | error e => exact good_none
    | ok rp =>
      try dsimp only
      cases hrs : s.resources with
      | none => exact good_none
      | some rs =>
        try dsimp only
        cases hi : InputResponses.decode rp.inputResponses with
        | error e => exact good_none
        | ok ins =>
          cases ho : openState s.stateSeal (stateBinding Method.resourcesRead.wire rp.uri .null) now
              rp.requestState with
          | error e => exact good_none
          | ok st =>
            try dsimp only
            have hpass : ResourceReadPasses s now params := ⟨rp, rs, hp, hrs, ⟨ins, hi⟩, ⟨st, ho⟩⟩
            cases hf : rs.resources.find? (·.descriptor.uri == rp.uri) with
            | some r => exact good_resource hrs (List.mem_of_find?_eq_some hf) hpass
            | none =>
              try dsimp only
              cases ht : rs.templates.findSome? (fun t =>
                  (UriTemplate.match t.parts rp.uri.toList).map (t, ·)) with
              | none => exact good_none
              | some tv =>
                obtain ⟨t, vars⟩ := tv
                exact good_template hrs (mem_of_findSome?_template ht) hpass

theorem servePlan_good [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request) :
    s.Offers (servePlan fi s now fresh scope req).invocation ∧
      ∀ k, (servePlan fi s now fresh scope req).invocation.kind = some k →
        (∃ a, gate s req = .ok a ∧ a.method = k.method) ∧ Passes s now req.params k := by
  unfold servePlan
  cases hg : gate s req with
  | error e => exact ⟨trivial, fun _ h => by simp [Planned.answer, Invocation.kind] at h⟩
  | ok a =>
    obtain ⟨ho, hk⟩ := routePlan_good s now scope a req.id req.params
    exact ⟨ho, fun k h => ⟨⟨a, rfl, ((hk k h).1).symm⟩, (hk k h).2⟩⟩

/-- **The invocation is one of THIS server's handlers.** -/
theorem servePlan_offers [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request) : s.Offers (servePlan fi s now fresh scope req).invocation :=
  (servePlan_good fi s now fresh scope req).1

/-- **A handler runs only for a request that passed every check of its
method** — the converse of `serve_toolsCall` and its siblings: the gate
admitted the request, for the handler's method; its params decoded; for a
tool, the tool is listed, the caller is NOT refused it and its arguments passed
the tool's schema; for a prompt, the prompt is listed and its arguments passed
their schema; its input responses decoded and its state opened. A refused or
malformed request runs no handler at all, and a request that is not a
`tools/call` runs no tool handler. -/
theorem servePlan_passes [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (k : HandlerKind)
    (h : (servePlan fi s now fresh scope req).invocation.kind = some k) :
    (∃ a, gate s req = .ok a ∧ a.method = k.method) ∧ Passes s now req.params k :=
  (servePlan_good fi s now fresh scope req).2 k h

/-- **The handler is of the method the gate admitted.** -/
theorem servePlan_kind [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request) (k : HandlerKind)
    (h : (servePlan fi s now fresh scope req).invocation.kind = some k) :
    ∃ a, gate s req = .ok a ∧ a.method = k.method :=
  (servePlan_passes fi s now fresh scope req k h).1

/-- **A tool handler runs only for a `tools/call` that passed every check**:
`servePlan_passes`, at tools. -/
theorem servePlan_tool [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request)
    (h : (servePlan fi s now fresh scope req).invocation.kind = some .tool) :
    (∃ a, gate s req = .ok a ∧ a.method = .toolsCall) ∧ ToolCallPasses s now req.params :=
  servePlan_passes fi s now fresh scope req .tool h

/-! ## What every handler has, every request has -/

/-- **A property every handler of the server has**, by family: every tool
handler, prompt handler, resource and template reader and the completion
handler — on every input and every `Call`. -/
structure Server.Every (Q : HandlerKind → (α : Type) → m α → Prop) (s : Server m) : Prop where
  tools : ∀ ts, s.tools = some ts → ∀ t ∈ ts.tools, ∀ i call, Q .tool _ (t.handler i call)
  prompts : ∀ ps, s.prompts = some ps → ∀ p ∈ ps.prompts, ∀ args call, Q .prompt _ (p.get args call)
  resources : ∀ rs, s.resources = some rs → ∀ r ∈ rs.resources, ∀ call, Q .resource _ (r.read call)
  templates : ∀ rs, s.resources = some rs → ∀ t ∈ rs.templates, ∀ uri vars call,
    Q .resource _ (t.read uri vars call)
  completions : ∀ c, s.completions = some c → ∀ ref arg v, Q .completion _ (c.complete ref arg v)

/-- **A server with tools only**: its tool handlers' property is the whole
server's. -/
theorem Server.Every.ofTools {Q : HandlerKind → (α : Type) → m α → Prop} {s : Server m}
    (hr : s.resources = none) (hp : s.prompts = none) (hc : s.completions = none)
    (ht : ∀ ts, s.tools = some ts → ∀ t ∈ ts.tools, ∀ i call, Q .tool _ (t.handler i call)) :
    s.Every Q where
  tools := ht
  prompts _ h := by rw [hp] at h; cases h
  resources _ h := by rw [hr] at h; cases h
  templates _ h := by rw [hr] at h; cases h
  completions _ h := by rw [hc] at h; cases h

/-- The property an offered invocation's handler has. -/
theorem Server.Every.invocation {Q : HandlerKind → (α : Type) → m α → Prop} {s : Server m}
    [Monad m] (hs : s.Every Q) {α : Type} (i : Invocation m α) (ho : s.Offers i) (k : HandlerKind)
    (hk : i.kind = some k) : Q k α i.run := by
  cases i with
  | none => cases hk
  | tool t inp c =>
    cases hk; obtain ⟨ts, h1, h2⟩ := ho; exact hs.tools ts h1 t h2 inp c
  | prompt p a c =>
    cases hk; obtain ⟨ps, h1, h2⟩ := ho; exact hs.prompts ps h1 p h2 a c
  | resource r c =>
    cases hk; obtain ⟨rs, h1, h2⟩ := ho; exact hs.resources rs h1 r h2 c
  | template t uri vars c =>
    cases hk; obtain ⟨rs, h1, h2⟩ := ho; exact hs.templates rs h1 t h2 uri vars c
  | completion c ref arg v =>
    cases hk; exact hs.completions c ho ref arg v

/-- **What every handler has, every request has** — for every request, every
method, every refusal path. `Q` is a property of actions that `pure` has and
mapping a pure function keeps (in a state monad: "keeps an invariant"; in a
model: "changes the world only as …"). -/
theorem serve_every [Monad m] [LawfulMonad m] (Q : (α : Type) → m α → Prop)
    (hpure : ∀ α (a : α), Q α (pure a))
    (hmap : ∀ α β (f : α → β) (x : m α), Q α x → Q β (f <$> x))
    (s : Server m) (hs : s.Every fun _ => Q) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) : Q _ (serve s now fresh scope req) := by
  rw [serve_eq_plan]
  apply hmap
  have ho := servePlan_offers finishInput s now fresh scope req
  generalize servePlan finishInput s now fresh scope req = p at ho ⊢
  obtain ⟨α, i, c⟩ := p
  dsimp only at ho ⊢
  cases hk : i.kind with
  | none =>
    cases i <;> simp [Invocation.kind] at hk
    exact hpure _ ()
  | some k => exact hs.invocation i ho k hk

/-! ## In a state monad: invariants -/

/-- Mapping a pure function leaves the state an action leaves. -/
theorem StateM.snd_map {σ α β : Type} (f : α → β) (x : StateM σ α) (st : σ) :
    ((f <$> x).run st).2 = (x.run st).2 := rfl

/-- **An action that keeps `P`**: from every state satisfying it, to one that
does. -/
def Keeps {σ : Type} (P : σ → Prop) (α : Type) (x : StateM σ α) : Prop :=
  ∀ st, P st → P (x.run st).2

/-- **An invariant every handler keeps, `serve` keeps** — for every request:
the gate's refusals, every method, every refusal on the way to a handler, and
the one handler a request may run, of whatever family. -/
theorem serve_preserves {σ : Type} (P : σ → Prop) (s : Server (StateM σ))
    (hs : s.Every fun _ => Keeps P) (now : Nat) (fresh : s.Fresh) (scope : Scope (StateM σ))
    (req : Request) (st : σ) (hst : P st) : P ((serve s now fresh scope req).run st).2 :=
  serve_every (Keeps P) (fun _ _ _ h => h) (fun _ _ f x hx st h => by
      show P ((f <$> x).run st).2
      rw [StateM.snd_map]
      exact hx st h)
    s hs now fresh scope req st hst

/-! ## The property over dispatchers, observed -/

/-- **The trace monad**: the world is the list of handler families that ran. -/
abbrev TraceM := StateM (List HandlerKind)

/-- **A server whose handlers announce themselves**: each appends its family's
tag, and does nothing else. -/
def Server.Tagged (s : Server TraceM) : Prop :=
  s.Every fun k _ x => ∀ l, (x.run l).2 = l ++ [k]

/-- **What a request must have passed for a handler of family `k` to run**:
the gate admitted it, for `k`'s method, and every check of that method
(`Passes`). -/
def Reaches (s : Server m) (now : Nat) (req : Request) (k : HandlerKind) : Prop :=
  (∃ a, gate s req = .ok a ∧ a.method = k.method) ∧ Passes s now req.params k

/-- A dispatcher over the trace monad. -/
abbrev TraceDispatcher := (s : Server TraceM) → (now : Nat) → s.Fresh → Request → TraceM Reply

/-- **The property**: on a server whose handlers announce themselves, every
request leaves at most one announcement, and only of a family the request
`Reaches`. Two handlers for one request break the first clause; a handler run
for a refused or malformed request, the second. -/
def OneHandler (d : TraceDispatcher) : Prop :=
  ∀ s, s.Tagged → ∀ now fresh req (l : List HandlerKind), ∃ ks : List HandlerKind,
    ((d s now fresh req).run l).2 = l ++ ks ∧ ks.length ≤ 1 ∧ ∀ k ∈ ks, Reaches s now req k

/-- The real dispatcher, as a trace dispatcher. -/
def serveTraced : TraceDispatcher := fun s now fresh req => serve s now fresh noEmit req

theorem servePlan_reaches [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (k : HandlerKind)
    (h : (servePlan fi s now fresh scope req).invocation.kind = some k) : Reaches s now req k :=
  servePlan_passes fi s now fresh scope req k h

theorem oneHandler_serve : OneHandler serveTraced := by
  intro s hs now fresh req l
  have ho := servePlan_offers finishInput s now fresh noEmit req
  have hr := servePlan_reaches finishInput s now fresh noEmit req
  refine ⟨((servePlan finishInput s now fresh noEmit req).invocation.kind).toList, ?_, ?_, ?_⟩
  · show ((serve s now fresh noEmit req).run l).2 = _
    rw [serve_eq_plan, StateM.snd_map]
    generalize servePlan finishInput s now fresh noEmit req = p at ho ⊢
    obtain ⟨α, i, c⟩ := p
    dsimp only at ho ⊢
    cases hk : i.kind with
    | none =>
      cases i <;> simp [Invocation.kind] at hk
      simp only [Option.toList, List.append_nil]
      rfl
    | some k => exact hs.invocation i ho k hk l
  · cases (servePlan finishInput s now fresh noEmit req).invocation.kind <;> simp
  · intro k hk
    exact hr k (by
      cases h : (servePlan finishInput s now fresh noEmit req).invocation.kind <;>
        simp_all)

end Mcp
