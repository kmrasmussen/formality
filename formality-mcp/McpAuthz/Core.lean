-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Store
public import Authz.Endpoint
public import Authz.Pep.Introspected
public import Mcp.Server
public import Mcp.Census
import Mcp.Dispatch

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpAuthz.Core` — MCP tools whose effects run only through formality-authz's PEP

**The framework-neutral half** (2026-11-13; a package of its own): the tools,
their compilation against a PEP, the listing and its refusals, and the PEP over `PepOps` (`execLoaded`,
`execIntrospected`) — no connection, no wall clock, no seal, no introspection
client, no web framework (pinned in `McpGuards`). Everything Ndugueo-shaped is
ndugueo-mcp's: the PEP as a Ndugueo PROGRAM (`McpNdugueo.Authz.Program`:
`programExec`, `programExecIntrospected`, `programExecCertified`), the PEP for
the evidence a guarded route admits (`McpNdugueo.Authz.Certified`:
`execCertified`), and the native host — the PEP program interpreted over an
`Orm.Conn` (`interpConnAt`, `bindingExecAdmittedFor`), the deployment's `Admission`
(`admittedScopes`), the production seal
(`McpNdugueo.Authz`). The namespace is `McpAuthz` throughout, so every name is
unchanged.

MCP 2026-07-28 stops at the token: a protected server checks the audience and
then "Servers MUST account for scope hierarchies" — per-tool authorization is
the server's business, and the spec says nothing about it. The hierarchy is
the application's declaration (`Authz.App.scopeOrder`). Every declared
tool is LISTED, whatever the caller's scopes (`toolSetFor`); a CALL is
refused for scope by the dispatcher, before anything runs, exactly when the
tool's footprint needs a scope the caller does not hold — decided with the
PEP's own computation (`permittedBy` is `Authz.missingFrom` being empty), so
the dispatcher refuses exactly when the PEP would
(`permitted_iff_not_scope_refused`), and its `403` names exactly the missing
scopes (`serve_unpermitted_challenges`). formality-authz
proves, for its PEP, that **the writes a body performs equal what the grant
permits** (`Authz.sendEndpoint_exact`). This library makes those theorems apply
to MCP tool calls.

## Generic over the application (K1, 2026-10-18)

`AuthorizedTool A` is an MCP tool of ANY `Authz.App` `A`: the fixture app's
`send_message`/`get_listing` below are its first instance, and an application's
catalogue tools are the second. Authorization belongs to the OPERATION —
the plan's body, with its declared footprint — and this file is only the MCP
surface over it; a Ndugueo authorized route is the other surface, over the same
`Authz.run`.

## An authorized tool has no effects of its own

`AuthorizedTool A` is a `Tool` without a handler. In its place is a declared
`footprint` (the effect kinds its body may perform) and `plan`: a PURE
function from the typed input (and the MRTR answers) to either "ask the user
first" or **a body** (`Authz.Body A footprint`, the closed language of `A`'s
effects). It cannot hold IO, a connection, a grant or a token — there is no
field to put one in. `compile exec` turns it into an ordinary `Tool` whose
handler runs the body through `exec`, the PEP, and nothing else.

So "every tool's effects run through `Authz.run`" is not a review obligation:
`compile_handler` states the compiled handler IS `exec` on the planned body,
for every tool, and `pepOnlySpec` exhibits the compiler that skips the PEP for
one tool and proves the property rejects it.

## The PEPs

* `modelExec v` — `Authz.run v` on a model store, in `StateM`: the semantics,
  where the theorems live (`sendMessage_exact`: through the MCP tool, the
  store changes by exactly `Authz.permittedFor`).
* `execLoaded B ops v` — the binding's `txnLoaded` in one store transaction:
  what runs. On SQLite (`Authz.Sql.SqlBinding.toStore`, in formality-authz-sqlite)
  that is one `BEGIN IMMEDIATE` transaction, and `sendTxn_trace` carries the model
  theorems to the INSERTs SQLite executes, relative to `Faithful`. This package
  names no database: the store is `Authz.StoreBinding`, an interface.

Both take the certificate `VerifiedAccess` — and the tool does not: a tool
receives only its input. The certificate reaches the PEP through the server
the protected route builds from it (`McpHttp.protectedRoute`).

## Refusals

| PEP outcome | tool reply | wire |
|---|---|---|
| `denied q` (the grant does not cover this request) | `refused (.insufficient … (A.deniedScope q))` | 403, `insufficient_scope` — with `scope=` only when the app declares which consent governs `q` (the budget bridge) |
| `scope ts` (the footprint, or a call, needs scopes the grant lacks) | `refused (.insufficient … ts)` | 403, `insufficient_scope`, `scope="…"` — ONE step-up naming every missing scope |
| `notAdmitted` (a write the app's policy does not admit for the grantor) | `refused (.insufficient … ∅)` | 403 |
| `grant` (no grant, revoked, not this token's) | `refused (.invalidGrant …)` | 401, `invalid_token` |
| `aborted` (the body declined, e.g. no such entry) | `failed` | 200, `isError: true` |
| `storage` / database failure | `internal` | 500 |
-/

open Mcp

namespace McpAuthz

open Authz (App Body)

/-- What a plan sees of the call: the MRTR answers and the verified state. -/
structure CallView where
  inputResponses : InputResponses
  state : Option String

/-- **A tool of app `A` whose only effects are a body for the PEP.** -/
structure AuthorizedTool (A : App) where
  In : Type
  [api : ToolInput In]
  returns : Returns
  name : ToolName
  title : Option String
  description : Option String
  annotations : Option ToolAnnotations
  objectInput : (Json.Schema.schemaOf In).type = [.object]
  /-- The effect kinds the body may perform. The PEP checks it against the
  grant before the first effect (`Authz.run_footprint_refused`). -/
  footprint : Effects.Footprint A.Kind
  /-- Pure: ask first, or the body to run under the caller's grant. -/
  plan : In → CallView → Outcome (Body A footprint (ToolReply returns))

/-- Why a body did not commit. -/
inductive ExecError (A : App) where
  | refused (r : Authz.Refusal A.Req)
  | storage (why : String)

/-- **The PEP**, as the compiled tool sees it: run a body, all or nothing. -/
abbrev Exec (A : App) (m : Type → Type u) :=
  {ε : Effects.Footprint A.Kind} → {α : Type} → Body A ε α → m (Except (ExecError A) α)

def grantText : Authz.GrantRefusal → String
  | .noGrant => "the token's grant does not exist"
  | .revoked => "the grant has been revoked"
  | .mismatch => "the token does not match its grant"

variable {A : App}

/-- **A denial, on the wire**: `insufficient` naming the scopes whose consent
governs the request (`Authz.App.deniedScope`; none for most apps, where no
scope helps — the reply is then exactly what it always was). Naming them is
the step-up BRIDGE for budgets: a scope-only client that steps
up on `403 insufficient_scope` reaches the consent screen that can cover the
request. An extension, and one a deployment opts into. -/
def deniedRefusal (sc : Oauth.ScopeSet) : AuthzRefusal :=
  if sc.toList.isEmpty then .insufficient "the grant does not cover this request" ∅
  else .insufficient s!"the grant does not cover this request; authorizing {sc.render} again \
    lets the resource owner extend it" sc

/-- **An app that names no scope answers a denial exactly as before** — the
bridge costs every other app nothing. -/
theorem deniedRefusal_none : deniedRefusal ∅ = .insufficient "the grant does not cover this request" ∅ := rfl

/-- **A denial names exactly the app's declared scopes** — the challenge's
`scope` (`McpHttp.refusalChallenge_scope`) is `A.deniedScope q`. -/
theorem deniedRefusal_scope (sc : Oauth.ScopeSet) : ∃ why, deniedRefusal sc = .insufficient why sc := by
  unfold deniedRefusal
  split
  · rename_i h
    have : sc = ∅ := Oauth.ScopeSet.ext (by rw [List.isEmpty_iff] at h; exact h)
    subst this; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The tool reply for a PEP outcome (the table in the module docstring). -/
def replyOf {r : Returns} : Except (ExecError A) (ToolReply r) → ToolReply r
  | .ok reply => reply
  | .error (.refused (.denied q)) => .refused (deniedRefusal (A.deniedScope q))
  | .error (.refused (.scope ts)) =>
    .refused (.insufficient s!"this call needs the scopes {ts.render}" ts)
  | .error (.refused (.notAdmitted _)) =>
    .refused (.insufficient "this call is not something the person who consented may do" ∅)
  | .error (.refused (.grant g)) => .refused (.invalidGrant (grantText g))
  | .error (.refused (.aborted w)) => .failed [.text w]
  | .error (.refused (.storage w)) => .internal s!"storage: {w}"
  | .error (.storage w) => .internal s!"storage: {w}"

/-- **The PEP's refusals keep their meaning on the wire**: a denial is
`insufficient` (403, step-up), a grant that no longer stands is `invalidGrant`
(401) — not a tool execution error the model is invited to "self-correct". -/
theorem replyOf_refusals {r : Returns} (q : A.Req) (g : Authz.GrantRefusal) :
    (replyOf (A := A) (r := r) (.error (.refused (.denied q))) = .refused (deniedRefusal (A.deniedScope q))) ∧
    (replyOf (A := A) (r := r) (.error (.refused (.grant g))) = .refused (.invalidGrant (grantText g))) :=
  ⟨rfl, rfl⟩

/-- **Missing scopes are ONE step-up naming exactly them** — the refusal
carries every scope the footprint (or the call) needs and the grant lacks,
which `McpHttp.refusalChallenge` puts in the challenge's `scope`
(`refusalChallenge_scope`). -/
theorem replyOf_scope {r : Returns} (ts : Oauth.ScopeSet) :
    ∃ why, replyOf (A := A) (r := r) (.error (.refused (.scope ts))) = .refused (.insufficient why ts) :=
  ⟨_, rfl⟩

/-- **The scopes a tool's footprint needs** — what a caller holding nothing
would be asked for: `Authz.missingFrom` from the empty set. Published in the
tool's description (`scopeNote`) so a client can see, before calling, what
the call will ask for. Under a hierarchy a broader scope also satisfies a
need (`catalogue:write` covers `catalogue:read`); the list names the needs
themselves, and holding them is enough (`permittedBy_requiredScopes`). -/
def AuthorizedTool.requiredScopes (t : AuthorizedTool A) : Oauth.ScopeSet :=
  Authz.missingFrom A ∅ t.footprint

/-- What the description adds: the needed scopes, or nothing for a tool whose
footprint needs none. -/
def scopeNote (sc : Oauth.ScopeSet) : Option String :=
  if sc.toList.isEmpty then none else some s!"Requires the OAuth scopes: {sc.render}."

/-- The published description: the tool's own, then the scope note. -/
def describe (own : Option String) (note : Option String) : Option String :=
  match own, note with
  | some d, some n => some s!"{d}\n\n{n}"
  | some d, none => some d
  | none, n => n

/-- **Compile an authorized tool against a PEP.** The handler's only effect is
`exec` on the planned body; the description names the scopes the footprint
needs (`scopeNote`), so what `tools/list` says comes from the same footprint
the PEP checks. -/
def AuthorizedTool.compile {m : Type → Type u} [Monad m] (exec : Exec A m) (t : AuthorizedTool A) :
    Tool m :=
  { In := t.In, api := t.api, returns := t.returns, name := t.name, title := t.title
    description := describe t.description (scopeNote t.requiredScopes)
    annotations := t.annotations, objectInput := t.objectInput
    handler := fun i call =>
      match t.plan i ⟨call.inputResponses, call.state⟩ with
      | .inputRequired ir => pure (.inputRequired ir)
      | .complete body => (fun r => .complete (replyOf r)) <$> exec body }

/-- **An authorized tool carries no effects certificate, so its hints are
counted** (`Mcp.census`, Kasper K2): it is hand-hinted exactly when its
annotations say `readOnlyHint` or `openWorldHint`. Its body is an
`Authz.Body`, not an `Effects.Program`, and `Authz.App` has no safety
classification yet, so there is nothing to certify from. -/
theorem AuthorizedTool.compile_handHinted {m : Type → Type u} [Monad m] (exec : Exec A m)
    (t : AuthorizedTool A) :
    (t.compile exec).handHinted =
      t.annotations.any fun a => a.readOnlyHint.isSome || a.openWorldHint.isSome := rfl

/-! ## The PEPs -/

open Oauth.AccessToken in
/-- The model PEP, for every app: `Authz.run` on the store, committing exactly
its writes. -/
def modelExec {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x) :
    Exec A (StateM (Authz.Store A)) := fun body s =>
  let o := Authz.run v s body
  (o.result.mapError .refused, s.commit o.written)

/-! ### The production PEPs, for every application with a store binding

The store is an interface (`Authz.StoreBinding`: a type of transactions and the
two producers); these are its MCP surface, so an application's tools are
compiled once against whichever admission the deployment chose. SQLite is one
instance (`Authz.Sql.SqlBinding.toStore`, formality-authz-sqlite), a Worker's
store backend another; this package links neither: the protocol release carries
no C, so there is no store implementation in it. -/

/-- A transaction's outcome, as the compiled tool sees it. -/
def ofTxn {A : App} {α : Type} : Except (Authz.TxnFailure (Authz.Refusal A.Req)) α → Except (ExecError A) α
  | .ok a => .ok a
  | .error (.aborted r) => .error (.refused r)
  | .error (.storage w) => .error (.storage w)

/-! ### The PEP over exactly the operations it needs

What a tool call does to the world: under an introspected admission, read the
decision instant; then **one** write transaction, the binding's own `Tx`.
Nothing else is expressible, because the PEP is written against `PepOps` — two
operations, the clock and the store's write transaction — and nothing else of
any host. It names no effect signature: a framework supplies those two
operations in whatever monad its handlers run in (`m`), and the function below
cannot reach a third, however `m` is chosen (parametricity: it is a function of
`ops`, and `ops` has two fields).

**One definition, every host.** Ndugueo's binding (`McpAuthz.Program`) takes
`m` to be its program monad over the footprint `[clock, dbWrite]`, where the
operation set is also pinned by the TYPE (`pepFootprint`) and the trace of a
call is literally one `write` (`programExec_trace`) — at most one store
transaction per request, for every MCP tool. The native PEPs
(`bindingExecFor`, `bindingExecAdmittedFor`) are those programs interpreted over the connection at the request's clock reading. A Worker
interprets the same program through its store backend; a framework that is not
Ndugueo supplies its own `PepOps` and gets the same two definitions. -/

/-- **What a PEP performs**: the clock (introspection's freshness) and the
store's write transaction — the whole interface between the PEP and its host. -/
structure PepOps (Tx : Type → Type → Type) (m : Type → Type u) where
  /-- The decision instant (seconds since the epoch). -/
  now : m Nat
  /-- Run a transaction body, all or nothing. -/
  write : {e α : Type} → Tx e α → m (Except (Authz.TxnFailure e) α)

/-- What a stale introspection answer is told. -/
def staleAnswer {A : App} {α : Type} : Except (ExecError A) α :=
  .error (.storage "the authorization server's answer is older than the window; retry")

open Oauth.AccessToken in
/-- **The PEP over a binding, local producer**:
`StoreBinding.txnLoaded` — the grant row the verified token names, read in the
same `BEGIN IMMEDIATE` transaction as the snapshot and the writes. One `write`
and nothing else. -/
def execLoaded {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {jwks : Jose.JwkSet} {x : Expected}
    (v : VerifiedAccess jwks x) : Exec A m := fun body =>
  ofTxn <$> ops.write (B.txnLoaded v body)

open Oauth.Introspection in
/-- **The PEP over a binding, introspection producer**: the decision instant
is read, the answer must be fresh at it (the runner REQUIRES `Fresh`), then one
transaction. -/
def execIntrospected {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {jwks : Jose.JwkSet}
    {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)} (w : AnswerWindow)
    (i : IntrospectedAccess jwks r dec) : Exec A m := fun body => do
  let now ← ops.now
  if hf : Fresh w i now then
    ofTxn <$> ops.write (B.txnIntrospected w i now hf body)
  else pure staleAnswer

open Oauth.AccessToken in
/-- **A verified call is one write transaction, and nothing else**, at every
host: `execLoaded` performs `ops.write` of the binding's transaction and no
other operation — whatever `m` and `ops` are. The generic statement of the
one-write rule; Ndugueo's `programExec_eq`/`programExec_trace` are its
instance (ndugueo-mcp). A clock read before the write (mutation P1)
is a different term, so this stops being `rfl`. -/
theorem execLoaded_eq {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {jwks : Jose.JwkSet} {x : Expected}
    (v : VerifiedAccess jwks x) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    execLoaded B ops v body = ofTxn <$> ops.write (B.txnLoaded v body) := rfl

open Oauth.Introspection in
/-- **An introspected call reads the clock, then writes only at an instant the
answer is fresh at**, at every host: the generic statement of
`programExecIntrospected_trace`. -/
theorem execIntrospected_eq {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {jwks : Jose.JwkSet}
    {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)} (w : AnswerWindow)
    (i : IntrospectedAccess jwks r dec) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    execIntrospected B ops w i body = (do
      let now ← ops.now
      if hf : Fresh w i now then ofTxn <$> ops.write (B.txnIntrospected w i now hf body)
      else pure staleAnswer) := rfl

/-! The PEP for a caller admitted under any trust (`execCertified`, over
`Oauth.ResourceServer.Certified`) is ndugueo-mcp's `McpNdugueo.Authz.Certified`.
It is generic over the store (`Authz.StoreBinding`) like the two functions above,
and what keeps it out of this package is not the store but the certificate's
TYPE: `Certified` lives in formality-oauth-rs, whose manifest requires Ndugueo
(see that module's docstring). -/

/-! ## Every tool is listed; a call is admitted by its footprint

`tools/list` shows EVERY declared tool, each description naming the scopes its
footprint needs (`scopeNote`); the per-call check is what remains, and it is
the same relation as the PEP's: `permittedBy` IS the PEP's footprint pre-check
— `Authz.missingFrom` is empty, under the app's declared hierarchy — so the
dispatcher's refusal cannot use a different relation from the PEP's without
breaking `permitted_iff_not_scope_refused`. Whether a call is refused is
computed from the tool's FOOTPRINT, never from a self-declared flag
(`annotations.readOnlyHint` is advice to the client and is not consulted).
`.detail`-gated kinds cannot be decided before the call (they depend on live
data), so they never cause a pre-call refusal; the PEP decides them per call.

A client calls the tools it sees. A listing filtered to the caller's scopes
therefore made an operation needing a higher scope unreachable: the client
never called it, never received `403 insufficient_scope`, and never stepped
up. The MCP authorization spec does not ask a server to filter `tools/list`
by permission, and its step-up sections presuppose that a client can reach an
operation needing more scope than it holds.

**What protects the data — the listing never did, and now says so.** Two
checks stand between a caller and an effect, and neither is the listing:
(1) the dispatcher's refusal (`serve_unpermitted_challenges`): a call to a
tool whose footprint is not held is answered `403` before its arguments are
decoded, its state opened or its plan consulted — so the user is not asked
to confirm an action that would then be refused; (2) the PEP itself, which
re-reads the grant row and refuses a footprint the grant does not hold
before the first effect (`Authz.run_footprint_refused`), and of which every
write is a permitted call (`compile_trace`). (2) holds whatever (1) does —
`compile_trace` does not mention the tool set — so forgetting (1) would cost
the clean `403` before an MRTR question, not a write; `Mcp.Theory.refusedSpec`
pins (1) on the dispatcher's output. The price: an authenticated caller
learns every tool's name, schema and needed scopes without naming them. An
unauthenticated request still sees nothing (`401`). -/

/-- **Does a caller holding `scopes` pass the tool's footprint pre-check?**
Exactly when its footprint misses no scope: the PEP's own pre-check
(`Authz.missingFrom`), under the app's scope hierarchy. -/
def AuthorizedTool.permittedBy (scopes : Oauth.ScopeSet) (t : AuthorizedTool A) : Bool :=
  (Authz.missingFrom A scopes t.footprint).toList.isEmpty

theorem permittedBy_iff {scopes : Oauth.ScopeSet} {t : AuthorizedTool A} :
    t.permittedBy scopes = true ↔ (Authz.missingFrom A scopes t.footprint).toList = [] :=
  List.isEmpty_iff

/-- **A permitted tool's footprint is held**: every scope any kind of its
footprint needs is implied by a scope in the set, under the app's hierarchy. -/
theorem permittedBy_held {scopes : Oauth.ScopeSet} {t : AuthorizedTool A}
    (h : t.permittedBy scopes = true) :
    ∀ k ∈ t.footprint, ∀ s, A.need k = .scope s → A.scopeOrder.Held scopes s :=
  (Authz.missingFrom_eq_nil_iff scopes).mp (permittedBy_iff.mp h)

/-- **The dispatcher's pre-check and the PEP agree**: for the grant the
PEP runs under, a tool is permitted exactly when running its body would NOT
be refused for scope — for every context, table state and body. Neither can
be changed to plain membership (or any other relation) without breaking
this. -/
theorem permitted_iff_not_scope_refused (g : Authz.Grant A.Detail) (t : AuthorizedTool A) (ctx : Authz.Ctx)
    (d : A.Data) {α : Type} (body : Authz.Prog A t.footprint g α) :
    t.permittedBy g.scopes = true ↔ ¬ ∃ m, (Authz.runUnder g ctx d body).result = .error (.scope m) := by
  rw [Authz.runUnder_scope_iff, permittedBy_iff, Authz.missingFrom_eq_nil_iff, Classical.not_not]

open Oauth.AccessToken in
/-- **Through the verified token**: what the dispatcher decides on
(`admittedScopes`, the token's `scope` claim) and what the PEP decides on
(the grant row the token names) agree — a loaded row's scopes are the claim's
(`Authz.loadGrant_ok`) — so a compiled tool's run is refused for scope
exactly when the dispatcher refuses the call. -/
theorem permitted_iff_run_not_scope_refused {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (s : Authz.Store A) (t : AuthorizedTool A) {α : Type} (body : Body A t.footprint α)
    {g : Authz.Grant A.Detail} (hg : Authz.loadGrant s.grants x v.claims = .ok g) :
    t.permittedBy v.claims.scope = true ↔ ¬ ∃ m, (Authz.run v s body).result = .error (.scope m) := by
  obtain ⟨_, _, _, _, _, _, _, hsc⟩ := Authz.loadGrant_ok hg
  rw [Authz.run_loaded v s body hg, ← hsc]
  exact permitted_iff_not_scope_refused g t _ _ (body g)

/-- The tools a caller holding `scopes` may call without stepping up — the
ones the dispatcher does not refuse. This is NOT what is listed. -/
def permittedTools (scopes : Oauth.ScopeSet) (ts : List (AuthorizedTool A)) : List (AuthorizedTool A) :=
  ts.filter (·.permittedBy scopes)

theorem mem_permittedTools {scopes : Oauth.ScopeSet} {ts : List (AuthorizedTool A)} {t : AuthorizedTool A} :
    t ∈ permittedTools scopes ts ↔ t ∈ ts ∧ t.permittedBy scopes = true := List.mem_filter

/-- **The scopes the tool's footprint needs and `scopes` lacks** — by
definition formality-authz's `Authz.missingFrom` under the app's declared
scope order, so the `403` before the call names exactly what the PEP's
footprint pre-check would (`missing_eq_authz`, `run_refusal_is_missing`), and
`permittedBy` is the same set being empty (`permittedBy_iff`). One relation
for all three; a redefinition of any of them breaks `missing_eq_authz` or
`permittedBy_iff`. -/
def AuthorizedTool.missing (scopes : Oauth.ScopeSet) (t : AuthorizedTool A) : Oauth.ScopeSet :=
  Authz.missingFrom A scopes t.footprint

theorem missing_eq_authz (g : Authz.Grant A.Detail) (t : AuthorizedTool A) :
    Authz.missing g t.footprint = t.missing g.scopes := rfl

/-- **An unpermitted tool's refusal names at least one scope**: there is
something to step up to. -/
theorem missing_ne_nil {scopes : Oauth.ScopeSet} {t : AuthorizedTool A}
    (h : t.permittedBy scopes = false) : (t.missing scopes).toList ≠ [] := by
  intro hnil
  have h' : t.permittedBy scopes = true := permittedBy_iff.mpr hnil
  rw [h] at h'
  cases h'

/-- **When the PEP refuses for scope, it names exactly `t.missing`** — the
set the dispatcher's `403` names. So the two checks do not merely agree on
WHETHER to refuse; they ask for the same step-up. -/
theorem run_refusal_is_missing (g : Authz.Grant A.Detail) (t : AuthorizedTool A) (ctx : Authz.Ctx)
    (d : A.Data) {α : Type} (body : Authz.Prog A t.footprint g α) (m : Oauth.ScopeSet)
    (h : (Authz.runUnder g ctx d body).result = .error (.scope m)) : m = t.missing g.scopes := by
  have hno : t.permittedBy g.scopes = false := by
    cases hp : t.permittedBy g.scopes
    · rfl
    · exact absurd ⟨m, h⟩ ((permitted_iff_not_scope_refused g t ctx d body).mp hp)
  have hm : (Authz.missing g t.footprint).toList ≠ [] := missing_ne_nil hno
  unfold Authz.runUnder at h
  rw [ite_eq_right hm] at h
  cases h
  rfl

/-- The refusal a call to an unpermitted tool gets: the PEP's own wording for
a footprint the grant does not hold (`replyOf` on `.scope`). -/
def AuthorizedTool.refusal (scopes : Oauth.ScopeSet) (t : AuthorizedTool A) : AuthzRefusal :=
  .insufficient s!"this call needs the scopes {(t.missing scopes).render}" (t.missing scopes)

/-- **The published scopes suffice**: a caller holding exactly the scopes a
tool's description names passes its pre-check. -/
theorem permittedBy_requiredScopes (t : AuthorizedTool A) : t.permittedBy t.requiredScopes = true := by
  refine permittedBy_iff.mpr ((Authz.missingFrom_eq_nil_iff _).mpr fun k hk s hs => ?_)
  exact Authz.ScopeOrder.Held.of_mem ((Authz.mem_missingFrom ∅ s).mpr
    ⟨⟨k, hk, hs⟩, fun ⟨_, h, _⟩ => List.not_mem_nil (h : _ ∈ ([] : List Oauth.ScopeToken))⟩)

/-- The refusals for a caller holding `scopes`: every declared tool its
scopes do not permit, with the refusal a call to it gets. -/
def refusalsFor (scopes : Oauth.ScopeSet) (ts : List (AuthorizedTool A)) : List (ToolName × AuthzRefusal) :=
  (ts.filter (fun t => !t.permittedBy scopes)).map fun t => (t.name, t.refusal scopes)

/-- **The tool set a caller is served**: EVERY declared tool, compiled
against the caller's PEP — listed whatever the scopes — with the refusals of
the ones its scopes do not permit. -/
def toolSetFor {m : Type → Type u} [Monad m] (exec : Exec A m) (scopes : Oauth.ScopeSet)
    (ts : List (AuthorizedTool A)) (unique : (ts.map (·.name.val)).Nodup) (listCache : CacheHint) :
    ToolSet m :=
  { tools := ts.map (·.compile exec)
    uniqueNames := by
      rw [List.map_map]
      exact unique
    listCache
    refusals := refusalsFor scopes ts }

/-- **Every declared tool is listed, compiled against the given PEP** — and
nothing else is. -/
theorem mem_toolSetFor {m : Type → Type u} [Monad m] (exec : Exec A m) (scopes : Oauth.ScopeSet)
    (ts : List (AuthorizedTool A)) (unique : (ts.map (·.name.val)).Nodup) (c : CacheHint) (tool : Tool m) :
    tool ∈ (toolSetFor exec scopes ts unique c).tools ↔ ∃ t ∈ ts, tool = t.compile exec := by
  simp only [toolSetFor, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

/-- **The listing does not depend on the caller's scopes** — two callers
holding anything at all are shown the same tools. -/
theorem toolSetFor_listing_scope_free {m : Type → Type u} [Monad m] (exec : Exec A m) (S S' : Oauth.ScopeSet)
    (ts : List (AuthorizedTool A)) (unique : (ts.map (·.name.val)).Nodup) (c : CacheHint) :
    (toolSetFor exec S ts unique c).tools = (toolSetFor exec S' ts unique c).tools := rfl

/-- In a list whose keys are distinct, the first element with `x`'s key is `x`. -/
theorem find?_key_unique {α : Type _} (key : α → String) :
    ∀ {l : List α} {x : α}, (l.map key).Nodup → x ∈ l → l.find? (fun y => key y == key x) = some x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hn, hx => by
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hk : key y = key x
    · rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · exact absurd (hk ▸ List.mem_map_of_mem hx') hn.1
    · have hxy : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hk
        · exact hx'
      have hb : (key y == key x) = false := by simp [hk]
      rw [List.find?_cons, hb]
      exact find?_key_unique key hn.2 hxy

/-- The listed tool a call naming a declared tool reaches is that tool. -/
theorem toolSetFor_find {m : Type → Type u} [Monad m] (exec : Exec A m) (scopes : Oauth.ScopeSet)
    (ts : List (AuthorizedTool A)) (unique : (ts.map (·.name.val)).Nodup) (c : CacheHint)
    (t : AuthorizedTool A) (ht : t ∈ ts) :
    (toolSetFor exec scopes ts unique c).tools.find? (·.name.val == t.name.val) = some (t.compile exec) := by
  show (ts.map (·.compile exec)).find? (·.name.val == t.name.val) = _
  rw [List.find?_map]
  have := find?_key_unique (fun u : AuthorizedTool A => u.name.val) unique ht
  rw [show ((fun x : Tool m => x.name.val == t.name.val) ∘ AuthorizedTool.compile exec)
      = (fun y : AuthorizedTool A => y.name.val == t.name.val) from rfl, this]
  rfl

/-- **The dispatcher refuses a declared tool exactly when its footprint is
not held — and the refusal is `t.refusal`, naming `t.missing`.** Stated as
the lookup `serve` performs, in both directions. -/
theorem refusalsFor_find (scopes : Oauth.ScopeSet) (ts : List (AuthorizedTool A))
    (unique : (ts.map (·.name.val)).Nodup) (t : AuthorizedTool A) (ht : t ∈ ts) :
    (refusalsFor scopes ts).find? (·.1.val == t.name.val) =
      if t.permittedBy scopes then none else some (t.name, t.refusal scopes) := by
  unfold refusalsFor
  rw [List.find?_map]
  cases hp : t.permittedBy scopes
  · have hu : ((ts.filter (fun t => !t.permittedBy scopes)).map (·.name.val)).Nodup :=
      (List.filter_sublist.map _).nodup unique
    have hmem : t ∈ ts.filter (fun t => !t.permittedBy scopes) := List.mem_filter.mpr ⟨ht, by simp [hp]⟩
    have := find?_key_unique (fun u : AuthorizedTool A => u.name.val) hu hmem
    simp only [Function.comp_def] at this ⊢
    rw [this]
    rfl
  · rw [ite_eq_left rfl, Option.map_eq_none_iff, List.find?_eq_none]
    intro u hu heq
    have hn : u.name.val = t.name.val := beq_iff_eq.mp heq
    have hut : u = t := by
      have h1 := find?_key_unique (fun u : AuthorizedTool A => u.name.val) unique (List.mem_filter.mp hu).1
      have h2 := find?_key_unique (fun u : AuthorizedTool A => u.name.val) unique ht
      rw [hn, h2] at h1
      exact (Option.some.inj h1).symm
    subst hut
    have := (List.mem_filter.mp hu).2
    rw [hp] at this
    cases this

/-- **Refused on the dispatcher's output**: a `tools/call` naming a
declared tool — listed, like every declared tool — that the caller's scopes
do not permit is answered by `serve` itself, with its arguments undecoded and
no plan or handler run, with `insufficient` naming exactly the scopes its
footprint needs and the grant lacks (`missing_ne_nil`: at least one;
`Authz.mem_missingFrom`: exactly those). Over HTTP that is `403`,
`WWW-Authenticate: Bearer error="insufficient_scope"`, `scope=<those
scopes>`, `resource_metadata`, `error_description` (`Mcp.statusOf_refused`,
`McpHttp.replyAt_refused`, `refusalChallenge_scope`). `Mcp.Theory.refusedSpec`
exhibits the dispatcher this rules out: one that lists every tool and
forgets the per-call check. -/
theorem serve_unpermitted_challenges {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams)
    (exec : Exec A m) (scopes : Oauth.ScopeSet) (ts : List (AuthorizedTool A))
    (unique : (ts.map (·.name.val)).Nodup) (c : CacheHint) (t : AuthorizedTool A)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp)
    (hts : s.tools = some (toolSetFor exec scopes ts unique c))
    (ht : t ∈ ts) (hname : cp.name = t.name.val) (hno : t.permittedBy scopes = false) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := []
             body := .error (.unauthorized (.insufficient
               s!"this call needs the scopes {(t.missing scopes).render}" (t.missing scopes))) } := by
  refine serve_refused s now fresh scope req a cp _ (t.compile exec) t.name _ hg hm hp hts ?_ ?_
  · rw [hname]; exact toolSetFor_find exec scopes ts unique c t ht
  · rw [hname]
    show (refusalsFor scopes ts).find? (·.1.val == t.name.val) = some (t.name, t.refusal scopes)
    rw [refusalsFor_find scopes ts unique t ht, hno]
    rfl

/-- **A permitted call reaches its tool, and only the PEP acts**: a
`tools/call` naming a declared tool the caller's scopes permit is not refused
by the dispatcher; once its arguments decode and its state opens, the reply
is the compiled tool's — the PEP running the planned body
(`compile_handler`). Together with `serve_unpermitted_challenges`: the
dispatcher refuses a declared tool for scope iff its footprint is not held. -/
theorem serve_permitted_reaches_tool {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams)
    (exec : Exec A m) (scopes : Oauth.ScopeSet) (ts : List (AuthorizedTool A))
    (unique : (ts.map (·.name.val)).Nodup) (c : CacheHint) (t : AuthorizedTool A)
    (input : t.In) (rs : InputResponses) (st : Option String)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp)
    (hts : s.tools = some (toolSetFor exec scopes ts unique c))
    (ht : t ∈ ts) (hname : cp.name = t.name.val) (hyes : t.permittedBy scopes = true)
    (hd : (t.compile exec).decodeArgs cp.arguments = .ok input)
    (hr : InputResponses.decode cp.inputResponses = .ok rs)
    (ho : openState s.stateSeal
            (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) now
            cp.requestState = .ok st) :
    serve s now fresh scope req =
      (fun o => { id := req.id, notifications := []
                  body := finish finishInput s.stateSeal s.stateTtl now fresh a.requestMeta.clientCapabilities
                    (.mrtr (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj [])))
                      (match o with
                       | .complete r => .complete ((t.compile exec).render r)
                       | .inputRequired ir => .inputRequired ir)) })
        <$> (t.compile exec).handler input (mkCall scope a.requestMeta rs st s.logging) := by
  have hf : (toolSetFor exec scopes ts unique c).tools.find? (·.name.val == cp.name) = some (t.compile exec) := by
    rw [hname]; exact toolSetFor_find exec scopes ts unique c t ht
  have hnr : (toolSetFor exec scopes ts unique c).refusals.find? (·.1.val == cp.name) = none := by
    rw [hname]
    show (refusalsFor scopes ts).find? (·.1.val == t.name.val) = none
    rw [refusalsFor_find scopes ts unique t ht, hyes]
    rfl
  rw [serve_toolsCall s now fresh scope req a cp _ (t.compile exec) input rs st hg hm hp hts hf hnr hd hr ho]
  congr 1
  funext o
  cases o <;> rfl

/-! ## The PEP is the only way a compiled tool acts — for every app -/

/-- **For every tool and every call: the compiled handler is the PEP running
the planned body** (or the plan's question, with no effect at all). -/
theorem compile_handler {m : Type → Type u} [Monad m] (exec : Exec A m) (t : AuthorizedTool A)
    (i : t.In) (call : Call m) :
    (t.compile exec).handler i call =
      match t.plan i ⟨call.inputResponses, call.state⟩ with
      | .inputRequired ir => pure (.inputRequired ir)
      | .complete body => (fun r => .complete (replyOf r)) <$> exec body := rfl

/-- A compiler, as an implementation: the handler an authorized tool becomes,
over the model PEP's monad. -/
abbrev Compiler (A : App) :=
  Exec A (StateM (Authz.Store A)) → (t : AuthorizedTool A) → t.In → Call (StateM (Authz.Store A)) →
    StateM (Authz.Store A) (Outcome (ToolReply t.returns))

/-- The real compiler, at this type. -/
def compiler : Compiler A := fun exec t => (t.compile exec).handler

/-- **The property**: whenever a tool's plan yields a body, the handler is the
given PEP running it — for every PEP, every tool, every call. -/
def PepOnly (c : Compiler A) : Prop :=
  ∀ exec t i call body, t.plan i ⟨call.inputResponses, call.state⟩ = .complete body →
    c exec t i call = (fun r => .complete (replyOf r)) <$> exec body

theorem compiler_pepOnly : PepOnly (A := A) compiler := by
  intro exec t i call body h
  show (t.compile exec).handler i call = _
  rw [compile_handler, h]
  rfl

open Oauth.AccessToken in
/-- **What a compiled tool does to the store is what the PEP wrote** — for every
app and every authorized tool whose plan yields a body. -/
theorem compile_effect {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (t : AuthorizedTool A) (s : Authz.Store A) (i : t.In) (call : Call (StateM (Authz.Store A)))
    (body : Body A t.footprint (ToolReply t.returns))
    (h : t.plan i ⟨call.inputResponses, call.state⟩ = .complete body) :
    (((t.compile (modelExec v)).handler i call).run s).2 = s.commit (Authz.run v s body).written := by
  show ((match t.plan i ⟨call.inputResponses, call.state⟩ with
      | .inputRequired ir => pure (Outcome.inputRequired ir)
      | .complete body => (fun r => Outcome.complete (replyOf r)) <$> modelExec v body :
        StateM (Authz.Store A) (Outcome (ToolReply _))).run s).2 = _
  rw [h]
  rfl

open Oauth.AccessToken in
/-- A plan that asks first changes nothing. -/
theorem compile_ask_no_effect {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (t : AuthorizedTool A) (s : Authz.Store A) (i : t.In) (call : Call (StateM (Authz.Store A)))
    (ir : InputRequired) (h : t.plan i ⟨call.inputResponses, call.state⟩ = .inputRequired ir) :
    (((t.compile (modelExec v)).handler i call).run s).2 = s := by
  show ((match t.plan i ⟨call.inputResponses, call.state⟩ with
      | .inputRequired ir => pure (Outcome.inputRequired ir)
      | .complete body => (fun r => Outcome.complete (replyOf r)) <$> modelExec v body :
        StateM (Authz.Store A) (Outcome (ToolReply _))).run s).2 = _
  rw [h]
  rfl

open Oauth.AccessToken in
/-- **The end-to-end statement, through any compiled tool of any app**: the
store changes by a trace of permitted calls of kinds in the tool's declared
footprint, under the grant row the token names — or not at all
(`Authz.run_trace`). -/
theorem compile_trace {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (t : AuthorizedTool A) (s : Authz.Store A) (i : t.In) (call : Call (StateM (Authz.Store A)))
    (body : Body A t.footprint (ToolReply t.returns))
    (h : t.plan i ⟨call.inputResponses, call.state⟩ = .complete body) :
    (((t.compile (modelExec v)).handler i call).run s).2 = s.commit (Authz.run v s body).written ∧
      ((Authz.run v s body).written = [] ∨
        ∃ g, Authz.loadGrant s.grants x v.claims = .ok g ∧ (Authz.missing g t.footprint).toList = [] ∧
          Authz.Trace g (Authz.ctxOf x v.verifiedAt) t.footprint s.data (Authz.run v s body).written) :=
  ⟨compile_effect v t s i call body h, Authz.run_trace v s body⟩

/-! ## The first instance: the fixture app -/

/-- The scope-only PEP as an executor: run the body under the store's first
grant row, checking only scopes (`Authz.interpScopeOnly`). -/
def scopeOnlyExec : Exec Authz.roomie (StateM (Authz.Store Authz.roomie)) := fun body s =>
  match s.grants.head? with
  | none => (.error (.refused (.grant .noGrant)), s)
  | some row =>
    let o := Authz.outcomeOf (Authz.interpScopeOnly row.grant ⟨row.resource, 0⟩ s.data (body row.grant))
    (o.result.mapError .refused, s.commit o.written)

/-- **The plausible wrong compiler**: one tool — the one that writes, under
deadline — is wired to a PEP that checks the scope only; every other tool goes
through the PEP it was given. -/
def skipPepFor (name : String) : Compiler Authz.roomie := fun exec t =>
  if t.name.val = name then (t.compile scopeOnlyExec).handler else (t.compile exec).handler

/-- The fixture: a send tool with no confirmation step, so the counterexample
evaluates in the kernel. -/
structure FixtureIn where
  listing : Nat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

def fixtureTool : AuthorizedTool Authz.roomie :=
  { In := FixtureIn, returns := .content, name := ⟨"send_message", by decide⟩
    title := none, description := none, annotations := none, objectInput := rfl
    footprint := [.send]
    plan := fun i _ => .complete fun g =>
      (Authz.sendEndpoint g ⟨0, i.listing, "hi"⟩).map fun _ => .ok [] }

def fixtureStore : Authz.Store Authz.roomie :=
  { data := { listings := [⟨id% 7, id% 20, .norrebro, 7000, by decide⟩], accounts := [⟨id% 10, ⟨"", ""⟩, some ⟨"https://op.example", "tenant"⟩⟩], messages := [] }
    grants := [⟨1, { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "agent", scopes := ∅, details :=
      [⟨["rs"], [.sendMessage], [.norrebro], 8000, 0, ⟨0, 100, by decide, by decide⟩, [], by decide, by decide, by decide⟩] }, "rs", .active, none⟩] }

def refuseAll : Exec Authz.roomie (StateM (Authz.Store Authz.roomie)) :=
  fun _ s => (.error (.refused (.aborted "no")), s)

def fixtureCall : Call (StateM (Authz.Store Authz.roomie)) :=
  { requestMeta := { protocolVersion := protocolVersion, clientCapabilities := ClientCapabilities.none
                     clientInfo := none, logLevel := none, progressToken := none }
    inputResponses := .empty, state := none, progress := fun _ _ _ => pure () }

/-- **"Every tool's effects go through the PEP" has teeth.** The real compiler
satisfies it; the compiler that wires one tool to a scope-only PEP does not: it
writes a message the given PEP (which refuses everything) would not, against a
grant whose budget for that entry is zero. Kernel-evaluated. -/
def pepOnlySpec : Formality.Spec (Compiler Authz.roomie) where
  prop := PepOnly
  impl := compiler
  satisfies := compiler_pepOnly
  counter := skipPepFor "send_message"
  rejects := by
    intro h
    have := h refuseAll fixtureTool ⟨7⟩ fixtureCall _ rfl
    have h2 := congrArg (fun f => ((f fixtureStore).2.data.messages.length)) this
    revert h2
    decide

/-! ## The worked example: `send_message`, under a contact-landlord grant -/

/-- The tool's input — formality-authz's `SendReq`, typed for the wire: which
`authorization_details` entry the agent acts under, the listing, the body. -/
structure SendInput where
  detail : Nat
  listing : Nat
  body : String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

/-- What the user is asked before a message is sent on their behalf. -/
structure SendConfirm where
  send : Bool
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

def confirmQuestion : Question SendConfirm :=
  { key := "confirm_send", message := "Send this message to the landlord?", flat := by decide }

/-- The body for a confirmed send: formality-authz's `sendEndpoint`, its `Unit`
relabelled as the tool's reply. -/
def sendBody (i : SendInput) : Body Authz.roomie [.send] (ToolReply .content) := fun g =>
  (Authz.sendEndpoint g ⟨i.detail, i.listing, i.body⟩).map fun _ =>
    .ok [.text s!"sent to the landlord of listing {i.listing}"]

/-- The plan: ask for confirmation (MRTR, with a sealed ticket), then send. -/
def sendPlan (i : SendInput) (cv : CallView) : Outcome (Body Authz.roomie [.send] (ToolReply .content)) :=
  let ask := Outcome.inputRequired (.ask (.single confirmQuestion.key confirmQuestion.request)
    (some s!"send:{i.listing}"))
  match confirmQuestion.answer? cv.inputResponses, cv.state with
  | .error e, _ => .complete fun _ => .done (.failed [.text s!"bad confirmation: {e}"])
  | .ok none, _ | .ok (some _), none => ask
  | .ok (some (.accept c)), some _ =>
    if c.send then .complete (sendBody i)
    else .complete fun _ => .done (.failed [.text "the user chose not to send"])
  | .ok (some .decline), some _ | .ok (some .cancel), some _ =>
    .complete fun _ => .done (.failed [.text "the user declined"])

def sendMessage : AuthorizedTool Authz.roomie :=
  { In := SendInput, returns := .content, name := ⟨"send_message", by decide⟩
    title := some "Message a landlord"
    description := some "Message the landlord of a listing, under an authorization_details entry \
      of type contact-landlord. Asks the user to confirm first."
    annotations := some { title := none, readOnlyHint := some false, destructiveHint := some false
                          idempotentHint := some false, openWorldHint := some false }
    objectInput := rfl
    footprint := [.send]
    plan := sendPlan }

/-- The listing, as a read-only tool's output. -/
structure ListingView where
  id : Nat
  district : String
  rentDkk : Nat
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure GetListingInput where
  listing : Nat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

def districtName : Authz.District → String
  | .norrebro => "norrebro" | .vesterbro => "vesterbro" | .osterbro => "osterbro"
  | .frederiksberg => "frederiksberg" | .amager => "amager" | .valby => "valby"

/-- A read: still a body, so it needs a live grant (a revoked one is `401`), and
it writes nothing (`readListing` is not a write). -/
def getListing : AuthorizedTool Authz.roomie :=
  { In := GetListingInput, returns := .bounded ListingView inferInstance
    name := ⟨"get_listing", by decide⟩, title := some "Look up a listing"
    description := some "District and rent of a listing."
    annotations := some { title := none, readOnlyHint := some true, destructiveHint := none
                          idempotentHint := some true, openWorldHint := some false }
    objectInput := rfl
    footprint := [.readListing]
    plan := fun i _ => .complete fun _ => do
      match ← Authz.readListing i.listing with
      | some l => return .ok ⟨l.id.val, districtName l.district, l.rentDkk⟩
      | none => return .failed [.text s!"no listing {i.listing}"] }

/-! ## The headline, through the MCP tool (the fixture app) -/

open Oauth.AccessToken

abbrev RStore := Authz.Store Authz.roomie

/-- **A confirmed `send_message` call changes the store by EXACTLY what the
verified token's grant permits for this request** — `Authz.sendEndpoint_exact`,
carried through the MCP tool: the plan, the result relabelling (`run_map_written`)
and the compiled handler. -/
theorem sendMessage_exact {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (s : RStore) (i : SendInput) (call : Call (StateM RStore))
    (hc : sendMessage.plan i ⟨call.inputResponses, call.state⟩ = .complete (sendBody i)) :
    (((sendMessage.compile (modelExec v)).handler i call).run s).2 =
      s.commit (Authz.permittedFor v s ⟨i.detail, i.listing, i.body⟩) := by
  rw [compile_effect v sendMessage s i call (sendBody i) hc]
  have := (Authz.run_map_written v s (fun g => Authz.sendEndpoint g ⟨i.detail, i.listing, i.body⟩)
    (fun _ => (ToolReply.ok [ContentBlock.text s!"sent to the landlord of listing {i.listing}"] :
      ToolReply .content))).1
  rw [Authz.sendEndpoint_exact] at this
  exact congrArg s.commit this

/-- **THE HEADLINE, on the dispatcher's output.** An MCP `tools/call` of
`send_message`, admitted by the gate, not refused before the call (its
footprint held: `serve_permitted_reaches_tool`), decoded, its state opened, and confirmed
— served by ANY server whose `send_message` tool is the compiled one under the
caller's certificate — changes the store by exactly what that certificate's
grant permits for this request. Nothing in the serving path other than the PEP
writes (`Mcp.serve_toolsCall`). -/
theorem serve_sendMessage_exact {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (srv : Server (StateM RStore)) (now : Nat) (fresh : srv.Fresh)
    (scope : Scope (StateM RStore))
    (req : Request) (a : Admitted) (cp : CallToolParams) (ts : ToolSet (StateM RStore))
    (input : SendInput) (rs : InputResponses) (st : Option String) (store : RStore)
    (hg : gate srv req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp) (hts : srv.tools = some ts)
    (hf : ts.tools.find? (·.name.val == cp.name) = some (sendMessage.compile (modelExec v)))
    (hnr : ts.refusals.find? (·.1.val == cp.name) = none)
    (hd : (sendMessage.compile (modelExec v)).decodeArgs cp.arguments = .ok input)
    (hr : InputResponses.decode cp.inputResponses = .ok rs)
    (ho : openState srv.stateSeal
            (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) now
            cp.requestState = .ok st)
    (hc : sendMessage.plan input ⟨rs, st⟩ = .complete (sendBody input)) :
    ((serve srv now fresh scope req).run store).2 =
      store.commit (Authz.permittedFor v store ⟨input.detail, input.listing, input.body⟩) := by
  rw [serve_toolsCall srv now fresh scope req a cp ts _ input rs st hg hm hp hts hf hnr hd hr ho]
  have := sendMessage_exact v store input (mkCall scope a.requestMeta rs st srv.logging) hc
  rw [← this]
  rfl

/-- **Every write of every compiled fixture-app tool is consented and within
budget** — `Authz.run_sound`, for any authorized tool's body. -/
theorem compile_sound {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (t : AuthorizedTool Authz.roomie) (s : RStore) (i : t.In) (call : Call (StateM RStore))
    (body : Body Authz.roomie t.footprint (ToolReply t.returns))
    (h : t.plan i ⟨call.inputResponses, call.state⟩ = .complete body)
    (g : Authz.Grant Authz.ContactLandlord) (hg : Authz.loadGrant s.grants x v.claims = .ok g)
    (hb : Authz.WithinBudget g s.data) :
    (((t.compile (modelExec v)).handler i call).run s).2 = s.commit (Authz.run v s body).written ∧
      Authz.WithinBudget g (s.data.insertAll (Authz.run v s body).written) ∧
      ∀ m ∈ (Authz.run v s body).written, Authz.Consented g s.data x.resource.toString m :=
  ⟨compile_effect v t s i call body h, Authz.run_sound v s body g hg hb⟩

end McpAuthz
