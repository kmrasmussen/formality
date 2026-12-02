-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Http

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

universe u

/-!
# `Mcp.Dispatch` — what `serve` does with a `tools/call` that reaches a tool

The connection between the dispatcher and a tool's handler, as an equation on
`serve`'s output: once the gate admits a `tools/call`, its params decode, the
tool exists, the caller is not refused it (`ToolSet.refusals`), its arguments
pass the derived schema and its state opens, the
reply `serve` produces is the handler's outcome, finished — and nothing else
runs. In a state monad that is the statement "the effects of serving this
request ARE the effects of this handler", which is what lets a theorem about a
handler (`McpAuthz`: its writes equal the grant's permitted set) become a
theorem about the endpoint.

Stated for every lawful monad and every server; proved by unfolding, no
evaluation.
-/

open Rfc8259 (JsonValue)

namespace Mcp

theorem serve_toolsCall {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams) (ts : ToolSet m) (t : Tool m) (input : t.In)
    (rs : InputResponses) (st : Option String)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp) (hts : s.tools = some ts)
    (hf : ts.tools.find? (·.name.val == cp.name) = some t)
    (hnr : ts.refusals.find? (·.1.val == cp.name) = none)
    (hd : t.decodeArgs cp.arguments = .ok input)
    (hr : InputResponses.decode cp.inputResponses = .ok rs)
    (ho : openState s.stateSeal
            (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) now
            cp.requestState = .ok st) :
    serve s now fresh scope req =
      (fun o => { id := req.id, notifications := []
                  body := finish finishInput s.stateSeal s.stateTtl now fresh a.requestMeta.clientCapabilities
                    (.mrtr (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj [])))
                      (match o with
                       | .complete r => .complete (t.render r)
                       | .inputRequired ir => .inputRequired ir)) })
        <$> t.handler input (mkCall scope a.requestMeta rs st s.logging) := by
  unfold serve serveWith
  rw [hg]
  simp only
  unfold route routePlan
  rw [hm]
  simp only [hp, hts, hf, hnr, hd, hr, ho, Planned.run_call, Invocation.runThen]
  rw [bind_assoc, ← bind_pure_comp]
  congr 1
  funext o
  simp only [pure_bind]
  cases o <;> rfl

/-- **Arguments that fail the tool's derived schema are `-32602`, and no
handler runs** — for every server, once the call reaches a tool the caller is
not refused. -/
theorem serve_badArgs {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams) (ts : ToolSet m) (t : Tool m) (e : String)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp) (hts : s.tools = some ts)
    (hf : ts.tools.find? (·.name.val == cp.name) = some t)
    (hnr : ts.refusals.find? (·.1.val == cp.name) = none)
    (hd : t.decodeArgs cp.arguments = .error e) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := [], body := .error (.invalidParams e) } := by
  unfold serve serveWith
  rw [hg]
  simp only
  unfold route routePlan
  rw [hm]
  simp only [hp, hts, hf, hnr, hd, Planned.run_answer]
  rw [pure_bind]
  rfl

/-- **A `tools/call` naming a listed tool the caller is refused is answered
with that refusal, and nothing else happens** — on `serve`'s output, for
every server: once the gate admits the call and its params decode, a name a
listed tool has and `ToolSet.refusals` refuses gets the refusal (a `403` with
its challenge over HTTP, `statusOf_refused`) — before the arguments are
decoded, the state opened or the handler run. `serve` is `pure` of the reply:
in a state monad, the store is untouched.

Every tool is listed, and THIS is the per-call check. A refused tool is not
withheld from `tools/list`: a client that only calls what it sees would then
never call it, never get the `403`, and never step up.
`Mcp.Theory.refusedSpec`'s counter is the dispatcher that lists everything
and forgets this check. -/
theorem serve_refused {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams) (ts : ToolSet m) (t : Tool m) (n : ToolName)
    (r : AuthzRefusal)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp) (hts : s.tools = some ts)
    (hf : ts.tools.find? (·.name.val == cp.name) = some t)
    (hw : ts.refusals.find? (·.1.val == cp.name) = some (n, r)) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := [], body := .error (.unauthorized r) } := by
  unfold serve serveWith
  rw [hg]
  simp only
  unfold route routePlan
  rw [hm]
  simp only [hp, hts, hf, hw, Planned.run_answer]
  rw [pure_bind]
  rfl

/-- **Under a scope floor the caller does not hold, every listed tool is
refused before it runs** — its arguments undecoded, its state unopened, its
handler not called — with `insufficient` naming exactly the missing scopes
(`mem_missingScopes`). Over HTTP: `403`, `WWW-Authenticate: Bearer
error="insufficient_scope"` with those scopes (`statusOf_refused`,
`McpHttp.replyAt_refused`). -/
theorem serve_floor_refuses {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams) (ts : ToolSet m) (t : Tool m)
    (required held : Oauth.ScopeSet)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp)
    (hts : s.tools = some (ts.withFloor required held))
    (hf : ts.tools.find? (·.name.val == cp.name) = some t) (hno : ¬ required ⊆ held) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := []
             body := .error (.unauthorized
               (.insufficient (floorWhy required held) (missingScopes required held))) } := by
  refine serve_refused s now fresh scope req a cp _ t t.name _ hg hm hp hts hf ?_
  simp only [ToolSet.withFloor, floorRefusals, hno, ite_false, List.find?_map]
  simp only [Function.comp_def, hf, Option.map_some]

/-- **An authorization refusal travels as its RFC 6750 status**: a tool's
`insufficient` refusal is a `403`, an `invalidGrant` one a `401` — never the
`400` every other application error gets. The transport binding then adds the
challenge (`McpHttp.replyAt_refused`). -/
theorem statusOf_refused (r : AuthzRefusal) :
    Http.statusOf (.error (.unauthorized r)) =
      (match r with | .insufficient _ _ => 403 | .invalidGrant _ => 401 | .userAuthentication _ _ _ => 401) ∧
    Http.refusalOf (.error (.unauthorized r)) = some r := by
  cases r <;> exact ⟨rfl, rfl⟩

end Mcp
