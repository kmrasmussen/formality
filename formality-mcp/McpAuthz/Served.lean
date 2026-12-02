-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Protected
public import McpDelegation
import Mcp.Dispatch

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpAuthz.Served` — what `Mcp.serve` does to the store of a protected server

Step 3 of the delegated-write chain, stated on the DISPATCHER'S
OUTPUT for EVERY protected server — not on a helper: a property of a result
cannot establish that the helper is called, so the statement is on the
dispatcher's result.

**Not expert-reviewed.**

## What is proved

For every protected declaration `p : ProtectedServer A`, every verified token
`v`, every scopes, seal, instant, nonce, request scope and request, and every
model store `s` — with the server served under the model PEP of `v`
(`modelExec v`, `Authz.run` on the store), the store after `Mcp.serve`:

* `serve_protected_store`: is `s` itself, OR the gate admitted a
  `tools/call` naming a tool `t` the declaration declares, and the store is
  `s` with EXACTLY the PEP's writes for some body of `t`'s footprint
  committed. Nothing else in the serving path writes: not `tools/list`, not
  `server/discover`, not a refused, malformed or unknown call, not a plan
  that asks first — and there is no resource, prompt or completion handler
  to write (`ProtectedServer`).
* `serve_protected_other`: for every method other than `tools/call`, the
  store is unchanged — whatever the request scope does.
* `serve_protected_delegated`: in formality-authz's terms, the store is
  unchanged, or the token's grant row LOADED from the very store the call
  wrote (`Authz.loadGrant s.grants`), held the tool's whole footprint, and
  the store is `s` with a trace of permitted calls committed — each call's
  need held by the grant's scopes under the app's hierarchy, its writes its
  denotation, every write admitted by the app's policy for the grantor the
  grant records (`Authz.Trace`, `Authz.Permitted`).
* `serve_protected_certified`: …and that grant IS the certificate's: the
  authority `McpDelegation.Authority.mint?` mints from the same token and the
  same store's grant table exists, and its view's grantor, grant client,
  token client and scopes are the loaded grant's — the client bound to the
  token's (`Authority.client_bound`). So the "which table" wall of
  `McpDelegation.Authority.grantor_is_the_tables` is closed IN THE MODEL: the
  authority a served call acts under is minted from the store the call
  writes, never from a table the caller chose.

## What is NOT proved here — and why it is not `McpDelegation.Sound`

The issue's title asks for `McpDelegation.Sound` on `serve`'s output. That
property is stated over `McpDelegation`'s toy model (stores `R → V`, a
per-resource `need`, ownership read in the store BEFORE the call, an executor
handed a `View`), and the real PEP is not an `Executor` of that model.
What is proved here is the same lift with the PEP's own
statement (`Authz.run_trace`) in place of `Sound`; whichever form the
contract ultimately takes, it is derived from this one.

Relative to the model: the native PEP is `Authz.Sql`'s transaction, related to
`Authz.run` by `Faithful` (formality-authz); this file is about the model
store.
-/

open Mcp Authz Oauth.AccessToken

namespace McpAuthz

variable {A : App}

/-- In `StateM`, binding into a `pure` leaves the store where the first
action left it. -/
theorem StateM.bind_pure_store {σ α β : Type} (x : StateM σ α) (f : α → β) (s : σ) :
    ((x >>= fun a => pure (f a)).run s).2 = (x.run s).2 := rfl

section Route
variable {σ : Type} (p : ProtectedServer A) (exec : Exec A (StateM σ)) (scopes : Oauth.ScopeSet)
  (sealer : Option StateSeal)

/-- **One routed request on a protected server**: it leaves the store alone,
or it is a `tools/call` of a declared tool and the store is what `exec` left
for a body of that tool's footprint. -/
theorem route_protected (now : Nat) (scope : Scope (StateM σ)) (a : Admitted) (id : RequestId)
    (params : Option Rfc8259.JsonValue) (s : σ) :
    ((route (p.serverWith exec scopes sealer) now scope a id params).run s).2 = s ∨
      (a.method = .toolsCall ∧ ∃ t ∈ p.tools, ∃ body : Body A t.footprint (ToolReply t.returns),
        ((route (p.serverWith exec scopes sealer) now scope a id params).run s).2 = ((exec body).run s).2) := by
  unfold route routePlan
  cases hm : a.method
  case toolsCall =>
    -- tools/call is the only method with a handler on a protected server
    simp only [ProtectedServer.serverWith]
    split
    · left; rfl
    · split
      · left; rfl
      · rename_i t ht
        split
        · left; rfl
        · split
          · left; rfl
          · left; rfl
          · left; rfl
          · rename_i input rs st _ _ _
            obtain ⟨u, hu, rfl⟩ := (p.mem_toolSet exec scopes t).mp (List.mem_of_find?_eq_some ht)
            simp only [Planned.run_call, Invocation.runThen]
            rw [StateM.bind_pure_store]
            cases hp : u.plan input ⟨rs, st⟩ with
            | inputRequired ir =>
              left
              dsimp only [AuthorizedTool.compile, mkCall]
              rw [hp]
              rfl
            | complete body =>
              refine .inr ⟨by trivial, u, hu, body, ?_⟩
              dsimp only [AuthorizedTool.compile, mkCall]
              rw [hp]
              rfl
  all_goals
    left
    simp only [ProtectedServer.serverWith]
    first
      | rfl
      | (split <;> rfl)

/-- **Every method other than `tools/call` leaves the store alone** on a
protected server — whatever the request scope does. -/
theorem route_protected_other (now : Nat) (scope : Scope (StateM σ)) (a : Admitted) (id : RequestId)
    (params : Option Rfc8259.JsonValue) (s : σ) (hm : a.method ≠ .toolsCall) :
    ((route (p.serverWith exec scopes sealer) now scope a id params).run s).2 = s :=
  (route_protected p exec scopes sealer now scope a id params s).resolve_right fun h => hm h.1

end Route

section Serve
variable {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x) (p : ProtectedServer A)
  (scopes : Oauth.ScopeSet) (sealer : Option StateSeal)

/-- The server a protected declaration is served as, under the model PEP of `v`. -/
abbrev modelServer : Server (StateM (Store A)) := p.serverWith (modelExec v) scopes sealer

/-- **The store after `Mcp.serve` on a protected server** is the store before,
or the gate admitted a `tools/call` of a declared tool and the store is the
store before with exactly the PEP's writes for a body of its footprint. -/
theorem serve_protected_store (now : Nat) (fresh : (modelServer v p scopes sealer).Fresh)
    (scope : Scope (StateM (Store A))) (req : Request) (s : Store A) :
    ((serve (modelServer v p scopes sealer) now fresh scope req).run s).2 = s ∨
      ∃ a, gate (modelServer v p scopes sealer) req = .ok a ∧ a.method = .toolsCall ∧
        ∃ t ∈ p.tools, ∃ body : Body A t.footprint (ToolReply t.returns),
          ((serve (modelServer v p scopes sealer) now fresh scope req).run s).2 =
            s.commit (Authz.run v s body).written := by
  unfold serve serveWith
  split
  · left; rfl
  · rename_i a hg
    rw [StateM.bind_pure_store]
    rcases route_protected p (modelExec v) scopes sealer now scope a req.id req.params s with h | ⟨hm, t, ht, body, h⟩
    · left; exact h
    · exact .inr ⟨a, hg, hm, t, ht, body, h⟩

/-- **Every method other than `tools/call`, and every request the gate
refuses, leaves the store alone** on a protected server. -/
theorem serve_protected_other (now : Nat) (fresh : (modelServer v p scopes sealer).Fresh)
    (scope : Scope (StateM (Store A))) (req : Request) (s : Store A)
    (h : ∀ a, gate (modelServer v p scopes sealer) req = .ok a → a.method ≠ .toolsCall) :
    ((serve (modelServer v p scopes sealer) now fresh scope req).run s).2 = s := by
  rcases serve_protected_store v p scopes sealer now fresh scope req s with h' | ⟨a, hg, hm, -⟩
  · exact h'
  · exact absurd hm (h a hg)

/-- **Delegated write soundness on the dispatcher's output, in the PEP's own
terms.** The store after `Mcp.serve` on a protected server is unchanged, or:
the gate admitted a `tools/call` of a declared tool `t`; the grant row the
token names loaded from THIS store; it held `t`'s whole footprint; and the
store is this one with a trace of permitted calls of kinds in that footprint
committed — each call's need held by the grant, its writes its denotation,
every write admitted by the app's policy for the grantor the grant records. -/
theorem serve_protected_delegated (now : Nat) (fresh : (modelServer v p scopes sealer).Fresh)
    (scope : Scope (StateM (Store A))) (req : Request) (s : Store A) :
    ((serve (modelServer v p scopes sealer) now fresh scope req).run s).2 = s ∨
      ∃ a, gate (modelServer v p scopes sealer) req = .ok a ∧ a.method = .toolsCall ∧
        ∃ t ∈ p.tools, ∃ g, loadGrant s.grants x v.claims = .ok g ∧ (missing g t.footprint).toList = [] ∧
          ∃ ws, Trace g (ctxOf x v.verifiedAt) t.footprint s.data ws ∧
            ((serve (modelServer v p scopes sealer) now fresh scope req).run s).2 = s.commit ws := by
  rcases serve_protected_store v p scopes sealer now fresh scope req s with h | ⟨a, hg, hm, t, ht, body, h⟩
  · exact .inl h
  · rcases run_trace v s body with h0 | ⟨g, hl, hmiss, tr⟩
    · left; rw [h, h0]; rfl
    · exact .inr ⟨a, hg, hm, t, ht, g, hl, hmiss, _, tr, h⟩

/-- **…and the grant it acted under is the certificate's.** When the store
changed, the authority `McpDelegation.Authority.mint?` mints from the same
verified token and THIS store's grant table exists, its view is the loaded
grant's (grantor, grant client, scopes) with the token's client, and the grant
was issued to that client. The table the authority comes from is the table
the call wrote: `grantor_is_the_tables`' wall, closed in the model. -/
theorem serve_protected_certified {dec : Oauth.Introspection.DetailsDecoder (List A.Detail)}
    (now : Nat) (fresh : (modelServer v p scopes sealer).Fresh)
    (scope : Scope (StateM (Store A))) (req : Request) (s : Store A)
    (hch : ((serve (modelServer v p scopes sealer) now fresh scope req).run s).2 ≠ s) :
    ∃ g, loadGrant s.grants x v.claims = .ok g ∧
      (∃ au : McpDelegation.Authority dec x, McpDelegation.Authority.mint? (.loaded v s.grants) = .ok au ∧
        au.view = McpDelegation.viewOf v.claims.clientId g) ∧
      g.client = v.claims.clientId := by
  rcases serve_protected_delegated v p scopes sealer now fresh scope req s with h | ⟨-, -, -, -, -, g, hl, -, -, -, -⟩
  · exact absurd h hch
  · obtain ⟨row, -, hrg, -, -, hcl, -, -⟩ := loadGrant_ok hl
    refine ⟨g, hl, ?_, hrg ▸ hcl⟩
    have hm := McpDelegation.Authority.mint?_loaded (dec := dec) v s.grants
    rw [hl] at hm
    cases ha : McpDelegation.Authority.mint? (dec := dec) (.loaded v s.grants) with
    | error e => rw [ha] at hm; cases hm
    | ok au =>
      rw [ha] at hm
      exact ⟨au, rfl, by simpa [Except.map] using hm⟩

end Serve

end McpAuthz
