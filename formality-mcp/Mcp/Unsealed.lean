-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Principal
public import Spec
import all Mcp.Server
import all Mcp.State

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Unsealed` — a server that parks no state

`Server.stateSeal = none` is a server with no AEAD key: it is served with no
nonce (`StateSeal.Fresh none = Unit`), so a host with neither OpenSSL nor a
nonce source of the `Crypto.Aead.Nonce` kind — a Cloudflare Worker — can run
its dispatcher. What it must still do is mrtr rules 4–5: never put state on
the wire unprotected, and never let state it cannot verify reach a handler.
Both are stated here on the DISPATCHER'S OUTPUT:

* `unsealed_never_seals` — no reply carries a `Sealed` state (a handler that
  parks some is answered `-32603`, `unsealedState`);
* `unsealed_refuses_toolsCall`, `unsealed_refuses_resourcesRead` — every
  `requestState` a client sends is refused, before any handler runs;
* `unissuedSpec` (in `test/McpKernelChecked.lean`, a plain file: its
  `rejects` is a kernel run of both dispatchers) — the property has teeth: the plausible Worker shortcut,
  "this host cannot check state, so drop it and serve the request", is
  rejected on a concrete exchange.

Why refusing is conformant, not a strengthening: a server issues
`requestState` only inside an `InputRequiredResult` it sent, and the client
returns only what it was given (basic/patterns/mrtr); a server with no key
issued none, so every token it receives "fails verification" (rule 4: "MUST
reject state that fails verification"). A conforming peer never sends one.
-/

open Rfc8259 (JsonValue)

namespace Mcp

universe u

/-- The empty `Fresh` of a server with no seal. -/
def Server.noFresh {m : Type → Type u} (s : Server m) (hs : s.stateSeal = none) : s.Fresh := by
  unfold Server.Fresh; rw [hs]; exact ()

/-- **Without a seal, `finish` never produces sealed state** — whatever the
step and the capabilities. -/
theorem finish_unsealed (ttl now : Nat) (caps : ClientCapabilities) (step : Step)
    (rs : List (String × InputRequest)) (st : Sealed) :
    finish finishInput none ttl now () caps step ≠ .inputRequired rs (some st) := by
  intro h
  cases step with
  | done r => cases r <;> simp [finish] at h
  | listen _ => simp [finish] at h
  | mrtr b o =>
    cases o with
    | complete r => cases r <;> simp [finish] at h
    | inputRequired ir =>
      simp only [finish, sealerFor, finishInput] at h
      split at h
      · split at h <;> simp_all
      · cases h

/-- **…nor drops it silently**: a handler that parks state on a server with
no seal gets `-32603` (`unsealedState`) — not an `input_required` without the
state, which the client would answer into a continuation that cannot resume. -/
theorem finishInput_parked_unsealed (caps : ClientCapabilities) (ir : InputRequired) (st : String)
    (hst : ir.requestState = some st)
    (hcov : ir.requests.filter (fun (_, r) => !r.coveredBy caps) = []) :
    finishInput none caps ir = .error unsealedState := by
  simp [finishInput, hcov, hst]

/-- **A server with no seal never puts state on the wire** (mrtr rule 4), on
the dispatcher's output. -/
theorem unsealed_never_seals (s : Server Id) (hs : s.stateSeal = none) (now : Nat)
    (scope : Scope Id) (req : Request) (rs : List (String × InputRequest)) (st : Sealed) :
    (serve s now (s.noFresh hs) scope req).body ≠ .inputRequired rs (some st) := by
  cases s with
  | mk info ins dc tools res prompts comps sl ttl he =>
    simp only at hs
    subst hs
    unfold serve serveWith
    split
    · intro h; cases h
    · exact finish_unsealed _ _ _ _ rs st

/-- **A server with no seal refuses every `requestState` on `tools/call`,
before any handler runs** (`serve_refuses_foreign_state`, whose premise is
vacuous here: there is no seal for the token to open under). -/
theorem unsealed_refuses_toolsCall {m : Type → Type} [Monad m] [LawfulMonad m]
    (s : Server m) (hs : s.stateSeal = none) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams) (t : String)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp) (ht : cp.requestState = some t) :
    ∃ e, serve s now fresh scope req = pure { id := req.id, notifications := [], body := .error e } :=
  serve_refuses_foreign_state s now fresh scope req a cp t hg hm hp ht
    (fun sl hsl => by rw [hs] at hsl; cases hsl)

/-- **…and on `resources/read`**, at the dispatcher's output. -/
theorem unsealed_refuses_resourcesRead (s : Server Id) (hs : s.stateSeal = none) (now : Nat)
    (fresh : s.Fresh) (scope : Scope Id) (req : Request) (a : Admitted) (p : ReadResourceParams)
    (t : String) (hg : gate s req = .ok a) (hm : a.method = .resourcesRead)
    (hp : decodeParams ReadResourceParams req.params = .ok p) (ht : p.requestState = some t) :
    ∃ e, (serve s now fresh scope req).body = .error e := by
  unfold serve serveWith
  rw [hg]
  simp only
  unfold route routePlan
  rw [hm]
  simp only [hp]
  cases s.resources with
  | none => exact ⟨_, rfl⟩
  | some rs =>
    simp only
    cases InputResponses.decode p.inputResponses with
    | error e => exact ⟨_, rfl⟩
    | ok ins =>
      simp only [ht, openState, hs]
      exact ⟨_, rfl⟩

/-! ## The property, with teeth -/

/-- A dispatcher over the servers the theorems are about. -/
abbrev UnsealedDispatcher := (s : Server Id) → s.stateSeal = none → (now : Nat) → Request → Reply

/-- **The property**: at a server with no seal, a `resources/read` carrying a
`requestState` is answered with an error. -/
def RefusesUnissued (d : UnsealedDispatcher) : Prop :=
  ∀ s hs now req a p t, gate s req = .ok a → a.method = .resourcesRead →
    decodeParams ReadResourceParams req.params = .ok p → p.requestState = some t →
    ∃ e, (d s hs now req).body = .error e

/-- The real dispatcher. -/
def unsealedServe : UnsealedDispatcher := fun s hs now req => serve s now (s.noFresh hs) noEmit req

/-- `params` without its `requestState` member. -/
def dropState : Option JsonValue → Option JsonValue
  | some (.obj kvs) => some (.obj (kvs.filter (·.1 != "requestState")))
  | p => p

/-- **The plausible wrong one**: a host that cannot verify state (no key)
drops it and serves the request as a first round. It never trusts a forged
token — and still violates rule 4, because the handler runs on a request the
client sent as a continuation. -/
def droppingServe : UnsealedDispatcher := fun s hs now req =>
  serve s now (s.noFresh hs) noEmit { req with params := dropState req.params }

/-- The fixture: one resource, `u`, that asks for a form before it answers; no
seal. (Its first round needs no state: an ask without `requestState` is what
a server without a seal may still send.) -/
def plainServer : Server Id :=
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
    stateSeal := none
    stateTtl := 0 }

/-- A continuation of `resources/read u`, carrying a token, from a client that
declares form elicitation. -/
def continuedRead : Request :=
  { id := .int 1, method := "resources/read"
    params := some (.obj [("uri", .str "u"), ("requestState", .str "x"), (MetaKey.field, .obj
      [(MetaKey.protocolVersion, .str protocolVersion),
       (MetaKey.clientCapabilities, .obj [("elicitation", .obj [("form", .obj [])])])])]) }

/-! `droppingServe_serves`, `unsealedServe_refuses` and `unissuedSpec` — the
dispatchers run on `continuedRead` by the kernel — are in the plain file
`test/McpKernelChecked.lean`: the run reaches formality-json's derived decoders
and formality-parse's repeat detector, whose bodies are not exported. -/

end Mcp
