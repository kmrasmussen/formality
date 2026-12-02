-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Authz.Certified
public import AuthzSqlite.SqlBinding
public import Ndugueo.Effect
public import Spec

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpNdugueo.Authz.Program` — the PEP as a Ndugueo program

**The Ndugueo binding of the PEP.** `McpAuthz.Core` states the PEP once, over
`PepOps` (the clock and the write transaction); this module instantiates it at
`Ndugueo.Effect.Program pepFootprint`, the programs-as-data both Ndugueo hosts
run, and states what only Ndugueo's signature can say: the operation set is
pinned by the footprint's TYPE, and the trace of a call is one `write`.

The names are `programExec`, `programExecIntrospected`, `programExecCertified`,
`ExecProgram`, `pepFootprint`; each is a one-line instantiation, and each
theorem is stated and proved at the instantiation, where the preservation is
`rfl` — a Ndugueo program IS the generic function at Ndugueo's operations.

A framework that is not Ndugueo does not need this module: it requires
`formality-mcp` alone and imports `McpAuthz.Core` (that package names no
framework, and its manifest says so).
-/

open Mcp

namespace McpAuthz

open Authz (App Body)

/-- **What a PEP program may do**: the clock (introspection's freshness) and
the store's write transaction. -/
abbrev pepFootprint : Ndugueo.Effect.Footprint := [.clock, .dbWrite]

/-- A PEP whose calls are programs over `pepFootprint`. -/
abbrev ExecProgram (A : App) := Exec A (Ndugueo.Effect.Program pepFootprint)

/-- **Ndugueo's answers to the PEP's two operations**: its `now` and its `write`,
each under `pepFootprint` (the membership proofs are discharged by `decide`). -/
def ndugueoOps : PepOps Orm.Txn (Ndugueo.Effect.Program pepFootprint) where
  now := Ndugueo.Effect.now
  write := fun t => do
    let r ← Ndugueo.Effect.write t
    pure (r.mapError Authz.Sql.failureOf)

open Oauth.AccessToken in
/-- **The PEP over a binding, local producer, as a program**: `execLoaded` at
Ndugueo's operations. -/
def programExec {A : App} (B : Authz.Sql.SqlBinding A) {jwks : Jose.JwkSet} {x : Expected}
    (v : VerifiedAccess jwks x) : ExecProgram A :=
  execLoaded B.toStore ndugueoOps v

open Oauth.Introspection in
/-- **The PEP over a binding, introspection producer, as a program**:
`execIntrospected` at Ndugueo's operations. -/
def programExecIntrospected {A : App} (B : Authz.Sql.SqlBinding A) {jwks : Jose.JwkSet}
    {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)} (w : AnswerWindow)
    (i : IntrospectedAccess jwks r dec) : ExecProgram A :=
  execIntrospected B.toStore ndugueoOps w i

open Oauth.Introspection in
/-- **The PEP program for a caller admitted under any trust** — what the native
route's admitted caller (`Oauth.ResourceServer.Admitted adm`, which IS `Certified
adm.trust`) and a Worker's run, one function: `execCertified` at Ndugueo's
operations. -/
def programExecCertified {A : App} (B : Authz.Sql.SqlBinding A)
    {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec} :
    Oauth.ResourceServer.Certified t → ExecProgram A :=
  execCertified B.toStore ndugueoOps

open Oauth.Introspection in
/-- **Under local verification it is `programExec`** of the certificate's
token — one write of the binding's transaction (`programExec_eq`). -/
theorem programExecCertified_verified {A : App} (B : Authz.Sql.SqlBinding A)
    {dec : DetailsDecoder (List A.Detail)} {x : Oauth.AccessToken.Expected} {keys : Jose.JwkSet}
    (v : Oauth.AccessToken.VerifiedAccess keys x) {ε : Effects.Footprint A.Kind} {α : Type}
    (body : Body A ε α) :
    programExecCertified (dec := dec) B (.verified v) body = programExec B v body := rfl

open Oauth.Introspection in
/-- **Under introspection it is `programExecIntrospected` at the trust's
window** — not a window the caller or the answer chooses: the one the
deployment configured (`Trust.introspecting`). -/
theorem programExecCertified_introspected {A : App} (B : Authz.Sql.SqlBinding A)
    {dec : DetailsDecoder (List A.Detail)} {r : RsIdentity} {keys : Jose.JwkSet} {w : AnswerWindow}
    (i : IntrospectedAccess keys r dec) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    programExecCertified B (Oauth.ResourceServer.Certified.introspected (window := w) i) body
      = programExecIntrospected B w i body := rfl

/-! #### What the programs are, and that the native PEP did not change -/

open Oauth.AccessToken in
/-- **A verified call is one write transaction, and nothing else**: the
program is the single operation `write (B.txnLoaded v body)`. -/
theorem programExec_eq {A : App} (B : Authz.Sql.SqlBinding A) {jwks : Jose.JwkSet} {x : Expected}
    (v : VerifiedAccess jwks x) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    programExec B v body =
      .op (.write (B.txnLoaded v body)) (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
        (fun r => .done (ofTxn (r.mapError Authz.Sql.failureOf))) := rfl

open Oauth.AccessToken in
/-- …so its trace, whatever the store answers, is that one write: at most one
store transaction per tool call, for every application. -/
theorem programExec_trace {A : App} (B : Authz.Sql.SqlBinding A) {jwks : Jose.JwkSet} {x : Expected}
    (v : VerifiedAccess jwks x) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α)
    (answer : (o : Ndugueo.Effect.Op) → o.Ret) :
    (programExec B v body).trace answer = [.write (B.txnLoaded v body)] := rfl

open Oauth.Introspection in
/-- **An introspected call reads the clock, then is one write transaction or
the stale-answer refusal** — never a write at an instant the answer is not
fresh at. -/
theorem programExecIntrospected_trace {A : App} (B : Authz.Sql.SqlBinding A) {jwks : Jose.JwkSet}
    {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)} (w : AnswerWindow)
    (i : IntrospectedAccess jwks r dec) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α)
    (answer : (o : Ndugueo.Effect.Op) → o.Ret) :
    (programExecIntrospected B w i body).trace answer =
      .now :: (if hf : Fresh w i (answer .now) then [.write (B.txnIntrospected w i (answer .now) hf body)]
               else []) := by
  simp only [programExecIntrospected, execIntrospected, ndugueoOps, Ndugueo.Effect.now, Ndugueo.Effect.write,
    Effects.Program.perform, Effects.Program.bind_eq, Effects.Program.bind, Effects.Program.trace]
  split <;> rfl

/-! #### The PEP for a request: a certificate checked before it does not act -/

open Oauth.Introspection in
/-- **The PEP program for a request at `now`** (`execCertifiedAt` at Ndugueo's
operations): what a protected route mints for the caller of the request whose
reading is `now`. -/
def programExecCertifiedFor {A : App} (B : Authz.Sql.SqlBinding A)
    {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec}
    (now : Nat) (c : Oauth.ResourceServer.Certified t) : ExecProgram A :=
  execCertifiedAt B.toStore ndugueoOps now c

open Oauth.Introspection in
/-- A PEP minted from the request's instant and the caller's certificate. -/
abbrev PepMint (A : App) {D : Type} {dec : DetailsDecoder D} (t : Oauth.ResourceServer.Trust dec) : Type 1 :=
  Nat → Oauth.ResourceServer.Certified t → ExecProgram A

open Oauth.Introspection in
/-- **The minted PEP refuses a certificate checked before the request**, with
no operation — for every request instant, every certificate checked before it
and every body. -/
def RequestBound {A : App} {D : Type} {dec : DetailsDecoder D} {t : Oauth.ResourceServer.Trust dec}
    (mint : PepMint A t) : Prop :=
  ∀ now c, ¬ c.CheckedSince now → ∀ {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α),
    mint now c body = pure staleAuthority

open Oauth.Introspection in
/-- **An authority checked for one request does not authorize another**, with
the consumer that accepts a certificate checked earlier as its counter: the
PEP minted from the certificate alone (`programExecCertified`), which a
server built once and reused across requests would be. Stated for every
certificate `c` checked before some instant `now`, and any body: the counter
then performs an operation (a write, or the introspection clock read) where
the property requires the refusal. -/
def requestBoundSpec {A : App} (B : Authz.Sql.SqlBinding A) {dec : DetailsDecoder (List A.Detail)}
    {t : Oauth.ResourceServer.Trust dec} (c : Oauth.ResourceServer.Certified t) (now : Nat)
    (hc : c.checkedAt < now) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    Formality.Spec (PepMint A t) where
  prop := RequestBound
  impl := programExecCertifiedFor B
  satisfies := fun _ _ h _ _ body => execCertifiedAt_stale _ _ h body
  counter := fun _ c => programExecCertified B c
  rejects := fun h => by
    have hs : ¬ c.CheckedSince now := by
      simp only [Oauth.ResourceServer.Certified.CheckedSince]; omega
    have this : programExecCertified B c body = pure staleAuthority := h now c hs body
    cases c with
    | verified v =>
      rw [programExecCertified_verified, programExec_eq] at this
      cases this
    | introspected i =>
      rw [programExecCertified_introspected] at this
      simp only [programExecIntrospected, execIntrospected, ndugueoOps, Ndugueo.Effect.now,
        Effects.Program.perform, Effects.Program.bind_eq, Effects.Program.bind] at this
      cases this

end McpAuthz
