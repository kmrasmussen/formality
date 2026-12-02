-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Authz.Program
public import AuthzSqlite.Database
public import McpAuthz.Protected
import Mcp.Dispatch
import Mcp.OneHandler

public section
@[expose] section

/-!
# `McpNdugueo.Authz.DelegatedWrite` — delegated-write soundness on the production path

> A request admitted with a certificate the resource server minted, served by
> the production PEP program over SQLite, commits exactly the writes of a plan
> the grant covers — every one touching only what the grantor may touch under
> the app's policy — or nothing; and a refused request leaves the world equal.

`Authz.DelegatedWrite` states the sentence over an abstract database;
`AuthzSqlite.Database` proves it of SQLite's rows (`toDatabase_sound`). Neither
speaks of the code that runs: the PEP is `programExecCertified B c`, a Ndugueo
program over `[clock, dbWrite]` dispatched on the resource server's
certificate. This module composes the three:

| premise | what it gives | owner |
|---|---|---|
| `Oauth.ResourceServer.Certified t` | the caller holds a `VerifiedAccess` or an `IntrospectedAccess`, nothing else (no constructor from bytes) | formality-oauth-rs — by type |
| `Authz.Grant.tenant_lt` | the grant's account is below `2^63`, from the AS's resolver to the row (`OauthAs.Tenant`) and in `grantOf` | the AS lane — by type |
| `SqlBinding.toDatabase_refinesLoaded` / `_refinesIntrospected` | SQLite's rows refine the model PEP | formality-authz-sqlite — proved, under its four obligations |

and states the result of the PROGRAM, run in Ndugueo's effect model
(`Ndugueo.Effect.model`): the world the native host's `interpIn (connOps conn)`
is the interpretation of (`Effects.Program.interpIn_stateM`). Nothing here is
new mathematics: every clause is one of those lemmas, carried across the one
`write` the program performs (`programExec_eq`).

## The headline theorems

* `programExec_run`, `programExecIntrospected_run` — the PEP program, run in
  the model, IS the database instance's `answer`/`serve` (one `write`).
* `programExecCertified_sound` — the sentence, for every certificate.
* `programExecCertified_grantorOnly` — its "touches only what the grantor could
  touch" clause, spelled out: every written resource is one the policy lets the
  certificate's grant's grantor act on, and that grant's account is the
  token's subject.
* `compiledTool_sound`, `serve_sound` — the MCP profile: the same, through
  any tool of a protected MCP server, and through the dispatcher for EVERY
  request (a request runs at most one handler, and a protected server has no
  handler but its compiled tools: `Mcp.serve_every`).

## What the theorems rest on (hypotheses, never axioms)

* **`hans`** — SQLite answers exactly (`Orm.Rows.AnswersExactly`), in every
  state. FFI; satisfiable on every state (`Rows.exactAnswers_exact`); checked
  by `authzdiff`.
* **`hom : B.OmitsGrants`** — the app's image holds no grant table. Per app.
* **`hc : B.grants.Lawful`** — the grant table's `details` codec round-trips
  (`parse (wire ds) = .ok ds`). From it `SqlBinding.grantReadExact` proves
  the grant read exact (the per-producer theorems take `GrantReadExact`
  itself). The introspection producer does not need it.
* **`hsnap : B.SnapshotExact`** — the app's snapshot decodes to the model's
  slice. Per app. Proved for the contact-landlord example binding (`Authz.Sql.binding`, the
  one `oauth-as` serves at `/mcp`): `Authz.Sql.binding_snapshotExact` (v0.6.3;
  it was FALSE before — an exact answer has no order, and the model's numbers
  wrapped in `Int64`). `OauthAsDemo.mcp_delegatedWrite` is this module's
  `compiledTool_sound` at that binding, resting on `hans` alone.
* **The world's rows are a storable store's image** (`hw`, `hst`, `hinv`) —
  the `Faithful` of the instance: the grant table storable, and the app's data
  holding its schema's invariant (`SqlBinding.Inv`, unique keys); preserved by
  every request (part of the result).
* **The native host interprets the program as the model does** — `connOps`'s
  `conn.transaction` is `Orm.Txn.commitOn` on the database's rows. That is the
  `hans` FFI assumption again, plus serial commits (`BEGIN IMMEDIATE`,
  measured by `authzrace`).
-/

namespace McpAuthz

open Authz Authz.DelegatedWrite Authz.Sql Oauth.AccessToken Oauth.Introspection
open Oauth.ResourceServer (Trust Certified)

/-! ## `run` of a bind — the equations the program's semantics is used through

`Effects.Program.run` is not exposed; its two equations (`run_done`, `run_op`)
are its interface. These follow from them. They belong in formality-effects
beside `interp_bind`, and are stated here only because this module is the first
to need them. -/

section RunLemmas
universe u
variable {σ : Effects.Sig.{u}} {ε : Effects.Footprint σ.Kind}

theorem programRun_bind (M : Effects.Model σ) {α β : Type} (p : Effects.Program σ ε α)
    (f : α → Effects.Program σ ε β) (s : M.State) :
    (p >>= f).run M s = (f (p.run M s).1).run M (p.run M s).2 := by
  rw [Effects.Program.bind_eq]
  induction p generalizing s with
  | done a => rw [Effects.Program.done_bind, Effects.Program.run_done]
  | op o h k ih =>
    rw [Effects.Program.op_bind, Effects.Program.run_op, Effects.Program.run_op]
    exact ih _ _

theorem programRun_map (M : Effects.Model σ) {α β : Type} (f : α → β) (p : Effects.Program σ ε α)
    (s : M.State) : (f <$> p).run M s = (f (p.run M s).1, (p.run M s).2) := by
  rw [Effects.Program.map_eq, ← Effects.Program.bind_eq, programRun_bind]
  exact Effects.Program.run_done M _ _

theorem programRun_pure (M : Effects.Model σ) {α : Type} (a : α) (s : M.State) :
    (pure a : Effects.Program σ ε α).run M s = (a, s) := Effects.Program.run_done M a s

end RunLemmas

variable {A : App}

/-- An abort is the PEP's refusal on the tool's side: `ofTxn` of the model's
result, aborted, is the model's result, refused. -/
theorem ofTxn_aborted {α : Type} (r : Except (Refusal A.Req) α) :
    ofTxn (r.mapError TxnFailure.aborted) = r.mapError ExecError.refused := by
  cases r <;> rfl

/-! ## The PEP program, run, is the database instance -/

/-- **The local producer's program, in the model, is one `write` of the
binding's transaction**: its answer is the SQLite instance's `answer` (through
`ofTxn`) and the world it leaves differs from `w` only in the rows, which are
the instance's `serve`. -/
theorem programExec_run (B : SqlBinding A) (ans : Ndugueo.Effect.Answers) (O : Effects.Outside)
    {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x) {ε : Effects.Footprint A.Kind}
    {α : Type} (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω) :
    (programExec B v body).run (Ndugueo.Effect.model ans O) w =
      (ofTxn ((B.toDatabase ans).answer v body w.rows),
        { w with rows := (B.toDatabase ans).serve v body w.rows }) := by
  rw [programExec_eq]
  exact (Effects.Program.run_op (Ndugueo.Effect.model ans O) _ _ _ w).trans ((Effects.Program.run_done _ _ _).trans rfl)

/-- **The introspection producer's program, in the model**: the clock is the
world's; at an instant the answer is fresh at it is one `write`, the
instance's; otherwise the stale-answer refusal, and the world unchanged. -/
theorem programExecIntrospected_run (B : SqlBinding A) (ans : Ndugueo.Effect.Answers)
    (O : Effects.Outside) {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    (win : AnswerWindow) (i : IntrospectedAccess jwks r dec) {ε : Effects.Footprint A.Kind} {α : Type}
    (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω) :
    (programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w =
      if hf : Fresh win i w.clock then
        (ofTxn ((B.toDatabase ans).answerIntrospected win i w.clock hf body w.rows),
          { w with rows := (B.toDatabase ans).serveIntrospected win i w.clock hf body w.rows })
      else (staleAnswer, w) := by
  have hp : programExecIntrospected B win i body =
      (Effects.Program.op Ndugueo.Effect.Op.now (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
        (fun now => if hf : Fresh win i now then
            Effects.Program.op (Ndugueo.Effect.Op.write (B.txnIntrospected win i now hf body))
              (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
              (fun r => Effects.Program.done (ofTxn (r.mapError Authz.Sql.failureOf)))
          else Effects.Program.done staleAnswer) :
        Ndugueo.Effect.Program pepFootprint (Except (ExecError A) α)) := rfl
  rw [hp]
  refine (Effects.Program.run_op (Ndugueo.Effect.model ans O) _ _ _ w).trans ?_
  show Effects.Program.run (Ndugueo.Effect.model ans O)
    (if hf : Fresh win i w.clock then _ else _ : Ndugueo.Effect.Program pepFootprint _) w = _
  by_cases hf : Fresh win i w.clock
  · rw [dite_eq_left hf, dite_eq_left hf]
    exact (Effects.Program.run_op (Ndugueo.Effect.model ans O) _ _ _ w).trans ((Effects.Program.run_done _ _ _).trans rfl)
  · rw [dite_eq_right hf, dite_eq_right hf]
    exact Effects.Program.run_done (Ndugueo.Effect.model ans O) _ w

/-! ## The sentence, for every certificate -/

section Sentence
variable {dec : DetailsDecoder (List A.Detail)} {t : Trust dec}

/-- **The grant a certificate's producer yields from the store**: the active
row a verified token names (`loadGrant`), or the introspection answer's grant
(`grantOf`). -/
def CertGrant : Certified t → Store A → Grant A.Detail → Prop
  | .verified (x := x) v, s, g => loadGrant s.grants x v.claims = .ok g
  | .introspected i, _, g => grantOf i.claims = .ok g

/-- **The writes are a covered plan under the certificate's grant, or none** —
`SoundWrites` / `SoundWritesIntrospected`, by the certificate's kind. `now` is
the decision instant (introspection's; a verified token's context is its own
`verifiedAt`). -/
def CertSoundWrites (c : Certified t) (now : Nat) (ε : Effects.Footprint A.Kind) (s : Store A)
    (ws : List A.Write) : Prop :=
  match c with
  | .verified v => SoundWrites v ε s ws
  | .introspected i => SoundWritesIntrospected i now ε s.data ws

/-- **Delegated-write soundness on the production path, local producer**, with
the answer: the program answers the model PEP's result and commits exactly its
writes, which are a covered plan or none; a refusal leaves the world equal. -/
theorem programExec_sound (B : SqlBinding A) (ans : Ndugueo.Effect.Answers) (O : Effects.Outside)
    (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hgr : B.GrantReadExact)
    (hsnap : B.SnapshotExact) {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω)
    (s : Store A) (hw : w.rows = B.rowImage s) (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    ((programExec B v body).run (Ndugueo.Effect.model ans O) w).1 =
        (Authz.run v s body).result.mapError ExecError.refused ∧
      ((programExec B v body).run (Ndugueo.Effect.model ans O) w).2 =
        { w with rows := B.rowImage (s.commit (Authz.run v s body).written) } ∧
      SoundWrites v ε s (Authz.run v s body).written ∧
      ((∃ e, (Authz.run v s body).result = .error e) →
        ((programExec B v body).run (Ndugueo.Effect.model ans O) w).2 = w) := by
  have hf : (B.toDatabase ans).Faithful w.rows s := ⟨hw, hst, hinv⟩
  obtain ⟨h1, ⟨h2, _⟩, h3⟩ :=
    SqlBinding.toDatabase_refinesLoaded ans hans hom hgr hsnap _ x ε α v body w.rows s hf
  rw [programExec_run]
  refine ⟨?_, ?_, run_soundWrites v s body, ?_⟩
  · show ofTxn ((B.toDatabase ans).answer v body w.rows) = _
    rw [h1, ofTxn_aborted]
  · show ({ w with rows := (B.toDatabase ans).serve v body w.rows } : Ndugueo.Effect.World O.Ω) = _
    rw [h2]
  · intro he
    show ({ w with rows := (B.toDatabase ans).serve v body w.rows } : Ndugueo.Effect.World O.Ω) = w
    rw [h3 he]

/-- **…introspection producer**: at a fresh instant, the model PEP's result and
writes; at a stale one, the stale-answer refusal and nothing written. -/
theorem programExecIntrospected_sound (B : SqlBinding A) (ans : Ndugueo.Effect.Answers)
    (O : Effects.Outside) (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants)
    (hsnap : B.SnapshotExact) {jwks : Jose.JwkSet} {r : RsIdentity}
    (win : AnswerWindow) (i : IntrospectedAccess jwks r dec) {ε : Effects.Footprint A.Kind} {α : Type}
    (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω) (s : Store A) (hw : w.rows = B.rowImage s)
    (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    (∀ hf : Fresh win i w.clock,
      ((programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w).1 =
          (runIntrospected win i w.clock hf s.data body).result.mapError ExecError.refused ∧
        ((programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w).2 =
          { w with rows := B.rowImage (s.commit (runIntrospected win i w.clock hf s.data body).written) } ∧
        SoundWritesIntrospected i w.clock ε s.data (runIntrospected win i w.clock hf s.data body).written ∧
        ((∃ e, (runIntrospected win i w.clock hf s.data body).result = .error e) →
          ((programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w).2 = w)) ∧
    (¬ Fresh win i w.clock →
      (programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w = (staleAnswer, w)) := by
  refine ⟨fun hf => ?_, fun hn => ?_⟩
  · have hfa : (B.toDatabase ans).Faithful w.rows s := ⟨hw, hst, hinv⟩
    obtain ⟨h1, ⟨h2, _⟩, h3⟩ :=
      SqlBinding.toDatabase_refinesIntrospected ans hans hom hsnap _ r dec ε α win i w.clock hf body w.rows s hfa
    rw [programExecIntrospected_run, dite_eq_left hf]
    refine ⟨?_, ?_, runIntrospected_soundWrites win i w.clock hf s.data body, ?_⟩
    · show ofTxn ((B.toDatabase ans).answerIntrospected win i w.clock hf body w.rows) = _
      rw [h1, ofTxn_aborted]
    · show ({ w with rows := (B.toDatabase ans).serveIntrospected win i w.clock hf body w.rows } :
        Ndugueo.Effect.World O.Ω) = _
      rw [h2]
    · intro he
      show ({ w with rows := (B.toDatabase ans).serveIntrospected win i w.clock hf body w.rows } :
        Ndugueo.Effect.World O.Ω) = w
      rw [h3 he]
  · rw [programExecIntrospected_run, dite_eq_right hn]

/-- **Delegated-write soundness on the production path, for every certificate
the resource server mints** (O-2).

For a caller admitted under any trust (`Certified t`), served by the production
PEP program (`programExecCertified`) in Ndugueo's effect model, from a world
whose rows are a storable store's image: the world afterwards differs only in
its rows, which are the image of the store with `ws` committed — still a
storable store, so the next request is in the theorem's domain too — where
`ws` is a plan the certificate's grant covers, or nothing; and a refused
request (the PEP's refusal, a revoked or mismatched grant, a stale answer)
leaves the world EQUAL. -/
theorem programExecCertified_sound (B : SqlBinding A) (ans : Ndugueo.Effect.Answers)
    (O : Effects.Outside) (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants)
    (hc : B.grants.Lawful) (hsnap : B.SnapshotExact) (c : Certified t)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω)
    (s : Store A) (hw : w.rows = B.rowImage s) (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    ∃ ws : List A.Write,
      ((programExecCertified B c body).run (Ndugueo.Effect.model ans O) w).2 =
          { w with rows := B.rowImage (s.commit ws) } ∧
        (GrantsStorable (s.commit ws).grants ∧ B.Inv (s.commit ws).data) ∧
        CertSoundWrites c w.clock ε s ws ∧
        ((∃ e, ((programExecCertified B c body).run (Ndugueo.Effect.model ans O) w).1 = .error e) →
          ((programExecCertified B c body).run (Ndugueo.Effect.model ans O) w).2 = w) := by
  cases c with
  | @verified x keys v =>
    obtain ⟨h1, h2, h3, h4⟩ := programExec_sound B ans O hans hom (SqlBinding.grantReadExact hc) hsnap v body w s hw hst hinv
    refine ⟨_, h2, ⟨hst, B.inv_applyAll _ _ hinv⟩, h3, ?_⟩
    rintro ⟨e, he⟩
    apply h4
    have he' : ((programExec B v body).run (Ndugueo.Effect.model ans O) w).1 = .error e := he
    rw [h1] at he'
    cases hr : (Authz.run v s body).result with
    | ok a => rw [hr] at he'; cases he'
    | error e' => exact ⟨e', rfl⟩
  | @introspected r keys win i =>
    obtain ⟨hfresh, hstale⟩ := programExecIntrospected_sound (dec := dec) B ans O hans hom hsnap win i body w s hw hst hinv
    by_cases hf : Fresh win i w.clock
    · obtain ⟨h1, h2, h3, h4⟩ := hfresh hf
      refine ⟨_, h2, ⟨hst, B.inv_applyAll _ _ hinv⟩, h3, ?_⟩
      rintro ⟨e, he⟩
      apply h4
      have he' : ((programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w).1 = .error e := he
      rw [h1] at he'
      cases hr : (runIntrospected win i w.clock hf s.data body).result with
      | ok a => rw [hr] at he'; cases he'
      | error e' => exact ⟨e', rfl⟩
    · have hs := hstale hf
      refine ⟨[], ?_, ⟨hst, B.inv_applyAll _ _ hinv⟩, Or.inl rfl, fun _ => ?_⟩
      · show ((programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w).2 = _
        rw [hs]
        show w = { w with rows := B.rowImage s }
        rw [← hw]
      · show ((programExecIntrospected B win i body).run (Ndugueo.Effect.model ans O) w).2 = w
        rw [hs]

/-- **Delegated-write soundness for the PEP a protected route mints, for the
request at `now`** (`programExecCertifiedFor`: the PEP of
`McpAuthz.bindingExecAdmittedFor`). A certificate checked for this request
(`CheckedSince now`) is served by `programExecCertified`, so the theorem above
is the one; one checked before it is refused with no operation, so the world is
EQUAL and the writes are none. Either way the conclusion of
`programExecCertified_sound` holds — for EVERY `now`, which the route's
dispatcher is free to choose. -/
theorem programExecCertifiedFor_sound (B : SqlBinding A) (ans : Ndugueo.Effect.Answers)
    (O : Effects.Outside) (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants)
    (hc : B.grants.Lawful) (hsnap : B.SnapshotExact) (reqNow : Nat) (c : Oauth.ResourceServer.Certified t)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω)
    (s : Store A) (hw : w.rows = B.rowImage s) (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    ∃ ws : List A.Write,
      ((programExecCertifiedFor B reqNow c body).run (Ndugueo.Effect.model ans O) w).2 =
          { w with rows := B.rowImage (s.commit ws) } ∧
        (GrantsStorable (s.commit ws).grants ∧ B.Inv (s.commit ws).data) ∧
        CertSoundWrites c w.clock ε s ws ∧
        ((∃ e, ((programExecCertifiedFor B reqNow c body).run (Ndugueo.Effect.model ans O) w).1 = .error e) →
          ((programExecCertifiedFor B reqNow c body).run (Ndugueo.Effect.model ans O) w).2 = w) := by
  by_cases hck : c.CheckedSince reqNow
  · have e : programExecCertifiedFor B reqNow c body = programExecCertified B c body :=
      execCertifiedAt_since _ _ hck body
    rw [e]
    exact programExecCertified_sound B ans O hans hom hc hsnap c body w s hw hst hinv
  · have e : programExecCertifiedFor B reqNow c body = pure staleAuthority :=
      execCertifiedAt_stale _ _ hck body
    have hrun : ((programExecCertifiedFor B reqNow c body).run (Ndugueo.Effect.model ans O) w) =
        (staleAuthority, w) := by
      rw [e]; exact programRun_pure (Ndugueo.Effect.model ans O) _ w
    refine ⟨[], ?_, ⟨hst, B.inv_applyAll _ _ hinv⟩, ?_, fun _ => ?_⟩
    · rw [hrun]
      show w = { w with rows := B.rowImage s }
      rw [← hw]
    · cases c <;> exact Or.inl rfl
    · rw [hrun]

/-- **The writes touch only what the grantor may touch** — the sentence's
grantor clause, spelled out for every certificate: there is ONE grant, the one
the certificate's producer yields from the store (the active row the token
names, or the AS's answer), whose account is the token's subject; and every
`(action, resource)` every committed write performs is one the app's policy
lets that grant's grantor — the consenting identity the AS recorded — perform,
across the permitted call that wrote it. (The account is below `2^63` by its
type, `Grant.tenant_lt`: the AS lane's bound.) -/
theorem programExecCertified_grantorOnly (B : SqlBinding A) (ans : Ndugueo.Effect.Answers)
    (O : Effects.Outside) (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants)
    (hc : B.grants.Lawful) (hsnap : B.SnapshotExact) (c : Certified t)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) (w : Ndugueo.Effect.World O.Ω)
    (s : Store A) (hw : w.rows = B.rowImage s) (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    ∃ ws : List A.Write,
      ((programExecCertified B c body).run (Ndugueo.Effect.model ans O) w).2 =
          { w with rows := B.rowImage (s.commit ws) } ∧
        (ws = [] ∨ ∃ g, CertGrant c s g ∧ tenantSubject g.tenant = c.principal.subject ∧
          ∀ wr ∈ ws, ∀ res ∈ A.policy.touches wr, ∃ (pre ws₁ : List A.Write), wr ∈ ws₁ ∧
            A.policy.May g.grantor res.1 res.2 (A.applyAll s.data pre)
              (A.applyAll (A.applyAll s.data pre) ws₁)) := by
  obtain ⟨ws, hrun, _, hsw, _⟩ :=
    programExecCertified_sound B ans O hans hom hc hsnap c body w s hw hst hinv
  refine ⟨ws, hrun, ?_⟩
  cases c with
  | verified v =>
    rcases hsw with h | ⟨g, hg, p⟩
    · exact .inl h
    · obtain ⟨_, _, _, _, _, _, ht, _⟩ := loadGrant_ok hg
      exact .inr ⟨g, hg, ht, p.grantor_only⟩
  | introspected i =>
    rcases hsw with h | ⟨g, hg, p⟩
    · exact .inl h
    · exact .inr ⟨g, hg, (grantOf_ok hg).2.1, p.grantor_only⟩

end Sentence

/-! ## The MCP profile (O-6): through a protected server's tools and its dispatcher -/

section Mcp
open Mcp
variable {dec : DetailsDecoder (List A.Detail)} {t : Trust dec}

/-- The PEP a protected MCP server is compiled against, for a certified caller. -/
abbrev certExec (B : SqlBinding A) (reqNow : Nat) (c : Certified t) : ExecProgram A :=
  programExecCertifiedFor B reqNow c

/-- **Through any tool of a protected MCP server** — every tool the server
compiled against the certificate's PEP (`ProtectedServer.serverWith`), every
input and every call: the tool either asks first and changes nothing, or its
world afterwards is the production PEP's on some body, so `ws` is a covered
plan or nothing and a refusal leaves the world equal. -/
theorem compiledTool_sound (B : SqlBinding A) (ans : Ndugueo.Effect.Answers) (O : Effects.Outside)
    (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hc : B.grants.Lawful)
    (hsnap : B.SnapshotExact) (reqNow : Nat) (c : Certified t) (p : ProtectedServer A) (scopes : Oauth.ScopeSet)
    (tool : Tool (Ndugueo.Effect.Program pepFootprint))
    (htool : tool ∈ (p.toolSet (certExec B reqNow c) scopes).tools) (i : tool.In)
    (call : Call (Ndugueo.Effect.Program pepFootprint)) (w : Ndugueo.Effect.World O.Ω)
    (s : Store A) (hw : w.rows = B.rowImage s) (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    ((tool.handler i call).run (Ndugueo.Effect.model ans O) w).2 = w ∨
      ∃ (ε : Effects.Footprint A.Kind) (ws : List A.Write),
        ((tool.handler i call).run (Ndugueo.Effect.model ans O) w).2 =
            { w with rows := B.rowImage (s.commit ws) } ∧
          (GrantsStorable (s.commit ws).grants ∧ B.Inv (s.commit ws).data) ∧ CertSoundWrites c w.clock ε s ws := by
  obtain ⟨tt, -, rfl⟩ := (p.mem_toolSet (certExec B reqNow c) scopes tool).mp htool
  rcases compile_actsOnlyThroughPep (certExec B reqNow c) tt i call with ⟨ir, h⟩ | ⟨ε, body, h⟩
  · left
    rw [h]
    exact congrArg Prod.snd (programRun_pure (Ndugueo.Effect.model ans O) _ w)
  · right
    obtain ⟨ws, h1, h2, h3, _⟩ := programExecCertifiedFor_sound B ans O hans hom hc hsnap reqNow c body w s hw hst hinv
    refine ⟨ε, ws, ?_, h2, h3⟩
    rw [h]
    exact (congrArg Prod.snd (programRun_map (Ndugueo.Effect.model ans O) _ _ w)).trans h1

/-- **Through the MCP dispatcher, for EVERY request** — whatever request the
protected server's dispatcher (`Mcp.serve`) is handed — a `tools/call` that
reaches a tool, one refused or malformed on the way, a listing, a method the
server does not serve: the world after serving it is the world before, or
the production PEP's on some body, so `ws` is a plan the certificate's grant
covers, or nothing. A request runs at most one handler, and only one of the
server's own (`Mcp.serve_every`, `Mcp.OneHandler`); a protected server's
handlers are its compiled tools and nothing else
(`ProtectedServer.serverWith_noHandlers`), each of which `compiledTool_sound`
covers. -/
theorem serve_sound (B : SqlBinding A) (ans : Ndugueo.Effect.Answers) (O : Effects.Outside)
    (hans : ∀ db : Orm.Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hc : B.grants.Lawful)
    (hsnap : B.SnapshotExact) (reqNow : Nat) (c : Certified t) (p : ProtectedServer A) (scopes : Oauth.ScopeSet)
    (sealer : Option StateSeal) (now : Nat)
    (fresh : (p.serverWith (certExec B reqNow c) scopes sealer).Fresh)
    (scope : Scope (Ndugueo.Effect.Program pepFootprint)) (req : Request)
    (w : Ndugueo.Effect.World O.Ω) (s : Store A) (hw : w.rows = B.rowImage s)
    (hst : GrantsStorable s.grants) (hinv : B.Inv s.data) :
    ((serve (p.serverWith (certExec B reqNow c) scopes sealer) now fresh scope req).run
        (Ndugueo.Effect.model ans O) w).2 = w ∨
      ∃ (ε : Effects.Footprint A.Kind) (ws : List A.Write),
        ((serve (p.serverWith (certExec B reqNow c) scopes sealer) now fresh scope req).run
            (Ndugueo.Effect.model ans O) w).2 = { w with rows := B.rowImage (s.commit ws) } ∧
          (GrantsStorable (s.commit ws).grants ∧ B.Inv (s.commit ws).data) ∧ CertSoundWrites c w.clock ε s ws := by
  refine serve_every
    (fun _ x => (x.run (Ndugueo.Effect.model ans O) w).2 = w ∨
      ∃ (ε : Effects.Footprint A.Kind) (ws : List A.Write),
        (x.run (Ndugueo.Effect.model ans O) w).2 = { w with rows := B.rowImage (s.commit ws) } ∧
          (GrantsStorable (s.commit ws).grants ∧ B.Inv (s.commit ws).data) ∧ CertSoundWrites c w.clock ε s ws)
    (fun _ a => .inl (congrArg Prod.snd (programRun_pure (Ndugueo.Effect.model ans O) a w)))
    (fun _ _ f x hx => by
      rw [show ((f <$> x).run (Ndugueo.Effect.model ans O) w).2 =
          (x.run (Ndugueo.Effect.model ans O) w).2 from
        congrArg Prod.snd (programRun_map (Ndugueo.Effect.model ans O) f x w)]
      exact hx)
    _ ?_ now fresh scope req
  exact Server.Every.ofTools rfl rfl rfl fun ts h tool ht i call => by
    obtain rfl := Option.some.inj h
    exact compiledTool_sound B ans O hans hom hc hsnap reqNow c p scopes tool ht i call w s hw hst hinv

end Mcp

end McpAuthz
