-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Introspected
public import Authz.Store

public section
@[expose] section

/-!
# `Authz.DelegatedWrite` — delegated-write soundness, stated ONCE for every app

> The rows the database commits for any request to a token-protected operation
> are exactly the writes of a plan whose footprint the grant covers, each
> write's need held, filters and budgets satisfied against live data, touching
> only the grantor's resources; a refused request commits nothing.

K1 proved the model half over a MODEL store (`run_trace`, `run_admitted`,
`run_error_written`); the SQL package proved the database half for the SQL
binding relative to `Faithful` (`txnLoaded_rows`). Nothing stated the two as ONE
sentence a reader can audit and an app can be checked against. This module is
that sentence. It is the STATEMENT, the proof of everything that composes from
existing theorems, and the list of what does not (the package notes, "Delegated-write
soundness: what is and is not proved").

## The three layers of the sentence

1. **`Plan`** — what "a plan whose footprint the grant covers, each write's
   need held, … touching only the grantor's resources" IS: the footprint
   pre-check passed (`Plan.footprint`) and the writes are a `Trace` of
   `Permitted` calls — each of a kind in the footprint, its need held, its
   denotation, its writes admitted for the grantor, each decided at the tables
   the writes before it produced (`Plan.need_held`, `Plan.admitted`,
   `Plan.grantor_only`). Budgets and filters are `Covered`, a `.detail`
   need, decided live at every call, so they are inside `Plan.need_held`;
   an app's budget as a stated invariant is `Plan.preserves`.
2. **`Database A B`** — what "the rows the database commits" is, abstractly,
   for the store binding `B`: a type of database states, a relation `Faithful`
   to the model store, and `exec`, what `B`'s transactions do to a state. The
   state a request leaves (`serve`, `serveIntrospected`, one per producer of
   the grant) is DERIVED — the state `B`'s own transaction leaves — so it is
   the state the PEP's one write commits (`Database.execLoaded_eq`), not a free
   field. Abstract because this package is C-free by design (a protocol package
   runs on a Worker): it names no SQL. The SQL package's `SqlBinding` is meant
   to be one instance; `Database.Refines` is the claim an instance owes, and
   the law `B` has relative to it.
3. **`DelegatedWriteSound D`** — the sentence, over `D`.

## Why the headline is `Refines` plus the model half, and no more

The model half holds for EVERY app (`run_soundWrites`, from `run_trace`): it is
proved here once. The database half cannot be proved in a package that names no
database; it is the one obligation an instance carries: `Refines` — the
binding's transaction answers the model's result, the database state it leaves
is faithful to the model store with the plan's writes committed, and a refused
request leaves the state EQUAL to what it was. The SQL
instance owes it; what exists toward it, and what is missing, is the gap list in
the package notes.

## What the statement rests on (each is a hypothesis, never an axiom)

* **The token** — `VerifiedAccess jwks x` (a signature verified, by OpenSSL's
  RS256 verifier, the one named axiom pair of the native check), or, on the
  introspection producer, `IntrospectedAccess` plus `Fresh` and — for
  revocation's bound — `AsTruthful`. A request without a certificate is not in
  the statement's domain: there is nothing to quantify over.
* **`Database.Faithful`** — the database's rows ARE the model store the PEP was
  proved about. Not provable (the database is outside the logic); backed by a
  differential test (`authzdiff`) for SQLite.
* **`Database.Refines`** — each app's binding claim: its SQL (or other store
  program) does to the rows what the model does to the store.
* **Serial commits** — that two requests do not interleave within the model's
  one-state view. Inside `Refines`: `serve` is ONE atomic step on the whole
  database state. SQLite's `BEGIN IMMEDIATE` provides it (measured by
  `authzrace`, not proved).
* **The app's own declarations** — its `Covered`, `denote`, `policy`: the
  theorem is about the policy the app chose, whatever it is (see "touching only
  the grantor's resources" in the package notes for what that means for shared rows).

TheoDD-comment-required: not worth a theorem — this module's content IS
theorems; the "bug" this issue closes is a missing statement, not a defect.
-/

namespace Authz.DelegatedWrite

open Oauth.AccessToken Oauth.Introspection Effects

section Model
variable {A : App}

/-- **A plan the grant covers**: the writes `ws`, from tables `d`, under grant
`g` in context `ctx`, for an operation whose footprint is `ε`. -/
structure Plan (g : Grant A.Detail) (ctx : Ctx) (ε : Footprint A.Kind) (d : A.Data)
    (ws : List A.Write) : Prop where
  /-- Every scope the footprint needs is held (under the app's hierarchy): the
  pre-check `missing` is empty. -/
  footprint : (missing g ε).toList = []
  /-- The writes are permitted calls, one after another, each at the tables the
  previous writes produced. -/
  trace : Trace g ctx ε d ws

namespace Plan
variable {g : Grant A.Detail} {ctx : Ctx} {ε : Footprint A.Kind} {d : A.Data} {ws : List A.Write}

/-- The empty plan: nothing written under a held footprint. -/
theorem nil (h : (missing g ε).toList = []) : Plan g ctx ε d [] := ⟨h, .nil d⟩

/-- **Every write belongs to a permitted call** of a kind in the footprint, at
the tables the writes before it produced. -/
theorem permitted (p : Plan g ctx ε d ws) : ∀ w ∈ ws,
    ∃ (pre ws₁ : List A.Write) (e : A.Eff g) (r : A.Ret e), A.kind e ∈ ε ∧
      Permitted g ctx (A.applyAll d pre) e r ws₁ ∧ w ∈ ws₁ :=
  p.trace.mem

/-- **Each write's need is held**: the scope under the hierarchy, or — for a
`.detail` need, which is where filters and budgets live — the app's `Covered`,
decided against the LIVE tables at that call. -/
theorem need_held (p : Plan g ctx ε d ws) : ∀ w ∈ ws,
    ∃ (pre : List A.Write) (e : A.Eff g), A.kind e ∈ ε ∧ NeedHeld g ctx (A.applyAll d pre) e := by
  intro w hw
  obtain ⟨pre, _, e, _, hk, ⟨hn, _, _⟩, _⟩ := p.permitted w hw
  exact ⟨pre, e, hk, hn⟩

/-- **Each write's call is admitted for the grantor** — the consenting identity
the grant row records. -/
theorem admitted (p : Plan g ctx ε d ws) : ∀ w ∈ ws,
    ∃ (pre ws₁ : List A.Write), w ∈ ws₁ ∧ Admitted g (A.applyAll d pre) ws₁ := by
  intro w hw
  obtain ⟨pre, ws₁, _, _, _, ⟨_, _, ho⟩, hw₁⟩ := p.permitted w hw
  exact ⟨pre, ws₁, hw₁, ho⟩

/-- **Touching only the grantor's resources**, as the app's policy defines them:
every `(action, resource)` a write performs is one the policy lets the grantor
perform, across the call that wrote it. -/
theorem grantor_only (p : Plan g ctx ε d ws) : ∀ w ∈ ws, ∀ r ∈ A.policy.touches w,
    ∃ (pre ws₁ : List A.Write), w ∈ ws₁ ∧
      A.policy.May g.grantor r.1 r.2 (A.applyAll d pre) (A.applyAll (A.applyAll d pre) ws₁) := by
  intro w hw r hr
  obtain ⟨pre, ws₁, hw₁, ho⟩ := p.admitted w hw
  exact ⟨pre, ws₁, hw₁, ho w hw₁ r hr⟩

/-- **A budget, as an invariant**: an app that proves every permitted call keeps
its invariant (`used < max`, a ledger within its cap) gets it for every plan. -/
theorem preserves (p : Plan g ctx ε d ws) (Inv : A.Data → Prop)
    (hstep : ∀ d (e : A.Eff g) r ws, A.kind e ∈ ε → Permitted g ctx d e r ws → Inv d →
      Inv (A.applyAll d ws)) :
    Inv d → Inv (A.applyAll d ws) :=
  Trace.preserves Inv hstep p.trace

end Plan

/-- **The writes committed for a request are a covered plan, or none**: under
the local producer, the loaded grant row is the plan's grant. -/
def SoundWrites {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (ε : Footprint A.Kind) (s : Store A) (ws : List A.Write) : Prop :=
  ws = [] ∨ ∃ g, loadGrant s.grants x v.claims = .ok g ∧ Plan g (ctxOf x v.verifiedAt) ε s.data ws

/-- The same, under the introspection producer: the ANSWER's grant is the plan's. -/
def SoundWritesIntrospected {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    (i : IntrospectedAccess jwks r dec) (now : Nat) (ε : Footprint A.Kind) (d : A.Data)
    (ws : List A.Write) : Prop :=
  ws = [] ∨ ∃ g, grantOf i.claims = .ok g ∧ Plan g (ctxOf r.expected now) ε d ws

/-- **The model half, for every app** (local producer): the writes `run`
commits are no writes, or a covered plan under the grant the token's row loads.
`run_trace`, restated as the sentence's clause. -/
theorem run_soundWrites {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α) :
    SoundWrites v ε s (run v s body).written := by
  rcases run_trace v s body with h | ⟨g, hg, hm, t⟩
  · exact .inl h
  · exact .inr ⟨g, hg, ⟨hm, t⟩⟩

/-- **The model half under introspection**: `runIntrospected_trace`, restated. -/
theorem runIntrospected_soundWrites {jwks : Jose.JwkSet} {r : RsIdentity}
    {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now)
    (d : A.Data) (body : Body A ε α) :
    SoundWritesIntrospected i now ε d (runIntrospected w i now hf d body).written := by
  rcases runIntrospected_trace w i now hf d body with h | ⟨g, hg, hm, t⟩
  · exact .inl h
  · exact .inr ⟨g, hg, ⟨hm, t⟩⟩

/-- **Soundness of a runner at the grant level** — the property a runner (a
PEP implementation) has when everything it commits is no writes, or a covered
plan, and a refused run commits nothing. The `Formality.Spec`s in
`Authz.DelegatedWriteTeeth` are over this; it is stated below the certificates
(a `Grant`, a context, tables) because a certificate has no constructor a test
may call. -/
def PlanSound {ε : Footprint A.Kind} {α : Type}
    (r : (g : Grant A.Detail) → Ctx → A.Data → Prog A ε g α → Outcome A α) : Prop :=
  ∀ g ctx d body,
    ((r g ctx d body).written = [] ∨ Plan g ctx ε d (r g ctx d body).written) ∧
    ((r g ctx d body).result.isOk = false → (r g ctx d body).written = [])

/-- **A refused `runUnder` writes nothing** (all or nothing). -/
theorem runUnder_error_written {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (d : A.Data) (body : Prog A ε g α) :
    (runUnder g ctx d body).result.isOk = false → (runUnder g ctx d body).written = [] := by
  unfold runUnder
  split
  · unfold outcomeOf; split
    · intro h; cases h
    · intro _; rfl
  · intro _; rfl

/-- **What `runUnder` commits is no writes, or a covered plan.** -/
theorem runUnder_plan {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (d : A.Data) (body : Prog A ε g α) :
    (runUnder g ctx d body).written = [] ∨ Plan g ctx ε d (runUnder g ctx d body).written := by
  by_cases hm : (missing g ε).toList = []
  · rw [runUnder_held g ctx d body hm]
    unfold outcomeOf
    split
    · rename_i a ws h
      exact .inr ⟨hm, interp_trace g ctx body d a ws h⟩
    · exact .inl rfl
  · have : runUnder g ctx d body = ⟨.error (.scope (missing g ε)), []⟩ := by simp [runUnder, hm]
    rw [this]
    exact .inl rfl

/-- The PEP's runner is plan-sound, for every app.

Each clause is closed by its own lemma, with `trivial` as the fallback only so
that `tool/mutations.sh`'s DW2/DW3 (which weaken `PlanSound`) reach the
`Formality.Spec`s' `rejects` fields — the check that the property has teeth —
instead of dying here. -/
theorem planSound_runUnder {ε : Footprint A.Kind} {α : Type} :
    PlanSound (A := A) (ε := ε) (α := α) fun g ctx d body => runUnder g ctx d body := by
  intro g ctx d body
  refine ⟨?_, ?_⟩
  · first | exact runUnder_plan g ctx d body | trivial
  · first | exact runUnder_error_written g ctx d body | trivial

end Model

/-! ## The database, abstractly

A database is the SEMANTICS of a store binding: it says what the binding's
transactions do to its states (`exec`), and `serve` — the state a request
leaves — is DERIVED from it as the state the binding's own transaction leaves.
So a database cannot have a `serve` that is not its binding's transaction: the
statement about `serve` below is a statement about what the PEP's one write
(`McpAuthz.execLoaded`: `ops.write (B.txnLoaded v body)`) commits, once
`ops.write` is `D.write` (`execLoaded_eq`). -/

/-- **A database serving app `A`'s token-protected operations, for the store
binding `B`, abstractly.**

`Faithful db s` is the stated assumption: the rows of `db` ARE the model store
`s` — the grant table and the app's tables — the store the PEP's theorems are
about. `exec t db` is what running the binding's transaction `t` on the state
`db` does: its answer (a value, the body's abort, or a storage failure) and the
state it leaves — one atomic step, all or nothing.

There is no `Db`-level notion of "a write" here: the sentence says what the
rows after the request are, not how they were produced. How they are produced
(SQL statements, a Worker's store) is the instance's, and is owed through
`Refines`. -/
structure Database (A : App) (B : StoreBinding A) where
  /-- The database's states: its rows. -/
  Db : Type
  /-- **`Faithful`** — the rows are the model store. A hypothesis in every
  statement below; backed by a differential test, never provable. -/
  Faithful : Db → Store A → Prop
  /-- **The binding's transactions, interpreted**: the answer, and the state
  left. -/
  exec : {ε α : Type} → B.Tx ε α → Db → Except (TxnFailure ε) α × Db

namespace Database
variable {A : App} {B : StoreBinding A}

/-- **The transaction as a host operation**: `exec` in the state monad over the
database's states — the `write` of a host whose store is `D`. -/
def write (D : Database A B) {ε α : Type} (t : B.Tx ε α) : StateM D.Db (Except (TxnFailure ε) α) :=
  fun db => D.exec t db

/-- **The state after serving a request, local producer** — DERIVED: the state
the binding's `txnLoaded` leaves. Not a field, so not free. -/
def serve (D : Database A B) {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) : D.Db :=
  (D.exec (B.txnLoaded v body) db).2

/-- **The answer a request gets, local producer**: the answer of the same
transaction. -/
def answer (D : Database A B) {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) : Except (TxnFailure (Refusal A.Req)) α :=
  (D.exec (B.txnLoaded v body) db).1

/-- **The state after serving a request, introspection producer** — the state
the binding's `txnIntrospected` leaves. -/
def serveIntrospected (D : Database A B) {jwks : Jose.JwkSet} {r : RsIdentity}
    {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now)
    (body : Body A ε α) (db : D.Db) : D.Db :=
  (D.exec (B.txnIntrospected w i now hf body) db).2

/-- The answer, introspection producer. -/
def answerIntrospected (D : Database A B) {jwks : Jose.JwkSet} {r : RsIdentity}
    {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now)
    (body : Body A ε α) (db : D.Db) : Except (TxnFailure (Refusal A.Req)) α :=
  (D.exec (B.txnIntrospected w i now hf body) db).1

/-- **G2, closed at the store: what the PEP's one write commits IS `serve`.**
The PEP over a binding performs exactly `ops.write (B.txnLoaded v body)`
(`McpAuthz.execLoaded_eq`); on a host whose `write` is `D.write`, that write
answers `D.answer` and leaves `D.serve` — so every theorem about `serve` below
(`RefinesLoaded`, `DelegatedWriteSound`) is about what the PEP commits, not
about a field an instance could fill with something else. A `serve` that
ignored the binding's transaction (tool/mutations.sh DW4) breaks this. -/
theorem execLoaded_eq (D : Database A B) {jwks : Jose.JwkSet} {x : Expected}
    {ε : Footprint A.Kind} {α : Type} (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) :
    D.write (B.txnLoaded v body) db = (D.answer v body db, D.serve v body db) := rfl

/-- The same, introspection producer. -/
theorem execIntrospected_eq (D : Database A B) {jwks : Jose.JwkSet} {r : RsIdentity}
    {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now)
    (body : Body A ε α) (db : D.Db) :
    D.write (B.txnIntrospected w i now hf body) db =
      (D.answerIntrospected w i now hf body db, D.serveIntrospected w i now hf body db) := rfl

/-- **The law a store binding has, relative to a database: local producer.**
Executing the binding's `txnLoaded` on a state faithful to the model store `s`
(1) answers the model PEP's result, a refusal as the body's abort — never a
storage failure; (2) leaves a state faithful to `s` with exactly the model's
writes committed (`run`); (3) on a refusal leaves the state EQUAL — not merely
faithful to the same store. -/
def RefinesLoaded (D : Database A B) : Prop :=
  ∀ (jwks : Jose.JwkSet) (x : Expected) (ε : Footprint A.Kind) (α : Type)
    (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) (s : Store A),
    D.Faithful db s →
      D.answer v body db = (run v s body).result.mapError .aborted ∧
      D.Faithful (D.serve v body db) (s.commit (run v s body).written) ∧
      ((∃ e, (run v s body).result = .error e) → D.serve v body db = db)

/-- **The law, introspection producer.** The tables are the RS's own
(`d := s.data`); the grant is the answer's. -/
def RefinesIntrospected (D : Database A B) : Prop :=
  ∀ (jwks : Jose.JwkSet) (r : RsIdentity) (dec : DetailsDecoder (List A.Detail))
    (ε : Footprint A.Kind) (α : Type) (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hf : Fresh w i now) (body : Body A ε α) (db : D.Db) (s : Store A),
    D.Faithful db s →
      D.answerIntrospected w i now hf body db =
        (runIntrospected w i now hf s.data body).result.mapError .aborted ∧
      D.Faithful (D.serveIntrospected w i now hf body db)
        (s.commit (runIntrospected w i now hf s.data body).written) ∧
      ((∃ e, (runIntrospected w i now hf s.data body).result = .error e) →
        D.serveIntrospected w i now hf body db = db)

/-- **The PEP's one write, against the model** — G2's statement for a lawful
database: from a state faithful to `s`, the write the PEP performs answers the
model's result and leaves a state faithful to the model's commit. This is what
a caller composes with `McpAuthz.execLoaded_eq` to say "the real ops commit what
`modelExec` commits". -/
theorem write_refinesLoaded (D : Database A B) (h : D.RefinesLoaded) {jwks : Jose.JwkSet}
    {x : Expected} {ε : Footprint A.Kind} {α : Type} (v : VerifiedAccess jwks x) (body : Body A ε α)
    (db : D.Db) (s : Store A) (hf : D.Faithful db s) :
    (D.write (B.txnLoaded v body) db).1 = (run v s body).result.mapError .aborted ∧
      D.Faithful (D.write (B.txnLoaded v body) db).2 (s.commit (run v s body).written) := by
  rw [execLoaded_eq]
  obtain ⟨h1, h2, _⟩ := h jwks x ε α v body db s hf
  exact ⟨h1, h2⟩

/-- The same, introspection producer. -/
theorem write_refinesIntrospected (D : Database A B) (h : D.RefinesIntrospected)
    {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hf : Fresh w i now) (body : Body A ε α) (db : D.Db) (s : Store A)
    (hfa : D.Faithful db s) :
    (D.write (B.txnIntrospected w i now hf body) db).1 =
        (runIntrospected w i now hf s.data body).result.mapError .aborted ∧
      D.Faithful (D.write (B.txnIntrospected w i now hf body) db).2
        (s.commit (runIntrospected w i now hf s.data body).written) := by
  rw [execIntrospected_eq]
  obtain ⟨h1, h2, _⟩ := h jwks r dec ε α w i now hf body db s hfa
  exact ⟨h1, h2⟩

end Database

/-! ## The sentence -/

variable {A : App} {B : StoreBinding A}

/-- **Delegated-write soundness, local producer, for the database `D`.**

For every verified token and every operation, from every database faithful to
a model store `s`:

1. **the rows committed are exactly the model's writes** — the database after
   serving is faithful to `s` with `(run v s body).written` committed;
2. **those writes are a covered plan, or none** — under the grant the token's
   row loads, the footprint held, each write a permitted call (need held,
   `Covered` decided live, admitted for the grantor), `SoundWrites`;
3. **a refused request commits nothing** — the rows are unchanged.

The grant table is not among what a write changes (`Store.commit_grants`), so a
request cannot widen its own grant. -/
def DelegatedWriteSound (D : Database A B) : Prop :=
  ∀ (jwks : Jose.JwkSet) (x : Expected) (ε : Footprint A.Kind) (α : Type)
    (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) (s : Store A),
    D.Faithful db s →
      D.Faithful (D.serve v body db) (s.commit (run v s body).written) ∧
      SoundWrites v ε s (run v s body).written ∧
      ((∃ e, (run v s body).result = .error e) → D.serve v body db = db)

/-- **The same, introspection producer** (the grant is the AS's fresh answer). -/
def DelegatedWriteSoundIntrospected (D : Database A B) : Prop :=
  ∀ (jwks : Jose.JwkSet) (r : RsIdentity) (dec : DetailsDecoder (List A.Detail))
    (ε : Footprint A.Kind) (α : Type) (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hf : Fresh w i now) (body : Body A ε α) (db : D.Db) (s : Store A),
    D.Faithful db s →
      D.Faithful (D.serveIntrospected w i now hf body db)
        (s.commit (runIntrospected w i now hf s.data body).written) ∧
      SoundWritesIntrospected i now ε s.data (runIntrospected w i now hf s.data body).written ∧
      ((∃ e, (runIntrospected w i now hf s.data body).result = .error e) →
        D.serveIntrospected w i now hf body db = db)

/-- **The composition**: an instance that owes `RefinesLoaded` has the sentence,
for every app — the model half is proved here once (`run_soundWrites`). -/
theorem delegatedWriteSound (D : Database A B) (h : D.RefinesLoaded) : DelegatedWriteSound D := by
  intro jwks x ε α v body db s hf
  obtain ⟨_, h1, h3⟩ := h jwks x ε α v body db s hf
  exact ⟨h1, run_soundWrites v s body, h3⟩

theorem delegatedWriteSoundIntrospected (D : Database A B) (h : D.RefinesIntrospected) :
    DelegatedWriteSoundIntrospected D := by
  intro jwks r dec ε α w i now hf body db s hfa
  obtain ⟨_, h1, h3⟩ := h jwks r dec ε α w i now hf body db s hfa
  exact ⟨h1, runIntrospected_soundWrites w i now hf s.data body, h3⟩

/-- **A refused request commits nothing** — the model half: no write, and the
store is unchanged. -/
theorem refused_commits_nothing {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α)
    (h : ∃ e, (run v s body).result = .error e) :
    (run v s body).written = [] ∧ s.commit (run v s body).written = s := by
  obtain ⟨e, he⟩ := h
  have hw := run_error_written v s body he
  refine ⟨hw, ?_⟩
  rw [hw]
  rfl

/-! ## The model is a database — the statement is satisfiable

The store ITSELF is a binding and a database. A model transaction is a function
of the snapshot to an answer and the writes it decided (`ModelTx`); the model
binding's producers are `run` and `runIntrospected`; the model database's rows
are the model store (`Faithful` is equality) and `exec` commits a transaction's
writes when it answers a value and nothing when it aborts. It owes `Refines`
and discharges it, so the sentence's hypotheses have an inhabitant for every
app (the abstract interface is not vacuous), and the model-store corollary of
the headline, for every app, is `delegatedWriteSound` at it. -/

/-- **A model transaction**: from the store it runs against, the answer and the
writes it decided. -/
abbrev ModelTx (A : App) (ε α : Type) : Type := Store A → Except ε α × List A.Write

/-- **The model store as a binding**: its producers are the model PEP. -/
def modelBinding (A : App) : StoreBinding A where
  Tx := ModelTx A
  txnLoaded v body s := let o := run v s body; (o.result, o.written)
  txnIntrospected w i now hf body s :=
    let o := runIntrospected w i now hf s.data body; (o.result, o.written)

/-- **A model transaction, executed**: all or nothing — the writes are
committed when the transaction answers a value, none when it aborts. -/
def ModelTx.exec {A : App} {ε α : Type} (t : ModelTx A ε α) (db : Store A) :
    Except (TxnFailure ε) α × Store A :=
  match t db with
  | (.ok a, ws) => (.ok a, db.commit ws)
  | (.error e, _) => (.error (.aborted e), db)

/-- **The model store as a database** for its binding. -/
def modelDatabase (A : App) : Database A (modelBinding A) where
  Db := Store A
  Faithful db s := db = s
  exec t db := ModelTx.exec t db

/-- `exec` of a model transaction whose aborts write nothing: the answer is its
own (an abort as `.aborted`) and the state is the commit of its writes. -/
theorem modelDatabase_exec {ε α : Type} (t : ModelTx A ε α) (db : Store A)
    (h : ∀ e, (t db).1 = .error e → (t db).2 = []) :
    (modelDatabase A).exec t db = ((t db).1.mapError .aborted, db.commit (t db).2) := by
  show ModelTx.exec t db = _
  unfold ModelTx.exec
  rcases ht : t db with ⟨r, ws⟩
  rw [ht] at h
  cases r with
  | ok a => rfl
  | error e =>
    have hw : ws = [] := h e rfl
    subst hw
    rfl

theorem modelDatabase_refinesLoaded : (modelDatabase A).RefinesLoaded := by
  intro jwks x ε α v body db s hf
  have hf' : db = s := hf
  subst hf'
  have he := modelDatabase_exec (A := A) ((modelBinding A).txnLoaded v body) db
    (fun e h => run_error_written v db body h)
  refine ⟨congrArg Prod.fst he, congrArg Prod.snd he, fun h => ?_⟩
  show ((modelDatabase A).exec ((modelBinding A).txnLoaded v body) db).2 = db
  rw [he]
  exact (refused_commits_nothing v db body h).2

theorem modelDatabase_refinesIntrospected : (modelDatabase A).RefinesIntrospected := by
  intro jwks r dec ε α w i now hf body db s hfa
  have hf' : db = s := hfa
  subst hf'
  have he := modelDatabase_exec (A := A) ((modelBinding A).txnIntrospected w i now hf body) db
    (fun e h => runIntrospected_error_written w i now hf db.data body h)
  refine ⟨congrArg Prod.fst he, congrArg Prod.snd he, fun ⟨e, h⟩ => ?_⟩
  show ((modelDatabase A).exec ((modelBinding A).txnIntrospected w i now hf body) db).2 = db
  rw [he]
  show db.commit (runIntrospected w i now hf db.data body).written = db
  rw [runIntrospected_error_written w i now hf db.data body h]
  rfl

/-- **Delegated-write soundness holds of the model store, for every app.** -/
theorem modelDatabase_sound : DelegatedWriteSound (modelDatabase A) :=
  delegatedWriteSound _ modelDatabase_refinesLoaded

theorem modelDatabase_soundIntrospected : DelegatedWriteSoundIntrospected (modelDatabase A) :=
  delegatedWriteSoundIntrospected _ modelDatabase_refinesIntrospected

end Authz.DelegatedWrite
