-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.App
public import Effects.Footprint

public section
@[expose] section

/-!
# `Authz.Prog` — operations as ordinary Lean code, and ONE PEP for every application

## The effect language

`Prog A ε g α` is a computation, under grant `g` of application `A`, that may
perform effects of the kinds in its **footprint** `ε` (and no others), and
returns an `α`. It is a `Monad`: operations are written with `do`, `for`
loops, `if`, helper functions and recursion — ordinary Lean. The only thing
an operation cannot do is reach the world other than through `perform`, which
takes one of the application's effect calls together with the proof that its
kind is in the footprint (`by decide` at a concrete footprint, so it vanishes
at call sites).

    def contactAll (g) (ls : List Nat) : Prog roomie [.send] g Unit := do
      for l in ls do
        perform (.send ⟨i, l, "hello"⟩)

There is no constructor holding `IO`, a connection or a grant: "nothing
else" is by construction. The footprint is formality-effects'
`Effects.Footprint`, with its `Subsumes` order (`Prog.weaken`).

## The PEP

`interp` runs a body against the live tables: each call is decided when it
runs, against the tables AS THEY ARE THEN — including the body's own earlier
writes — by its kind's need (`NeedHeld`: the scope held — under the app's
declared scope hierarchy, `ScopeOrder.Held` — or the app's `Covered`), then
denoted, then its writes are checked against the app's policy (`Admitted`),
then applied. All or nothing.

`run` is the only runner. It takes a VERIFIED token, loads the grant row it
names, and first checks the **footprint against the grant**: an operation
whose footprint needs a scope the grant does not hold is refused before its
first effect, with ONE refusal naming every missing scope (`missing`) — a
single `403 insufficient_scope` step-up, not one per effect discovered.

## Scope hierarchies (D2, 2026-10-20)

MCP's authorization draft: servers MUST account for scope hierarchies. Every
scope decision here — the per-call need (`NeedHeld`), the footprint
pre-check and the refusal's missing set (`missingFrom`), and, through it, the
MCP dispatcher's pre-call refusal (`McpAuthz.AuthorizedTool.permittedBy`) — asks ONE relation,
the app's `scopeOrder.Held`. What is proved of it:

* `missingFrom_eq_nil_iff` — the footprint is sufficient iff every scope it
  needs is implied by some held scope;
* `runUnder_scope_iff` — over the PEP's real decision: the runner refuses for
  scope exactly when some needed scope is implied by no held one (and then,
  `run_footprint_refused`, before the first effect, naming every one);
* `mem_missingFrom` / `missingFrom_least` — the missing set is the needed
  scopes NOT implied by any held scope, and every scope set that makes the
  footprint sufficient holds each of them (so none is superfluous);
* `missingFrom_stepUp` — ONE step-up suffices: any scope set holding the
  granted scopes and the missing ones makes the footprint sufficient;
* `missingFrom_supported` — the refusal names only `scopes_supported`;
* `scopeSound_runUnder` — the property as one statement over runners, with a
  `Formality.Spec` whose counter is the membership-only runner
  (`runUnderMembership`).

## What is proved, for every application `A`

* `interp_needs_scope` / `interp_detail_denied` — a call whose need is not held
  is refused, for every continuation (the read gate, generalised);
* `interp_trace` — the writes of a successful run are a `Trace`: a sequence of
  calls, each of a kind in the footprint, each `Permitted` (need held,
  denoted, admitted) **at the state the previous writes produced**;
* `Trace.preserves` — any invariant every permitted call preserves holds
  after the run (an application's budget is one: K1-b);
* `interp_admitted` — every action any write performs is admitted by the
  app's policy for the grantor (the consenting identity) across its call:
  the policy check on every write, for whatever relation the app chose;
* `outcome_op_done` — exactness for one call: the writes are the call's
  denotation if its need is held and its writes are admitted, else nothing;
* `run_footprint_refused` / `mem_missing` — the footprint pre-check;
* `run_refused`, `run_revoked`, `run_map_written`, `run_trace`, `run_admitted`.
-/

namespace Authz

open Effects

/-- **An operation's body**: under grant `g` of app `A`, performing only
effects of kinds in `ε`. -/
inductive Prog (A : App) (ε : Footprint A.Kind) (g : Grant A.Detail) (α : Type) : Type where
  | done (a : α)
  | abort (why : String)
  | op (e : A.Eff g) (hk : A.kind e ∈ ε) (k : A.Ret e → Prog A ε g α)

namespace Prog
variable {A : App} {ε δ : Footprint A.Kind} {g : Grant A.Detail}

def bind {α β : Type} : Prog A ε g α → (α → Prog A ε g β) → Prog A ε g β
  | .done a, f => f a
  | .abort w, _ => .abort w
  | .op e h k, f => .op e h (fun r => (k r).bind f)

instance : Monad (Prog A ε g) where
  pure := .done
  bind := Prog.bind

@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : Prog A ε g α) = .done a := rfl
@[simp] theorem bind_eq {α β : Type} (p : Prog A ε g α) (f : α → Prog A ε g β) :
    p >>= f = p.bind f := rfl

/-- **Perform one effect call** — the only way an operation touches the world. -/
def perform (e : A.Eff g) (hk : A.kind e ∈ ε := by decide) : Prog A ε g (A.Ret e) :=
  .op e hk .done

/-- Stop, writing nothing (all or nothing: earlier writes are dropped too). -/
def fail {α : Type} (why : String) : Prog A ε g α := .abort why

/-- Apply `f` to the result. Same calls, same writes, same refusals. -/
def map {α β : Type} (f : α → β) : Prog A ε g α → Prog A ε g β
  | .done a => .done (f a)
  | .abort w => .abort w
  | .op e h k => .op e h (fun r => (k r).map f)

/-- **Weakening**: a body at footprint `ε` is one at any `δ` subsuming it. -/
def weaken {α : Type} (h : Footprint.Subsumes ε δ) : Prog A ε g α → Prog A δ g α
  | .done a => .done a
  | .abort w => .abort w
  | .op e hk k => .op e (h _ hk) (fun r => (k r).weaken h)

end Prog

/-- **A body, for whichever grant the token turns out to name.** -/
abbrev Body (A : App) (ε : Footprint A.Kind) (α : Type) := (g : Grant A.Detail) → Prog A ε g α

/-- **The model store**: the framework's grant table and the app's tables. The
PEP writes only `data`, so no body can touch a grant row — structurally. -/
structure Store (A : App) where
  grants : GrantTable A.Detail
  data : A.Data

/-- Commit writes to the app's tables. -/
def Store.commit {A : App} (s : Store A) (ws : List A.Write) : Store A :=
  { s with data := A.applyAll s.data ws }

@[simp] theorem Store.commit_grants {A : App} (s : Store A) (ws : List A.Write) :
    (s.commit ws).grants = s.grants := rfl

/-- Why a body did not commit. -/
inductive Refusal (Req : Type) where
  /-- The PDP said no to this request (or the call named nothing). -/
  | denied (q : Req)
  | aborted (why : String)
  /-- The grant the token names cannot be acted under (F6(b), F11). -/
  | grant (r : GrantRefusal)
  /-- A stored row did not decode: the database is not what the model says. -/
  | storage (why : String)
  /-- The grant lacks these scopes. On the wire: `403 insufficient_scope`,
  `scope="…"` — a step-up. From the footprint pre-check, every missing scope
  at once; from a call, the one it needs. -/
  | scope (missing : Oauth.ScopeSet)
  /-- A write performs an action the app's policy does not admit for the
  grantor (`Admitted`). -/
  | notAdmitted (q : Req)
  deriving Repr

section PEP
variable {A : App} {ε : Footprint A.Kind}

/-- **The call's need is held**: the grant's scopes hold its scope under the
app's hierarchy (`ScopeOrder.Held` — never plain membership), or the app's
decision covers its request against the live tables. -/
def NeedHeld (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g) : Prop :=
  match A.need (A.kind e) with
  | .scope t => A.scopeOrder.Held g.scopes t
  | .detail => A.Covered g d (A.request g ctx e)

instance (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g) :
    Decidable (NeedHeld g ctx d e) := by
  unfold NeedHeld; split <;> infer_instance

/-- **The app's policy admits principal `p` for every action the writes
perform**, given the tables before and after them. -/
def AdmittedFor (p : Formality.Ownership.Ident) (d : A.Data) (ws : List A.Write) : Prop :=
  ∀ w ∈ ws, ∀ ar ∈ A.policy.touches w, A.policy.May p ar.1 ar.2 d (A.applyAll d ws)

instance (p : Formality.Ownership.Ident) (d : A.Data) (ws : List A.Write) :
    Decidable (AdmittedFor (A := A) p d ws) := by
  unfold AdmittedFor; infer_instance

/-- **Every write is something the grantor may do** — the grantor being the
consenting identity the grant row records (`Grant.grantor`), never the AS
account number. -/
def Admitted (g : Grant A.Detail) (d : A.Data) (ws : List A.Write) : Prop :=
  AdmittedFor (A := A) g.grantor d ws

instance (g : Grant A.Detail) (d : A.Data) (ws : List A.Write) : Decidable (Admitted g d ws) :=
  inferInstanceAs (Decidable (AdmittedFor _ _ _))

/-- The refusal for a need not held. -/
def needRefusal (g : Grant A.Detail) (ctx : Ctx) (e : A.Eff g) : Refusal A.Req :=
  match A.need (A.kind e) with
  | .scope t => .scope (Oauth.ScopeSet.ofList [t])
  | .detail => .denied (A.request g ctx e)

/-- **One call, decided**: need, then denotation, then the policy. -/
def step (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g) :
    Except (Refusal A.Req) (A.Ret e × List A.Write) :=
  if NeedHeld g ctx d e then
    match A.denote g ctx d e with
    | none => .error (.denied (A.request g ctx e))
    | some (r, ws) => if Admitted g d ws then .ok (r, ws) else .error (.notAdmitted (A.request g ctx e))
  else .error (needRefusal g ctx e)

/-- **A call the PEP lets through**: need held, denoted to these writes, admitted. -/
def Permitted (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g) (r : A.Ret e)
    (ws : List A.Write) : Prop :=
  NeedHeld g ctx d e ∧ A.denote g ctx d e = some (r, ws) ∧ Admitted g d ws

theorem step_ok {g : Grant A.Detail} {ctx : Ctx} {d : A.Data} {e : A.Eff g} {r : A.Ret e}
    {ws : List A.Write} (h : step g ctx d e = .ok (r, ws)) : Permitted g ctx d e r ws := by
  unfold step at h
  split at h
  · rename_i hn
    split at h
    · cases h
    · rename_i r' ws' hd
      split at h
      · rename_i ho; cases h; exact ⟨hn, hd, ho⟩
      · cases h
  · cases h

theorem step_of_permitted {g : Grant A.Detail} {ctx : Ctx} {d : A.Data} {e : A.Eff g} {r : A.Ret e}
    {ws : List A.Write} (h : Permitted g ctx d e r ws) : step g ctx d e = .ok (r, ws) := by
  obtain ⟨hn, hd, ho⟩ := h
  simp only [step, ite_eq_left hn, hd, ite_eq_left ho]

/-- **The PEP's semantics**: interpret a body against the live tables. -/
def interp (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write)
  | _, .done a => .ok (a, [])
  | _, .abort w => .error (.aborted w)
  | d, .op e _ k =>
    match step g ctx d e with
    | .error x => .error x
    | .ok (r, ws) =>
      match interp g ctx (A.applyAll d ws) (k r) with
      | .ok (a, ws') => .ok (a, ws ++ ws')
      | .error x => .error x

/-- How a successful call step decomposes. -/
theorem interp_op_ok {g : Grant A.Detail} {ctx : Ctx} {α : Type} {d : A.Data} {e : A.Eff g}
    {hk : A.kind e ∈ ε} {k : A.Ret e → Prog A ε g α} {a : α} {ws : List A.Write}
    (h : interp g ctx d (.op e hk k) = .ok (a, ws)) :
    ∃ r ws₁ ws₂, step g ctx d e = .ok (r, ws₁) ∧ ws = ws₁ ++ ws₂ ∧
      interp g ctx (A.applyAll d ws₁) (k r) = .ok (a, ws₂) := by
  simp only [interp] at h
  split at h
  · cases h
  · rename_i r ws₁ hs
    split at h
    · rename_i a' ws₂ hk'
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, ws₁, ws₂, hs, rfl, hk'⟩
    · cases h

/-- One permitted call, then the rest of the body against the tables it left. -/
theorem interp_op_of_step {g : Grant A.Detail} {ctx : Ctx} {α : Type} {d : A.Data} {e : A.Eff g}
    {hk : A.kind e ∈ ε} {k : A.Ret e → Prog A ε g α} {r : A.Ret e} {ws : List A.Write}
    (h : step g ctx d e = .ok (r, ws)) :
    interp g ctx d (.op e hk k) = (interp g ctx (A.applyAll d ws) (k r)).map (fun p => (p.1, ws ++ p.2)) := by
  simp only [interp, h]
  cases interp g ctx (A.applyAll d ws) (k r) <;> rfl

/-! ### The gates, for every continuation -/

/-- **A call whose kind needs a scope the grant does not hold is refused** —
for every continuation: `k` never sees store data, and nothing is written. -/
theorem interp_needs_scope (g : Grant A.Detail) (ctx : Ctx) {α : Type} (d : A.Data) (e : A.Eff g)
    (hk : A.kind e ∈ ε) (k : A.Ret e → Prog A ε g α) {t : Oauth.ScopeToken}
    (hn : A.need (A.kind e) = .scope t) (ht : ¬ A.scopeOrder.Held g.scopes t) :
    interp g ctx d (.op e hk k) = .error (.scope (Oauth.ScopeSet.ofList [t])) := by
  have : ¬ NeedHeld g ctx d e := by unfold NeedHeld; rw [hn]; exact ht
  simp only [interp, step, ite_eq_right this, needRefusal, hn]

/-- **A `.detail`-gated call the app's decision does not cover is denied** —
for every continuation. -/
theorem interp_detail_denied (g : Grant A.Detail) (ctx : Ctx) {α : Type} (d : A.Data) (e : A.Eff g)
    (hk : A.kind e ∈ ε) (k : A.Ret e → Prog A ε g α) (hn : A.need (A.kind e) = .detail)
    (hc : ¬ A.Covered g d (A.request g ctx e)) :
    interp g ctx d (.op e hk k) = .error (.denied (A.request g ctx e)) := by
  have : ¬ NeedHeld g ctx d e := by unfold NeedHeld; rw [hn]; exact hc
  simp only [interp, step, ite_eq_right this, needRefusal, hn]

/-! ### The trace: every write comes from a permitted call, decided live -/

/-- **A trace of permitted calls** from tables `d` producing writes `ws`: each
call of a kind in the footprint, permitted at the tables the previous writes
produced. -/
inductive Trace (g : Grant A.Detail) (ctx : Ctx) (ε : Footprint A.Kind) : A.Data → List A.Write → Prop where
  | nil (d : A.Data) : Trace g ctx ε d []
  | cons {d : A.Data} {e : A.Eff g} {r : A.Ret e} {ws ws' : List A.Write}
      (hk : A.kind e ∈ ε) (hp : Permitted g ctx d e r ws)
      (t : Trace g ctx ε (A.applyAll d ws) ws') : Trace g ctx ε d (ws ++ ws')

/-- **The trace theorem**: whatever a successful run writes is a trace. -/
theorem interp_trace (g : Grant A.Detail) (ctx : Ctx) {α : Type} (body : Prog A ε g α) :
    ∀ (d : A.Data) (a : α) (ws : List A.Write), interp g ctx d body = .ok (a, ws) →
      Trace g ctx ε d ws := by
  induction body with
  | done a' =>
    intro d a ws h
    simp only [interp, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact .nil d
  | abort w => intro d a ws h; simp [interp] at h
  | op e hk k ih =>
    intro d a ws h
    obtain ⟨r, ws₁, ws₂, hs, rfl, hk'⟩ := interp_op_ok h
    exact .cons hk (step_ok hs) (ih r _ a ws₂ hk')

/-- **Invariants**: anything every permitted call preserves, a trace preserves.
An application's budget (`used < max`) is proved this way (K1-b). -/
theorem Trace.preserves {g : Grant A.Detail} {ctx : Ctx} (Inv : A.Data → Prop)
    (hstep : ∀ d (e : A.Eff g) r ws, A.kind e ∈ ε → Permitted g ctx d e r ws → Inv d →
      Inv (A.applyAll d ws)) :
    ∀ {d ws}, Trace g ctx ε d ws → Inv d → Inv (A.applyAll d ws) := by
  intro d ws t
  induction t with
  | nil d => exact id
  | cons hk hp _ ih =>
    intro hi
    rw [App.applyAll_append]
    exact ih (hstep _ _ _ _ hk hp hi)

/-- **Every write is in some permitted call's writes**, at the tables the
writes before it produced. -/
theorem Trace.mem {g : Grant A.Detail} {ctx : Ctx} :
    ∀ {d ws}, Trace g ctx ε d ws → ∀ w ∈ ws,
      ∃ (pre ws₁ : List A.Write) (e : A.Eff g) (r : A.Ret e), A.kind e ∈ ε ∧
        Permitted g ctx (A.applyAll d pre) e r ws₁ ∧ w ∈ ws₁ := by
  intro d ws t
  induction t with
  | nil d => intro w hw; cases hw
  | cons hk hp _ ih =>
    rename_i d e r ws₁ ws₂ _
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨[], ws₁, e, r, hk, by simpa using hp, hw⟩
    · obtain ⟨pre, ws₃, e', r', hk', hp', hw'⟩ := ih w hw
      exact ⟨ws₁ ++ pre, ws₃, e', r', hk', by rw [App.applyAll_append]; exact hp', hw'⟩

/-- **The policy check, on every write**: every action any write of a
successful run performs is one the app's policy admits for the grantor —
the consenting identity — across the call that wrote it. For whatever
relation the app chose. -/
theorem interp_admitted (g : Grant A.Detail) (ctx : Ctx) {α : Type} (body : Prog A ε g α)
    (d : A.Data) (a : α) (ws : List A.Write) (h : interp g ctx d body = .ok (a, ws)) :
    ∀ w ∈ ws, ∀ r ∈ A.policy.touches w, ∃ pre ws₁, w ∈ ws₁ ∧
      A.policy.May g.grantor r.1 r.2 (A.applyAll d pre) (A.applyAll (A.applyAll d pre) ws₁) := by
  intro w hw r hr
  obtain ⟨pre, ws₁, _, _, _, ⟨_, _, ho⟩, hw₁⟩ := (interp_trace g ctx body d a ws h).mem w hw
  exact ⟨pre, ws₁, hw₁, ho w hw₁ r hr⟩

/-! ### Observation: what the PEP cannot tell apart -/

/-- **Congruence**: if a relation on tables makes every call's step agree, and
is kept by writes, the PEP cannot tell related tables apart. An application
proves the two per-call facts once; this gives "the PEP observes only this
slice" for every body (the first application's `run_slice`, the base of the
SQL binding's refinement). -/
theorem interp_congr {g : Grant A.Detail} {ctx : Ctx} {α : Type} (R : A.Data → A.Data → Prop)
    (hstep : ∀ d₁ d₂ (e : A.Eff g), R d₁ d₂ → step g ctx d₁ e = step g ctx d₂ e)
    (happly : ∀ d₁ d₂ ws, R d₁ d₂ → R (A.applyAll d₁ ws) (A.applyAll d₂ ws)) (body : Prog A ε g α) :
    ∀ d₁ d₂, R d₁ d₂ → interp g ctx d₁ body = interp g ctx d₂ body := by
  induction body with
  | done a => intro _ _ _; rfl
  | abort w => intro _ _ _; rfl
  | op e hk k ih =>
    intro d₁ d₂ h
    simp only [interp]
    rw [hstep d₁ d₂ e h]
    split
    · rfl
    · rename_i r ws _
      rw [ih r _ _ (happly _ _ ws h)]

/-! ### Exactness for one call -/

/-- What the semantics does with one call then `done`: its writes if its need
is held and they are admitted, nothing otherwise. -/
theorem interp_op_done (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g)
    (hk : A.kind e ∈ ε) :
    interp g ctx d (.op e hk .done) =
      (step g ctx d e).map (fun p => (p.1, p.2 ++ [])) := by
  simp only [interp]
  cases step g ctx d e <;> rfl

end PEP

/-! ## Outcomes, the footprint pre-check, and the runner -/

/-- What a run produced: the result, and the writes committed. -/
structure Outcome (A : App) (α : Type) where
  result : Except (Refusal A.Req) α
  written : List A.Write

/-- All or nothing. -/
def outcomeOf {A : App} {α : Type} : Except (Refusal A.Req) (α × List A.Write) → Outcome A α
  | .ok (a, ws) => ⟨.ok a, ws⟩
  | .error e => ⟨.error e, []⟩

section Run
variable {A : App} {ε : Footprint A.Kind}

/-- **Exactness for one call** (`outcome_op_done`): a body that performs one
call writes exactly that call's denotation when its need is held and its
writes are admitted — and nothing otherwise. Every application's single-call
endpoint equation (the first application's `sendEndpoint_exact`) is a corollary. -/
theorem outcome_op_done (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g)
    (hk : A.kind e ∈ ε) :
    (outcomeOf (interp g ctx d (.op e hk .done))).written =
      match A.denote g ctx d e with
      | some (_, ws) => if NeedHeld g ctx d e ∧ Admitted g d ws then ws else []
      | none => [] := by
  rw [interp_op_done]
  unfold step
  by_cases hn : NeedHeld g ctx d e
  · rw [ite_eq_left hn]
    cases hd : A.denote g ctx d e with
    | none => rfl
    | some p =>
      obtain ⟨r, ws⟩ := p
      by_cases ho : Admitted g d ws
      · simp [ho, hn, outcomeOf, Except.map]
      · simp [ho, outcomeOf, Except.map]
  · rw [ite_eq_right hn]
    cases hd : A.denote g ctx d e with
    | none => rfl
    | some p => simp [hn, outcomeOf, Except.map]

/-- **The scopes footprint `ε` needs that a token holding `S` does not hold**
— under the app's hierarchy: a needed scope implied by a held one is not
missing. Every one, each once. This is the ONE computation behind the
footprint pre-check, the `403`'s `scope=` and the MCP tool listing. -/
def missingFrom (A : App) (S : Oauth.ScopeSet) (ε : Footprint A.Kind) : Oauth.ScopeSet :=
  Oauth.ScopeSet.ofList ((ε.filterMap A.scopeOf).filter (fun t => !decide (A.scopeOrder.Held S t)))

/-- **The scopes the footprint needs and the grant does not hold.** -/
def missing (g : Grant A.Detail) (ε : Footprint A.Kind) : Oauth.ScopeSet := missingFrom A g.scopes ε

/-- **`missingFrom` names exactly the scopes some kind of the footprint needs
that no held scope implies** — the stated sense in which it is minimal: it
asks for nothing the footprint does not need, and for nothing already
held. -/
theorem mem_missingFrom (S : Oauth.ScopeSet) (t : Oauth.ScopeToken) :
    t ∈ missingFrom A S ε ↔ (∃ k ∈ ε, A.need k = .scope t) ∧ ¬ A.scopeOrder.Held S t := by
  unfold missingFrom
  rw [Oauth.ScopeSet.mem_ofList, List.mem_filter, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, hk, hs⟩, hn⟩
    refine ⟨⟨k, hk, ?_⟩, by simpa using hn⟩
    unfold App.scopeOf at hs; split at hs <;> simp_all
  · rintro ⟨⟨k, hk, hn⟩, ht⟩
    exact ⟨⟨k, hk, by simp [App.scopeOf, hn]⟩, by simpa using ht⟩

/-- `missing` names exactly the scopes some kind of the footprint needs that
the grant does not hold. -/
theorem mem_missing (g : Grant A.Detail) (t : Oauth.ScopeToken) :
    t ∈ missing g ε ↔ (∃ k ∈ ε, A.need k = .scope t) ∧ ¬ A.scopeOrder.Held g.scopes t :=
  mem_missingFrom g.scopes t

/-- **Sufficiency, characterised**: nothing is missing iff every scope the
footprint needs is implied by some held scope. -/
theorem missingFrom_eq_nil_iff (S : Oauth.ScopeSet) :
    (missingFrom A S ε).toList = [] ↔ ∀ k ∈ ε, ∀ t, A.need k = .scope t → A.scopeOrder.Held S t := by
  constructor
  · intro h k hk t hn
    refine Classical.byContradiction fun ht => ?_
    have : t ∈ missingFrom A S ε := (mem_missingFrom S t).mpr ⟨⟨k, hk, hn⟩, ht⟩
    rw [Oauth.ScopeSet.mem_def, h] at this
    cases this
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
    obtain ⟨⟨k, hk, hn⟩, hnh⟩ := (mem_missingFrom S t).mp ht
    exact hnh (h k hk t hn)

/-- **The footprint is held**: every scope a kind of `ε` needs is held by the
grant, under the app's hierarchy. -/
theorem footprint_held {g : Grant A.Detail} (h : (missing g ε).toList = []) :
    ∀ k ∈ ε, ∀ t, A.need k = .scope t → A.scopeOrder.Held g.scopes t :=
  (missingFrom_eq_nil_iff g.scopes).mp h

/-- **One step-up suffices**: a token holding the granted scopes AND the
missing ones — `granted ∪ missing`, or any larger set — makes the footprint
sufficient. So a client that re-requests exactly the union is never refused
for scope again by the same operation. -/
theorem missingFrom_stepUp {S S' : Oauth.ScopeSet} (hS : ∀ x ∈ S, x ∈ S')
    (hm : ∀ x ∈ missingFrom A S ε, x ∈ S') : (missingFrom A S' ε).toList = [] := by
  refine (missingFrom_eq_nil_iff S').mpr fun k hk t hn => ?_
  by_cases ht : A.scopeOrder.Held S t
  · exact ht.mono hS
  · exact ScopeOrder.Held.of_mem (hm t ((mem_missingFrom S t).mpr ⟨⟨k, hk, hn⟩, ht⟩))

/-- **Nothing in the missing set is superfluous**: every scope set that makes
the footprint sufficient holds each missing scope. -/
theorem missingFrom_least {S S' : Oauth.ScopeSet} (h : (missingFrom A S' ε).toList = [])
    {t : Oauth.ScopeToken} (ht : t ∈ missingFrom A S ε) : A.scopeOrder.Held S' t := by
  obtain ⟨⟨k, hk, hn⟩, _⟩ := (mem_missingFrom S t).mp ht
  exact (missingFrom_eq_nil_iff S').mp h k hk t hn

/-- **The refusal names only supported scopes** (`scopes_supported`), so a
client stepping up never asks the AS for a scope the resource did not
advertise. -/
theorem missingFrom_supported {S : Oauth.ScopeSet} {t : Oauth.ScopeToken}
    (ht : t ∈ missingFrom A S ε) : t ∈ A.scopesSupported := by
  obtain ⟨⟨_, _, hn⟩, _⟩ := (mem_missingFrom S t).mp ht
  exact A.need_mem_scopesSupported hn

/-- A larger scope set misses less. -/
theorem missingFrom_antitone {S S' : Oauth.ScopeSet} (hS : ∀ x ∈ S, x ∈ S') {t : Oauth.ScopeToken}
    (ht : t ∈ missingFrom A S' ε) : t ∈ missingFrom A S ε := by
  obtain ⟨hk, hn⟩ := (mem_missingFrom S' t).mp ht
  exact (mem_missingFrom S t).mpr ⟨hk, fun h => hn (h.mono hS)⟩

/-- **Run a body under a grant**: the footprint pre-check, then the PEP. -/
def runUnder {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) :
    Outcome A α :=
  if (missing g ε).toList = [] then outcomeOf (interp g ctx d body)
  else ⟨.error (.scope (missing g ε)), []⟩

/-- With the footprint held, the runner is the PEP's semantics. -/
theorem runUnder_held {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (body : Prog A ε g α)
    (h : (missing g ε).toList = []) : runUnder g ctx d body = outcomeOf (interp g ctx d body) := by
  simp [runUnder, h]

/-- **With the footprint held, no call is refused for scope** — whatever path
the body takes: every call it performs is of a kind in `ε`, and each such
kind's scope is held. -/
theorem interp_no_scope_refusal {g : Grant A.Detail} {ctx : Ctx} {α : Type}
    (hf : ∀ k ∈ ε, ∀ t, A.need k = .scope t → A.scopeOrder.Held g.scopes t) (body : Prog A ε g α) :
    ∀ d m, interp g ctx d body ≠ .error (.scope m) := by
  induction body with
  | done a => intro d m h; cases h
  | abort w => intro d m h; cases h
  | op e hk k ih =>
    intro d m h
    simp only [interp] at h
    split at h
    · rename_i x hs
      cases h
      unfold step at hs
      split at hs
      · split at hs
        · cases hs
        · split at hs <;> cases hs
      · rename_i hn
        unfold needRefusal at hs
        unfold NeedHeld at hn
        split at hs
        · rename_i t heq
          rw [heq] at hn
          exact hn (hf _ hk t heq)
        · cases hs
    · rename_i r ws _
      split at h
      · cases h
      · rename_i x hx
        cases h
        exact ih r _ m hx

/-- **The PEP refuses for scope exactly when some scope the footprint needs
is implied by no scope the grant holds** — stated over the runner's real
output, under the app's declared hierarchy. -/
theorem runUnder_scope_iff {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data)
    (body : Prog A ε g α) :
    (∃ m, (runUnder g ctx d body).result = .error (.scope m)) ↔
      ¬ ∀ k ∈ ε, ∀ t, A.need k = .scope t → A.scopeOrder.Held g.scopes t := by
  rw [← missingFrom_eq_nil_iff]
  show _ ↔ ¬ (missing g ε).toList = []
  unfold runUnder
  by_cases hm : (missing g ε).toList = []
  · rw [ite_eq_left hm]
    refine ⟨fun ⟨m, hr⟩ => ?_, fun h => absurd hm h⟩
    exfalso
    unfold outcomeOf at hr
    split at hr
    · cases hr
    · rename_i x hx
      cases hr
      exact interp_no_scope_refusal (footprint_held hm) body d m hx
  · rw [ite_eq_right hm]
    exact ⟨fun _ => hm, fun _ => ⟨_, rfl⟩⟩

/-- **Scope soundness, as a property of runners**: refused for scope exactly
when some needed scope is implied by no held scope — under the app's declared
hierarchy. The `Formality.Spec` over it (`hierarchySpec`) rejects
the membership-only runner. -/
def ScopeSound {α : Type}
    (r : (g : Grant A.Detail) → Ctx → A.Data → Prog A ε g α → Outcome A α) : Prop :=
  ∀ g ctx d body, (∃ m, (r g ctx d body).result = .error (.scope m)) ↔
    ¬ ∀ k ∈ ε, ∀ t, A.need k = .scope t → A.scopeOrder.Held g.scopes t

theorem scopeSound_runUnder {α : Type} :
    ScopeSound (A := A) (ε := ε) (α := α) fun g ctx d body => runUnder g ctx d body :=
  runUnder_scope_iff

/-- The PEP context of a verified token: the resource it was checked for and
the instant it was checked. Neither is the caller's to choose. -/
def ctxOf (x : Oauth.AccessToken.Expected) (now : Nat) : Ctx := ⟨x.resource.toString, now⟩

open Oauth.AccessToken in
/-- **The PEP: run an operation's body under the grant a VERIFIED token names,
as one transaction.** The only runner. -/
def run {jwks : Jose.JwkSet} {x : Expected} {α : Type} (v : VerifiedAccess jwks x) (s : Store A)
    (body : Body A ε α) : Outcome A α :=
  match loadGrant s.grants x v.claims with
  | .error e => ⟨.error (.grant e), []⟩
  | .ok g => runUnder g (ctxOf x v.verifiedAt) s.data (body g)

open Oauth.AccessToken

variable {jwks : Jose.JwkSet} {x : Expected} {α : Type}

/-- What `run` is, once the grant has loaded. -/
theorem run_loaded (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α)
    {g : Grant A.Detail} (hg : loadGrant s.grants x v.claims = .ok g) :
    run v s body = runUnder g (ctxOf x v.verifiedAt) s.data (body g) := by
  simp [run, hg]

/-- **Fail closed (P4)**: a token whose grant cannot be loaded writes nothing. -/
theorem run_refused (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α)
    {e : GrantRefusal} (h : loadGrant s.grants x v.claims = .error e) :
    (run v s body).written = [] := by
  simp [run, h]

/-- **Revocation (S3)**: a revoked row writes nothing, however long the token
has left. -/
theorem run_revoked (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α)
    {row : GrantRow A.Detail} (hrow : s.grants.grant? v.claims.grantId = some row)
    (hrev : row.status = .revoked) : (run v s body).written = [] :=
  run_refused v s body (e := .revoked) (by simp [loadGrant, hrow, hrev])

/-- **All or nothing**: a refused run writes nothing. -/
theorem run_error_written (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α)
    {e : Refusal A.Req} (h : (run v s body).result = .error e) : (run v s body).written = [] := by
  revert h
  unfold run
  split
  · intro _; rfl
  · unfold runUnder
    split
    · unfold outcomeOf
      split
      · intro h; cases h
      · intro _; rfl
    · intro _; rfl

/-- **The footprint pre-check**: an operation whose footprint needs a scope
the token's grant row lacks is refused before its first effect, with one
refusal naming every missing scope. -/
theorem run_footprint_refused (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α)
    {g : Grant A.Detail} (hg : loadGrant s.grants x v.claims = .ok g)
    (hm : (missing g ε).toList ≠ []) :
    run v s body = ⟨.error (.scope (missing g ε)), []⟩ := by
  rw [run_loaded v s body hg]; simp [runUnder, hm]

/-- **The end-to-end statement, for every application**: a run writes nothing,
or the token's grant row loaded, held the operation's whole footprint, and
the writes are a trace of permitted calls of kinds in that footprint. -/
theorem run_trace (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α) :
    (run v s body).written = [] ∨
      ∃ g, loadGrant s.grants x v.claims = .ok g ∧ (missing g ε).toList = [] ∧
        Trace g (ctxOf x v.verifiedAt) ε s.data (run v s body).written := by
  unfold run
  split
  · exact .inl rfl
  · rename_i g hg
    unfold runUnder
    split
    · rename_i hm
      unfold outcomeOf
      split
      · rename_i a ws h
        exact .inr ⟨g, hg, hm, interp_trace g _ (body g) s.data a ws h⟩
      · exact .inl rfl
    · exact .inl rfl

/-- **Every write of every run is something the grantor may do** — for every
application, whatever policy it chose; the grantor is the loaded row's
recorded consenting identity (`Loaded.grantor_row`). -/
theorem run_admitted (v : VerifiedAccess jwks x) (s : Store A) (body : Body A ε α) :
    ∀ w ∈ (run v s body).written, ∃ g, loadGrant s.grants x v.claims = .ok g ∧
      ∀ r ∈ A.policy.touches w, ∃ pre ws₁, w ∈ ws₁ ∧
        A.policy.May g.grantor r.1 r.2 (A.applyAll s.data pre)
          (A.applyAll (A.applyAll s.data pre) ws₁) := by
  intro w hw
  rcases run_trace v s body with h | ⟨g, hg, _, t⟩
  · rw [h] at hw; cases hw
  · refine ⟨g, hg, fun r hr => ?_⟩
    obtain ⟨pre, ws₁, _, _, _, ⟨_, _, ho⟩, hw₁⟩ := t.mem w hw
    exact ⟨pre, ws₁, hw₁, ho w hw₁ r hr⟩

/-! ### Re-labelling a result changes no write -/

theorem interp_map {g : Grant A.Detail} {ctx : Ctx} {β : Type} (f : α → β) (p : Prog A ε g α) :
    ∀ d, interp g ctx d (p.map f) = (interp g ctx d p).map (fun r => (f r.1, r.2)) := by
  induction p with
  | done a => intro d; rfl
  | abort w => intro d; rfl
  | op e hk k ih =>
    intro d
    simp only [Prog.map, interp]
    split
    · rfl
    · rw [ih]; cases interp g ctx _ (k _) <;> rfl

/-- **Mapping a body's result leaves the PEP's writes unchanged.** -/
theorem run_map_written (v : VerifiedAccess jwks x) (s : Store A) {β : Type} (body : Body A ε α)
    (f : α → β) :
    (run v s (fun g => (body g).map f)).written = (run v s body).written ∧
      (run v s (fun g => (body g).map f)).result = (run v s body).result.map f := by
  unfold run
  split
  · exact ⟨rfl, rfl⟩
  · unfold runUnder
    split
    · rw [interp_map]
      cases interp _ _ s.data (body _) with
      | error e => exact ⟨rfl, rfl⟩
      | ok r => exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

end Run

/-! ## Plausible wrong PEPs

The counterexamples the `Formality.Spec`s of each application need: each is
the PEP with ONE check removed, the way it would be removed under deadline.
They share the interpreter loop (`interpBy`) and differ in the step. -/

section Wrong
variable {A : App} {ε : Footprint A.Kind}

/-- The interpreter loop, over any per-call step. -/
def interpBy (g : Grant A.Detail)
    (st : (d : A.Data) → (e : A.Eff g) → Except (Refusal A.Req) (A.Ret e × List A.Write)) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write)
  | _, .done a => .ok (a, [])
  | _, .abort w => .error (.aborted w)
  | d, .op e _ k =>
    match st d e with
    | .error x => .error x
    | .ok (r, ws) =>
      match interpBy g st (A.applyAll d ws) (k r) with
      | .ok (a, ws') => .ok (a, ws ++ ws')
      | .error x => .error x

/-- Denote, then check the policy for principal `p`. -/
def denoteAdmittedFor (p : Formality.Ownership.Ident) (g : Grant A.Detail) (ctx : Ctx) (d : A.Data)
    (e : A.Eff g) : Except (Refusal A.Req) (A.Ret e × List A.Write) :=
  match A.denote g ctx d e with
  | none => .error (.denied (A.request g ctx e))
  | some (r, ws) => if AdmittedFor (A := A) p d ws then .ok (r, ws) else .error (.notAdmitted (A.request g ctx e))

/-- Denote, then check the policy for the grantor: what every step does once
it lets a call through. -/
def denoteAdmitted (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (e : A.Eff g) :
    Except (Refusal A.Req) (A.Ret e × List A.Write) :=
  denoteAdmittedFor g.grantor g ctx d e

/-- **The scope-only PEP**: scope-gated calls are checked, `.detail`-gated ones
go through — "the token has the right scope, let it through", MCP's own model,
and the reason RAR exists. -/
def interpScopeOnly (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write) :=
  interpBy g fun d e =>
    match A.need (A.kind e) with
    | .scope t => if A.scopeOrder.Held g.scopes t then denoteAdmitted g ctx d e
                  else .error (needRefusal g ctx e)
    | .detail => denoteAdmitted g ctx d e

/-- **The PEP that serves scope-gated calls unchecked** — reads were
"unauthorized" until 2026-10-18; this is that. -/
def interpServingScoped (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write) :=
  interpBy g fun d e =>
    match A.need (A.kind e) with
    | .scope _ => denoteAdmitted g ctx d e
    | .detail => if A.Covered g d (A.request g ctx e) then denoteAdmitted g ctx d e
                 else .error (needRefusal g ctx e)

/-- **The PEP that forgets the policy**: needs checked, writes not. -/
def interpIgnoringOwner (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write) :=
  interpBy g fun d e =>
    if NeedHeld g ctx d e then
      match A.denote g ctx d e with
      | none => .error (.denied (A.request g ctx e))
      | some p => .ok p
    else .error (needRefusal g ctx e)

/-- **The identity the access token names**: the AS's issuer and the account
number in `sub` (`toString g.tenant`) — what a resource server holding only a
self-contained JWT would take as "the user". -/
def Grant.tokenSubject {D : Type} (asIssuer : String) (g : Grant D) : Formality.Ownership.Ident :=
  ⟨asIssuer, toString g.tenant⟩

/-- **The PEP that asks the policy about the AS account, not the person**:
every check as `interp`, but the principal is the token's `(iss, sub)` — the
account number — instead of the consenting identity the row records. -/
def interpAsTokenSubject (asIssuer : String) (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write) :=
  interpBy g fun d e =>
    if NeedHeld g ctx d e then denoteAdmittedFor (g.tokenSubject asIssuer) g ctx d e
    else .error (needRefusal g ctx e)

/-- **The lazy runner**: no footprint pre-check — a missing scope is found only
if a call needing it is reached. -/
def runUnderLazy {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) :
    Outcome A α :=
  outcomeOf (interp g ctx d body)

/-- What a membership-only check misses: the needed scopes not literally in
the grant — a declared hierarchy ignored. -/
def missingMembership (g : Grant A.Detail) (ε : Footprint A.Kind) : Oauth.ScopeSet :=
  Oauth.ScopeSet.ofList ((ε.filterMap A.scopeOf).filter (fun t => !decide (t ∈ g.scopes)))

/-- **The membership-only PEP**: every check as `interp`, but a scope need is
`t ∈ g.scopes` — the PEP this stack had until 2026-10-20. -/
def interpMembership (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Except (Refusal A.Req) (α × List A.Write) :=
  interpBy g fun d e =>
    match A.need (A.kind e) with
    | .scope t => if t ∈ g.scopes then denoteAdmitted g ctx d e else .error (needRefusal g ctx e)
    | .detail => if A.Covered g d (A.request g ctx e) then denoteAdmitted g ctx d e
                 else .error (needRefusal g ctx e)

/-- **The membership-only runner** — `runUnder` with the hierarchy ignored in
the pre-check and in every call: a `catalogue:write` token is refused
`list_cards`, though the app declared `catalogue:write ⊒ catalogue:read`. -/
def runUnderMembership {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) :
    Outcome A α :=
  if (missingMembership g ε).toList = [] then outcomeOf (interpMembership g ctx d body)
  else ⟨.error (.scope (missingMembership g ε)), []⟩

end Wrong

end Authz
