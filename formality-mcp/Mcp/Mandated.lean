-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Dispatch
public import Mcp.OneHandler
public import Mcp.EffectTool
public import Effects.ToolSpec
public import Spec
public import Std.Sync.Mutex
public import Std.Data.HashMap
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Mandated` — a call outside the principal's mandate is refused before it runs

## The question (decisions/0002, T-4)

An operator declares a mandate for the agents that call this server: "read-only,
at most three calls". Each tool publishes a specification (`EffectTool.spec`):
what one call may do. Before a call runs, the server asks ONE question —
whatever this call may do within its specification, does the principal's run so
far, plus this call, stay inside the mandate? (`Effects.check`, sound by
`Effects.check_sound`). If not, the call is refused **before its body runs**:
nothing is done, so nothing has to be undone (Kasper Q2: refuse up front, never
stop a call halfway).

## The shape

* `MandatedTools C` — the operator's declaration: the tools under a typed name
  (`Name`, a finite type the mandate's `callOf` atoms speak of — never a string
  lookup), and the mandate, a `Mandate.Fragment` over the agent's selectors
  (Q3: the operator declares it).
* `Ledger m L` — where ONE principal's run is kept, in the server's monad: read
  it, append a letter, and run a call exclusively (Q4: one call at a time per
  principal). Over stdio the principal is the process; over HTTP the
  authenticated grant, whose ledger the transport looks up before building the
  caller's server (as `ToolSet.refusals` is built per caller today).
* `toolSet D L h` — the tool set whose every handler is `handle`: read the
  run, `check`, and either refuse (a tool result with `isError: true` naming
  why, so the model can adapt — not a JSON-RPC error, which reads as a broken
  transport) or record the call marker and run the tool with a host that
  records each operation's kind as it is performed.

## What is proved

Every theorem below is **relative to a well-classified host and a ledger from a
pinned mint**: it is stated in a model (`StateM (Ledgered S L)`, the world and
the principal's run), and the ledger's constructor is private, its mints pinned
(`#mints Mcp.Ledger` in `McpGuards`).

* `handle_within` — in the model, a mandated handler takes a state `Within`
  the mandate to a state `Within` it, for every tool, input, view, host model
  and state. `Within` is two facts: the run is **faithful** to the world (its
  operations are exactly the world's own history — `Effects.Model.traced`, a
  record the world appends to as it is stepped and no handler writes), and the
  mandate **allows** the run. The composition theorem (`Effects.run_respects`)
  one call at a time, with the history the handler READ, not one passed in.
* `world_allowed` — what the world was actually made to do, read as a run, is
  allowed: a statement about the world alone.
* `serve_respects_mandate`, `serve_all_respect_mandate` — **on the
  dispatcher**: a principal served any sequence of requests by `serve` stays
  `Within` the mandate, at every request boundary — for every request (the
  gate, every method, every refusal path), on a server with resources,
  templates, prompts and completions too, provided those leave the run and the
  world's history alone (`LeavesRun`; `LeavesRun.ofTools` for a server without
  them). Through `Mcp.serve_preserves` (`Mcp.OneHandler`).
* `serve_refuses_outside` — a `tools/call` the check refuses is answered with
  the refusal, and the state — world and run — is exactly as it was: the
  handler did not run.
* `Probe.uncheckedSpec`, `Probe.afterSpec`, `Probe.forgetfulSpec` —
  `Formality.Spec`s over handler families. The property: every handler keeps
  every state `Within`. Three counters, each a server someone would write: one
  that records and runs but never checks; one that runs the tool first and
  checks afterwards (the "monitor" reading); and one that checks and records
  the call, then runs the tool on the bare host (`forgetful`: proof audit
  2026-11-29, A3). `Probe.forgetful_keeps_record` shows the property as it was
  stated before — the run checked against itself — accepted `forgetful`.

## The honest wall

* **The model is a premise.** The theorems are in `StateM (Ledgered S L)`:
  the host is an `Effects.Model`, the ledger a state component. That the IO
  ledger (`Ledger.ofRef`) and a real host behave like them is not provable
  here; the IO ledger is three lines over an `IO.Ref` and a mutex. Every
  certificate and census built on this module is relative to a well-classified
  host and a ledger from a pinned mint.
* **Calls are attested by the run itself.** The world's history records
  OPERATIONS; a call marker (`.call n`) is the server's own record, and the
  world cannot see a call that performs no operation. So a budget on calls
  (`atMost [.call] 3`) is held only as faithfully as `handle` writes its
  marker: a handler that checks, skips the marker and runs the tool under the
  recording host keeps `Within` (the run is still the world's operations, and
  a fragment is closed under deleting letters, `Fragment.allows_sublist`) while
  never being charged a call. Operations — a write budget such as "at most n writes" — are
  attested by the world. **Open design question (Kasper's, not decided here):** should the
  framework perform a world-recorded "call begins" operation before each call,
  so that a handler skipping the `.call` marker cannot keep `Within`? It would
  make calls as attested as operations, at the price of a signature operation
  every `Classified` must carry and every host must answer.
* **Resources, prompts and completions are outside the mandate.** Their
  handlers are arbitrary actions in `m`: `LeavesRun` asks that they leave the
  run and the world's history alone — so a resource reader that performs an
  operation is outside the premise, not silently uncounted. A mandate over
  reads of resources (a letter per `resources/read`, a resource's own
  footprint, as an `EffectTool` has one) is decided for v0.7.
* **The history grows.** The ledger keeps the run's letters, and `check`
  recomputes the residual (`Fragment.afterAll`). Storing the residual instead
  is a few counters; it needs `check` stated over the residual.
* **Sequential.** The theorems are about one request after another. That the
  IO ledger's `exclusive` serialises a principal's calls is the mutex's; the
  parallel admission by reservation (0002 §5.5) is later work.
* **Arguments are not in the mandate.** The precondition is checked by the
  tool (`EffectTool.run`) and plays no part in containment (0002 Q1).
-/

universe u v

open Effects (AgentLetter AgentSel check)
open Effects.Mandate (Fragment Vocab)

namespace Mcp

/-! ## The ledger -/

/-- **Where one principal's run is kept**, in the server's monad.

Its constructor is private: a ledger is minted only by `Ledger.ofRef`,
`LedgerStore.ledger`, `modelLedger` and `MandatedTools.toolSetAnonymous`
(`#mints` in `McpGuards` pins the list). A ledger is part of what a mandated
tool's certificate is issued around (`compileOne`, `Tool.Published.ofSpecAround`),
so a caller-written one — a `record` that writes a file, a `history` that
always answers `[]` — would let a "certified" tool do what its document does not
say. Each mint's `record` only appends to the principal's run. A mint applies
the private constructor, so its body is not exported (`@[no_expose]`); the
model ledger's behaviour is exported as equations (`modelLedger_exclusive`,
`modelLedger_history_bind`, `modelLedger_record_bind`, `recording_model`). -/
structure Ledger (m : Type → Type v) (L : Type) where
  private mk ::
  /-- The run so far. -/
  history : m (List L)
  /-- Append one letter. -/
  record : L → m Unit
  /-- Run one call with no other call of this principal in between (Q4). -/
  exclusive : {α : Type} → m α → m α

/-- **The production ledger**: a reference, and a mutex held for the whole
call, so the check and every record of the call are one atomic step for this
principal. -/
@[no_expose] def Ledger.ofRef {L : Type} (r : IO.Ref (List L)) (mx : Std.BaseMutex) : Ledger IO L where
  history := r.get
  record l := r.modify (· ++ [l])
  exclusive x := do
    mx.lock
    try x finally mx.unlock

/-- **Every principal's ledger, in one store** — over HTTP, one per
authenticated grant (`McpNdugueo`'s `principalOf`). Each principal has its own
run and its own mutex, so calls of different principals do not wait for each
other (Q4 is per principal); the store's lock is held only to find or create an
entry. -/
structure LedgerStore (L : Type) where
  entries : IO.Ref (Std.HashMap String (IO.Ref (List L) × Std.BaseMutex))
  lock : Std.BaseMutex

namespace LedgerStore

variable {L : Type}

/-- An empty store. -/
def new : IO (LedgerStore L) := do
  pure { entries := ← IO.mkRef {}, lock := ← Std.BaseMutex.new }

/-- The principal's entry, created empty on its first call. -/
def entry (s : LedgerStore L) (principal : String) : IO (IO.Ref (List L) × Std.BaseMutex) := do
  s.lock.lock
  try
    match (← s.entries.get).get? principal with
    | some e => pure e
    | none =>
      let e := (← IO.mkRef [], ← Std.BaseMutex.new)
      s.entries.modify (·.insert principal e)
      pure e
  finally
    s.lock.unlock

/-- **The principal's ledger.** Built purely, so a per-request server builder
(`VerifiedAccess → Server IO`) can name it; its actions find the entry. -/
@[no_expose] def ledger (s : LedgerStore L) (principal : String) : Ledger IO L where
  history := do (← s.entry principal).1.get
  record l := do (← s.entry principal).1.modify (· ++ [l])
  exclusive x := do
    let (_, mx) ← s.entry principal
    mx.lock
    try x finally mx.unlock

end LedgerStore

/-! ## The operator's declaration -/

/-- **Tools under typed names, and the mandate their calls are held to.** -/
structure MandatedTools (C : Classified.{u}) where
  /-- The tools' names, as a type: a mandate's `callOf` names one. -/
  Name : Type
  [decEq : DecidableEq Name]
  /-- Every name, once. -/
  names : List Name
  mem_names : ∀ n, n ∈ names
  /-- The tool of each name. -/
  tool : Name → EffectTool C
  /-- The dispatch key is unique. -/
  uniqueNames : (names.map fun n => (tool n).name.val).Nodup
  /-- **The mandate**, over calls and the server's operations (0002 §4). -/
  mandate : Fragment (AgentSel Name C.sig.Kind)
  listCache : CacheHint

attribute [instance] MandatedTools.decEq

namespace MandatedTools

variable {C : Classified.{u}} (D : MandatedTools C)

/-- A letter of a principal's run. -/
abbrev Letter := AgentLetter D.Name C.sig.Kind

/-- The agent's vocabulary over this server. -/
abbrev vocab : Vocab (AgentSel D.Name C.sig.Kind) D.Letter :=
  Effects.agentVocab C D.names D.mem_names

/-- **A run the mandate allows.** -/
def Allows (h : List D.Letter) : Prop := (D.mandate.denote D.vocab).allows h

/-- **The question before a call of `n`**, decided (`Effects.check`). -/
def admits (h : List D.Letter) (n : D.Name) : Bool :=
  check C D.names D.mem_names D.mandate h n (D.tool n).spec.post

/-- What a refused call answers: a tool execution error the model reads. -/
def refusal (n : D.Name) : ToolReply (D.tool n).returns :=
  .failed [.text s!"{(D.tool n).toTool.name}: refused before it ran; this call is outside the mandate this server holds its callers to"]

/-- The host, recording each operation's kind before it is performed. -/
def recording {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (o : C.sig.Op) : m (C.sig.Ret o) := do
  L.record (.op (C.sig.kind o))
  h o

/-- **One mandated call**: read the run, check, then refuse or record the
marker and run the tool under the recording host. All of it exclusive. -/
def handle {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (n : D.Name) (i : (D.tool n).In) (v : CallView) :
    m (Outcome (ToolReply (D.tool n).returns)) :=
  L.exclusive do
    let hist ← L.history
    if D.admits hist n then
      L.record (.call n)
      (D.tool n).run (D.recording L h) i v
    else pure (.complete (D.refusal n))

/-- The served tool of one name: `compile`'s listing, `handle`'s handler. -/
def compileOne {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (n : D.Name) : Tool m :=
  { In := (D.tool n).In
    api := (D.tool n).toTool.api
    returns := (D.tool n).returns
    name := (D.tool n).name
    title := (D.tool n).title
    description := (D.tool n).description
    annotations := some (D.tool n).hints
    objectInput := (D.tool n).objectInput
    handler := fun i call => D.handle L h n i call.view
    -- The certificate of `handle`: the tool's body behind its precondition,
    -- run under the recording host, inside the ledger's check and record.
    effects := some (Tool.Published.ofSpecAround (D.tool n).spec (D.tool n).body
      (D.tool n).spec_holds (D.tool n).preRefusal fun _ _ k =>
        L.exclusive do
          let hist ← L.history
          if D.admits hist n then
            L.record (.call n)
            k (D.recording L h)
          else pure (.complete (D.refusal n))) }

/-- **A mandated tool publishes its tool's own document**, postcondition
included: the certificate is of `handle`, the handler `tools/call` runs. -/
theorem compileOne_meta {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (n : D.Name) :
    (D.compileOne L h n).descriptor.metaObject = some (effectsMeta (D.tool n).effectsDoc) := by
  show some (effectsMeta (Tool.Published.ofSpecAround (D.tool n).spec (D.tool n).body
    (D.tool n).spec_holds (D.tool n).preRefusal _).doc) = _
  rw [Tool.Published.ofSpecAround_doc]; rfl

/-- **The mandated tool set**, for one principal's ledger. -/
def toolSet {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) : ToolSet m :=
  { tools := D.names.map (D.compileOne L h)
    uniqueNames := by rw [List.map_map]; exact D.uniqueNames
    listCache := D.listCache }

/-- **An endpoint with no principal** (unauthenticated HTTP): the mandate must
have no budget (Q3) — a budget over calls or operations needs a run to count
against, and there is no one to count for. The obligation `budgetFree` IS the
configuration refusal: a mandate with an `atMost` does not compile here
(`by decide` fails), rather than being served with its budget silently
unenforced. The ledger keeps nothing; `admits_budgetFree` is why that answers
as the real run would. That ledger has no name of its own: a public
`Ledger.none` let `D.toolSet Ledger.none h` serve a budgeted mandate with the
budget silently unenforced (proof audit 2026-11-29, A3), so the only ledger
that keeps nothing is minted here, behind `budgetFree`. -/
@[no_expose] def toolSetAnonymous {m : Type → Type v} [Monad m]
    (budgetFree : D.mandate.budgetFree = true := by decide)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) : ToolSet m :=
  have _ := budgetFree
  D.toolSet { history := pure [], record := fun _ => pure (), exclusive := fun x => x } h

/-- **Without a budget the history does not matter**: for an allowed run, the
check against it is the check against nothing. -/
theorem admits_budgetFree (hb : D.mandate.budgetFree = true) (hist : List D.Letter)
    (hh : D.Allows hist) (n : D.Name) : D.admits hist n = D.admits [] n := by
  simp only [admits, Effects.check, Fragment.afterAll_budgetFree _ hb]
  have h0 : (D.mandate.denote D.vocab).allows [] := (D.mandate.denote D.vocab).allows_nil
  have hh' : (D.mandate.denote D.vocab).allows hist := hh
  simp [hh', h0]

/-- The listing is the compiled tools' listing: a mandate changes no
descriptor. -/
theorem compileOne_descriptor {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (n : D.Name) :
    (D.compileOne L h n).descriptor = ((D.tool n).compile h).descriptor := by
  -- Every field but `_meta` is the same term; `_meta` is the same document,
  -- certified for two different handlers (`handle` and `run`).
  have hm : (D.compileOne L h n).descriptor.metaObject =
      ((D.tool n).compile h).descriptor.metaObject := by
    rw [D.compileOne_meta, EffectTool.descriptor_meta_effects]
  unfold Tool.descriptor
  congr 1
  all_goals exact hm

theorem mem_toolSet {m : Type → Type v} [Monad m] (L : Ledger m D.Letter)
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (t : Tool m) :
    t ∈ (D.toolSet L h).tools ↔ ∃ n, t = D.compileOne L h n := by
  simp only [toolSet, List.mem_map]
  exact ⟨fun ⟨n, _, e⟩ => ⟨n, e.symm⟩, fun ⟨n, e⟩ => ⟨n, D.mem_names n, e.symm⟩⟩

end MandatedTools

/-! ## The model: the world, the world's own history, and the run

Two records of what a principal's calls did, kept apart on purpose:

* the **run** (`Ledgered.run`) — the server's OWN record, the one `check` reads,
  written by `handle` through the ledger, exactly as the IO ledger is;
* the **world's history** (`Effects.Model.traced`, the second component of
  `world`) — the kind of every operation the world was asked to perform,
  appended by the world as it is stepped. No handler writes it.

The theorems keep `Within`: the run is FAITHFUL to the world (its operations
are exactly the world's history) and the mandate allows it. Before 2026-11-29
they kept only "the mandate allows the run", a property of the record checked
against itself: a handler that recorded its call marker and ran the tool on the
bare host kept it (proof audit 2026-11-29, A3 — the `forgetful` handler, now
`Probe.forgetfulSpec`'s counter), and under a write budget it was never refused,
because its run held no writes. -/

/-- **A state holding the world and one principal's run.** -/
structure Ledgered (S L : Type) where
  world : S
  run : List L

/-- The model's ledger: the `run` component. -/
@[no_expose] def modelLedger {S L : Type} : Ledger (StateM (Ledgered S L)) L where
  history := fun s => (s.run, s)
  record l := fun s => ((), { s with run := s.run ++ [l] })
  exclusive x := x

/-- The model's host: the `world` component, stepped by an `Effects.Model`.
At `M.traced` (every theorem below) the world appends each operation's kind to
its own history as it is performed. -/
def modelHost {C : Classified.{u}} {L : Type} (M : Effects.Model C.sig) (o : C.sig.Op) :
    StateM (Ledgered M.State L) (C.sig.Ret o) :=
  fun s => ((M.step o s.world).1, { s with world := (M.step o s.world).2 })

@[simp] theorem modelLedger_exclusive {S L α : Type} (x : StateM (Ledgered S L) α) :
    (modelLedger (S := S)).exclusive x = x := (rfl)

theorem modelLedger_history_bind {S L α : Type} (f : List L → StateM (Ledgered S L) α)
    (s : Ledgered S L) : (modelLedger.history >>= f).run s = (f s.run).run s := (rfl)

theorem modelLedger_record_bind {S L α : Type} (l : L) (x : StateM (Ledgered S L) α)
    (s : Ledgered S L) :
    (modelLedger.record l >>= fun _ => x).run s = x.run { s with run := s.run ++ [l] } := (rfl)

/-- **The operations of a run**, its call markers dropped. -/
def runOps {N K : Type} : List (AgentLetter N K) → List K :=
  List.filterMap fun | .op k => some k | .call _ => none

@[simp] theorem runOps_append {N K : Type} (h t : List (AgentLetter N K)) :
    runOps (h ++ t) = runOps h ++ runOps t := List.filterMap_append

@[simp] theorem runOps_call {N K : Type} (n : N) : runOps [AgentLetter.call (K := K) n] = [] := rfl

@[simp] theorem runOps_ops {N K : Type} (ks : List K) :
    runOps (ks.map (AgentLetter.op (Name := N))) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (k :: ·) ih

/-- A run's operations, read back as letters, are a sub-run of it. -/
theorem runOps_sublist {N K : Type} (h : List (AgentLetter N K)) :
    ((runOps h).map AgentLetter.op).Sublist h := by
  induction h with
  | nil => exact .slnil
  | cons l h ih =>
    cases l with
    | call n => exact .cons _ ih
    | op k => exact .cons_cons _ ih

namespace MandatedTools

variable {C : Classified.{u}} (D : MandatedTools C)

/-- **The run is faithful to the world**: the operations the server recorded
are exactly the operations the world performed, in order. `S` is the world's
own state; the second component is its history (`Effects.Model.traced`). -/
def Faithful {S : Type} (s : Ledgered (S × List C.sig.Kind) D.Letter) : Prop :=
  runOps s.run = s.world.2

/-- **What a mandated server keeps**: a faithful run the mandate allows. -/
def Within {S : Type} (s : Ledgered (S × List C.sig.Kind) D.Letter) : Prop :=
  D.Faithful s ∧ D.Allows s.run

/-- **The world's own history is allowed**: whatever a state `Within` the
mandate records, the operations the world actually performed, read as a run,
are allowed — a statement about the world alone. For a mandate over operations
only (a write budget) it is the whole content; a budget on calls is
the server's own decision and is read from the run (`Within`). -/
theorem world_allowed {S : Type} (s : Ledgered (S × List C.sig.Kind) D.Letter)
    (hs : D.Within s) : D.Allows (s.world.2.map AgentLetter.op) := by
  rw [← hs.1]
  exact Fragment.allows_sublist _ _ (runOps_sublist s.run) hs.2

/-- **The recording host, in the model**: one operation is the world's step,
and the operation's kind appended to the run. The model ledger's `record`, as an
equation, so a dependent can compute a mandated call without unfolding a
ledger's mint. -/
theorem recording_model (M : Effects.Model C.sig) (o : C.sig.Op) (s : Ledgered M.State D.Letter) :
    (D.recording modelLedger (modelHost M) o).run s =
      ((M.step o s.world).1,
        { world := (M.step o s.world).2, run := s.run ++ [.op (C.sig.kind o)] }) := (rfl)

/-- **The recording host records exactly what the world performs**: running a
program under it appends the kinds of one run of the program (`Program.Runs`)
to the run AND, written by the world itself, to the world's history. -/
theorem interp_recording (M : Effects.Model C.sig) {ε : Effects.Footprint C.sig.Kind} {α : Type}
    (p : Effects.Program C.sig ε α) (s : Ledgered M.traced.State D.Letter) :
    ∃ es, p.Runs es ∧
      ((p.interp (D.recording modelLedger (modelHost M.traced))).run s).2.run =
        s.run ++ es.map (fun e => .op (C.sig.kind e.op)) ∧
      ((p.interp (D.recording modelLedger (modelHost M.traced))).run s).2.world.2 =
        s.world.2 ++ es.map (fun e => C.sig.kind e.op) := by
  induction p generalizing s with
  | done a =>
    refine ⟨[], .nil _, ?_, ?_⟩ <;>
    · rw [Effects.Program.interp_done, List.map_nil, List.append_nil]
      rfl
  | op o h k ih =>
    obtain ⟨es, hr, he, hw⟩ := ih (M.traced.step o s.world).1
      { world := (M.traced.step o s.world).2, run := s.run ++ [.op (C.sig.kind o)] }
    refine ⟨⟨o, (M.traced.step o s.world).1⟩ :: es, .op _ hr, ?_, ?_⟩
    all_goals
      have hstep : ((Effects.Program.op o h k).interp (D.recording modelLedger (modelHost M.traced))).run s =
          ((k (M.traced.step o s.world).1).interp (D.recording modelLedger (modelHost M.traced))).run
            { world := (M.traced.step o s.world).2, run := s.run ++ [.op (C.sig.kind o)] } := by
        rw [Effects.Program.interp_op]; rfl
      rw [hstep]
    · rw [he]; simp
    · rw [hw]
      show s.world.2 ++ [C.sig.kind o] ++ _ = _
      simp

/-- How one mandated call runs in the model. -/
theorem handle_run (M : Effects.Model C.sig) (n : D.Name) (i : (D.tool n).In) (v : CallView)
    (s : Ledgered M.State D.Letter) :
    (D.handle modelLedger (modelHost M) n i v).run s =
      if D.admits s.run n then
        ((D.tool n).run (D.recording modelLedger (modelHost M)) i v).run
          { s with run := s.run ++ [.call n] }
      else (.complete (D.refusal n), s) := by
  simp only [MandatedTools.handle, modelLedger_exclusive, modelLedger_history_bind]
  cases D.admits s.run n <;> rfl

/-- **A mandated call keeps the run faithful and allowed** — for every tool,
input, view, model and state. The check reads the history the handler holds;
the call's letters are its marker and the kinds of a run of its body (or none,
for a refused precondition), and the world's history grows by exactly those
kinds; `check_sound` and the tool's `spec_holds` close it. -/
theorem handle_within (M : Effects.Model C.sig) (n : D.Name) (i : (D.tool n).In) (v : CallView)
    (s : Ledgered M.traced.State D.Letter) (hs : D.Within s) :
    D.Within ((D.handle modelLedger (modelHost M.traced) n i v).run s).2 := by
  rw [handle_run]
  cases hadm : D.admits s.run n with
  | false => exact hs
  | true =>
    simp only [↓reduceIte]
    have hc := Effects.check_sound C D.names D.mem_names D.mandate s.run n _ hadm
    cases hpre : (D.tool n).admits i with
    | false =>
      rw [EffectTool.run_refused _ _ _ _ hpre]
      refine ⟨?_, ?_⟩
      · show runOps (s.run ++ [.call n]) = s.world.2
        rw [runOps_append, runOps_call, List.append_nil]; exact hs.1
      · exact hc [] ((Fragment.denote _ _).allows_nil)
    | true =>
      rw [EffectTool.run_admitted _ _ _ _ hpre]
      obtain ⟨es, hr, he, hw⟩ := D.interp_recording M ((D.tool n).body i v)
        { s with run := s.run ++ [.call n] }
      refine ⟨?_, ?_⟩
      · show runOps _ = _
        rw [he, hw]
        have h1 : runOps (s.run ++ [.call n] ++ es.map (fun e => AgentLetter.op (C.sig.kind e.op))) =
            runOps s.run ++ es.map (fun e => C.sig.kind e.op) := by
          rw [runOps_append, runOps_append, runOps_call, List.append_nil]
          congr 1
          have := runOps_ops (N := D.Name) (es.map (fun e => C.sig.kind e.op))
          simpa [List.map_map, Function.comp_def] using this
        rw [h1, hs.1]
      · rw [he]
        have hp : (D.tool n).spec.pre i := of_decide_eq_true hpre
        have hpost := Fragment.allows_of_runs ((D.tool n).spec_holds v i hp) hr
        have := hc _ hpost
        have heq : s.run ++ [.call n] ++ es.map (fun e => AgentLetter.op (C.sig.kind e.op)) =
            s.run ++ AgentLetter.call n :: (es.map (C.sig.kind ∘ Effects.Event.op)).map AgentLetter.op := by
          simp [List.map_map, Function.comp_def]
        show D.Allows (s.run ++ [.call n] ++ es.map (fun e => AgentLetter.op (C.sig.kind e.op)))
        rw [heq]
        exact this

/-- `handle_within`'s second half, as it was stated before 2026-11-29: the run
stays allowed. Kept as the corollary it is; on its own it is the property the
`forgetful` handler also has (`Probe.forgetful_keeps_record`). -/
theorem handle_preserves (M : Effects.Model C.sig) (n : D.Name) (i : (D.tool n).In) (v : CallView)
    (s : Ledgered M.traced.State D.Letter) (hs : D.Within s) :
    D.Allows ((D.handle modelLedger (modelHost M.traced) n i v).run s).2.run :=
  (D.handle_within M n i v s hs).2

end MandatedTools

/-! ## On the dispatcher -/

/-- `x >>= pure ∘ f` leaves the state `x` leaves. -/
theorem StateM.snd_bind_pure {σ α β : Type} (x : StateM σ α) (f : α → β) (st : σ) :
    ((x >>= fun a => pure (f a)).run st).2 = (x.run st).2 := by
  rw [StateT.run_bind]; rfl

/-- **The handlers outside the mandate leave the run and the world's history
alone**: every resource and template reader, prompt handler and completion
handler, from every state, leaves the principal's run and the world's history
as it found them. The mandate speaks of tool calls and the operations their
bodies perform (0002 §4); a handler of another family is not counted, so it must
not record — and, holding no ledger, cannot — and it must not perform an
operation on the world either, since nothing would count it. (Before
2026-11-29 only the run was asked about, so a resource reader that WROTE the
world was outside every theorem's sight; now it is outside the premise, which is
where it belongs until resources carry a footprint of their own — the module's
honest wall.) -/
def LeavesRun {S K L : Type} (s : Server (StateM (Ledgered (S × List K) L))) : Prop :=
  s.Every fun k _ x => k ≠ .tool → ∀ st,
    (x.run st).2.run = st.run ∧ (x.run st).2.world.2 = st.world.2

/-- A server with no resource, prompt or completion handler leaves the run
alone outside its tools, vacuously. -/
theorem LeavesRun.ofTools {S K L : Type} {s : Server (StateM (Ledgered (S × List K) L))}
    (hr : s.resources = none) (hp : s.prompts = none) (hc : s.completions = none) : LeavesRun s :=
  Server.Every.ofTools hr hp hc fun _ _ _ _ _ _ h => absurd rfl h

/-- **Served by `serve`, a principal's run stays faithful to the world and
inside the mandate** — for every request, from every state `Within` it, on a
server whose tools are the mandated tool set over the world `M.traced` and
whose other handlers — resources, templates, prompts, completions — leave the
run and the world's history alone (`LeavesRun`). With `world_allowed`: what the
world was actually made to do is allowed. -/
theorem serve_respects_mandate {C : Classified.{u}} (D : MandatedTools C) (M : Effects.Model C.sig)
    (s : Server (StateM (Ledgered M.traced.State D.Letter)))
    (hts : s.tools = some (D.toolSet modelLedger (modelHost M.traced))) (hother : LeavesRun s)
    (now : Nat) (fresh : s.Fresh) (scope : Scope (StateM (Ledgered M.traced.State D.Letter)))
    (req : Request) (st : Ledgered M.traced.State D.Letter) (hst : D.Within st) :
    D.Within ((serve s now fresh scope req).run st).2 := by
  have keep : ∀ (α : Type) (x : StateM (Ledgered M.traced.State D.Letter) α),
      (∀ st, (x.run st).2.run = st.run ∧ (x.run st).2.world.2 = st.world.2) →
        Keeps (fun st => D.Within st) α x :=
    fun _ _ h st hs => by
      obtain ⟨h1, h2⟩ := h st
      exact ⟨(congrArg runOps h1).trans (hs.1.trans h2.symm), (congrArg D.Allows h1).mpr hs.2⟩
  refine serve_preserves (fun st => D.Within st) s ?_ now fresh scope req st hst
  exact
    { tools := fun ts h t ht i call st hs => by
        obtain rfl : ts = _ := Option.some.inj (h.symm.trans hts)
        obtain ⟨n, rfl⟩ := (D.mem_toolSet modelLedger (modelHost M.traced) t).mp ht
        exact D.handle_within M n i call.view st hs
      prompts := fun ps h p hp args call =>
        keep _ _ (hother.prompts ps h p hp args call (by decide))
      resources := fun rs h r hr call =>
        keep _ _ (hother.resources rs h r hr call (by decide))
      templates := fun rs h t ht uri vars call =>
        keep _ _ (hother.templates rs h t ht uri vars call (by decide))
      completions := fun c h ref arg v =>
        keep _ _ (hother.completions c h ref arg v (by decide)) }

/-- Serve a list of requests, one after another, from a state. -/
def serveAll {σ : Type} (s : Server (StateM σ)) (now : Nat) (fresh : s.Fresh)
    (scope : Scope (StateM σ)) : List Request → σ → σ
  | [], st => st
  | r :: rs, st => serveAll s now fresh scope rs ((serve s now fresh scope r).run st).2

/-- **Any sequence of requests**: the run stays faithful and inside the
mandate after each. -/
theorem serve_all_respect_mandate {C : Classified.{u}} (D : MandatedTools C) (M : Effects.Model C.sig)
    (s : Server (StateM (Ledgered M.traced.State D.Letter)))
    (hts : s.tools = some (D.toolSet modelLedger (modelHost M.traced))) (hother : LeavesRun s)
    (now : Nat) (fresh : s.Fresh) (scope : Scope (StateM (Ledgered M.traced.State D.Letter)))
    (reqs : List Request) (st : Ledgered M.traced.State D.Letter) (hst : D.Within st) :
    D.Within (serveAll s now fresh scope reqs st) := by
  induction reqs generalizing st with
  | nil => exact hst
  | cons r rs ih =>
    exact ih _ (serve_respects_mandate D M s hts hother now fresh scope r st hst)

/-- **A call the check refuses is answered with the refusal, and NOTHING has
happened**: the world and the run are as they were. On `serve`'s output, once
the call reaches the tool (`serve_toolsCall`'s premises). -/
theorem serve_refuses_outside {C : Classified.{u}} (D : MandatedTools C) (M : Effects.Model C.sig)
    (s : Server (StateM (Ledgered M.State D.Letter)))
    (now : Nat) (fresh : s.Fresh) (scope : Scope (StateM (Ledgered M.State D.Letter)))
    (req : Request) (a : Admitted) (cp : CallToolParams) (n : D.Name) (input : (D.tool n).In)
    (rs : InputResponses) (stt : Option String)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp)
    (hts : s.tools = some (D.toolSet modelLedger (modelHost M)))
    (hf : (D.toolSet modelLedger (modelHost M)).tools.find? (·.name.val == cp.name) =
      some (D.compileOne modelLedger (modelHost M) n))
    (hd : (D.compileOne modelLedger (modelHost M) n).decodeArgs cp.arguments = .ok input)
    (hrs : InputResponses.decode cp.inputResponses = .ok rs)
    (ho : openState s.stateSeal
            (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) now
            cp.requestState = .ok stt)
    (st : Ledgered M.State D.Letter) (hout : D.admits st.run n = false) :
    (serve s now fresh scope req).run st =
      ({ id := req.id, notifications := []
         body := finish finishInput s.stateSeal s.stateTtl now fresh a.requestMeta.clientCapabilities
           (.mrtr (stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj [])))
             (.complete ((D.compileOne modelLedger (modelHost M) n).render (D.refusal n)))) },
       st) := by
  rw [serve_toolsCall s now fresh scope req a cp _ _ input rs stt hg hm hp hts hf rfl hd hrs ho]
  have h1 : ((D.compileOne modelLedger (modelHost M) n).handler input
      (mkCall scope a.requestMeta rs stt s.logging)).run st = (.complete (D.refusal n), st) := by
    show (D.handle modelLedger (modelHost M) n input
      (mkCall scope a.requestMeta rs stt s.logging).view).run st = _
    rw [D.handle_run, hout]; rfl
  rw [map_eq_pure_bind, StateT.run_bind, h1]
  rfl

/-! ## Teeth: the property over mandated handlers, and two servers it rejects -/

namespace Probe

/-- The probe's tools, by name. -/
inductive PName where
  | get | put
  deriving DecidableEq, Repr

/-- **The operator's declaration**: `probe_get` and `probe_put`, under "only
calls and observations, at most three calls" — read-only, three calls. -/
def mandated : MandatedTools classified where
  Name := PName
  names := [.get, .put]
  mem_names n := by cases n <;> simp
  tool | .get => getTool | .put => putTool
  uniqueNames := by decide
  mandate := .and (.only [.call, .cls .observe]) (.atMost [.call] 3)
  listCache := { ttlMs := 0, cacheScope := .«private» }

/-- The model's state: the probe's store keeping its own history, and the run. -/
abbrev St := Ledgered model.traced.State mandated.Letter

/-- The model's host, at the probe: the store, which records its own history. -/
abbrev host : (o : classified.sig.Op) → StateM St (classified.sig.Ret o) :=
  modelHost (C := classified) (L := mandated.Letter) model.traced

/-- A mandated server's handlers, as an implementation: one per name. -/
abbrev Handlers :=
  (n : PName) → (mandated.tool n).In → CallView → StateM St (Outcome (ToolReply (mandated.tool n).returns))

/-- **The property**: every handler keeps every state `Within` the mandate —
the run faithful to the world's own history, and allowed. By
`serve_respects_mandate`'s argument (`Mcp.serve_preserves`), a server whose
tool handlers meet it, and whose other handlers leave the run and the world's
history alone, keeps it at the endpoint. -/
def KeepsAllowed (hd : Handlers) : Prop :=
  ∀ n i v (s : St), mandated.Within s → mandated.Within ((hd n i v).run s).2

/-- **The property before 2026-11-29**: the run alone, checked against itself.
Kept to state what it missed (`forgetful_keeps_record`). -/
def KeepsRecordAllowed (hd : Handlers) : Prop :=
  ∀ n i v (s : St), mandated.Allows s.run → mandated.Allows ((hd n i v).run s).2.run

/-- This module's handlers. -/
def checked : Handlers := mandated.handle modelLedger host

/-- **Counter: records and runs, never checks** — a server with a ledger and
no question asked of it. -/
def unchecked : Handlers := fun n i v => do
  modelLedger.record (.call n)
  (mandated.tool n).run (mandated.recording modelLedger host) i v

/-- **Counter: runs first, checks afterwards** — the monitor reading of a
mandate, refusing a call whose effects have already happened. -/
def checkedAfter : Handlers := fun n i v => do
  let hist ← modelLedger.history
  modelLedger.record (.call n)
  let o ← (mandated.tool n).run (mandated.recording modelLedger host) i v
  pure (if mandated.admits hist n then o else .complete (mandated.refusal n))

/-- **Counter: checks and records the call, then runs the tool on the bare
host** — `handle` with `recording` forgotten (proof audit 2026-11-29, A3). Its
run never holds an operation, so under a budget on operations
(at most `n` writes) it is never refused. -/
def forgetful : Handlers := fun n i v => do
  let hist ← modelLedger.history
  if mandated.admits hist n then
    modelLedger.record (.call n)
    (mandated.tool n).run host i v
  else pure (.complete (mandated.refusal n))

/-- Three calls of `probe_get` made, each one read — and the store's own
history holds the three reads. -/
def threeGets : St :=
  { world := (0, [.get, .get, .get])
    run := (List.replicate 3 [AgentLetter.call PName.get, .op Kind.get]).flatten }

theorem threeGets_within : mandated.Within threeGets := by
  unfold MandatedTools.Within MandatedTools.Faithful MandatedTools.Allows; decide

/-- What a fourth `probe_get` call leaves, run without a check: the three
calls, a fourth marker, and the reads of a run of the body. -/
def afterFourth (es : List (Effects.Event classified.sig)) : List mandated.Letter :=
  threeGets.run ++ [.call .get] ++ es.map (fun e => .op (classified.sig.kind e.op))

/-- A fourth call is outside the mandate, whatever the body read: its
marker alone breaks the budget, and the mandate is prefix-closed. -/
theorem afterFourth_out (es : List (Effects.Event classified.sig)) :
    ¬ mandated.Allows (afterFourth es) := by
  intro h
  have hp : (mandated.mandate.denote mandated.vocab).allows (threeGets.run ++ [.call .get]) :=
    (mandated.mandate.denote mandated.vocab).prefixClosed _ _ h
  revert hp
  decide

/-- The unchecked server's fourth call: some run of the body, after the marker. -/
theorem unchecked_state :
    ∃ es, ((unchecked .get (⟨0⟩ : Args) call.view).run threeGets).2.run = afterFourth es := by
  obtain ⟨es, -, he, -⟩ := mandated.interp_recording model
    ((mandated.tool .get).body (⟨0⟩ : Args) call.view)
    { threeGets with run := threeGets.run ++ [.call .get] }
  refine ⟨es, ?_⟩
  have hrun := EffectTool.run_admitted (mandated.recording modelLedger host) (mandated.tool .get)
    (⟨0⟩ : Args) call.view rfl
  exact (congrArg (fun p => (StateT.run p { threeGets with run := threeGets.run ++ [.call .get] }).2.run)
    hrun).trans he

/-- Checking afterwards: the same, since the check comes after the run. -/
theorem checkedAfter_state :
    ∃ es, ((checkedAfter .get (⟨0⟩ : Args) call.view).run threeGets).2.run = afterFourth es := by
  obtain ⟨es, -, he, -⟩ := mandated.interp_recording model
    ((mandated.tool .get).body (⟨0⟩ : Args) call.view)
    { threeGets with run := threeGets.run ++ [.call .get] }
  refine ⟨es, ?_⟩
  show ((((mandated.tool .get).run (mandated.recording modelLedger host) (⟨0⟩ : Args)
      call.view) >>= fun o => pure (if mandated.admits threeGets.run .get then o
        else .complete (mandated.refusal .get))).run
    { threeGets with run := threeGets.run ++ [.call .get] }).2.run = _
  have hrun := EffectTool.run_admitted (mandated.recording modelLedger host) (mandated.tool .get)
    (⟨0⟩ : Args) call.view rfl
  exact (congrArg Ledgered.run (StateM.snd_bind_pure _ _ _)).trans
    ((congrArg (fun p => (StateT.run p { threeGets with run := threeGets.run ++ [.call .get] }).2.run)
      hrun).trans he)

/-- Any handler family whose fourth call leaves `afterFourth es` is not
`KeepsAllowed`. -/
theorem fourth_breaks (hd : Handlers)
    (hs : ∃ es, ((hd .get (⟨0⟩ : Args) call.view).run threeGets).2.run = afterFourth es) :
    ¬ KeepsAllowed hd := by
  intro h
  obtain ⟨es, he⟩ := hs
  have := (h .get (⟨0⟩ : Args) call.view threeGets threeGets_within).2
  rw [he] at this
  exact afterFourth_out es this

/-- **`Formality.Spec`: the check before the call, against a server that never
checks.** The fourth call of a three-call budget is admitted by the counter. -/
def uncheckedSpec : Formality.Spec Handlers where
  prop := KeepsAllowed
  impl := checked
  satisfies n i v s hs := mandated.handle_within model n i v s hs
  counter := unchecked
  rejects := fourth_breaks _ unchecked_state

/-- **`Formality.Spec`: refuse up front, against a server that runs the tool and
checks afterwards.** Its refusal comes after the fourth call's read is done. -/
def afterSpec : Formality.Spec Handlers where
  prop := KeepsAllowed
  impl := checked
  satisfies n i v s hs := mandated.handle_within model n i v s hs
  counter := checkedAfter
  rejects := fourth_breaks _ checkedAfter_state

/-! ### The forgetful handler -/

/-- The empty start: nothing done, nothing recorded. -/
def start : St := { world := (0, []), run := [] }

theorem start_within : mandated.Within start := by
  unfold MandatedTools.Within MandatedTools.Faithful MandatedTools.Allows; decide

/-- `probe_get`'s body, interpreted: one `get`, whatever the host. -/
theorem get_body_interp (h : (o : classified.sig.Op) → StateM St (classified.sig.Ret o))
    (v : CallView) :
    ((mandated.tool .get).body (⟨0⟩ : Args) v).interp h =
      (h .get >>= fun _ => pure (.complete (.ok []))) := by
  show (getTool.body (⟨0⟩ : Args) v).interp h = _
  simp only [getTool, EffectTool.body, Effects.Program.bind_eq, Effects.Program.perform_eq,
    Effects.Program.op_bind, Effects.Program.done_bind, Effects.Program.interp_op,
    Effects.Program.interp_done, Effects.Program.pure_eq]
  rfl

/-- **What the forgetful handler leaves after one `probe_get`**: the world has
performed a read, and the run records the call and no read. -/
theorem forgetful_first :
    ((forgetful .get (⟨0⟩ : Args) call.view).run start).2 =
      { world := (0, [.get]), run := [.call .get] } := by
  show (((mandated.tool .get).run host (⟨0⟩ : Args) call.view).run
      { start with run := [.call .get] }).2 = _
  rw [EffectTool.run_admitted host (mandated.tool .get) (⟨0⟩ : Args) call.view rfl,
    get_body_interp]
  rfl

/-- **`Formality.Spec`: the run is the world's, against a server that records
the call and forgets the operations.** The counter is exactly the audit's
`forgetful` handler; it is rejected at its first call, where the world has
read once and the run says it has not. -/
def forgetfulSpec : Formality.Spec Handlers where
  prop := KeepsAllowed
  impl := checked
  satisfies n i v s hs := mandated.handle_within model n i v s hs
  counter := forgetful
  rejects h := by
    have := (h .get (⟨0⟩ : Args) call.view start start_within).1
    rw [forgetful_first] at this
    revert this
    unfold MandatedTools.Faithful
    decide

/-- **Why the property changed**: the forgetful handler keeps the property as
it was stated before 2026-11-29 — the run checked against itself. So no `Spec`
over that property could have had it as a counter. -/
theorem forgetful_keeps_record : KeepsRecordAllowed forgetful := by
  intro n i v s hs
  show mandated.Allows ((do
      let hist ← modelLedger.history
      if mandated.admits hist n then
        modelLedger.record (.call n)
        (mandated.tool n).run host i v
      else pure (.complete (mandated.refusal n)) : StateM St _).run s).2.run
  rw [modelLedger_history_bind]
  cases hadm : mandated.admits s.run n with
  | false => exact hs
  | true =>
    simp only [↓reduceIte]
    have hc := Effects.check_sound classified mandated.names mandated.mem_names mandated.mandate
      s.run n _ hadm
    -- The bare host never touches the run: whatever the body does, the run is
    -- the old one and the marker.
    have hrun : ∀ {α : Type} {ε : Effects.Footprint classified.sig.Kind}
        (p : Effects.Program classified.sig ε α) (s' : St), ((p.interp host).run s').2.run = s'.run := by
      intro α ε p
      induction p with
      | done a => intro s'; rw [Effects.Program.interp_done]; rfl
      | op o h k ih =>
        intro s'
        rw [Effects.Program.interp_op, StateT.run_bind]
        exact ih _ _
    have hmark : mandated.Allows (s.run ++ [.call n]) := hc [] ((Fragment.denote _ _).allows_nil)
    show mandated.Allows (((mandated.tool n).run host i v).run { s with run := s.run ++ [.call n] }).2.run
    cases hpre : (mandated.tool n).admits i with
    | false => rw [EffectTool.run_refused _ _ _ _ hpre]; exact hmark
    | true => rw [EffectTool.run_admitted _ _ _ _ hpre, hrun]; exact hmark

/-! ### The honest wall, as a theorem: a handler that skips the call marker

The world's history records operations; a call marker is the server's own
record. So `Within` attests operations, and attests calls only as faithfully as
the handler writes its marker. `markerless` checks, then runs the tool under the
recording host WITHOUT recording `.call n`: four calls of `probe_get`, under a
mandate of at most three calls, all admitted, and the end state is `Within`. No
property over the world's history can tell it from `checked`, because the world
cannot see a call. Whether the framework should perform a world-recorded "call
begins" operation, so that this handler leaves the world's history and the run
apart, is an open design question. -/

/-- **Checks, then runs the tool under the recording host, never recording the
call.** -/
def markerless : Handlers := fun n i v => do
  let hist ← modelLedger.history
  if mandated.admits hist n then (mandated.tool n).run (mandated.recording modelLedger host) i v
  else pure (.complete (mandated.refusal n))

/-- `k` reads done, no call recorded. -/
def gets (k : Nat) : St :=
  { world := (0, List.replicate k .get), run := List.replicate k (.op .get) }

/-- One admitted `probe_get` under `markerless`: the world reads, the run gains
the read and no marker. -/
theorem markerless_get (s : St) (h : mandated.admits s.run .get = true) :
    ((markerless .get (⟨0⟩ : Args) call.view).run s).2 =
      { world := (s.world.1, s.world.2 ++ [.get]), run := s.run ++ [.op .get] } := by
  have e : (markerless .get (⟨0⟩ : Args) call.view).run s =
      ((mandated.tool .get).run (mandated.recording modelLedger host) (⟨0⟩ : Args) call.view).run s := by
    unfold markerless
    rw [modelLedger_history_bind, h]
    rfl
  rw [e, EffectTool.run_admitted (mandated.recording modelLedger host) (mandated.tool .get)
    (⟨0⟩ : Args) call.view rfl, get_body_interp, StateT.run_bind, mandated.recording_model]
  rfl

theorem markerless_next (k : Nat) (h : mandated.admits (gets k).run .get = true) :
    ((markerless .get (⟨0⟩ : Args) call.view).run (gets k)).2 = gets (k + 1) := by
  rw [markerless_get _ h]
  simp [gets, List.replicate_succ']

/-- **Four calls under a three-call budget, and `Within` holds**: from nothing,
`markerless` is admitted four times — its run never holds a call — and the
state it leaves is faithful to the world (four reads) and allowed. `checked`
refuses the fourth (`get_fourth_refused`). -/
theorem markerless_escapes_call_budget :
    ((markerless .get (⟨0⟩ : Args) call.view).run
        ((markerless .get (⟨0⟩ : Args) call.view).run
          ((markerless .get (⟨0⟩ : Args) call.view).run
            ((markerless .get (⟨0⟩ : Args) call.view).run start).2).2).2).2 = gets 4 ∧
      mandated.Within (gets 4) := by
  refine ⟨?_, by unfold MandatedTools.Within MandatedTools.Faithful MandatedTools.Allows gets; decide⟩
  have h0 : start = gets 0 := rfl
  rw [h0, markerless_next 0 (by decide), markerless_next 1 (by decide),
    markerless_next 2 (by decide), markerless_next 3 (by decide)]

/-- **A writing tool is refused at the first call**: `probe_put`'s
specification (its footprint, `[put]`, a `mutate` kind) is outside "only
observations", with nothing done yet. -/
theorem put_refused_first : mandated.admits [] .put = false := by decide

/-- And `probe_get` is admitted, three times, and not a fourth. -/
theorem get_admitted : mandated.admits [] .get = true := by decide
theorem get_fourth_refused : mandated.admits threeGets.run .get = false := by decide

end Probe

end Mcp
