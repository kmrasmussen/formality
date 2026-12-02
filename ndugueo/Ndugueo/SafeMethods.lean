-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
public import Spec

public section
@[expose] section

/-!
# `Ndugueo.SafeMethods` — RFC 9110 §9.2.1, for every route of every app

> "Request methods are considered 'safe' if their defined semantics are
> essentially read-only; i.e., the client does not request, and does not
> expect, any state change on the origin server as a result of applying a
> safe method to a target resource." — RFC 9110 §9.2.1

The instance was settled on 2026-11-09 (Ndugueo refuses a state change a
safe request did not ask for) and the mechanism on 2026-11-10 (handlers are
programs as data, the dispatcher their one interpreter). This module is the
statement at the level an application is written at.

## What is proved

* `runProgram_model` — the function the dispatcher runs a route's program with
  (`Route.runProgram`, at `ContextAsync` with the app's `Caps`), run at the
  model's handlers, IS `Program.run` against `Effect.model`. So what follows
  is about the dispatcher's own function, at a different monad
  (formality-effects `interp_stateM`), not about a parallel definition.
* **`safe_invisible`** — for every route of every app, on GET, HEAD or OPTIONS
  without an exemption: its footprint mutates nothing, and whatever program
  that footprint admits — the route's own, for every request — leaves the
  origin's state (the rows) as it was and is invisible to every later program
  of any footprint, in whatever environment (time, entropy) that program is
  given (formality-effects `safe_invisible_env`, with `Effect.wellClassified`).
  There is no per-route proof: `Route.safeOk` is in the route's type.
* `refresh_invisible` — the same for `App.refresh`, which runs before every
  request (the handler design's §4 hole, now a program).
* `safeSpec` — the property has teeth: stated over the UNTYPED dispatch table
  (`Erased`), where a GET that writes can be written, it holds of every app's
  table (`App.safe`) and fails for the realistic mistake, a `GET /inbox` that
  marks the messages read.
* `egressSpec` (the registered-primitive rule) — the same table property covers the PEERS a
  program reaches through a registered primitive (outbound HTTP): a GET that
  tells a peer to change state fails it, against an outside that counts such
  requests.

## What it does not cover — counted, not hidden

A route with no `program` is a legacy ambient handler (`ContextAsync`, which
lifts `IO`); nothing here is claimed of it. `Census` counts those routes per
app, the safe-method ones by name, so the remaining migration debt is a number
an app's suite reports and pins (a blog app: `Test/Effects.lean`). The census
goes to zero, then the escape is deleted (the handler design's §5).

What every result rests on is in `Ndugueo.Effect`'s docstring: SQLite behaves
like `Orm.Rows`, an app's `Caps` are honest, time and entropy are the
environment.
-/

namespace Ndugueo

namespace SafeMethods

open Effect

variable {Env : Type}

/-! ## The dispatcher's runner, at the model -/

/-- **`Route.runProgram` at the model is `run`** — on a safe method through
`execSafe` with the read handlers, otherwise through `exec`. -/
theorem runProgram_model {Deps In Out Err : Type} [ApiType In] [ApiType Out] [ApiErrorLike Err]
    (r : Route Deps In Out Err) (ans : Answers) (O : Effects.Outside) {α : Type}
    (p : Effect.Program r.footprint α) (w : World O.Ω) :
    (r.runProgram (Handlers.model ans O) p).run w = p.run (model ans O) w := by
  unfold Route.runProgram
  split
  · exact execSafe_model ans O _ p w
  · exact exec_model ans O p w

/-- The same, for a mounted route. -/
theorem _root_.Ndugueo.AnyRoute.runProgram_model (r : AnyRoute Env) (ans : Answers)
    (O : Effects.Outside) {α : Type} (p : Effect.Program r.footprint α) (w : World O.Ω) :
    (r.runProgram (Handlers.model ans O) p).run w = p.run (model ans O) w := by
  cases r with
  | mk Deps In Out Err iIn iOut iErr kind rt provide envOf =>
    exact SafeMethods.runProgram_model rt ans O p w

/-! ## The theorem -/

/--
**RFC 9110 §9.2.1, for every route of every app.** A route on GET, HEAD or
OPTIONS without an exemption has a footprint that mutates nothing; and every
program that footprint admits — so the route's program, for every request —
run as the dispatcher runs it, leaves the origin's state (the rows) exactly as
it was, leaves every peer it reached through a registered primitive (outbound
HTTP) as it was, for every lawful outside `O` (`Effects.Outside`: RFC 9110
§9.2.1's allocation — a request of a safe method asks for no change), and
every later program, of any footprint, in any environment `e` (its own time,
its own entropy), computes exactly what it would have computed had the
request never been served.

"In any environment", not "in the environment the safe request left": a
program that drew a nonce consumed entropy, so a later draw from what is left
answers differently — which is not a state change §9.2.1 is about, and not one
a later request can tell apart from its own fresh entropy.

`app` and `hr` are not used by the proof, and that is the point: the guarantee
is in the route's type (`Route.safeOk`), so an app cannot be assembled from
routes that break it.
-/
theorem safe_invisible (app : App Env) (r : AnyRoute Env) (_hr : r ∈ app.routes)
    (hm : r.method.isSafe = true) (he : r.exemption = none) :
    Effects.NoMutate safety r.footprint ∧
    ∀ (ans : Answers) (O : Effects.Outside) {α : Type} (p : Effect.Program r.footprint α)
      (w : World O.Ω) {δ : Effect.Footprint} {β : Type} (q : Effect.Program δ β) (e : (env ans O).E),
      ((r.runProgram (Handlers.model ans O) p).run w).2.rows = w.rows ∧
      ((r.runProgram (Handlers.model ans O) p).run w).2.outside = w.outside ∧
      (q.run (model ans O) ((env ans O).set ((r.runProgram (Handlers.model ans O) p).run w).2 e)).1
        = (q.run (model ans O) ((env ans O).set w e)).1 := by
  refine ⟨r.safeOk hm he, fun ans O α p w δ β q e => ?_⟩
  rw [AnyRoute.runProgram_model]
  have hv := Effects.Program.run_preservesIn (wellClassified ans O) (r.safeOk hm he) p w
  simp only [World.visible, Prod.mk.injEq] at hv
  exact ⟨hv.1, hv.2,
    (Effects.Program.safe_invisible_env (wellClassified ans O) (r.safeOk hm he) p q w e).1⟩

/-- **The per-request refresh is invisible**: run as the dispatcher runs it
(`App.refreshed`, by `execSafe` with the read handlers), it leaves the
origin's state as it was, for every app and every environment. -/
theorem refresh_invisible (app : App Env) (ans : Answers) (O : Effects.Outside)
    (e : Env) (w : World O.Ω) :
    ((execSafe (Handlers.model ans O).toRead refreshFootprint_noMutate (app.refresh e)).run w).2.rows
      = w.rows := by
  rw [execSafe_model]
  exact congrArg Prod.fst
    (Effects.Program.run_preservesIn (wellClassified ans O) refreshFootprint_noMutate _ w)

/-! ## The untyped table, and the Spec -/

/-- **A route as an untyped dispatcher sees it**: a method, an exemption, and
a program that may do anything in the signature. Today's `ContextAsync`
handlers are this type at its most permissive — so it is the type in which the
mistake can be written, and the one the `Spec` quantifies over. -/
structure Erased where
  method : Method
  exemption : Option Exemption
  Arg : Type
  Res : Type
  program : Arg → Effect.Program sig.every Res

/-- A program route, erased. Changes the index only (`Program.run_weaken`). -/
def _root_.Ndugueo.AnyRoute.erase? (r : AnyRoute Env) : Option Erased :=
  r.program.map fun p =>
    { method := r.method, exemption := r.exemption
      Arg := r.Deps × r.In × RequestContext r.reads, Res := Except r.Err r.Out
      program := fun a => (p a.1 a.2.1 a.2.2).weaken (sig.subsumes_every _) }

/-- An app's program routes, erased. -/
def _root_.Ndugueo.App.erased (app : App Env) : List Erased := app.routes.filterMap AnyRoute.erase?

/-- **§9.2.1 over an untyped table**: every entry on a safe method without an
exemption, for every argument, every lawful outside and from every world,
leaves what a later request can see — the rows and the peers' state — as it
was. -/
def SafeTable (t : List Erased) : Prop :=
  ∀ e ∈ t, e.method.isSafe = true → e.exemption = none →
    ∀ (ans : Answers) (O : Effects.Outside) (a : e.Arg) (w : World O.Ω),
      ((e.program a).run (model ans O) w).2.visible = w.visible

/-- **Every app's table is safe** — by the routes' types. -/
theorem _root_.Ndugueo.App.safe (app : App Env) : SafeTable app.erased := by
  intro e he hm hx ans O a w
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp he
  unfold AnyRoute.erase? at hr
  cases hp : r.program with
  | none => rw [hp] at hr; cases hr
  | some p =>
    rw [hp] at hr
    cases hr
    exact (congrArg (fun x : _ × World O.Ω => x.2.visible)
      (Effects.Program.run_weaken (model ans O) _ _ (w : (model ans O).State))).trans
      (Effects.Program.run_preservesIn (wellClassified ans O) (r.safeOk hm hx) _ w)

/-! ### The mistake

A mailbox: `messages(id, read)`. `GET /inbox` lists the messages; the
mistake is the "opening it marks it read" feature shipped on GET — so a link
prefetcher, a crawler or a mail scanner marks a person's mail read. -/

namespace Inbox

/-- The table. -/
@[reducible] def messages : Orm.Table :=
  { name := "messages"
    columns := [{ name := "id", type := .int, primaryKey := true }, { name := "read", type := .int }] }

/-- `messages.read`. -/
@[reducible] def readCol : Orm.ColRef messages := ⟨{ name := "read", type := .int }, by decide⟩

/-- `messages.id`. -/
@[reducible] def idCol : Orm.ColRef messages := ⟨{ name := "id", type := .int, primaryKey := true }, by decide⟩

/-- Every message. -/
def listAll : Orm.Reads (Array Int64) := do
  return (← Orm.Reads.rows ({ project := [idCol] } : Orm.Select messages))

/-- Mark every message read. -/
def markAllRead : Orm.Txn String Nat := Orm.Txn.update { set := [{ col := readCol, value := (1 : Int64) }] }

/-- `GET /inbox`, as an app writes it: a read. -/
def inbox : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/inbox"
  footprint := [.dbRead]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.read listAll
    return .ok {}

/-- An app with the inbox. -/
def app : App Unit where
  info := { title := "inbox", version := "0" }
  env := ()
  deployment := .anyHost "a model, never served"
  routes := [anyRoute id inbox]

/-- **The counter**: `GET /inbox` that marks every message read. As a `Route`
it does not compile (`test/SafeMethod.lean`); as an untyped entry it can be
written, and this is it. -/
def marksRead : Erased where
  method := .get
  exemption := none
  Arg := Unit
  Res := Unit
  program _ := do
    let _ ← Effect.read listAll
    let _ ← Effect.write markAllRead
    return ()

/-- **What the counter does, against any model**: the read's step, then the
write's, and nothing else — stated through the language's equations
(`perform_eq`, `op_bind`, `done_bind`, `run_op`, `run_done`), not by running
the interpreter's body, which formality-effects does not expose
. The rejection below decides only what remains: one model's
two steps on one world. -/
theorem marksRead_run (M : Effects.Model sig) (s : M.State) :
    (marksRead.program ()).run M s
      = ((), (M.step (.write markAllRead) (M.step (.read listAll) s).2).2) := by
  simp only [marksRead, Effect.read, Effect.write, Effects.Program.bind_eq,
    Effects.Program.pure_eq, Effects.Program.perform_eq, Effects.Program.op_bind,
    Effects.Program.done_bind, Effects.Program.run_op, Effects.Program.run_done]

/-- One unread message, beside a given outside. -/
def oneUnread {Ω : Type} (ω : Ω) : World Ω :=
  { rows := [("messages", [[("id", .int 1), ("read", .int 0)]])], clock := 0, appClock := 0
    entropy := fun _ => 0, outside := ω }

/-- Whether the stored messages are unread, by the reference semantics'
comparison — a decidable observation of the rows. -/
def unread (rows : Orm.Rows) : List Bool :=
  (rows.table "messages").map fun r => r.compares "read" (.int 0) .eq

end Inbox

/-- **§9.2.1 has teeth at the App level**: every app's untyped table satisfies
it (`App.safe`), and the inbox that marks its messages read on `GET` does not —
from one unread message, under any answer function, the GET leaves it read. -/
def safeSpec : Formality.Spec (List Erased) where
  prop := SafeTable
  impl := App.erased Inbox.app
  satisfies := App.safe Inbox.app
  counter := [Inbox.marksRead]
  rejects h := by
    have hw := h Inbox.marksRead (List.mem_singleton_self _) rfl rfl
      (fun _ s => Orm.Statement.noRows s) Effects.Outside.counting () (Inbox.oneUnread (0 : Nat))
    have hr : ((Inbox.marksRead.program ()).run
        (model (fun _ s => Orm.Statement.noRows s) Effects.Outside.counting)
        (Inbox.oneUnread (0 : Nat))).2.rows = (Inbox.oneUnread (0 : Nat)).rows := congrArg Prod.fst hw
    have : Inbox.unread ((Inbox.marksRead.program ()).run
        (model (fun _ s => Orm.Statement.noRows s) Effects.Outside.counting)
        (Inbox.oneUnread (0 : Nat))).2.rows = Inbox.unread (Inbox.oneUnread (0 : Nat)).rows := by
      rw [hr]
    revert this
    rw [Inbox.marksRead_run (model (fun _ s => Orm.Statement.noRows s) Effects.Outside.counting)
      (Inbox.oneUnread (0 : Nat))]
    decide

/-! ### The environment has teeth too

`wellClassified` lets an `observe` operation change the environment and
nothing else. The plausible mistake it must refuse: a sign-in start that
REMEMBERS the nonces it issued — "so the callback can check them" — in a
table. Drawing is environment; remembering is origin state, and a later
request can read it. -/

/-- A step function: what the model does per operation, over an outside `O`. -/
abbrev Stepper (O : Effects.Outside) := (o : Op) → World O.Ω → o.Ret × World O.Ω

/-- The model a step function defines. -/
def modelOf {O : Effects.Outside} (st : Stepper O) : Effects.Model sig where
  State := World O.Ω
  step := st

/-- The environment of any such model: the clocks, the entropy stream and the
keys — `Effect.env`'s, restated for any stepper (a copy: a field added to one
must be added to the other, as `World.clockSub` was). -/
def envOf {O : Effects.Outside} (st : Stepper O) : Effects.Environment (modelOf st) where
  E := (Nat × Fin 1000) × Nat × (Nat → UInt8) × (Crypto.Purpose → ByteArray)
  get w := ((w.clock, w.clockSub), w.appClock, w.entropy, w.keys)
  set w e := { w with clock := e.1.1, clockSub := e.1.2, appClock := e.2.1, entropy := e.2.2.1, keys := e.2.2.2 }
  get_set _ _ := rfl

/-- No rows answer anything. -/
noncomputable def noRowsAns : Answers := fun _ s => Orm.Statement.noRows s

/-- **The counter**: a draw that also records an issued nonce in a table. -/
noncomputable def recordsNonces : Stepper Effects.Outside.still
  | .random n, w =>
    (World.draw w.entropy n,
      { w with rows := ("issued_nonces", [[("bytes", .int (Int64.ofNat n))]]) :: w.rows
               entropy := fun i => w.entropy (i + n) })
  | o, w => step noRowsAns Effects.Outside.still o w

/-- An empty world, beside a given outside. -/
def emptyWorld {Ω : Type} (ω : Ω) : World Ω :=
  { rows := [], clock := 0, appClock := 0, entropy := fun _ => 0, outside := ω }

/-- **Drawing is an observation of the environment, and remembering is not**:
the real model satisfies the classification premise; the one whose draw
records the nonce in a table does not — from the empty world, a one-byte draw
leaves a row behind. -/
noncomputable def entropySpec : Formality.Spec (Stepper Effects.Outside.still) where
  prop st := Effects.WellClassifiedIn safety (modelOf st) World.visible (envOf st)
  impl := step noRowsAns Effects.Outside.still
  satisfies := wellClassified noRowsAns Effects.Outside.still
  counter := recordsNonces
  rejects h := by
    have := congrArg World.rows (h.observe (.random 1) (emptyWorld ()) rfl)
    simp [recordsNonces, modelOf, envOf, emptyWorld] at this

/-! ### Outbound requests have teeth too (the registered-primitive rule)

A route's program reaches a peer only through a registered primitive
(formality-effects `Effects.Registry`; outbound HTTP is the HTTP client layer's
registration), whose kind carries its class. The plausible mistake: a page
view that tells a peer something happened — `GET /unsubscribe` that calls the
mailing provider's API, a GET that fires a webhook. As a `Route` it does not
compile (`safeOk`; `test/SafeMethod.lean`); as an untyped entry it can be
written, and `SafeTable` — which now says the PEERS' state is unchanged too —
rejects it against an outside that counts the requests that may change it.

`Remote` is a stand-in primitive with no registration in this library: a
mint here would be one more line in every app's `#uses
Effects.Registration.register` pin. The Spec is stated for EVERY registration
of it. -/

namespace Remote

/-- Ask a peer for a value, or tell it to move one on. -/
inductive Op where
  | peek
  | bump

/-- `peek` observes the network; `bump` may change it. -/
def kind : Op → Effects.Primitive.Kind
  | .peek => ⟨.net, .observe⟩
  | .bump => ⟨.net, .mutate⟩

/-- The domain's statement: `peek` asks for no change, `bump` does. -/
def inert : Op → Prop
  | .peek => True
  | .bump => False

/-- The stand-in primitive. -/
def primitive : Effects.Primitive where
  Op := Op
  Ret _ := Unit
  kind := kind
  inert := inert
  admissible o h := by
    cases o with
    | peek => trivial
    | bump => exact absurd rfl h
  nonempty _ := ⟨()⟩

end Remote

/-- **The counter**: `GET` that tells the peer to move on. -/
def bumpsOnGet (r : Effects.Registration Remote.primitive) : Erased where
  method := .get
  exemption := none
  Arg := Unit
  Res := Unit
  program _ := do
    let _ ← Effect.call r Remote.Op.bump
    return ()

/-- **What the counter does, against any model**: the one mutating call's
step, stated through the language's equations as `Inbox.marksRead_run` is. -/
theorem bumpsOnGet_run (r : Effects.Registration Remote.primitive) (M : Effects.Model sig)
    (s : M.State) :
    ((bumpsOnGet r).program ()).run M s
      = ((), (M.step (.registered Remote.primitive r Remote.Op.bump) s).2) := by
  simp only [bumpsOnGet, Effect.call, Effects.Program.bind_eq, Effects.Program.pure_eq,
    Effects.Program.perform_eq, Effects.Program.op_bind, Effects.Program.done_bind,
    Effects.Program.run_op, Effects.Program.run_done]

/-- **§9.2.1 covers the peers**: every app's table satisfies `SafeTable`,
whose visible state is the rows AND the outside; a GET performing a mutating
registered operation does not — from an empty world, the counting outside
moves from 0 to 1. For every registration of the stand-in primitive. -/
noncomputable def egressSpec (r : Effects.Registration Remote.primitive) :
    Formality.Spec (List Erased) where
  prop := SafeTable
  impl := App.erased Inbox.app
  satisfies := App.safe Inbox.app
  counter := [bumpsOnGet r]
  rejects h := by
    have hw := congrArg Prod.snd (h (bumpsOnGet r) (List.mem_singleton_self _) rfl rfl noRowsAns
      Effects.Outside.counting () (emptyWorld (0 : Nat)))
    rw [bumpsOnGet_run r (model noRowsAns Effects.Outside.counting) (emptyWorld (0 : Nat))] at hw
    simp [model, step, Effects.Outside.counting, Remote.primitive, Remote.inert, World.visible,
      emptyWorld] at hw

/-! ## The census -/

/-- A route, named as a reader of the census reads it. -/
def _root_.Ndugueo.AnyRoute.name (r : AnyRoute Env) : String := s!"{r.method.httpName} {r.path}"

/-- **What remains of the migration, for one app.** -/
structure Census where
  /-- Routes whose handler is a program. -/
  programs : List String
  /-- Legacy routes on an unsafe method: ambient `IO`, no §9.2.1 question. -/
  legacy : List String
  /-- Legacy routes on a SAFE method: §9.2.1 unchecked. The number that
  matters most. -/
  legacySafe : List String
  /-- Program routes on a safe method that mutate under an exemption. -/
  exempt : List (String × Exemption)
  /-- The app runs ambient `IO` before every request (`App.perRequest`). -/
  ambientRefresh : Bool
  deriving DecidableEq, Repr

/-- The census of a route list. -/
def Census.ofRoutes (routes : List (AnyRoute Env)) (ambientRefresh : Bool) : Census where
  programs := (routes.filter (·.isProgram)).map (·.name)
  legacy := (routes.filter fun r => !r.isProgram && !r.method.isSafe).map (·.name)
  legacySafe := (routes.filter fun r => !r.isProgram && r.method.isSafe).map (·.name)
  exempt := routes.filterMap fun r =>
    if r.isProgram && r.method.isSafe then r.exemption.map (r.name, ·) else none
  ambientRefresh

/-- **An app's census.** -/
def _root_.Ndugueo.App.census (app : App Env) : Census := Census.ofRoutes app.routes app.perRequest.isSome

/-- The migration debt, as one number: legacy routes, and the ambient refresh
if there is one. Zero is the goal. -/
def Census.debt (c : Census) : Nat :=
  c.legacy.length + c.legacySafe.length + (if c.ambientRefresh then 1 else 0)

/-- One line for a log. -/
def Census.render (c : Census) : String :=
  let names (l : List String) := if l.isEmpty then "" else s!" ({", ".intercalate l})"
  s!"effects census: {c.programs.length} program route(s), " ++
  s!"{c.legacySafe.length} legacy on a safe method{names c.legacySafe}, " ++
  s!"{c.legacy.length} legacy on an unsafe method{names c.legacy}, " ++
  s!"{c.exempt.length} exempt{names (c.exempt.map fun (n, x) => s!"{n}: {x.citation}")}, " ++
  s!"ambient refresh: {if c.ambientRefresh then "yes" else "no"}; debt {c.debt}"

end SafeMethods

end Ndugueo
