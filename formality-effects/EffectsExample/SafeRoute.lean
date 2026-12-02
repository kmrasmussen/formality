-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Safety
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Safety

public section

/-! **Exposed bodies**: `model`, `Safe`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `EffectsExample.SafeRoute` — a route whose method fixes what its handler may do

The worked example of the handler design the README states: a route type in
which a handler on a safe method (RFC 9110 §9.2.1) **cannot be written** with a
footprint that mutates, and a `Formality.Spec` whose counter is the mistake
people actually make — "opening the inbox marks the message read", on `GET`.

Like `EffectsExample/SiteHandler.lean`, this does not `require` the web
framework: `Method` below mirrors the framework's `Method` literally, with its
safety predicate taken from `Rfc9110.Method.isSafe` minus `TRACE`, which the
framework has no constructor for. The design's proposal is that the real route
type grows the fields `SafeRoute` adds; until it does, the mirror is the
accepted cost, and it goes stale silently if the framework's shape changes.

## The signature: a mailbox

Three operations, one of each safety class:

* `list` — read the messages (`observe`);
* `log line` — append to an access log no operation reads (`sink`): RFC 9110
  §9.2.1's own example of a safe side effect;
* `markRead id` — flag a message read (`mutate`).
-/

namespace EffectsExample.SafeRoute

open Effects

/-! ## The signature and its model -/

/-- A message: its id, and whether it has been read. -/
abbrev Message := Nat × Bool

inductive Op where
  | list
  | log (line : String)
  | markRead (id : Nat)

inductive Kind where
  | list | log | markRead
  deriving @[expose] DecidableEq, Repr

abbrev Op.kind : Op → Kind
  | .list => .list
  | .log _ => .log
  | .markRead _ => .markRead

abbrev Op.Ret : Op → Type
  | .list => List Message
  | .log _ => Unit
  | .markRead _ => Unit

/-- `abbrev`: instance search must see `mailbox.Kind` as `Kind`, or
`Program mailbox [.list]` finds no `Monad` (the footprint literal is a
`List Kind`). -/
abbrev mailbox : Sig where
  Op := Op
  Ret := Op.Ret
  Kind := Kind
  kind := Op.kind
  kinds := [.list, .log, .markRead]
  mem_kinds k := by cases k <;> decide

/-- **The classification table** — the one place a reviewer reads to know
which kinds a safe route may use. -/
def safety : Kind → Safety
  | .list => .observe
  | .log => .sink
  | .markRead => .mutate

/-- The world: the messages, and the access log. -/
structure State where
  mail : List Message
  accessLog : List String

/-- What each operation does. -/
def step : (o : Op) → State → o.Ret × State
  | .list, s => (s.mail, s)
  | .log line, s => ((), { s with accessLog := s.accessLog ++ [line] })
  | .markRead id, s => ((), { s with mail := s.mail.map fun m => if m.1 = id then (m.1, true) else m })

@[expose] def model : Model mailbox where
  State := State
  step := step

/-- What a response can depend on: the messages. NOT the access log — no
operation reads it, which is what makes it a sink. -/
def visible (s : model.State) : List Message := s.mail

/-- The premise, discharged: the model behaves as the table says. -/
theorem wellClassified : WellClassified (σ := mailbox) safety model visible where
  observe o s h := by cases o <;> simp_all [safety, model, step] <;> rfl
  sink o s h := by cases o <;> simp_all [safety, model, step, visible]
  congr o s t h := by
    cases o <;> simp_all [model, step, visible] <;> rfl

/-! ## The operations, under any footprint that permits them

One function per operation, its membership obligation stated in the
operation's own kind — the shape a front-desk application's `sendP`/`inboxP`
already have over its authorization footprint. -/

variable {ε : Footprint Kind}

def list (h : Kind.list ∈ ε := by decide) : Program mailbox ε (List Message) :=
  Program.perform (σ := mailbox) .list h

def log (line : String) (h : Kind.log ∈ ε := by decide) : Program mailbox ε Unit :=
  Program.perform (σ := mailbox) (.log line) h

def markReadOp (id : Nat) (h : Kind.markRead ∈ ε := by decide) : Program mailbox ε Unit :=
  Program.perform (σ := mailbox) (.markRead id) h

/-! ## Routes -/

/-- Mirrors a web framework's `Method`. -/
inductive Method where
  | get | put | post | delete | options | head | patch
  deriving @[expose] DecidableEq, Repr

/-- RFC 9110 §9.2.1. `Rfc9110.Method.isSafe`, restricted to the methods the
framework can route. -/
def Method.isSafe : Method → Bool
  | .get | .head | .options => true
  | _ => false

/--
**A route whose method fixes its handler's footprint.**

`footprint` is declared, like the framework's route inputs: a reader of the
route — and of its OpenAPI entry — sees what the handler may do without
reading the handler. `safeOk` is discharged by `decide` where the route is written: on a
safe method, the footprint holds no `mutate` kind. The handler is a
`Program` under that footprint, so it cannot perform anything else; there is
no `IO` in its type to escape through.
-/
structure SafeRoute (In : Type) where
  method : Method
  path : String
  footprint : Footprint Kind
  safeOk : method.isSafe = true → NoMutate safety footprint := by decide
  handler : In → Program mailbox footprint Unit

/-- **The route as an untyped dispatcher sees it**: a method, and a handler
that may do anything in the signature. This is the type a framework's route is
(its handler is `ContextAsync`, which can do anything at all) — so it is the
type in which the realistic mistake is representable, and therefore the type
the `Spec` below quantifies over. -/
structure AnyRoute (In : Type) where
  method : Method
  path : String
  handler : In → Program mailbox mailbox.every Unit

/-- Erasing the footprint. Changes the index only (`Program.run_weaken`). -/
def SafeRoute.erase {In : Type} (r : SafeRoute In) : AnyRoute In where
  method := r.method
  path := r.path
  handler i := (r.handler i).weaken (mailbox.subsumes_every r.footprint)

/--
**RFC 9110 §9.2.1 for a route**: if its method is safe, then whatever request
it answers, from whatever state, every later program sees what it would have
seen without it — in particular, the messages are as they were.

Stated over `AnyRoute`, the type in which the violation can be written, so
that "the typed route satisfies it" is a statement with a counterexample.
-/
@[expose] def Safe {In : Type} (r : AnyRoute In) : Prop :=
  r.method.isSafe = true → ∀ (i : In) (s : model.State),
    visible ((r.handler i).run model s).2 = visible s

/-- **Every typed route is safe** — by its type, through `safe_invisible`'s
first half (`run_preserves`). There is no route-by-route proof: the route
type carries it. -/
theorem SafeRoute.safe {In : Type} (r : SafeRoute In) : Safe r.erase := by
  intro hm i s
  show visible (((r.handler i).weaken _).run model s).2 = visible s
  rw [Program.run_weaken]
  exact Program.run_preserves wellClassified (r.safeOk hm) (r.handler i) s

/-! ## The inbox -/

/-- `GET /inbox`: list the messages, and write an access-log line — the side
effect RFC 9110 §9.2.1 names as safe. Its footprint is `[list, log]`. -/
def inbox : SafeRoute Unit where
  method := .get
  path := "/inbox"
  footprint := [.list, .log]
  handler _ := do
    let ms ← list
    log (s!"GET /inbox: {ms.length} messages")

/-- `POST /inbox/read`: marking a message read is a state change the client
asks for, on a method that may make one. -/
def markRead : SafeRoute Nat where
  method := .post
  path := "/inbox/read"
  footprint := [.markRead, .log]
  handler id := do
    markReadOp (id)
    log (s!"POST /inbox/read {id}")

/-! ## The mistake, and the Spec that rules it out -/

/-- **The counter**: `GET /inbox` that marks every listed message read. The
"opening it means you read it" feature, shipped on `GET`, so that a link
prefetcher, a crawler or a security scanner reading the page marks a user's
mail read. Writable only as an `AnyRoute`; as a `SafeRoute` it does not
compile (below). -/
def inboxMarksRead : AnyRoute Unit where
  method := .get
  path := "/inbox"
  handler _ := do
    let ms ← list
    for m in ms do
      markReadOp (m.1)
    log (s!"GET /inbox: {ms.length} messages")

/-- One unread message. -/
def oneUnread : model.State := { mail := [(1, false)], accessLog := [] }

/-- **§9.2.1 has teeth**: the property holds of the typed inbox and fails for
the inbox that marks read on `GET`, from a state with one unread message. -/
def safeSpec : Formality.Spec (AnyRoute Unit) where
  prop := Safe
  impl := inbox.erase
  satisfies := inbox.safe
  counter := inboxMarksRead
  rejects h := absurd (h rfl () oneUnread) (by decide)

/-! ## Negative: the mistake does not compile as a `SafeRoute` -/

/--
error: Tactic `decide` proved that the proposition
  NoMutate safety [Kind.list, Kind.markRead, Kind.log]
is false
-/
#guard_msgs in
example : SafeRoute Unit where
  method := .get
  path := "/inbox"
  footprint := [.list, .markRead, .log]
  safeOk _ := by decide
  handler _ := do
    let ms ← list
    for m in ms do
      markReadOp (m.1)

/-! And a footprint cannot be understated to get past `safeOk`: performing
`markRead` under `[list, log]` is refused at the operation itself. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  Kind.markRead ∈ [Kind.list, Kind.log]
is false
-/
#guard_msgs in
example : SafeRoute Unit where
  method := .get
  path := "/inbox"
  footprint := [.list, .log]
  handler _ := do
    markReadOp (1)

end EffectsExample.SafeRoute
