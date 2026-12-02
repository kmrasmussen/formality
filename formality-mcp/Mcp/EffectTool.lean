-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Tool
public import Effects.Tool
public import EffectsDoc.Doc
public import Effects.ToolSpec
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.EffectTool` — a tool whose hints are COMPUTED from what its body may do

## The gap this closes

A `Mcp.Tool m` has one monad for the whole server, so its handler's footprint is
the server's, and `annotations` is a free field: `readOnlyHint := some true` on a
tool whose body writes type-checks (`Tool.descriptor` copies the claim to the
wire). That is the shape of every `Tool` in the tree before this module.

An `EffectTool C` carries its OWN footprint and a body that is an
`Effects.Program` under it. It has **no `annotations` field**: there is nowhere
to write a hint. `EffectTool.hints` computes them from the footprint and the
classification `C.safety`, and `compile` puts exactly those on the wire.

## What is proved

* `compile_readOnly_iff` — the compiled tool lists `readOnlyHint: true` exactly
  when its footprint has no `mutate` kind (`Effects.NoMutate`).
* `compile_openWorld_iff` — `openWorldHint: true` exactly when a kind in the
  footprint reaches outside the server.
* `listed_readOnly_invisible` — **a tool whose listing says `readOnlyHint: true`
  leaves the visible state unchanged, for every input and call, in every model
  the classification is well-formed for.** `compile_readOnly_iff` plus
  `Effects.Program.run_preserves`, through `interp_stateM`.
* `readOnlySpec` — the property over a COMPILER (author's claim and tool in,
  served tool out), whose `counter` is today's construction: copy the claim.
* `toProgram_trace` — widening into a server-wide footprint does not change what
  the body does.
* `descriptor_meta_effects`, `toProgram_meta_effects` — the listing publishes,
  under `_meta["formality/effects"]`, exactly `Effects.Doc.ofFootprint C` of the
  TOOL's footprint (`rfl`), also after the tool is weakened into a server-wide
  footprint; `encode_meta_effects` is the same on the wire.
* `Probe.publishSpec` — the property over a publisher, whose `counter`
  forgets the document. (A narrower document — the writes left out — is no
  longer representable: `Tool.Published`.)

## What is NOT proved (the honest wall)

* **The classification is a premise.** `WellClassified` says the model behaves as
  the table says; that a real handler (SQLite, a clock, a registered primitive)
  behaves like the model is the host's, covered by its differential oracle, never
  by this module.
* **Progress, log and cancellation are not available to a body.** It receives
  `CallView`, the pure part of a `Call`. Progress is a MAY; protocol operations
  can return as module-local sink operations later.
* **`destructiveHint` and `idempotentHint` are derived only from read-only**
  (`false` / `true`); otherwise omitted, which the specification reads as its
  conservative defaults. Proving more needs a finer `Safety`.
* **A `sink` counts as read-only**, as in `Effects.Safety`: MCP's "does not
  modify its environment" is about the client's environment, and
  `WellClassified.congr` says nothing can read a sink back.
* **The published document is the server's word.** `descriptor_meta_effects`
  is a fact about the function that builds the listing; a client that does not
  trust the server's build learns nothing from it (`Effects.Doc`'s own wall).
* **`Tool.effects` is a certificate, not a claim** (2026-11-29): its type,
  `Tool.Published handler`, is indexed by the tool's handler and its
  constructor is private to `Mcp.Tool`, minted only by `Published.ofSpec`,
  `ofSpecWeaken` and `ofSpecAround` — from a `Program` body proved to meet its
  `ToolSpec`, the handler being that body behind its precondition, interpreted
  (`run`) or weakened; so the document, postcondition included, describes the
  SERVED handler. A plain `Tool` can only say `none`; `{ t with handler := … }`
  does not keep a certificate, because the index no longer matches. What it does
  NOT rule out is the private constructor's known holes (`by constructor`, as
  recorded in the sign-in glue's `Auth.Principal`), and the classification is still a
  premise: a body over an invented signature whose host does anything is
  certified for the footprint it declares.

## Where the tool itself lives (2026-11-28)

The tool concept — input, name, footprint, `Program` body, computed hints, and
`Classified` — is `Effects.Tool` in formality-effects, so an agent loop can
link a tool without this package's closure. `EffectTool` is MCP's refinement of
it (`toTool`), and every theorem here kept its name and statement; the
read-only theorem is `Effects.Tool.readOnly_invisible` through `compile`.
-/

universe u v

namespace Mcp

/-! ## The classified signature -/

/-- **A signature with what an MCP listing needs to know of its kinds** —
`Effects.Classified`, moved down into formality-effects on 2026-11-28 so that
a tool can be named without formality-mcp. The name stays, for the theorems
and clients that use it. -/
abbrev Classified := Effects.Classified

/-! `CallView` and `Call.view`, what a body sees of a call, are in `Mcp.Tool`
(2026-11-29): `Tool.Published`, the certificate a compiled tool carries, names
the handler built from them. -/

/-! ## Effect tools -/

/-- **A tool with its own footprint and a program body** — MCP's refinement
of `Effects.Tool`. The tool itself (input type, name, description, footprint,
body) is `toTool`, an `Effects.Tool` whose input interface is `ToolInput` and
whose body sees `CallView`; this structure adds only what MCP needs beyond it:

* `returns`, which fixes the body's result type (`Outcome (ToolReply
  returns)`), and so comes first;
* `nameValid` — the tool's name is a valid MCP `ToolName`. A PROOF about
  `toTool.name`, not a second name: the dispatch key and the tool's name are
  one string (`EffectTool.name`);
* `title`, and `objectInput` (MCP lists object-shaped inputs only).

As `Tool`, except that there is no `annotations` field — see `hints`; the
footprint is the tool's, not the server's; and the body is a `Program` under
that footprint, which no constructor lets hold `IO`. -/
structure EffectTool (C : Classified.{u}) where
  returns : Returns
  toTool : Effects.Tool C.sig CallView ToolInput (Outcome (ToolReply returns))
  nameValid : ToolName.validChars toTool.name.toList = true
  title : Option String
  objectInput : (@Json.Schema.schemaOf toTool.In toTool.api.toHasSchema).type = [.object]
  /-- **What a call does, as a specification** (`Effects.ToolSpec`): a
  decidable precondition on the decoded input, and a postcondition — a
  `Mandate.Fragment` over the server's kinds — on the operations the call
  performs. By default the footprint, with no precondition. -/
  spec : Effects.ToolSpec C.sig toTool.In := .ofFootprint toTool.footprint
  /-- **The body meets it**, whatever the call view: over `Program.Runs`, every
  prefix of every path, every answer. For the default it is
  `ToolSpec.ofFootprint_holds`, filled in; a narrower specification is proved
  by `Mandate.Fragment.respects_op`/`respects_done`. -/
  spec_holds : ∀ v, spec.Holds (fun i => toTool.body i v) := by
    exact fun _ => Effects.ToolSpec.ofFootprint_holds _

namespace EffectTool

variable {C : Classified.{u}}

/-! ### The `Effects.Tool` parts, under the names they had -/

/-- The tool's input type. -/
abbrev In (t : EffectTool C) : Type := t.toTool.In

instance (t : EffectTool C) : ToolInput t.In := t.toTool.api

/-- The tool's footprint: its own, not the server's. -/
abbrev footprint (t : EffectTool C) : Effects.Footprint C.sig.Kind := t.toTool.footprint

/-- The tool's body. -/
abbrev body (t : EffectTool C) :
    t.In → CallView → Effects.Program C.sig t.footprint (Outcome (ToolReply t.returns)) :=
  t.toTool.body

/-- The tool's description. -/
abbrev description (t : EffectTool C) : Option String := t.toTool.description

/-- The tool's name, as a `ToolName`: `toTool`'s name with the proof
`nameValid`. -/
def name (t : EffectTool C) : ToolName := ⟨t.toTool.name, t.nameValid⟩

/-- **The hints the footprint proves**, and none it does not: MCP's spelling of
`Effects.Tool.hints`. `readOnlyHint` is `NoMutate`, decided; `openWorldHint` is
"some kind reaches outside". The other two are derived from read-only only: a
read-only tool is not destructive and is idempotent; otherwise they are
omitted, which the specification reads as the conservative
`destructive = true`, `idempotent = false`. -/
def hints (t : EffectTool C) : ToolAnnotations := footprintAnnotations C t.footprint

/-- **The postcondition a listing publishes** (decisions/0002 §6): the footprint
AND the specification's postcondition — both hold of the served tool, so the
conjunction does — in normal form, each atom once. Over kinds; the document
names them (`effectsDoc`). It means exactly `and (only footprint) spec.post`
(`allows_published`), so a client never reads a postcondition wider than the
footprint, and the default specification publishes `{"and":[{"only":[…]}]}`. -/
def published (t : EffectTool C) : Effects.Mandate.Fragment C.sig.Kind :=
  certifiedPost C t.footprint t.spec.post

/-- **The effects document the tool's listing publishes**: its own footprint,
named and classified by `C` (`Effects.Doc.ofFootprint`), and its published
postcondition, its kinds named by `C`. -/
def effectsDoc (t : EffectTool C) : Effects.Doc := certifiedDoc C t.footprint t.spec.post

/-- **Does the precondition admit this input?** Decided. -/
def admits (t : EffectTool C) (i : t.In) : Bool := decide (t.spec.pre i)

/-- What a call its precondition refuses answers: a tool execution error
(`isError: true`), which the model can read and correct — not a protocol error,
since the arguments passed the input schema. -/
def preRefusal (t : EffectTool C) : ToolReply t.returns :=
  .failed [.text s!"{t.toTool.name}: the arguments are outside this tool's precondition; nothing was done"]

/-- **One call, given the host's handlers**: the precondition first, then the
body. A refused input runs no operation, so the specification's postcondition
holds of what the call does on EVERY input (`toProgram_respects`), and the published
postcondition is true of the served tool, not only of the inputs the author
meant. -/
def run {m : Type → Type v} [Monad m] (h : (o : C.sig.Op) → m (C.sig.Ret o))
    (t : EffectTool C) (i : t.In) (v : CallView) : m (Outcome (ToolReply t.returns)) :=
  if t.admits i then (t.body i v).interp h else pure (.complete t.preRefusal)

/-- On an admitted input, a call is its body, interpreted. -/
theorem run_admitted {m : Type → Type v} [Monad m] (h : (o : C.sig.Op) → m (C.sig.Ret o))
    (t : EffectTool C) (i : t.In) (v : CallView) (hi : t.admits i = true) :
    t.run h i v = (t.body i v).interp h := by
  simp [run, hi]

/-- On a refused input, a call is the refusal, and nothing else. -/
theorem run_refused {m : Type → Type v} [Monad m] (h : (o : C.sig.Op) → m (C.sig.Ret o))
    (t : EffectTool C) (i : t.In) (v : CallView) (hi : t.admits i = false) :
    t.run h i v = pure (.complete t.preRefusal) := by
  simp [run, hi]

/-- **Into any monad, given the host's handlers.** The compiled `Tool`'s
annotations ARE `hints`: the compiler takes no claim. -/
def compile {m : Type → Type v} [Monad m] (h : (o : C.sig.Op) → m (C.sig.Ret o))
    (t : EffectTool C) : Tool m :=
  { In := t.In
    api := t.toTool.api
    returns := t.returns
    name := t.name
    title := t.title
    description := t.description
    annotations := some t.hints
    objectInput := t.objectInput
    handler := fun i call => t.run h i call.view
    -- The certificate of THIS handler: the precondition, then the body.
    effects := some (Tool.Published.ofSpec h t.spec t.body t.spec_holds t.preRefusal) }

/-- **Into a server-wide program monad.** Tools with different footprints share
one `ToolSet` by weakening each body into the server's `ε`; the annotations stay
the tool's OWN (`toProgram_annotations`), not the server's. -/
def toProgram (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε := by decide) :
    Tool (Effects.Program C.sig ε) :=
  { In := t.In
    api := t.toTool.api
    returns := t.returns
    name := t.name
    title := t.title
    description := t.description
    annotations := some t.hints
    objectInput := t.objectInput
    handler := fun i call =>
      if t.admits i then (t.body i call.view).weaken hs else pure (.complete t.preRefusal)
    -- The TOOL's footprint, not the server's `ε`: a client deciding what to
    -- approve is told what this tool may do, not what its neighbours may.
    effects := some (Tool.Published.ofSpecWeaken hs t.spec t.body t.spec_holds t.preRefusal) }

/-! ## The theorems -/

/-- **A listed `readOnlyHint: true` is exactly `NoMutate`.** -/
theorem compile_readOnly_iff {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (t : EffectTool C) :
    (t.compile h).descriptor.annotations.bind (·.readOnlyHint) = some true ↔
      Effects.NoMutate C.safety t.footprint := by
  simp [compile, Tool.descriptor, hints, footprintAnnotations, Effects.Footprint.hints]

/-- **A listed `openWorldHint: true` is exactly "some kind of the footprint
reaches outside".** -/
theorem compile_openWorld_iff {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (t : EffectTool C) :
    (t.compile h).descriptor.annotations.bind (·.openWorldHint) = some true ↔
      ∃ k ∈ t.footprint, C.reachesOut k = true := by
  simp [compile, Tool.descriptor, hints, footprintAnnotations, Effects.Footprint.hints]

/-- **The compiled tool publishes its own footprint's document under
`_meta["formality/effects"]`**, and nothing else in `_meta`. -/
theorem descriptor_meta_effects {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (t : EffectTool C) :
    (t.compile h).descriptor.metaObject =
      some (effectsMeta t.effectsDoc) := by
  show some (effectsMeta (Tool.Published.ofSpec h t.spec t.body t.spec_holds t.preRefusal).doc) = _
  rw [Tool.Published.ofSpec_doc]; rfl

/-- **Weakened into a server-wide footprint, the tool still publishes ITS
footprint**, not the server's `ε`. -/
theorem toProgram_meta_effects (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε) :
    (t.toProgram ε hs).descriptor.metaObject =
      some (effectsMeta t.effectsDoc) := by
  show some (effectsMeta
    (Tool.Published.ofSpecWeaken hs t.spec t.body t.spec_holds t.preRefusal).doc) = _
  rw [Tool.Published.ofSpecWeaken_doc]; rfl

/-- **On the wire**: the `tools/list` entry's `_meta` member is
`{"formality/effects": <the footprint's document>}`. -/
theorem encode_meta_effects {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (t : EffectTool C) :
    (Json.encode (t.compile h).descriptor).lookup MetaKey.field =
      some (.obj [(MetaKey.effects, t.effectsDoc.toJson)]) := by
  rw [ToolDescriptor.lookup_meta, descriptor_meta_effects]
  rfl

/-- The weakened tool lists the same annotations as the compiled one. -/
theorem toProgram_annotations (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε) {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) :
    (t.toProgram ε hs).descriptor.annotations = (t.compile h).descriptor.annotations := rfl

/-- **Widening does not change what the body does**: on an input the
precondition admits, the trace of the weakened handler is the body's.
(`Program.trace_weaken`.) -/
theorem toProgram_trace (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε)
    (answer : (o : C.sig.Op) → C.sig.Ret o) (i : t.In) (hi : t.admits i = true)
    (call : Call (Effects.Program C.sig ε)) :
    ((t.toProgram ε hs).handler i call).trace answer = (t.body i call.view).trace answer := by
  simp only [toProgram, hi, ↓reduceIte]
  exact Effects.Program.trace_weaken answer hs _

/-- **On an input the precondition refuses, the served tool does nothing.** -/
theorem toProgram_refused (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε) (i : t.In) (hi : t.admits i = false)
    (call : Call (Effects.Program C.sig ε)) :
    (t.toProgram ε hs).handler i call = .done (.complete t.preRefusal) := by
  simp [toProgram, hi]

/-- **The served tool meets its specification's postcondition, on every input**
— not only on the inputs its precondition admits, because the others run
nothing. Stated of the handler `tools/call` runs (`toProgram`), so a server that
forgot the precondition (`run` without `admits`) is not covered by it. -/
theorem toProgram_respects (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε) (i : t.In)
    (call : Call (Effects.Program C.sig ε)) :
    t.spec.post.toMandate.Respects ((t.toProgram ε hs).handler i call) := by
  cases hi : t.admits i with
  | false =>
    rw [toProgram_refused t ε hs i hi]
    exact Effects.Mandate.Fragment.respects_done _ _
  | true =>
    have hpre : t.spec.pre i := of_decide_eq_true hi
    simp only [toProgram, hi, ↓reduceIte]
    intro es hes
    exact t.spec_holds call.view i hpre es (Effects.Program.Runs.of_weaken hs hes)

/-! ## The headline: a listed read-only tool is invisible -/

/-- The model as a handler at the state monad: what `interp_stateM` is about. -/
def modelHandler (M : Effects.Model C.sig) (o : C.sig.Op) : StateM M.State (C.sig.Ret o) :=
  fun s => M.step o s

/-- **A tool whose listing says `readOnlyHint: true` leaves the visible state as
it was — for every input, every call, every start state — in every model the
classification is well-formed for.** -/
theorem listed_readOnly_invisible {M : Effects.Model C.sig} {O : Type}
    {V : M.State → O} (w : Effects.WellClassified C.safety M V) (t : EffectTool C)
    (hl : ((t.compile (modelHandler M)).descriptor.annotations.bind (·.readOnlyHint)) = some true)
    (i : t.In) (call : Call (StateM M.State)) (s : M.State) :
    V (((t.compile (modelHandler M)).handler i call).run s).2 = V s := by
  have hn : Effects.NoMutate C.safety t.footprint := (compile_readOnly_iff _ t).mp hl
  show V (((t.run (modelHandler M) i call.view)).run s).2 = V s
  unfold run
  cases t.admits i
  · rfl
  · simp only [↓reduceIte]
    rw [show modelHandler M = fun o => fun s => M.step o s from rfl,
      Effects.Program.interp_stateM]
    exact Effects.Tool.readOnly_invisible w t.toTool
      ((Effects.Tool.hints_readOnly_iff t.toTool).mpr hn) i call.view s

/-- **The published postcondition means `and (only footprint) spec.post`**:
removing repeated atoms and reading the normal form back change nothing. -/
theorem allows_published {L : Type} (V : Effects.Mandate.Vocab C.sig.Kind L) (t : EffectTool C)
    (x : List L) :
    (t.published.denote V).allows x ↔
      ((Effects.Mandate.Fragment.and (.only t.footprint) t.spec.post).denote V).allows x := by
  rw [Effects.Mandate.Fragment.allows_normal V t.published,
    Effects.Mandate.Fragment.allows_normal V (.and _ _)]
  simp only [published, certifiedPost, Effects.Mandate.Fragment.normal_ofAtoms, List.mem_eraseDups]

/-- **The served tool meets the postcondition its listing publishes**, on every
input: its operations are of the footprint (every run of the body is), and
within the specification's postcondition (`toProgram_respects`). -/
theorem toProgram_respects_published (t : EffectTool C) (ε : Effects.Footprint C.sig.Kind)
    (hs : Effects.Footprint.Subsumes t.footprint ε) (i : t.In)
    (call : Call (Effects.Program C.sig ε)) :
    t.published.toMandate.Respects ((t.toProgram ε hs).handler i call) := by
  intro es hes
  have hpost := toProgram_respects t ε hs i call es hes
  rw [Effects.Mandate.Fragment.toMandate_allows] at hpost ⊢
  rw [allows_published]
  refine ⟨?_, hpost⟩
  -- every operation is of the footprint
  intro l hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  have hk : C.sig.kind e.op ∈ t.footprint := by
    cases hi : t.admits i with
    | false =>
      rw [toProgram_refused t ε hs i hi call] at hes
      cases hes
      simp at he
    | true =>
      simp only [toProgram, hi, ↓reduceIte] at hes
      exact Effects.Program.runs_kinds (Effects.Program.Runs.of_weaken hs hes) e he
  simpa [Effects.Mandate.Vocab.picks_ofSig] using hk

end EffectTool

/-! ## The Spec: the property over a compiler, with today's compiler as the counter -/

/-- **A way to turn an effect tool, plus the hints its AUTHOR claims, into a
served tool.** The shape in which the defect is representable: `Tool.descriptor`
copies `annotations`, so "today's compiler" takes the claim and writes it. -/
abbrev Compiler (C : Classified.{u}) (M : Effects.Model C.sig) :=
  Option ToolAnnotations → EffectTool C → Tool (StateM M.State)

/-- **The property**: whatever the author claims and whatever the tool, a served
tool whose listing says `readOnlyHint: true` leaves the visible state as it was. -/
def ListedReadOnlyIsInvisible {C : Classified.{u}} {M : Effects.Model C.sig} {O : Type}
    (V : M.State → O) (cmp : Compiler C M) : Prop :=
  ∀ claim t, ((cmp claim t).descriptor.annotations.bind (·.readOnlyHint)) = some true →
    ∀ i (call : Call (StateM M.State)) s, V (((cmp claim t).handler i call).run s).2 = V s

/-! ### A two-operation signature, to make the Spec's `rejects` concrete

`get` observes a store of one number, `put` replaces it. The Spec needs a model in
which a mutating tool EXISTS, or its `rejects` could not be proved. -/

namespace Probe

inductive Op where
  | get
  | put (n : Nat)

inductive Kind where
  | get | put
  deriving DecidableEq, Repr

abbrev Op.kind : Op → Kind
  | .get => .get
  | .put _ => .put

abbrev Op.Ret : Op → Type
  | .get => Nat
  | .put _ => Unit

/-- `abbrev`, so instance search sees `sig.Kind` as `Kind` (as in
`EffectsExample.SafeRoute.mailbox`). -/
abbrev sig : Effects.Sig where
  Op := Op
  Ret := Op.Ret
  Kind := Kind
  kind := Op.kind
  kinds := [.get, .put]
  mem_kinds k := by cases k <;> decide

/-- **The classification table.** Nothing reaches outside. -/
def safety : Kind → Effects.Safety
  | .get => .observe
  | .put => .mutate

abbrev classified : Classified where
  sig := sig
  safety := safety
  reachesOut _ := false
  name | .get => "get" | .put => "put"

abbrev model : Effects.Model sig where
  State := Nat
  step
    | .get, s => (s, s)
    | .put n, _ => ((), n)

/-- What a response can depend on: the whole store. -/
def visible (s : model.State) : Nat := s

theorem wellClassified : Effects.WellClassified (σ := sig) safety model visible where
  observe o s h := by cases o <;> simp_all [safety, model] <;> rfl
  sink o s h := by cases o <;> simp_all [safety]
  congr o s t h := by cases o <;> simp_all [visible] <;> rfl

/-- The one argument both tools take. -/
structure Args where
  key : Nat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

abbrev getFp : Effects.Footprint Kind := [.get]
abbrev putFp : Effects.Footprint Kind := [.put]

/-- A tool that only reads. -/
def getTool : EffectTool classified :=
  { returns := .content, title := none, objectInput := rfl, nameValid := by decide
    toTool :=
      { In := Args, name := "probe_get", description := none, footprint := getFp
        body := fun _ _ => do
          let _ ← Effects.Program.perform (σ := sig) (ε := getFp) .get
          pure (.complete (.ok [])) } }

/-- A tool that writes. -/
def putTool : EffectTool classified :=
  { returns := .content, title := none, objectInput := rfl, nameValid := by decide
    toTool :=
      { In := Args, name := "probe_put", description := none, footprint := putFp
        body := fun i _ => do
          Effects.Program.perform (σ := sig) (ε := putFp) (.put i.key)
            (List.mem_singleton_self _)
          pure (.complete (.ok [])) } }

/-- A call built by hand, as theorem fixtures do. -/
def call : Call (StateM Nat) :=
  { requestMeta :=
      { protocolVersion := protocolVersion, clientCapabilities := ClientCapabilities.none
        clientInfo := none, logLevel := none, progressToken := none }
    inputResponses := .empty
    state := none
    progress := fun _ _ _ => pure () }

/-- The model as the host's handlers. -/
abbrev handler : (o : classified.sig.Op) → StateM model.State (classified.sig.Ret o) :=
  EffectTool.modelHandler (C := classified) model

/-- The compiler this module ships: the author's claim is ignored, the hints are
the footprint's. -/
def honest : Compiler classified model :=
  fun _claim t => t.compile (handler)

/-- **Today's construction**: the author's claim, copied to the wire
(`Tool.descriptor` copies `annotations`). -/
def copying : Compiler classified model :=
  fun claim t => { t.compile (handler) with annotations := claim }

/-- **The Spec.** `impl` ignores the claim; `counter` is `copying`, and is
rejected on a `put` tool the author calls read-only: the store changes from `0`
to `7`. -/
def readOnlySpec : Formality.Spec (Compiler classified model) where
  prop := ListedReadOnlyIsInvisible visible
  impl := honest
  satisfies := by
    intro claim t hl i call s
    exact EffectTool.listed_readOnly_invisible (C := classified) (M := model) (V := visible) wellClassified t hl i call s
  counter := copying
  rejects := by
    intro hp
    have hp : ListedReadOnlyIsInvisible visible copying := hp
    have := hp (some { title := none, readOnlyHint := some true, destructiveHint := none
                       idempotentHint := none, openWorldHint := none }) putTool rfl
      (⟨7⟩ : Args) call (0 : Nat)
    have h2 : visible ((((putTool.body (⟨7⟩ : Args) call.view).interp handler).run (0 : Nat)).2) =
        visible 0 := by
      rw [← EffectTool.run_admitted handler putTool (⟨7⟩ : Args) call.view rfl]; exact this
    revert h2
    rw [show handler = fun o => fun s => model.step o s from rfl,
      Effects.Program.interp_stateM]
    show ¬ visible ((Effects.Program.run model
      ((Effects.Program.perform (σ := sig) (ε := putFp) (.put 7) (List.mem_singleton_self _)).bind
        fun _ => (pure (.complete (.ok [])) : Effects.Program sig putFp (Outcome (ToolReply .content))))
      (0 : Nat)).2) = visible 0
    simp only [Effects.Program.perform, Effects.Program.op_bind, Effects.Program.done_bind]
    rw [Effects.Program.run_op, Effects.Program.pure_eq, Effects.Program.run_done]
    simp [visible]

/-! ### The publication Spec -/

/-- **A way to list an effect tool**, with its effects document. -/
abbrev Publisher := EffectTool classified → Tool (StateM model.State)

/-- **The property**: the listing publishes, under `_meta`, exactly the
document of the tool's own footprint. -/
def PublishesOwnFootprint (pub : Publisher) : Prop :=
  ∀ t, (pub t).descriptor.metaObject = some (effectsMeta t.effectsDoc)

/-- **The mistake that is still representable**: list the compiled tool and
forget its document (`effects := none`) — a tool that writes listed with no
footprint, so a client falls back to whatever it assumes.

The mistake this Spec was first written against — publishing a NARROWER
footprint than the tool has (its writes left out) — has no inhabitant since
2026-11-29: `Tool.effects` is a `Tool.Published handler`, minted only from the
body the handler is, so a document cannot be written by hand. -/
def forgetsDoc : Publisher := fun t => { t.compile handler with effects := none }

/-- **The Spec.** `impl` is `compile`; `counter` (`forgetsDoc`) is rejected on
`putTool`. -/
def publishSpec : Formality.Spec Publisher where
  prop := PublishesOwnFootprint
  impl := fun t => t.compile handler
  satisfies := fun t => EffectTool.descriptor_meta_effects handler t
  counter := forgetsDoc
  rejects := by
    intro hp
    have hp : PublishesOwnFootprint forgetsDoc := hp
    have h := hp putTool
    simp [forgetsDoc, Tool.descriptor] at h

end Probe

end Mcp
