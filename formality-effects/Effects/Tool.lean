-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Safety
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Program

public section

/-! **Exposed bodies**: `Sig.sum`, `Footprint.inl`, `Footprint.inr`,
`Model.sum`, `Classified.sum`, `Footprint.hints`, `Tool.hints`,
`Tool.footprintOf`, `Tool.mapApi`, `Tool.mapCtx`, `Tool.inl`, `Tool.inr`. Each is a type-level construction (a signature, a
footprint, a model, a classification) or a computation over footprints whose
body IS its specification: a caller decides `(t.hints C).readOnly` on a closed
footprint by unfolding it. `Program.inl`/`inr` are NOT exposed: their
equations (`inl_done`, `inl_op`, …) are the interface, as for `interp`. -/

/-!
# `Effects.Tool` — a tool, at the lowest layer that can say what it does

## Why here

A tool, to the two clients that link one, is: a name, a typed input, and a
body that is an `Effects.Program` under the tool's own footprint. Until
2026-11-28 that concept lived only in formality-mcp (`Mcp.EffectTool`), whose
closure carries OpenSSL, OAuth, JOSE and the authorization layer. An agent
loop (`harness`) that wants to LINK a tool — run its body in-process, under a
mandate, with "this tool only reads" a type rather than a claim — could not
name it without pulling all of that into its `#lean_free_at_runtime` core.

So the concept moves down, and formality-mcp refines it (`Mcp.EffectTool` is
`Effects.Tool C.sig CallView ToolInput …` plus MCP's fields). The project rule
it follows: *when an app needs something a lower layer does not provide, the
work is done IN that layer*.

## What is here

* `Classified` — a signature with what a listing needs of its kinds: the
  `Safety` table, which kinds reach outside, each kind's published spelling.
  (Was `Mcp.Classified`.)
* `Sig.sum` — the disjoint union of two signatures, so that a harness linking
  a clock tool and a notes tool runs both under ONE signature. `Classified.sum`
  and `Model.sum` alongside it, and the lifts `Program.inl`/`inr`,
  `Tool.inl`/`inr`.
* `Tool σ Ctx Api Out` — the tool. `Api` is the input interface the
  deployment needs (MCP's `ToolInput`: a JSON decoder and a JSON Schema),
  `Ctx` is what the body sees of a call (MCP's `CallView`; `Unit` for a
  linked tool), `Out` the result.
* `Footprint.hints`/`Tool.hints` — `readOnly` and `openWorld`, COMPUTED from
  the footprint and the classification. A tool has no field to write a hint
  in.

## What is proved

* `hints_readOnly_iff`, `hints_openWorld_iff` — the hints are exactly
  `NoMutate` and "some kind reaches outside".
* `Tool.readOnly_invisible` — a tool whose hints say read-only leaves the
  visible state unchanged, for every input and context, in every model the
  classification is well-formed for. (`Mcp.EffectTool.listed_readOnly_invisible`
  is this, through `compile`.)
* `Sig.sum` keeps what each summand said: `kind_inl`/`kind_inr`,
  `noMutate_inl_iff`/`noMutate_inr_iff`, `WellClassified.sum` (two
  well-classified models make a well-classified product model), and
  `Tool.hints_inl`/`hints_inr` (a lifted tool lists the hints it listed
  alone).
* `Program.inl`/`inr` do nothing but relabel: `trace_inl`/`trace_inr`,
  `interp_inl`/`interp_inr`, `run_inl`/`run_inr` (a left program leaves the
  right state as it was), and they are monad morphisms (`inl_bind`).
* `subsumes_footprintOf`, `footprintOf_least` — a list of tools' footprint is
  the least footprint covering each tool's: computed, never declared.

## The honest wall

* **The input interface is a parameter, not JSON.** formality-effects does not
  require formality-json (its wire is CBOR, `Effects.Codec`), so the decoder
  is whatever class `Api` names. Two deployments share a tool VALUE only when
  they agree on `Api` (or map one to the other, `Tool.mapApi`). Whether
  `Mcp.ToolInput` should itself move down into formality-json, so that MCP and
  the harness agree on it by construction, is an open design question.
* **The classification is a premise**, as everywhere in this package
  (`WellClassified`).
* **`Sig.sum`'s operations live in `Type (max u v)`**: summing Ndugueo's
  `Type 1` signature with a `Type` one is a `Type 1` signature, which every
  client holding a suspended program must accommodate.
-/

namespace Effects

universe u v

/-! ## Classified signatures -/

/-- **A signature with what a listing needs to know of its kinds.** `safety` is
the table `NoMutate` reads; `reachesOut` marks a kind that talks beyond the
host (the source of an "open world" hint); `name` is the kind's published
spelling. -/
structure Classified where
  sig : Sig.{u}
  safety : sig.Kind → Safety
  reachesOut : sig.Kind → Bool
  name : sig.Kind → String

/-! ## The sum of two signatures -/

/-- **The disjoint union of two signatures.** An operation is one of either;
it returns what it returned there, and is of the kind it was of there, tagged
with its side. Reducible, so instance search and `decide` see through it (the
a study found `decide` failing on composite signatures that were
not). -/
@[expose, reducible] def Sig.sum (σ : Sig.{u}) (τ : Sig.{v}) : Sig.{max u v} where
  Op := σ.Op ⊕ τ.Op
  Ret := Sum.elim σ.Ret τ.Ret
  Kind := σ.Kind ⊕ τ.Kind
  kind := Sum.map σ.kind τ.kind
  kinds := σ.kinds.map Sum.inl ++ τ.kinds.map Sum.inr
  mem_kinds k := by
    cases k with
    | inl k => exact List.mem_append_left _ (List.mem_map_of_mem (σ.mem_kinds k))
    | inr k => exact List.mem_append_right _ (List.mem_map_of_mem (τ.mem_kinds k))

section sum

variable {σ : Sig.{u}} {τ : Sig.{v}}

theorem Sig.kind_inl (o : σ.Op) : (σ.sum τ).kind (.inl o) = .inl (σ.kind o) := rfl
theorem Sig.kind_inr (o : τ.Op) : (σ.sum τ).kind (.inr o) = .inr (τ.kind o) := rfl

/-- A footprint of the left summand, as one of the sum. -/
@[expose, reducible] def Footprint.inl (ε : Footprint σ.Kind) : Footprint (σ.sum τ).Kind :=
  ε.map Sum.inl

/-- A footprint of the right summand, as one of the sum. -/
@[expose, reducible] def Footprint.inr (ε : Footprint τ.Kind) : Footprint (σ.sum τ).Kind :=
  ε.map Sum.inr

theorem Footprint.mem_inl {ε : Footprint σ.Kind} {k : σ.Kind} :
    (Sum.inl k : (σ.sum τ).Kind) ∈ Footprint.inl (τ := τ) ε ↔ k ∈ ε := by
  simp [Footprint.inl]

theorem Footprint.mem_inr {ε : Footprint τ.Kind} {k : τ.Kind} :
    (Sum.inr k : (σ.sum τ).Kind) ∈ Footprint.inr (σ := σ) ε ↔ k ∈ ε := by
  simp [Footprint.inr]

/-- Lifting keeps the order: what `ε` permits within `δ`, the lifts do too. -/
theorem Footprint.Subsumes.inl {ε δ : Footprint σ.Kind} (h : Footprint.Subsumes ε δ) :
    Footprint.Subsumes (Footprint.inl (τ := τ) ε) (Footprint.inl δ) := by
  intro k hk
  simp only [Footprint.inl, List.mem_map] at hk ⊢
  obtain ⟨k', hk', rfl⟩ := hk
  exact ⟨k', h k' hk', rfl⟩

theorem Footprint.Subsumes.inr {ε δ : Footprint τ.Kind} (h : Footprint.Subsumes ε δ) :
    Footprint.Subsumes (Footprint.inr (σ := σ) ε) (Footprint.inr δ) := by
  intro k hk
  simp only [Footprint.inr, List.mem_map] at hk ⊢
  obtain ⟨k', hk', rfl⟩ := hk
  exact ⟨k', h k' hk', rfl⟩

/-- **The sum of two classifications**: each kind is classified, reaches out
and is spelled as it was in its own signature. -/
@[expose, reducible] def Classified.sum (C : Classified.{u}) (D : Classified.{v}) :
    Classified.{max u v} where
  sig := C.sig.sum D.sig
  safety := Sum.elim C.safety D.safety
  reachesOut := Sum.elim C.reachesOut D.reachesOut
  name := Sum.elim C.name D.name

/-- **The left classification survives the sum**: a lifted footprint performs
no `mutate` kind exactly when it did not before. -/
theorem noMutate_inl_iff {C : Classified.{u}} {D : Classified.{v}} {ε : Footprint C.sig.Kind} :
    NoMutate (C.sum D).safety (Footprint.inl (τ := D.sig) ε) ↔ NoMutate C.safety ε := by
  constructor
  · intro h k hk
    exact h (.inl k) (Footprint.mem_inl.mpr hk)
  · intro h k hk
    simp only [Footprint.inl, List.mem_map] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact h k' hk'

/-- **The right classification survives the sum.** -/
theorem noMutate_inr_iff {C : Classified.{u}} {D : Classified.{v}} {ε : Footprint D.sig.Kind} :
    NoMutate (C.sum D).safety (Footprint.inr (σ := C.sig) ε) ↔ NoMutate D.safety ε := by
  constructor
  · intro h k hk
    exact h (.inr k) (Footprint.mem_inr.mpr hk)
  · intro h k hk
    simp only [Footprint.inr, List.mem_map] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact h k' hk'

/-- **Two worlds side by side**: the state is a pair, and an operation of
either side steps its own half and leaves the other as it was. -/
@[expose] def Model.sum (M : Model σ) (N : Model τ) : Model (σ.sum τ) where
  State := M.State × N.State
  step
    | .inl o, st => ((M.step o st.1).1, ((M.step o st.1).2, st.2))
    | .inr o, st => ((N.step o st.2).1, (st.1, (N.step o st.2).2))

/-- **Well-classified worlds make a well-classified sum** — with each side's
OWN classification, and the pair of what each side shows as visible. This is
the statement a sum that dropped one side's classification (calling the
right's writes observations, say) could not prove. -/
theorem WellClassified.sum {C : Classified.{u}} {D : Classified.{v}}
    {M : Model C.sig} {N : Model D.sig} {O P : Type} {V : M.State → O} {W : N.State → P}
    (wl : WellClassified C.safety M V) (wr : WellClassified D.safety N W) :
    WellClassified (C.sum D).safety (M.sum N) (fun st => (V st.1, W st.2)) where
  observe o st h := by
    cases o with
    | inl o =>
      show ((M.step o st.1).2, st.2) = st
      rw [wl.observe o st.1 h]; rfl
    | inr o =>
      show (st.1, (N.step o st.2).2) = st
      rw [wr.observe o st.2 h]; rfl
  sink o st h := by
    cases o with
    | inl o =>
      show (V (M.step o st.1).2, W st.2) = (V st.1, W st.2)
      rw [wl.sink o st.1 h]
    | inr o =>
      show (V st.1, W (N.step o st.2).2) = (V st.1, W st.2)
      rw [wr.sink o st.2 h]
  congr o s t h := by
    simp only [Prod.mk.injEq] at h
    obtain ⟨hv, hw⟩ := h
    cases o with
    | inl o =>
      obtain ⟨hr, hs⟩ := wl.congr o s.1 t.1 hv
      exact ⟨hr, by simp only [Model.sum, Prod.mk.injEq]; exact ⟨hs, hw⟩⟩
    | inr o =>
      obtain ⟨hr, hs⟩ := wr.congr o s.2 t.2 hw
      exact ⟨hr, by simp only [Model.sum, Prod.mk.injEq]; exact ⟨hv, hs⟩⟩

end sum

/-! ## Programs, lifted into a sum -/

namespace Program

variable {σ : Sig.{u}} {τ : Sig.{v}} {ε : Footprint σ.Kind} {δ : Footprint τ.Kind}

/-- **A program of the left summand, as a program of the sum.** Every
operation is tagged `inl`; nothing else changes. -/
def inl {α : Type} : Program σ ε α → Program (σ.sum τ) (Footprint.inl ε) α
  | .done a => .done a
  | .op o h k => .op (.inl o) (List.mem_map_of_mem h) (fun r => (k r).inl)

/-- **A program of the right summand, as a program of the sum.** -/
def inr {α : Type} : Program τ δ α → Program (σ.sum τ) (Footprint.inr δ) α
  | .done a => .done a
  | .op o h k => .op (.inr o) (List.mem_map_of_mem h) (fun r => (k r).inr)

theorem inl_done {α : Type} (a : α) :
    (Program.done a : Program σ ε α).inl (τ := τ) = .done a := (rfl)

theorem inl_op {α : Type} (o : σ.Op) (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).inl (τ := τ) =
      .op (.inl o) (List.mem_map_of_mem h) (fun r => (k r).inl) := (rfl)

theorem inr_done {α : Type} (a : α) :
    (Program.done a : Program τ δ α).inr (σ := σ) = .done a := (rfl)

theorem inr_op {α : Type} (o : τ.Op) (h : τ.kind o ∈ δ) (k : τ.Ret o → Program τ δ α) :
    (Program.op o h k).inr (σ := σ) =
      .op (.inr o) (List.mem_map_of_mem h) (fun r => (k r).inr) := (rfl)

/-- **Lifting is a monad morphism** (left). -/
theorem inl_bind {α β : Type} (p : Program σ ε α) (f : α → Program σ ε β) :
    (p.bind f).inl (τ := τ) = p.inl.bind (fun a => (f a).inl) := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [Program.bind, inl]; congr 1; funext r; exact ih r

/-- **Lifting is a monad morphism** (right). -/
theorem inr_bind {α β : Type} (p : Program τ δ α) (f : α → Program τ δ β) :
    (p.bind f).inr (σ := σ) = p.inr.bind (fun a => (f a).inr) := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [Program.bind, inr]; congr 1; funext r; exact ih r

/-- **A lifted program performs the same operations, tagged.** Under any
answer function for the sum, its trace is the original's — answered as the
sum answers left operations — with every operation `inl`. -/
theorem trace_inl (answer : (o : (σ.sum τ).Op) → (σ.sum τ).Ret o) {α : Type}
    (p : Program σ ε α) :
    (p.inl (τ := τ)).trace answer = (p.trace (fun o => answer (.inl o))).map Sum.inl := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [inl, trace, List.map_cons]; exact congrArg _ (ih _)

theorem trace_inr (answer : (o : (σ.sum τ).Op) → (σ.sum τ).Ret o) {α : Type}
    (p : Program τ δ α) :
    (p.inr (σ := σ)).trace answer = (p.trace (fun o => answer (.inr o))).map Sum.inr := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [inr, trace, List.map_cons]; exact congrArg _ (ih _)

/-- **A lifted program, interpreted, is the program interpreted by the sum
handler's left half.** So a host for the sum runs a left tool exactly as a
host for the left signature alone would. -/
theorem interp_inl {m : Type → Type v} [Monad m]
    (handle : (o : (σ.sum τ).Op) → m ((σ.sum τ).Ret o)) {α : Type} (p : Program σ ε α) :
    (p.inl (τ := τ)).interp handle = p.interp (fun o => handle (.inl o)) := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [inl, interp]; congr 1; funext r; exact ih r

theorem interp_inr {m : Type → Type v} [Monad m]
    (handle : (o : (σ.sum τ).Op) → m ((σ.sum τ).Ret o)) {α : Type} (p : Program τ δ α) :
    (p.inr (σ := σ)).interp handle = p.interp (fun o => handle (.inr o)) := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [inr, interp]; congr 1; funext r; exact ih r

/-- **A left program leaves the right world as it was**, and does to the left
world what it did alone. -/
theorem run_inl (M : Model σ) (N : Model τ) {α : Type} (p : Program σ ε α)
    (s : M.State) (t : N.State) :
    (p.inl (τ := τ)).run (M.sum N) (s, t) = ((p.run M s).1, ((p.run M s).2, t)) := by
  induction p generalizing s with
  | done _ => rfl
  | op o h k ih => simp only [inl, run, Model.sum]; exact ih _ _

/-- **A right program leaves the left world as it was.** -/
theorem run_inr (M : Model σ) (N : Model τ) {α : Type} (p : Program τ δ α)
    (s : M.State) (t : N.State) :
    (p.inr (σ := σ)).run (M.sum N) (s, t) = ((p.run N t).1, (s, (p.run N t).2)) := by
  induction p generalizing t with
  | done _ => rfl
  | op o h k ih => simp only [inr, run, Model.sum]; exact ih _ _

end Program

/-! ## Hints, computed from a footprint -/

/-- **What a footprint lets a listing say.** Two bits, both decided: no
`mutate` kind, and some kind reaching outside. A protocol maps them to its own
vocabulary (MCP: `readOnlyHint`, `openWorldHint`). -/
structure Hints where
  readOnly : Bool
  openWorld : Bool
  deriving @[expose] DecidableEq, Repr

/-- The hints a footprint proves, and none it does not. -/
@[expose] def Footprint.hints (C : Classified.{u}) (ε : Footprint C.sig.Kind) : Hints :=
  { readOnly := decide (NoMutate C.safety ε)
    openWorld := ε.any C.reachesOut }

theorem Footprint.hints_readOnly_iff (C : Classified.{u}) (ε : Footprint C.sig.Kind) :
    (Footprint.hints C ε).readOnly = true ↔ NoMutate C.safety ε := by
  simp [Footprint.hints]

theorem Footprint.hints_openWorld_iff (C : Classified.{u}) (ε : Footprint C.sig.Kind) :
    (Footprint.hints C ε).openWorld = true ↔ ∃ k ∈ ε, C.reachesOut k = true := by
  simp [Footprint.hints]

/-! ## Tools -/

/-- **A tool**: a name, a typed input, and a body that is a `Program` under the
tool's OWN footprint.

* `Api` is the input interface the deployment needs of `In` — MCP's
  `ToolInput` (a JSON decoder and a JSON Schema). A parameter, so this layer
  commits to no wire format; see the module's honest wall.
* `Ctx` is what the body sees of a call besides its input — MCP's `CallView`,
  or `Unit` for a tool linked into an agent.
* There is no hints field: `hints` computes them. No constructor of `Program`
  holds `IO`, so the body cannot do what its footprint does not name. -/
structure Tool (σ : Sig.{u}) (Ctx : Type) (Api : Type → Type) (Out : Type) where
  In : Type
  [api : Api In]
  name : String
  description : Option String
  footprint : Footprint σ.Kind
  body : In → Ctx → Program σ footprint Out

namespace Tool

variable {Ctx Ctx' : Type} {Api Api' : Type → Type} {Out : Type}

/-- **The tool's hints, computed from its footprint.** -/
@[expose] def hints {C : Classified.{u}} (t : Tool C.sig Ctx Api Out) : Hints :=
  Footprint.hints C t.footprint

theorem hints_readOnly_iff {C : Classified.{u}} (t : Tool C.sig Ctx Api Out) :
    t.hints.readOnly = true ↔ NoMutate C.safety t.footprint :=
  Footprint.hints_readOnly_iff C t.footprint

theorem hints_openWorld_iff {C : Classified.{u}} (t : Tool C.sig Ctx Api Out) :
    t.hints.openWorld = true ↔ ∃ k ∈ t.footprint, C.reachesOut k = true :=
  Footprint.hints_openWorld_iff C t.footprint

/-- **A tool whose hints say read-only leaves the visible state as it was** —
for every input, every context, every start state — in every model the
classification is well-formed for. -/
theorem readOnly_invisible {C : Classified.{u}} {M : Model C.sig} {O : Type}
    {V : M.State → O} (w : WellClassified C.safety M V) (t : Tool C.sig Ctx Api Out)
    (h : t.hints.readOnly = true) (i : t.In) (ctx : Ctx) (s : M.State) :
    V ((t.body i ctx).run M s).2 = V s :=
  Program.run_preserves w ((hints_readOnly_iff t).mp h) _ s

/-- Change the input interface, given that every `Api` input is an `Api'` one. -/
@[expose] def mapApi (f : ∀ {α : Type}, Api α → Api' α) {σ : Sig.{u}} (t : Tool σ Ctx Api Out) :
    Tool σ Ctx Api' Out :=
  { In := t.In, api := f t.api, name := t.name, description := t.description
    footprint := t.footprint, body := t.body }

/-- Change what the body sees of a call, given a way to see the old from the new. -/
@[expose] def mapCtx (g : Ctx' → Ctx) {σ : Sig.{u}} (t : Tool σ Ctx Api Out) : Tool σ Ctx' Api Out :=
  { In := t.In, api := t.api, name := t.name, description := t.description
    footprint := t.footprint, body := fun i c => t.body i (g c) }

theorem mapApi_footprint (f : ∀ {α : Type}, Api α → Api' α) {σ : Sig.{u}}
    (t : Tool σ Ctx Api Out) : (t.mapApi f).footprint = t.footprint := (rfl)

theorem mapCtx_footprint (g : Ctx' → Ctx) {σ : Sig.{u}} (t : Tool σ Ctx Api Out) :
    (t.mapCtx g).footprint = t.footprint := (rfl)

/-- **A tool of the left summand, as a tool of the sum.** -/
@[expose] def inl {σ : Sig.{u}} {τ : Sig.{v}} (t : Tool σ Ctx Api Out) : Tool (σ.sum τ) Ctx Api Out :=
  { In := t.In, api := t.api, name := t.name, description := t.description
    footprint := Footprint.inl t.footprint, body := fun i c => (t.body i c).inl }

/-- **A tool of the right summand, as a tool of the sum.** -/
@[expose] def inr {σ : Sig.{u}} {τ : Sig.{v}} (t : Tool τ Ctx Api Out) : Tool (σ.sum τ) Ctx Api Out :=
  { In := t.In, api := t.api, name := t.name, description := t.description
    footprint := Footprint.inr t.footprint, body := fun i c => (t.body i c).inr }

/-- **A lifted tool lists the hints it listed alone**: linking a tool next to
another changes neither its read-only nor its open-world hint. -/
theorem hints_inl {C : Classified.{u}} {D : Classified.{v}} (t : Tool C.sig Ctx Api Out) :
    (t.inl (τ := D.sig)).hints (C := C.sum D) = t.hints := by
  simp only [hints, Footprint.hints, inl, Hints.mk.injEq]
  exact ⟨decide_eq_decide.mpr noMutate_inl_iff, by simp [List.any_map, Function.comp_def]⟩

theorem hints_inr {C : Classified.{u}} {D : Classified.{v}} (t : Tool D.sig Ctx Api Out) :
    (t.inr (σ := C.sig)).hints (C := C.sum D) = t.hints := by
  simp only [hints, Footprint.hints, inr, Hints.mk.injEq]
  exact ⟨decide_eq_decide.mpr noMutate_inr_iff, by simp [List.any_map, Function.comp_def]⟩

/-! ## A set of tools: its footprint is computed -/

/-- **The footprint of a set of tools**: the union of theirs (`++`, which is
`Footprint.union`'s body, written out so that `decide` reduces it from another
module: `union`'s body is not exposed). Computed, so a
host that runs them all is typed by what they do, not by a declaration. -/
@[expose] def footprintOf {σ : Sig.{u}} : List (Tool σ Ctx Api Out) → Footprint σ.Kind
  | [] => []
  | t :: ts => t.footprint ++ footprintOf ts

/-- Every tool's footprint is within the set's. -/
theorem subsumes_footprintOf {σ : Sig.{u}} {ts : List (Tool σ Ctx Api Out)}
    {t : Tool σ Ctx Api Out} (h : t ∈ ts) : Footprint.Subsumes t.footprint (footprintOf ts) := by
  induction ts with
  | nil => exact absurd h (List.not_mem_nil)
  | cons t' ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact fun c hc => List.mem_append_left _ hc
    · exact fun c hc => List.mem_append_right _ (ih h c hc)

/-- **And it is the least such**: a footprint covering every tool covers the
set. So it says nothing the tools do not. -/
theorem footprintOf_least {σ : Sig.{u}} {ts : List (Tool σ Ctx Api Out)}
    {δ : Footprint σ.Kind} (h : ∀ t ∈ ts, Footprint.Subsumes t.footprint δ) :
    Footprint.Subsumes (footprintOf ts) δ := by
  induction ts with
  | nil => exact Footprint.Subsumes.empty δ
  | cons t ts ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h t (List.mem_cons_self ..) c hc
    · exact ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) c hc

end Tool

end Effects
