-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Fragment
public import Effects.Tool
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Mandate
import all Effects.Fragment

public section

/-! **Exposed bodies**: `ToolSpec.Holds`, `ToolSpec.ofFootprint`, `Fragment.map`,
`AgentLetter`, `AgentSel`, `agentVocab`, `CallRec.letters`, `flat`,
`liftPost`, `Contains`, `check`, `CheckSound`, `checkIgnoringBudgets`,
`checkAlone`. Each is a specification (Prop) or the decision procedure a server
and a client both run; its body IS its statement. -/

/-!
# `Effects.ToolSpec` — a tool's specification, and the composition theorem

## A tool specification

A Hoare-style specification of one call: a decidable precondition on the
decoded input, and a postcondition that is a `Mandate.Fragment` over the
server's operation kinds (`ToolSpec`). `Holds` is over `Program.Runs` — every
prefix of every path, every answer — never over an answer function
(`Mandate.Example.traces_miss_a_run` is why). The default specification is the
footprint (`ofFootprint`), and it holds of every body for free
(`ofFootprint_holds`). A narrower one is proved by the residual:
`respects_done` and `respects_op` (decide the first step, continue with what is
left), the induction a straight-line body closes by `intro` and `exact`.

## Two levels, one run

A tool specification speaks of server operations (a clock read). An agent's
mandate speaks of CALLS ("at most three") and of what calls do in a vocabulary
that works across servers: safety classes, "reaches outside", and, for a
mandate the server's own operator writes, kinds. One run holds both: each
call is its marker followed by its operations' kinds (`flat`). Since every
fragment is blind to answers and to order (`Fragment.allows_perm`), the run is
kept as LETTERS — the answers would be ignored anyway.

## The check, and the composition theorem

Before a call of `t`, the server asks `Contains M h t post`: whatever the call
does within its postcondition, the run so far plus this call stays within the
mandate. `check` decides it soundly (`check_sound`): the run so far must be
allowed, the call marker must be permitted next, and the postcondition, lifted
to the agent's letters (`liftPost`), must narrow what the mandate has left
after the marker (`Fragment.narrows?`).

**`run_respects`**: if every call's events are a run of its tool's body on an
input its precondition admitted (or none at all, for a refused precondition),
and every call was admitted by `check` against the REAL history before it, the
whole run is allowed. `run_respects_prefix`: so is every prefix — mid-call
included, so the live monitor never stops an admitted run.

## `Formality.Spec`s

`CheckSound` over checkers, two counters, each the mistake someone would make:

* `checkIgnoringBudgets` — compares what may occur and drops every budget of
  what the mandate has left. Witness: no history, "at most one observation",
  a tool whose postcondition is only "clock" (it may read twice).
* `checkAlone` — the real check, against an empty history: each call judged
  on its own, `admitNewOnly` one level up. Witness: "at most three calls",
  three made, a fourth.

## The honest wall

* **Completeness of `check` is not stated**; it inherits `narrows?`'s (sound,
  incomplete on overlapping budgets). A refusal is safe.
* **The precondition plays no part in containment** in v0.6.0: a call it
  refuses adds its marker and no events. It matters once mandates can speak of
  arguments.
* **One call at a time per principal.** `run_respects` reads each call's
  events as contiguous in the run; parallel calls interleave and are not
  covered.
* **The history is letters, not `Event`s.** Exact for the fragment (blind to
  answers); answer-dependent atoms would need the event history back.
-/

namespace Effects

open Mandate (Vocab Fragment)
open Mandate.Fragment (Atom)

universe u

/-! ## Tool specifications -/

/-- **A specification of one call**: a decidable precondition on the input, and
a postcondition on the operations the call performs. -/
structure ToolSpec (σ : Sig.{u}) (In : Type) where
  /-- Which inputs the tool accepts. -/
  pre : In → Prop
  [decPre : DecidablePred pre]
  /-- What the call may do. -/
  post : Fragment σ.Kind

attribute [instance] ToolSpec.decPre

namespace ToolSpec

variable {σ : Sig.{u}} {In : Type} {ε : Footprint σ.Kind} {α : Type}

/-- **A body meets its specification**: on every input the precondition
admits, every run of the body is allowed by the postcondition. -/
@[expose] def Holds (s : ToolSpec σ In) (body : In → Program σ ε α) : Prop :=
  ∀ i, s.pre i → s.post.toMandate.Respects (body i)

/-- **The default**: no precondition, the footprint as postcondition. -/
@[expose] def ofFootprint (ε : Footprint σ.Kind) : ToolSpec σ In where
  pre _ := True
  post := .only ε

/-- **The default holds of every body**, for free. -/
theorem ofFootprint_holds (body : In → Program σ ε α) : (ofFootprint (In := In) ε).Holds body :=
  fun i _ t ht => (Fragment.only_allows_iff ε t).mpr (Mandate.respects_footprint (body i) t ht)

end ToolSpec

namespace Mandate.Fragment

variable {σ : Sig.{u}} {ε : Footprint σ.Kind} {α : Type}

/-- **Done is allowed by everything.** -/
theorem respects_done (f : Fragment σ.Kind) (a : α) :
    f.toMandate.Respects (Program.done a : Program σ ε α) := by
  intro t ht
  cases ht
  exact f.toMandate.allows_nil

/-- **The residual step**: an operation the fragment permits first, followed by
a continuation that, for every answer, respects what is left. -/
theorem respects_op (f : Fragment σ.Kind) {o : σ.Op} {h : σ.kind o ∈ ε}
    {k : σ.Ret o → Program σ ε α}
    (hp : f.permitsFirst (Vocab.ofSig σ) (σ.kind o) = true)
    (hk : ∀ r, (f.after (Vocab.ofSig σ) (σ.kind o)).toMandate.Respects (k r)) :
    f.toMandate.Respects (Program.op o h k) := by
  intro t ht
  cases ht with
  | nil => exact f.toMandate.allows_nil
  | op r hr =>
    rw [toMandate_allows]
    simp only [List.map_cons, Function.comp_apply]
    rw [allows_cons]
    exact ⟨hp, (toMandate_allows _ _).mp (hk r _ hr)⟩

/-- **A run of a body meeting its specification is allowed, as kinds.** -/
theorem allows_of_runs {f : Fragment σ.Kind} {p : Program σ ε α} (h : f.toMandate.Respects p)
    {t : List (Event σ)} (ht : p.Runs t) :
    (f.denote (Vocab.ofSig σ)).allows (t.map (σ.kind ∘ Event.op)) :=
  (toMandate_allows f t).mp (h t ht)

/-- **Rename selectors.** -/
@[expose] def map {κ κ' : Type} (g : κ → κ') : Fragment κ → Fragment κ'
  | .allowAll => .allowAll
  | .denyAll => .denyAll
  | .only ks => .only (ks.map g)
  | .atMost ks n => .atMost (ks.map g) n
  | .and a b => .and (a.map g) (b.map g)

/-- A renaming that picks out, on the image of `e`, what the original picked
out, means the same there. -/
theorem allows_map {κ κ' L L' : Type} (V : Vocab κ L) (V' : Vocab κ' L') (g : κ → κ')
    (e : L → L') (hsel : ∀ k l, V'.sel (g k) (e l) = V.sel k l) (f : Fragment κ) (t : List L) :
    ((f.map g).denote V').allows (t.map e) ↔ (f.denote V).allows t := by
  have hp : ∀ ks l, V'.picks (ks.map g) (e l) = V.picks ks l := by
    intro ks l; simp [Vocab.picks, List.any_map, Function.comp_def, hsel]
  induction f with
  | allowAll => simp [map, denote, Over.allowAll]
  | denyAll => simp [map, denote, Over.denyAll]
  | only ks => simp [map, denote, Over.all, hp]
  | atMost ks n =>
    simp only [map, denote, Over.atMost, Over.count]
    rw [List.countP_map]
    simp [Function.comp_def, hp]
  | and a b iha ihb => exact and_congr iha ihb

end Mandate.Fragment

/-! ## The agent's level -/

/-- **A letter of the run an agent's mandate judges**: a call of a tool, or a
server operation of a kind. -/
inductive AgentLetter (Name K : Type) where
  | call (t : Name)
  | op (k : K)
  deriving DecidableEq, Repr

/-- **The agent's selectors.** -/
inductive AgentSel (Name K : Type) where
  /-- Any call. -/
  | call
  /-- A call of this tool. -/
  | callOf (t : Name)
  /-- A server operation of this safety class. -/
  | cls (c : Safety)
  /-- A server operation that reaches outside. -/
  | outward
  /-- A server operation of this kind (for a mandate the server's operator
  writes, and for a tool's lifted postcondition). -/
  | kind (k : K)
  deriving DecidableEq, Repr

/-- **The agent's vocabulary**, from the server's classification and its list
of tools. -/
@[expose] def agentVocab (C : Classified.{u}) {Name : Type} [DecidableEq Name]
    (names : List Name) (mem_names : ∀ t, t ∈ names) :
    Vocab (AgentSel Name C.sig.Kind) (AgentLetter Name C.sig.Kind) where
  sel
    | .call, .call _ => true
    | .callOf t, .call t' => t == t'
    | .cls c, .op k => C.safety k == c
    | .outward, .op k => C.reachesOut k
    | .kind k, .op k' => k == k'
    | _, _ => false
  letters := names.map .call ++ C.sig.kinds.map .op
  mem_letters l := by
    cases l with
    | call t => exact List.mem_append_left _ (List.mem_map_of_mem (mem_names t))
    | op k => exact List.mem_append_right _ (List.mem_map_of_mem (C.sig.mem_kinds k))

/-- **A call, as it happened**: the tool, and the kinds of the operations it
performed, in order. -/
structure CallRec (Name K : Type) where
  tool : Name
  kinds : List K

/-- A call's letters: its marker, then its operations. -/
@[expose] def CallRec.letters {Name K : Type} (c : CallRec Name K) : List (AgentLetter Name K) :=
  .call c.tool :: c.kinds.map .op

/-- **The run so far**, flattened. -/
@[expose] def flat {Name K : Type} (cs : List (CallRec Name K)) : List (AgentLetter Name K) :=
  cs.flatMap CallRec.letters

theorem flat_append {Name K : Type} (a b : List (CallRec Name K)) :
    flat (a ++ b) = flat a ++ flat b := by simp [flat]

section check

variable (C : Classified.{u}) {Name : Type} [DecidableEq Name] (names : List Name)
  (mem_names : ∀ t, t ∈ names)

local notation "AV" => agentVocab C names mem_names

/-- **A postcondition, lifted to the agent's letters**: only server operations,
and the postcondition read through `kind`. The first conjunct is what makes the
lift exact: a call marker is not something a call's own body does. -/
@[expose] def liftPost (post : Fragment C.sig.Kind) : Fragment (AgentSel Name C.sig.Kind) :=
  .and (.only (C.sig.kinds.map .kind)) (post.map .kind)

/-- **The question before a call of `t`**: whatever the call does within
`post`, the run so far plus this call stays within `M`. -/
@[expose] def Contains (M : Fragment (AgentSel Name C.sig.Kind))
    (h : List (AgentLetter Name C.sig.Kind)) (t : Name) (post : Fragment C.sig.Kind) : Prop :=
  ∀ ks : List C.sig.Kind, (post.denote (Vocab.ofSig C.sig)).allows ks →
    (M.denote AV).allows (h ++ .call t :: ks.map .op)

/-- **The check**: the run so far is allowed, the marker is permitted next, and
the lifted postcondition narrows what is left after it. The server keeps
`M.afterAll AV h` as its state; it is recomputed here so the statement is
about the real history. -/
@[expose] def check (M : Fragment (AgentSel Name C.sig.Kind))
    (h : List (AgentLetter Name C.sig.Kind)) (t : Name) (post : Fragment C.sig.Kind) : Bool :=
  let r := M.afterAll AV h
  decide ((M.denote AV).allows h) && r.permitsFirst AV (.call t) &&
    Fragment.narrows? AV (liftPost C post) (r.after AV (.call t))

theorem liftPost_allows (post : Fragment C.sig.Kind) (ks : List C.sig.Kind)
    (hk : (post.denote (Vocab.ofSig C.sig)).allows ks) :
    ((liftPost C post).denote AV).allows (ks.map .op) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    simp [Vocab.picks, agentVocab, List.any_map, C.sig.mem_kinds k]
  · exact (Fragment.allows_map (Vocab.ofSig C.sig) AV .kind .op
      (fun k l => by simp [agentVocab]) post ks).mpr hk

/-- **The check is sound.** -/
theorem check_sound (M : Fragment (AgentSel Name C.sig.Kind))
    (h : List (AgentLetter Name C.sig.Kind)) (t : Name) (post : Fragment C.sig.Kind)
    (hc : check C names mem_names M h t post = true) : Contains C names mem_names M h t post := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hh, hfirst⟩, hn⟩ := hc
  intro ks hks
  rw [Fragment.allows_append]
  refine ⟨hh, ?_⟩
  rw [Fragment.allows_cons]
  exact ⟨hfirst, Fragment.narrows?_sound _ _ _ hn _ (liftPost_allows C names mem_names post ks hks)⟩

/-! ## The composition theorem -/

/-- **Every call's spec within the mandate ⇒ the run respects it.** Each call's
operations are a run of its tool's body on an input its precondition admitted
(or none, for a refused precondition); each call was admitted by `check`
against the run before it. Then the whole run is allowed. -/
theorem run_respects (M : Fragment (AgentSel Name C.sig.Kind))
    {In : Name → Type} {ε : (t : Name) → Footprint C.sig.Kind} {α : Name → Type}
    (spec : (t : Name) → ToolSpec C.sig (In t)) (body : (t : Name) → In t → Program C.sig (ε t) (α t))
    (hholds : ∀ t, (spec t).Holds (body t))
    (calls : List (CallRec Name C.sig.Kind))
    (hran : ∀ c ∈ calls, c.kinds = [] ∨ ∃ i, (spec c.tool).pre i ∧
      ∃ es, (body c.tool i).Runs es ∧ es.map (C.sig.kind ∘ Event.op) = c.kinds)
    (hchecked : ∀ j (hj : j < calls.length),
      check C names mem_names M (flat (calls.take j)) calls[j].tool (spec calls[j].tool).post = true) :
    (M.denote AV).allows (flat calls) := by
  -- The last check, read with the actual operations, gives the whole run.
  by_cases hne : calls = []
  · subst hne; exact (M.denote AV).allows_nil
  · obtain ⟨init, c, hcalls⟩ : ∃ init c, calls = init ++ [c] :=
      ⟨calls.dropLast, calls.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hlen : init.length < calls.length := by simp [hcalls]
    have hchk := hchecked init.length hlen
    have htool : calls[init.length]'hlen = c := by simp [hcalls]
    have htake : calls.take init.length = init := by simp [hcalls]
    rw [htool, htake] at hchk
    have hc := check_sound C names mem_names M _ _ _ hchk
    have hpost : ((spec c.tool).post.denote (Vocab.ofSig C.sig)).allows c.kinds := by
      rcases hran c (by simp [hcalls]) with hnil | ⟨i, hi, es, hes, hk⟩
      · rw [hnil]; exact (Fragment.denote _ _).allows_nil
      · rw [← hk]; exact Fragment.allows_of_runs (hholds c.tool i hi) hes
    have := hc c.kinds hpost
    rw [hcalls, flat_append]
    simpa [flat, CallRec.letters] using this

/-- **And every prefix of it**: at every moment, mid-call included. -/
theorem run_respects_prefix (M : Fragment (AgentSel Name C.sig.Kind))
    {calls : List (CallRec Name C.sig.Kind)} (hall : (M.denote AV).allows (flat calls))
    {p : List (AgentLetter Name C.sig.Kind)} (hp : p <+: flat calls) : (M.denote AV).allows p :=
  Mandate.Over.allows_of_prefix _ hp hall

end check

/-! ## The `Formality.Spec`s -/

/-- A containment checker, for a given classification and tool list. -/
abbrev Checker (C : Classified.{u}) (Name : Type) :=
  Fragment (AgentSel Name C.sig.Kind) → List (AgentLetter Name C.sig.Kind) → Name →
    Fragment C.sig.Kind → Bool

/-- **A checker is sound**: its yes is `Contains`. -/
@[expose] def CheckSound (C : Classified.{u}) {Name : Type} [DecidableEq Name] (names : List Name)
    (mem_names : ∀ t, t ∈ names) (chk : Checker C Name) : Prop :=
  ∀ M h t post, chk M h t post = true → Contains C names mem_names M h t post

/-- Narrowing that drops every budget on the right: what may occur, compared;
how often, not. -/
@[expose] def narrowsIgnoringBudgets {κ L : Type} (V : Vocab κ L) (f : Fragment κ) :
    Fragment κ → Bool
  | .and a b => narrowsIgnoringBudgets V f a && narrowsIgnoringBudgets V f b
  | .atMost _ _ => true
  | g => Fragment.narrowsAtom V f g

/-- **Counter (a)**: the postcondition's kinds against the mandate's classes,
budgets ignored. -/
@[expose] def checkIgnoringBudgets (C : Classified.{u}) {Name : Type} [DecidableEq Name]
    (names : List Name) (mem_names : ∀ t, t ∈ names) : Checker C Name := fun M h t post =>
  let AV := agentVocab C names mem_names
  let rest := M.afterAll AV h
  decide ((M.denote AV).allows h) && rest.permitsFirst AV (.call t) &&
    narrowsIgnoringBudgets AV (liftPost C post) (rest.after AV (.call t))

/-- **Counter (b)**: the real check against an empty history — each call judged
alone. -/
@[expose] def checkAlone (C : Classified.{u}) {Name : Type} [DecidableEq Name]
    (names : List Name) (mem_names : ∀ t, t ∈ names) : Checker C Name := fun M _ t post =>
  check C names mem_names M [] t post

namespace ToolSpec.Example

/-- One operation: read the clock. -/
inductive ClockOp where
  | now
  deriving DecidableEq, Repr

/-- One kind. -/
inductive ClockKind where
  | clock
  deriving DecidableEq, Repr

/-- The clock's signature. -/
@[expose, reducible] def clockSig : Sig.{0} where
  Op := ClockOp
  Ret _ := Nat
  Kind := ClockKind
  kind _ := .clock
  kinds := [.clock]
  mem_kinds k := by cases k; simp

/-- Classified: the clock observes, and stays inside. -/
@[expose, reducible] def clock : Classified.{0} where
  sig := clockSig
  safety _ := .observe
  reachesOut _ := false
  name _ := "clock"

/-- One tool. -/
inductive Tool1 where
  | labTime
  deriving DecidableEq, Repr

theorem mem_tool1 (t : Tool1) : t ∈ [Tool1.labTime] := by cases t; simp

/-- "At most three calls". -/
@[expose] def threeCalls : Fragment (AgentSel Tool1 ClockKind) := .atMost [.call] 3

/-- "At most one observation". -/
@[expose] def oneObservation : Fragment (AgentSel Tool1 ClockKind) := .atMost [.cls .observe] 1

/-- Three calls of `lab_time` already made, each one clock read. -/
@[expose] def threeMade : List (AgentLetter Tool1 ClockKind) :=
  flat (List.replicate 3 ⟨.labTime, [.clock]⟩)

end ToolSpec.Example

open ToolSpec.Example in
/-- **`Formality.Spec`: the check is sound, and ignoring budgets is not.** No
history, "at most one observation", a tool whose postcondition is "only clock":
the footprint fits, but the tool may read the clock twice. -/
def checkBudgetSpec : Formality.Spec (Checker clock Tool1) where
  prop := CheckSound clock [Tool1.labTime] mem_tool1
  impl := check clock [Tool1.labTime] mem_tool1
  satisfies := check_sound clock [Tool1.labTime] mem_tool1
  counter := checkIgnoringBudgets clock [Tool1.labTime] mem_tool1
  rejects hs := by
    have h := hs oneObservation [] .labTime (.only [.clock]) (by decide) [.clock, .clock]
      (by decide)
    exact absurd h (by decide)

open ToolSpec.Example in
/-- **`Formality.Spec`: the check reads the real history.** "At most three
calls", three made: the fourth passes alone and breaks the mandate. -/
def checkHistorySpec : Formality.Spec (Checker clock Tool1) where
  prop := CheckSound clock [Tool1.labTime] mem_tool1
  impl := check clock [Tool1.labTime] mem_tool1
  satisfies := check_sound clock [Tool1.labTime] mem_tool1
  counter := checkAlone clock [Tool1.labTime] mem_tool1
  rejects hs := by
    have h := hs threeCalls threeMade .labTime (.only [.clock]) (by decide) []
      (by decide)
    exact absurd h (by decide)

end Effects
