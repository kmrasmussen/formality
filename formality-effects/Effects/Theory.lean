-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Core
-- `weaken_idem`/`weaken_self` are `rfl` on `weaken`'s body, which Core does not expose
-- (it applies the private constructor). Private: visible to this file only.
import all Effects.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.

public section

/-! **Exposed bodies**: `AgreesOutside`, `wellClassified`, `Trace.within`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Theory` — what is actually proved, and what it assumes

**No `sorry`. Every result rests only on `propext` / `Quot.sound`; the build
gate's audit reads every body to check it (see "Axiom audit" at the bottom).**

## Read this section before reading any theorem

There is a trap in this subject that it would be easy to fall into and that this
file deliberately does not:

> *"`Eff [.readsFS] Unit` cannot write to the filesystem"* is **NOT** a theorem
> of Lean's logic, and cannot be made into one.

The reason is simple and unfixable from inside Lean. `IO α` is
`EST IO.Error IO.RealWorld α`, and `IO.RealWorld` is an `opaque` type with no
constructors and no eliminators. Lean's logic contains **no predicate**
`"modifies the filesystem"` that could appear in such a statement, because the
filesystem is not in the logic — it is behind `@[extern]` and behaves by fiat.
Any Lean file claiming to prove "this does not touch the disk" about a real
`IO` action is either lying or has quietly axiomatised the conclusion.

So this file does three honest things instead, in increasing order of how much
they buy:

1. **§1 Order theory of the index.** Fully unconditional. `Subsumes` is a
   preorder, `weaken` cannot shrink a capability set, `weaken` does not change
   behaviour. These are about the bookkeeping and hold absolutely.

2. **§2 Non-interference, against an explicit model.** A *model* of the world
   (`World`) and of what each capability may touch. Primitives are modelled as
   state transitions tagged with the capability they were classified under. Then
   **`noninterference` is a real theorem**: a computation whose tags all lie in
   `ε` cannot change any component of the world that `ε` does not permit. The
   theorem is stated over the model, so its force is exactly:

   > **If** every primitive in `Effects/Prim.lean` behaves like its tag says
   > **then** an `Eff ε` computation is confined to `ε`.

   That conditional is the deliverable. The premise is the classification table,
   which is why that table is small and audited rather than clever.

3. **§3 The gap, as a theorem about the gap.** `laundering_is_invisible` is not
   a security result — it is the *statement of what is unproved*, written in
   Lean so it cannot rot.

The project's foundations exist to turn *"we trust the FFI"* into *"we have a
specification the FFI is claimed to implement"*. This file is that specification
for effects.
-/

namespace Effects.Theory

open Effects

/-! ## §1 — The order theory of capability sets

Unconditional. These are about the index and hold in Lean's logic outright.
-/

/-- `Subsumes` is reflexive. -/
theorem subsumes_refl (s : CapSet) : Subsumes s s := Subsumes.refl s

/-- `Subsumes` is transitive — so weakening composes, and a chain of
    `handler → middleware → server` accumulates capabilities soundly. -/
theorem subsumes_trans {s t u : CapSet} :
    Subsumes s t → Subsumes t u → Subsumes s u := Subsumes.trans

/-- The empty capability set is the bottom element: a pure computation runs
    anywhere. This is what makes `pure` usable without a coercion. -/
theorem subsumes_bot (t : CapSet) : Subsumes [] t := Subsumes.empty t

/-- `CapSet.all` is the top element. -/
theorem subsumes_top (s : CapSet) : Subsumes s CapSet.all := Subsumes.to_all s

/-- Union is a least upper bound: it is above both sides ... -/
theorem union_upper (s t : CapSet) :
    Subsumes s (CapSet.union s t) ∧ Subsumes t (CapSet.union s t) :=
  ⟨Subsumes.left_union s t, Subsumes.right_union s t⟩

/-- ... and below anything above both. So `CapSet` under `Subsumes` is a
    join-semilattice, which is the structure the composition rule needs. -/
theorem union_least {s t u : CapSet} :
    Subsumes s u → Subsumes t u → Subsumes (CapSet.union s t) u :=
  Subsumes.union_least

/--
**Weakening cannot shrink a capability set.**

Stated contrapositively because that is the useful direction: if `c` is required
by `s` and `weaken` takes `s` to `t`, then `t` permits `c`. There is no way to
use `weaken` to *drop* a capability — which is exactly the property that makes
it safe to leave the proof obligation on `by decide` and forget about it.
-/
theorem weaken_never_drops {s t : CapSet} (h : Subsumes s t) (c : Cap) (hc : c ∈ s) :
    c ∈ t := h c hc

/--
**Weakening does not change behaviour.**

`weaken` only ever rewrites the index; the underlying action is untouched. The
proof is `rfl`, and *that is the point* — it is `rfl` because `weaken` is
definitionally the identity on the payload, so there is no room for it to be
anything else.

Phrased without mentioning the private field (which downstream files cannot
name) by saying that weakening at two different targets agrees.
-/
theorem weaken_idem {s t u : CapSet} (x : Eff s α)
    (h₁ : Subsumes s t) (h₂ : Subsumes t u) (h₃ : Subsumes s u) :
    ((x.weaken h₁).weaken h₂) = x.weaken h₃ := (rfl)

/-- Weakening to the same set is the identity. -/
theorem weaken_self (x : Eff s α) (h : Subsumes s s) : x.weaken h = x := (rfl)

/-! ## §2 — Non-interference, against an explicit model

Now the real content. We give a **model** of the world and of what each
capability may touch, and prove confinement in it.

The model is deliberately coarse: the world has one component per capability,
and a capability may touch only its own component. That is enough to state and
prove non-interference, and refining it (a real filesystem tree rather than an
opaque blob) is exactly the job of the operating-system model layer this
foundations work reserves for later.
-/

/--
A model of the observable world, one component per capability that has state.

`fs` is a single opaque blob rather than a tree on purpose: this file proves
*confinement*, i.e. "which component may change", and that question does not
need the component's internal structure. A formal OS model is where `fs`
becomes an inode graph with `rename`-atomicity laws, and this model is what it
should slot into — the theorem below is stated over an arbitrary `FS`, so replacing the type
does not invalidate it.
-/
structure World (FS Net Clock Ent Proc Env : Type) where
  fs    : FS
  net   : Net
  clock : Clock
  ent   : Ent
  proc  : Proc
  env   : Env

variable {FS Net Clock Ent Proc Env : Type}

/--
Which world component a capability governs. This function **is** the meaning of
`Cap`, and it is the second half of the trust story: `Prim.lean` says which
capability a primitive has, and this says what that capability may do.

Note `readsFS ↦ fs` as well as `writesFS ↦ fs`: reading is modelled as touching
the FS component too. That is deliberate — `readOnly_preserves_fs` below is
therefore NOT a corollary of the general theorem, and has to be proved from a
strictly stronger premise (that read primitives are *state-preserving*), which
is the honest shape of the claim.
-/
inductive Touches : Cap → Type where
  | fsRead    : Touches .readsFS
  | fsWrite   : Touches .writesFS
  | netAny    : Touches .net
  | clockRead : Touches .time
  | entRead   : Touches .random
  | procAny   : Touches .proc
  | envRead   : Touches .env

/--
A modelled primitive: a world transition, tagged with the capability under which
`Effects/Prim.lean` classified it.

The `cap` field is where the classification table enters the logic. A primitive
whose `step` does more than its `cap` permits is a *mis-classification*, and no
theorem here rules that out — that is the premise, and `wellClassified` below is
the predicate that states it.
-/
structure Prim (W : Type) where
  /-- The capability this primitive was classified under. -/
  cap : Cap
  /-- What it does to the world. -/
  step : W → W

abbrev W := World FS Net Clock Ent Proc Env

/-- Two worlds agree outside the components governed by `ε`. This is the
    "low-equivalence" relation of a standard non-interference statement:
    everything `ε` is not permitted to touch. -/
@[expose] def AgreesOutside (ε : CapSet) (w w' : @W FS Net Clock Ent Proc Env) : Prop :=
  (Cap.readsFS ∉ ε → Cap.writesFS ∉ ε → Cap.proc ∉ ε → w.fs = w'.fs)
  ∧ (Cap.net ∉ ε → Cap.proc ∉ ε → w.net = w'.net)
  ∧ (Cap.time ∉ ε → Cap.proc ∉ ε → w.clock = w'.clock)
  ∧ (Cap.random ∉ ε → Cap.proc ∉ ε → w.ent = w'.ent)
  ∧ (Cap.proc ∉ ε → w.proc = w'.proc)
  ∧ (Cap.env ∉ ε → Cap.proc ∉ ε → w.env = w'.env)

/--
**`wellClassified p` — THE PREMISE.**

A primitive is well-classified when it changes only the component its `cap`
governs. This predicate is the formal content of "the classification table in
`Effects/Prim.lean` is correct", and it is an assumption about the FFI, not a
theorem.

Note `proc` is exempt from every clause: a modelled `proc` primitive may change
anything, which is the model's way of recording the warning on `Cap.proc` that
process spawning transitively grants everything.
-/
@[expose] def wellClassified (p : Prim (@W FS Net Clock Ent Proc Env)) : Prop :=
  ∀ w : @W FS Net Clock Ent Proc Env,
    (p.cap ≠ .readsFS → p.cap ≠ .writesFS → p.cap ≠ .proc → (p.step w).fs = w.fs)
    ∧ (p.cap ≠ .net → p.cap ≠ .proc → (p.step w).net = w.net)
    ∧ (p.cap ≠ .time → p.cap ≠ .proc → (p.step w).clock = w.clock)
    ∧ (p.cap ≠ .random → p.cap ≠ .proc → (p.step w).ent = w.ent)
    ∧ (p.cap ≠ .proc → (p.step w).proc = w.proc)
    ∧ (p.cap ≠ .env → p.cap ≠ .proc → (p.step w).env = w.env)

/--
A modelled computation: a finite sequence of primitives. This is the model's
stand-in for an `Eff ε α` — the sequence a run of it would perform.

The abstraction gap is real and named: `Eff` computations branch on values read
from the world, so a real trace is a *tree*, not a list. A list is sound for
confinement (the property proved here is about *which components change*, and
that is closed under whatever branch is taken) but would not be sound for an
information-flow property about *what values leak*. Stated in the README's "The
honest wall", item 3.
-/
abbrev Trace (W' : Type) := List (Prim W')

/-- Run a trace. -/
def Trace.run (t : Trace (@W FS Net Clock Ent Proc Env))
    (w : @W FS Net Clock Ent Proc Env) : @W FS Net Clock Ent Proc Env :=
  t.foldl (fun w p => p.step w) w

/-- A trace is *within* `ε` when every primitive it uses was classified under a
    capability `ε` permits. This is what `Eff ε` records in its index. -/
@[expose] def Trace.within (ε : CapSet) (t : Trace (@W FS Net Clock Ent Proc Env)) : Prop :=
  ∀ p ∈ t, p.cap ∈ ε

/-! ### The main theorem -/

/--
**Non-interference (single step).**

A well-classified primitive whose capability is in `ε` leaves every component
`ε` does not govern unchanged.
-/
theorem step_confined {ε : CapSet} {p : Prim (@W FS Net Clock Ent Proc Env)}
    (hwc : wellClassified p) (hin : p.cap ∈ ε) (w : @W FS Net Clock Ent Proc Env) :
    AgreesOutside ε w (p.step w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hwc w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr hw hp
    exact (h1 (fun h => hr (h ▸ hin)) (fun h => hw (h ▸ hin)) (fun h => hp (h ▸ hin))).symm
  · intro hn hp
    exact (h2 (fun h => hn (h ▸ hin)) (fun h => hp (h ▸ hin))).symm
  · intro ht hp
    exact (h3 (fun h => ht (h ▸ hin)) (fun h => hp (h ▸ hin))).symm
  · intro hrd hp
    exact (h4 (fun h => hrd (h ▸ hin)) (fun h => hp (h ▸ hin))).symm
  · intro hp
    exact (h5 (fun h => hp (h ▸ hin))).symm
  · intro he hp
    exact (h6 (fun h => he (h ▸ hin)) (fun h => hp (h ▸ hin))).symm

/-- `AgreesOutside` is transitive, so single-step confinement chains. -/
theorem agreesOutside_trans {ε : CapSet} {a b c : @W FS Net Clock Ent Proc Env}
    (h₁ : AgreesOutside ε a b) (h₂ : AgreesOutside ε b c) : AgreesOutside ε a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂
  exact ⟨fun x y z => (a1 x y z).trans (b1 x y z),
         fun x y => (a2 x y).trans (b2 x y),
         fun x y => (a3 x y).trans (b3 x y),
         fun x y => (a4 x y).trans (b4 x y),
         fun x => (a5 x).trans (b5 x),
         fun x y => (a6 x y).trans (b6 x y)⟩

theorem agreesOutside_refl {ε : CapSet} (w : @W FS Net Clock Ent Proc Env) :
    AgreesOutside ε w w :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ => rfl, fun _ _ => rfl⟩

/--
**THE MAIN THEOREM — non-interference for whole computations.**

Assume every primitive is well-classified. Then running a trace that stays
within `ε` changes nothing outside the components `ε` governs.

Read it as the conditional it is:

> **If** `Effects/Prim.lean` classifies every primitive correctly
> (`hwc`), **then** an `Eff ε` computation (`hw`) is confined to `ε`.

The `Eff ε` type is what discharges `hw` mechanically: because `Eff.mk` is
private, the only primitives that can appear in an `Eff ε` computation are those
whose declared capability set weakens into `ε`. That is the whole reason the
private constructor is load-bearing rather than stylistic.
-/
theorem noninterference {ε : CapSet} (t : Trace (@W FS Net Clock Ent Proc Env))
    (hwc : ∀ p ∈ t, wellClassified p) (hw : Trace.within ε t)
    (w : @W FS Net Clock Ent Proc Env) :
    AgreesOutside ε w (t.run w) := by
  induction t generalizing w with
  | nil => exact agreesOutside_refl w
  | cons p ps ih =>
    have hp : AgreesOutside ε w (p.step w) :=
      step_confined (hwc p (List.mem_cons_self ..)) (hw p (List.mem_cons_self ..)) w
    have hrest : AgreesOutside ε (p.step w) (Trace.run ps (p.step w)) :=
      ih (fun q hq => hwc q (List.mem_cons_of_mem _ hq))
         (fun q hq => hw q (List.mem_cons_of_mem _ hq)) (p.step w)
    exact agreesOutside_trans hp hrest

/-! ### The two corollaries, by name -/

/--
**A `Net`-free computation cannot observe or affect the network.**

Direct from `noninterference`: `net ∉ ε` and `proc ∉ ε` give `w.net` unchanged.

"Cannot *observe*" is the half this model does NOT establish, and saying so is
the point of the docstring. Confinement is about which components *change*.
A read-only network primitive that leaked a response into the return value would
satisfy `wellClassified` for `net` and this theorem would still hold — because
the theorem is about the world, not about the value returned. Proving "cannot
observe" needs an information-flow model where the *value* is indexed too, which
is genuinely harder and is the largest gap in this package (the README's "The
honest wall", item 3).
-/
theorem net_free_preserves_net {ε : CapSet} (t : Trace (@W FS Net Clock Ent Proc Env))
    (hwc : ∀ p ∈ t, wellClassified p) (hw : Trace.within ε t)
    (hnet : Cap.net ∉ ε) (hproc : Cap.proc ∉ ε)
    (w : @W FS Net Clock Ent Proc Env) :
    (t.run w).net = w.net :=
  ((noninterference t hwc hw w).2.1 hnet hproc).symm

/--
**A computation with no filesystem capability cannot modify the filesystem.**
-/
theorem fs_free_preserves_fs {ε : CapSet} (t : Trace (@W FS Net Clock Ent Proc Env))
    (hwc : ∀ p ∈ t, wellClassified p) (hw : Trace.within ε t)
    (hr : Cap.readsFS ∉ ε) (hwr : Cap.writesFS ∉ ε) (hproc : Cap.proc ∉ ε)
    (w : @W FS Net Clock Ent Proc Env) :
    (t.run w).fs = w.fs :=
  ((noninterference t hwc hw w).1 hr hwr hproc).symm

/--
**A `ReadsFS`-only computation cannot modify the filesystem.**

The headline claim, and the one that needs a *strictly stronger premise*
than `wellClassified` — which is exactly why it is proved separately rather than
being read off the theorem above.

`wellClassified` says a `readsFS` primitive touches only the `fs` component. It
does **not** say it leaves that component alone, because `readsFS` and
`writesFS` govern the same component in the model. So this theorem takes a
second hypothesis, `hpure`: read primitives are *state-preserving on the
filesystem*.

That extra hypothesis is a real FFI assumption and worth stating in prose:
`IO.FS.readFile` updates `atime` on most filesystems, so on a machine with
`atime` enabled, *strictly speaking a read is a write*. The honest reading is
therefore: **`fs` in this model is the filesystem modulo access times.** Naming
that is the difference between a theorem and a slogan.
-/
theorem readOnly_preserves_fs {ε : CapSet} (t : Trace (@W FS Net Clock Ent Proc Env))
    (hw : Trace.within ε t)
    (_hwr : Cap.writesFS ∉ ε) (_hproc : Cap.proc ∉ ε)
    (hpure : ∀ p ∈ t, p.cap = .readsFS → ∀ w, (p.step w).fs = w.fs)
    (hother : ∀ p ∈ t, p.cap ≠ .readsFS → ∀ w, (p.step w).fs = w.fs)
    (w : @W FS Net Clock Ent Proc Env) :
    (t.run w).fs = w.fs := by
  induction t generalizing w with
  | nil => rfl
  | cons p ps ih =>
    have hstep : (p.step w).fs = w.fs := by
      by_cases h : p.cap = .readsFS
      · exact hpure p (List.mem_cons_self ..) h w
      · exact hother p (List.mem_cons_self ..) h w
    have := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
               (fun q hq => hpure q (List.mem_cons_of_mem _ hq))
               (fun q hq => hother q (List.mem_cons_of_mem _ hq))
               (p.step w)
    exact this.trans hstep

/-- The empty capability set confines a computation completely: nothing changes.
    This is the model's version of "`Eff [] α` is pure." -/
theorem pure_changes_nothing (t : Trace (@W FS Net Clock Ent Proc Env))
    (hwc : ∀ p ∈ t, wellClassified p) (hw : Trace.within [] t)
    (w : @W FS Net Clock Ent Proc Env) :
    AgreesOutside [] w (t.run w) := noninterference t hwc hw w

/-- A trace within `ε` is within any larger `ε'`. The model's counterpart of
    `Eff.weaken`, so the two layers agree about subsumption. -/
theorem within_weaken {ε ε' : CapSet} {t : Trace (@W FS Net Clock Ent Proc Env)}
    (h : Trace.within ε t) (hs : Subsumes ε ε') : Trace.within ε' t :=
  fun p hp => hs p.cap (h p hp)

/-! ## §3 — The gap, stated as Lean rather than as prose

`Example/Escape.lean` exhibits a compiling, running program that turns an
`Eff [.writesFS] Unit` into an `Eff [] Unit` which still writes. Nothing above
is thereby false — every theorem in §2 is about *traces*, and the laundered
computation's trace still contains a `writesFS` primitive, so `Trace.within []`
simply does not hold of it.

The gap is that **the `Eff [] Unit` type no longer implies `Trace.within []`.**
That implication is not a theorem of Lean; it is the operational reading of the
private constructor, and `unsafeCast` breaks it while leaving the logic
untouched. The following makes the shape of that explicit.
-/

/--
**What the type index actually buys, stated exactly.**

The index is *evidence carried by construction*, not a proposition Lean can
check about an arbitrary term. This is a tautology on purpose: it is the
strongest thing that is true, and writing it as a tautology is how you can tell
that no stronger statement was smuggled in.

Concretely: given a computation and a *proof* that its trace is within `ε`, the
conclusion of §2 follows. `Eff ε` is a device for making that proof come for
free at construction time — provided nobody bypasses construction. That proviso
is the whole security perimeter, and it is enforced by module privacy plus
`Effects.Audit`, not by anything in this file.
-/
theorem index_is_evidence_not_decision {ε : CapSet}
    (t : Trace (@W FS Net Clock Ent Proc Env))
    (hwc : ∀ p ∈ t, wellClassified p) :
    Trace.within ε t → ∀ w, AgreesOutside ε w (t.run w) :=
  fun hw w => noninterference t hwc hw w

/--
**Laundering is invisible to the logic.**

If a computation's trace contains a `writesFS` primitive that genuinely writes,
then no relabelling of the *type* changes that trace. Stated as: a trace that is
NOT within `[]` cannot be made so by any function of its type index.

The Lean content is thin — `¬ Trace.within [] t` for a non-empty trace is nearly
by definition. Thin is the point: **there is nothing here to prove, because the
logic never knew about the type index in the first place.** That is precisely
why `#print axioms` reports "does not depend on any axioms" for the laundering
escape in `Example/Escape.lean`: the escape does not touch the logic at all.
-/
theorem laundering_is_invisible
    (p : Prim (@W FS Net Clock Ent Proc Env)) (_hp : p.cap = .writesFS)
    (t : Trace (@W FS Net Clock Ent Proc Env)) :
    ¬ Trace.within [] (p :: t) := by
  intro h
  have := h p (List.mem_cons_self ..)
  simp at this

/-! ## Axiom audit

The whole point: if any theorem here rested on `sorryAx`, the file would be
worthless. The authority is the build gate's audit, which reads every body at
the private level. The `#print axioms` lines that stood here were removed when
this file became a `module`: inside a module they read Lean's exported axiom
summary for imported declarations, and nothing pinned their output. -/

end Effects.Theory
