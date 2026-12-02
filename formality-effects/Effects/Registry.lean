-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Safety
public import Effects.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Safety
import all Effects.Core

public section

/-! **Exposed bodies**: `all`, `Primitive.Admissible`, `still`, `counting`, `ExtOp.kind`, `Model.extend`, `Environment.extend`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Registry` — a primitive another package declares, under a classification it proves

**Why a registry.** Before this module the operation
tables were closed: `Effects.Prim` for `Eff`, and a host's own `Op` inductive
for `Program` (a web framework's effect type). A package outside
formality-effects could not declare a primitive, so outbound HTTP could not be
an operation, and every OpenID Connect sign-in stayed ambient `IO`. The
alternative rejected was a second copy of the operation type per package, which
no proof can relate to this one.

## The shape: three values, and which of them carries trust

* **`Primitive`** — the operations, what each returns, and its classification:
  every operation has a `Primitive.Kind` (the OS capability it uses, from
  `Cap`, and its RFC 9110 §9.2.1 class), and the primitive states, as a
  predicate on its OWN operations, which of them are **inert** — request no
  state change of the world they talk to. The obligation, discharged where the
  primitive is defined: **every operation classified `observe` or `sink` is
  inert** (`Primitive.Admissible`). A `Primitive` is public data: its kinds
  must reduce where a footprint is checked by `decide`, and a lie in one is
  harmless on its own — nothing runs a `Primitive`.
* **`Registration P`** — `P` together with its live interpreter, the `IO` that
  performs each operation. **Private constructor**; the one mint is
  `Registration.register`. This is where `IO` enters, so it is the value that
  must be enumerable: `#mints Effects.Registration` lists the mints (one), and
  `#uses Effects.Registration.register` lists every registration in an import
  closure — pinned under `#guard_msgs` in a plain audit root, so adding one is
  a visible, reviewed diff (this package's `EffectsExample.AuditorControls`,
  and the HTTP client layer's own audit).
* **`Outside`** — the model of the world registered operations talk to: a
  state, an answer for every operation of every primitive, and the one law —
  **an inert operation leaves the state as it was**. Not a restriction on real
  peers; RFC 9110 §9.2.1's own allocation of responsibility: a server that
  changes state on a GET does so on its own account, "the client does not
  request" it. Every theorem quantifies over every lawful outside.

## What makes a wrong registration fail

The classification is not trusted: `Admissible` ties it to `inert`, and
`inert` is the DOMAIN's own predicate — for HTTP, `Rfc9110.Method.isSafe`
of the request's method, the same table a web framework's safe-method rule
reads. So "a POST-capable client registered as `observe`" has no `Primitive`:
POST is not inert (`HttpClient.registrationSpec`). What stays trusted is that
`inert` is the domain's definition rather than one written for the registration
— a `fun _ => True` would admit anything. That predicate is the review surface,
and it is one line in a pinned registration.

## Soundness: `safe_invisible_env` survives the extension

`Sig.extend σ` adds every registered operation to any signature;
`Model.extend M O` runs them against an `Outside` beside `M`'s state. If `M`
is well classified, so is the extension (`WellClassifiedIn.extend`), with the
outside's state VISIBLE — a later request can observe a peer — and
`extendSafety c` reading a registered kind's class from the kind itself. So
`Program.safe_invisible_registered`: a program whose footprint mutates
nothing, registered operations included, leaves both the host's visible state
and every lawful peer's state as they were, and is invisible to every later
program in any environment. No new premise: each registration's obligation
was discharged when its `Primitive` was built.

A host whose `Op` must keep its own constructors (a web framework: footprint
literals like `.dbRead`) adds a `registered` constructor and proves its own
premise with `Outside.answer_nonMutating`, the one fact the extension uses.

## The honest wall

* `Registration.register` is public. Anyone can call it; what stops an
  unreviewed registration is the pin, exactly as `Eff.unsafeAssume` is
  stopped by `#audit_no_unsafe_assume` — an audit, not a type.
* That the live interpreter performs the operation the model describes
  (sends exactly the request, to exactly the endpoint) is the registrant's
  assumption, covered by its own differential oracle (the HTTP client layer
  runs one against a real server), never by a theorem here.
* A program holding a `.registered … r o` operation holds `r`, so the
  sentence "no constructor of a program holds `IO`" (`Effects.Program`) now
  reads "the only `IO` a program can reach is a pinned registration's".
-/

namespace Effects

universe u

/-- A class's name, as published (`x-formality-effects`). -/
def Safety.name : Safety → String
  | .observe => "observe" | .sink => "sink" | .mutate => "mutate"

/-! ## The kind of a registered operation -/

/-- **The kind of a registered operation**: the OS capability it uses (`Cap`,
the vocabulary `Eff` is indexed by) and its §9.2.1 class. Finite (21 values),
so a host signature that admits registered kinds is still a `Sig` with every
kind listed; and it carries its own class, so a host reads a registered
kind's safety from the kind, not from a table of its own. -/
structure Primitive.Kind where
  cap : Cap
  safety : Safety
  deriving @[expose] DecidableEq, Repr

namespace Primitive.Kind

/-- Every kind. -/
@[expose] def all : List Primitive.Kind :=
  Cap.every.flatMap fun c => [⟨c, .observe⟩, ⟨c, .sink⟩, ⟨c, .mutate⟩]

theorem mem_all (k : Primitive.Kind) : k ∈ all := by
  obtain ⟨c, s⟩ := k
  cases c <;> cases s <;> decide

/-- As published: `net-observe`, `net-mutate`. -/
def name (k : Primitive.Kind) : String := s!"{k.cap.name.toLower}-{k.safety.name}"

end Primitive.Kind

/-- **The registration obligation**: every operation classified `observe` or
`sink` is inert. -/
@[expose] def Primitive.Admissible {Op : Type} (kind : Op → Primitive.Kind) (inert : Op → Prop) : Prop :=
  ∀ o, (kind o).safety ≠ .mutate → inert o

/-- **A primitive**: operations, their results, their kinds, the domain's
statement of which request no state change, and the obligation that ties the
two. Public data: see the module docstring for why that is safe. -/
structure Primitive where
  /-- The operations, with their arguments. -/
  Op : Type
  /-- What each returns. -/
  Ret : Op → Type
  /-- Each operation's kind. -/
  kind : Op → Primitive.Kind
  /-- **The domain's own statement** that an operation requests no state
  change of the world it talks to. For HTTP, RFC 9110 §9.2.1: the method is
  safe. The review surface of a registration. -/
  inert : Op → Prop
  /-- Every operation classified `observe` or `sink` is inert. -/
  admissible : Primitive.Admissible kind inert
  /-- Every operation has a possible result. Without it "for every lawful
  `Outside`" could be vacuous: an outside must answer every operation
  (`Outside.still` exists because of this field). -/
  nonempty : ∀ o, Nonempty (Ret o)

/-! ## The registration: where `IO` enters -/

/--
**A registered primitive**: `P` and the `IO` that performs each of its
operations. Private constructor, one mint (`register`), pinned by `#mints` and
`#uses` in a plain audit root. The live interpreter is private too: reading it
is `run`, and unwrapping it through the generated `casesOn` is what
`#audit_no_forging` and `#mints` exist to catch.
-/
structure Registration (P : Primitive) where
  private mk ::
  private live : (o : P.Op) → IO (P.Ret o)

namespace Registration

/-- **Register a primitive.** The one mint. The classification obligation is
`P.admissible`, already discharged; what this adds is the live interpreter,
which is the registrant's assumption (module docstring, "The honest wall").
Every call is listed by `#uses Effects.Registration.register`. -/
def register (P : Primitive) (live : (o : P.Op) → IO (P.Ret o)) : Registration P :=
  ⟨live⟩

/-- Perform an operation, live. -/
def run {P : Primitive} (r : Registration P) (o : P.Op) : IO (P.Ret o) :=
  r.live o

/-- **The same operation, as an `Eff`**, indexed by the capability its kind
names — derived from the reviewed kind, not asserted at the call site. So a
registered primitive extends `Effects.Prim`'s table too, for the shallow
discipline. -/
def eff {P : Primitive} (r : Registration P) (o : P.Op) :
    Eff [(P.kind o).cap] (P.Ret o) :=
  Eff.unsafeAssume _ (r.live o)

end Registration

/-! ## The outside: what registered operations talk to, in the model -/

/-- **An outside world**: a state, an answer for every operation of every
primitive, and the law that an inert operation leaves the state as it was. -/
structure Outside where
  Ω : Type
  answer : (P : Primitive) → (o : P.Op) → Ω → P.Ret o × Ω
  lawful : ∀ P o s, P.inert o → (answer P o s).2 = s

namespace Outside

/-- **A non-mutating registered operation leaves every lawful outside as it
was** — the classification obligation, used. The one fact a host needs. -/
theorem answer_nonMutating (O : Outside) {P : Primitive} {o : P.Op}
    (h : (P.kind o).safety ≠ .mutate) (s : O.Ω) : (O.answer P o s).2 = s :=
  O.lawful P o s (P.admissible o h)

/-- An outside nothing changes, answering arbitrarily: lawful outsides exist,
so no theorem quantified over them is vacuous. -/
@[expose] noncomputable def still : Outside where
  Ω := Unit
  answer P o s := (Classical.choice (P.nonempty o), s)
  lawful _ _ _ _ := rfl

open Classical in
/-- **An outside that counts the requests that may change it**: every
operation that is not inert moves it on. Lawful, and the witness that a
`mutate` classification is not vacuous — the Specs use it. -/
@[expose] noncomputable def counting : Outside where
  Ω := Nat
  answer P o n := (Classical.choice (P.nonempty o), if P.inert o then n else n + 1)
  lawful P o n h := by simp [h]

end Outside

/-! ## Any signature, extended by the registered primitives -/

namespace Sig

/-- An operation of `σ`, or of a registered primitive. -/
inductive ExtOp (σ : Sig.{u}) : Type (max u 1) where
  | base (o : σ.Op)
  | registered (P : Primitive) (r : Registration P) (o : P.Op)

/-- A kind of `σ`, or a registered kind. -/
inductive ExtKind (κ : Type) : Type where
  | base (k : κ)
  | registered (k : Primitive.Kind)
  deriving @[expose] DecidableEq

/-- What an extended operation returns. -/
abbrev ExtOp.Ret {σ : Sig.{u}} : ExtOp σ → Type
  | .base o => σ.Ret o
  | .registered P _ o => P.Ret o

/-- An extended operation's kind. -/
@[expose] def ExtOp.kind {σ : Sig.{u}} : ExtOp σ → ExtKind σ.Kind
  | .base o => .base (σ.kind o)
  | .registered P _ o => .registered (P.kind o)

/-- **`σ`, extended by every registered primitive.** -/
abbrev extend (σ : Sig.{u}) : Sig.{max u 1} where
  Op := ExtOp σ
  Ret := ExtOp.Ret
  Kind := ExtKind σ.Kind
  kind := ExtOp.kind
  kinds := σ.kinds.map .base ++ Primitive.Kind.all.map .registered
  mem_kinds k := by
    cases k with
    | base k => exact List.mem_append_left _ (List.mem_map_of_mem (σ.mem_kinds k))
    | registered k => exact List.mem_append_right _ (List.mem_map_of_mem (Primitive.Kind.mem_all k))

end Sig

/-- **The extended classification**: `σ`'s kinds as `c` says, a registered
kind as the kind itself says. -/
def extendSafety {κ : Type} (c : κ → Safety) : Sig.ExtKind κ → Safety
  | .base k => c k
  | .registered k => k.safety

variable {σ : Sig.{u}}

/-- **The extended model**: `σ`'s operations on `M`'s state, registered ones
on the outside's, side by side. -/
@[expose] def Model.extend (M : Model σ) (O : Outside) : Model σ.extend where
  State := M.State × O.Ω
  step
    | .base o, s => ((M.step o s.1).1, ((M.step o s.1).2, s.2))
    | .registered P _ o, s => ((O.answer P o s.2).1, (s.1, (O.answer P o s.2).2))

/-- The environment of the extension: `M`'s. The outside is not environment —
it is a peer's state, and a later request can observe it. -/
@[expose] def Environment.extend {M : Model σ} (env : Environment M) (O : Outside) :
    Environment (M.extend O) where
  E := env.E
  get s := env.get s.1
  set s e := (env.set s.1 e, s.2)
  get_set s e := env.get_set s.1 e
  set_get s := by
    obtain ⟨s, ω⟩ := s
    show (env.set s (env.get s), ω) = (s, ω)
    rw [env.set_get]

/-- **The extension is well classified.** If `M` is, relative to `V` and
`env`, then `M.extend O` is — for EVERY lawful outside `O` — relative to `V`
and the outside's state together, with `extendSafety c`. The registered half
needs nothing but `Outside.answer_nonMutating`: each registration's
obligation, discharged when its `Primitive` was built. -/
theorem WellClassifiedIn.extend {c : σ.Kind → Safety} {M : Model σ} {O' : Type} {V : M.State → O'}
    {env : Environment M} (w : WellClassifiedIn c M V env) (O : Outside) :
    WellClassifiedIn (σ := σ.extend) (extendSafety c) (M.extend O) (fun s => (V s.1, s.2))
      (env.extend O) where
  observe o s h := by
    obtain ⟨s, ω⟩ := s
    cases o with
    | base o =>
      have := w.observe o s h
      show ((M.step o s).2, ω) = (env.set s (env.get (M.step o s).2), ω)
      rw [← this]
    | registered P r o =>
      have hω := O.answer_nonMutating (o := o) (by simp_all [extendSafety, Sig.ExtOp.kind]) ω
      simp only [Model.extend, Environment.extend, hω, env.set_get]
  sink o s h := by
    obtain ⟨s, ω⟩ := s
    cases o with
    | base o =>
      show (V (M.step o s).2, ω) = (V s, ω)
      rw [w.sink o s h]
    | registered P r o =>
      have hω := O.answer_nonMutating (o := o) (by simp_all [extendSafety, Sig.ExtOp.kind]) ω
      simp only [Model.extend, hω]
  congr o s t hv he := by
    obtain ⟨s, ω⟩ := s
    obtain ⟨t, ω'⟩ := t
    simp only [Prod.mk.injEq] at hv
    obtain ⟨hv, rfl⟩ := hv
    cases o with
    | base o =>
      obtain ⟨h1, h2, h3⟩ := w.congr o s t hv he
      exact ⟨h1, by simp only [Model.extend]; rw [h2], h3⟩
    | registered P r o => exact ⟨rfl, by simp only [Model.extend]; rw [hv], he⟩
  set_visible s e := by
    obtain ⟨s, ω⟩ := s
    exact Prod.ext (w.set_visible s e) rfl

/-- **RFC 9110 §9.2.1 with registered primitives.** A program over `σ`
extended by registered primitives, whose footprint mutates nothing, leaves the
host's visible state AND every lawful peer's state as they were, and every
later program — of any footprint, in any environment — computes what it would
have computed had the safe one never run. `safe_invisible_env` at the
extension; the only premise is `M`'s own. -/
theorem Program.safe_invisible_registered {c : σ.Kind → Safety} {M : Model σ} {O' : Type}
    {V : M.State → O'} {env : Environment M} (w : WellClassifiedIn c M V env) (O : Outside)
    {ε δ : Footprint (Sig.ExtKind σ.Kind)} (hε : NoMutate (extendSafety c) ε) {α β : Type}
    (p : Program σ.extend ε α) (q : Program σ.extend δ β) (s : (M.extend O).State) (e : env.E) :
    (q.run (M.extend O) ((env.extend O).set (p.run (M.extend O) s).2 e)).1
        = (q.run (M.extend O) ((env.extend O).set s e)).1 ∧
      (V (q.run (M.extend O) ((env.extend O).set (p.run (M.extend O) s).2 e)).2.1,
          (q.run (M.extend O) ((env.extend O).set (p.run (M.extend O) s).2 e)).2.2)
        = (V (q.run (M.extend O) ((env.extend O).set s e)).2.1,
          (q.run (M.extend O) ((env.extend O).set s e)).2.2) :=
  Program.safe_invisible_env (w.extend O) hε p q s e

end Effects
