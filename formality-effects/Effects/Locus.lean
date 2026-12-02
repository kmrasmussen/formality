-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Declared
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Declared

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `ofKind`, `NoStore`, `stepAt` and `runAt` (pending a dependent's migration), `Quiet`, `Catalog.Answers`, `locus`, `declare`, `Keeps`, `Model.host`, `Located`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Locus` — which operations touch the shared store

The serial-execution result — a
concurrent run of programs equals a sequential one — is proved on the programs
servers run (`Effects.Step`, the step machine a host holds), not on a separate
smaller model. This module is the vocabulary; `Effects.Serializable` is
the theorem.

## The classifier

Every operation of a signature is one of

* `store` — it reads or writes the one store all requests share (a database
  transaction, a Durable Object's storage), as ONE atomic step;
* `env` — it is answered by the environment and never changes the store: the
  clock, the CSPRNG, a peer's reply to an outbound request.

A host's table is on KINDS, like `Safety`'s (`Locus.ofKind`): a web
framework's would send `dbRead` and `dbWrite` to `store` — a read is a
transaction too, so the discipline is "at most one of {read, write}", not "at
most one write" — and `clock`, `entropy` and every registered kind to `env`. `NoStore loc ε` is
decidable, so "this footprint touches no store" is `by decide`.

## What the classification must satisfy, and what it need not

The theorem is stated over a `Host`, whose type carries the
classification: an `env` operation is answered by `Host.answer`, which is
given the environment's input and NOT the store, and leaves the store as it
was — by construction, so in a `Host` the defect "an environment operation
that writes the store" has no inhabitant.

What remains is to check a host's table against a richer description — a
`Model`, or a host with a larger store — and the one fact the check needs is
**`Keeps`: every operation called `env` leaves the part of the store a
property mentions as it was.** Nothing about reads. An `env` operation may
well read the store (a lookup misclassified as environment); its answer is
then treated as the environment's — the adversary's — in every theorem, which
is sound and merely weak: a proof that used the value would have to work for
every value. Misclassifying the other way (an `env` operation called `store`)
is sound too: it makes the at-most-one discipline harder to satisfy. The only
unsound misclassification is an operation that writes the store called `env`,
and that is exactly what `Keeps` refuses (`EffectsExample.Redeem.locusSpec`
has the plausible wrong table: everything `env`).

## The catalog

A declared or registered primitive (`Sig.declare`, `Sig.extend`) talks to a
PEER, never to the host's store: its kinds are `env` (`declareLocus`), and
this is checked twice — `Host.declare` answers a declared operation from the
environment's input alone (a declared operation has no access to `H.S`, by
type), and `Keeps.extend` proves that in the framework's own model
(`Model.extend`) a registered operation leaves the host's state as it was.
A peer's state is a SECOND store, which no theorem here composes with the
first: what it answers is environment.
-/

namespace Effects

universe u v

/-- **Where an operation acts.** See the module docstring. -/
inductive Locus where
  /-- Reads or writes the shared store, as one atomic step. -/
  | store
  /-- Answered by the environment; never changes the store. -/
  | env
  deriving @[expose] DecidableEq, Repr

namespace Locus

theorem eq_env_of_ne_store {l : Locus} (h : l ≠ .store) : l = .env := by
  cases l
  · exact absurd rfl h
  · rfl

theorem env_ne_store : Locus.env ≠ Locus.store := fun h => Locus.noConfusion h

/-- **A kind table, read on operations**: an operation is where its kind is. -/
@[expose] def ofKind (σ : Sig.{u}) (loc : σ.Kind → Locus) : σ.Op → Locus := fun o => loc (σ.kind o)

end Locus

/-- **The footprint touches no store.** Decidable, so `by decide` at a route. -/
@[expose] def NoStore {κ : Type} (loc : κ → Locus) (ε : Footprint κ) : Prop :=
  ∀ k ∈ ε, loc k ≠ .store

instance {κ : Type} (loc : κ → Locus) (ε : Footprint κ) : Decidable (NoStore loc ε) :=
  inferInstanceAs (Decidable (∀ k ∈ ε, loc k ≠ .store))

theorem NoStore.of_subsumes {κ : Type} {loc : κ → Locus} {ε δ : Footprint κ}
    (h : NoStore loc δ) (hs : Footprint.Subsumes ε δ) : NoStore loc ε :=
  fun k hk => h k (hs k hk)

/-! ## The host -/

/-- **A host, as the theorem sees it**: the store `S` all
requests share, the input `E` the environment supplies at one step of one
request, and what each operation does — an `env` operation from the input
alone, a `store` operation from the input and the store, atomically. The
classification `cls` is in the type, so an `env` operation cannot reach the
store. -/
structure Host (σ : Sig.{u}) (cls : σ.Op → Locus) where
  /-- The shared store. -/
  S : Type v
  /-- What the environment supplies at one step: a clock reading, random
  bytes, a peer's reply — chosen, in every theorem, by an adversary. -/
  E : Type v
  /-- An environment operation's answer. No store. -/
  answer : (o : σ.Op) → cls o = .env → E → σ.Ret o
  /-- A store operation: one atomic transaction, which may also consult the
  input (the time at commit, a `busy` that exhausted its retries). -/
  txn : (o : σ.Op) → cls o = .store → E → S → σ.Ret o × S

namespace Host

variable {σ : Sig.{u}} {cls : σ.Op → Locus}

/-- **One operation, against the store.** -/
def step (H : Host.{u, v} σ cls) (o : σ.Op) (e : H.E) (s : H.S) : σ.Ret o × H.S :=
  match h : cls o with
  | .store => H.txn o h e s
  | .env => (H.answer o h e, s)

theorem step_env (H : Host.{u, v} σ cls) {o : σ.Op} (h : cls o = .env) (e : H.E) (s : H.S) :
    H.step o e s = (H.answer o h e, s) := by
  unfold step
  split
  · next h' => exact absurd (h.symm.trans h') Locus.env_ne_store
  · rfl

theorem step_store (H : Host.{u, v} σ cls) {o : σ.Op} (h : cls o = .store) (e : H.E) (s : H.S) :
    H.step o e s = H.txn o h e s := by
  unfold step
  split
  · rfl
  · next h' => exact absurd (h'.symm.trans h) Locus.env_ne_store

/-- **An environment operation leaves the store as it was**, by construction. -/
theorem step_env_keeps (H : Host.{u, v} σ cls) {o : σ.Op} (h : cls o = .env) (e : H.E) (s : H.S) :
    (H.step o e s).2 = s := by rw [H.step_env h]

/-- **And its answer does not depend on the store**, by construction. -/
theorem step_env_blind (H : Host.{u, v} σ cls) {o : σ.Op} (h : cls o = .env) (e : H.E)
    (s t : H.S) : (H.step o e s).1 = (H.step o e t).1 := by
  rw [H.step_env h, H.step_env h]

end Host

/-! ## A step machine, against a host -/

namespace Step

variable {σ : Sig.{u}} {cls : σ.Op → Locus} {α : Type}

/-- Is the step about to perform a store operation? -/
def isStore (cls : σ.Op → Locus) : Step σ α → Bool
  | .done _ => false
  | .ask o _ => decide (cls o = .store)

/-- **One step of one request**, fed one input, against the store. A finished
request ignores its input. -/
-- Exposed, pending a dependent's migration: it reasons about the scheduler by
-- reducing this body, and the migration will cite the equations stated here
-- (`stepAt_done`, `stepAt_ask`). Hide once that lands.
@[expose] def stepAt (H : Host.{u, v} σ cls) : Step σ α → H.E → H.S → H.S × Step σ α
  | .done a, _, s => (s, .done a)
  | .ask o k, e, s => ((H.step o e s).2, k (H.step o e s).1)

/-- **A request run alone** over a list of inputs, from a store. -/
-- Exposed, pending a dependent's migration: it reasons about the scheduler by
-- reducing this body, and the migration will cite the equations stated here
-- (`runAt_nil`, `runAt_cons`). Hide once that lands.
@[expose] def runAt (H : Host.{u, v} σ cls) (p : Step σ α) (es : List H.E) (s : H.S) : H.S × Step σ α :=
  es.foldl (fun sp e => sp.2.stepAt H e sp.1) (s, p)

/-- **No store operation reachable**: every path ends without touching the
store. -/
inductive StoreFree (cls : σ.Op → Locus) : Step σ α → Prop where
  | done (a : α) : StoreFree cls (.done a)
  | ask (o : σ.Op) (k : σ.Ret o → Step σ α) :
      cls o = .env → (∀ r, StoreFree cls (k r)) → StoreFree cls (.ask o k)

/-- **The discipline**: along every path, at most one store operation —
environment steps before it, environment steps after it. A check-then-act
split across two transactions has no proof of this
(`EffectsExample.Redeem.broken_not_atMostOne`). -/
inductive AtMostOne (cls : σ.Op → Locus) : Step σ α → Prop where
  | free {p : Step σ α} : StoreFree cls p → AtMostOne cls p
  | env (o : σ.Op) (k : σ.Ret o → Step σ α) :
      cls o = .env → (∀ r, AtMostOne cls (k r)) → AtMostOne cls (.ask o k)
  | store (o : σ.Op) (k : σ.Ret o → Step σ α) :
      cls o = .store → (∀ r, StoreFree cls (k r)) → AtMostOne cls (.ask o k)

/-- **Quiet**: run on the inputs `es`, the step reaches no store operation.
Independent of the store: the answers on a quiet path are the environment's. -/
@[expose] def Quiet (H : Host.{u, v} σ cls) : Step σ α → List H.E → Prop
  | _, [] => True
  | .done _, _ :: _ => True
  | .ask o k, e :: es => ∃ h : cls o = .env, Quiet H (k (H.answer o h e)) es

/-! ### Single-request lemmas -/

variable (H : Host.{u, v} σ cls)

@[simp] theorem stepAt_done (a : α) (e : H.E) (s : H.S) :
    (Step.done a : Step σ α).stepAt H e s = (s, .done a) := (rfl)

/-- An `ask` steps the host once: its equation, whatever the operation's
locus (`stepAt_ask_env`/`_store` refine it by the locus). -/
theorem stepAt_ask {o : σ.Op} {k : σ.Ret o → Step σ α} (e : H.E) (s : H.S) :
    (Step.ask o k).stepAt H e s = ((H.step o e s).2, k (H.step o e s).1) := (rfl)

theorem stepAt_ask_env {o : σ.Op} {k : σ.Ret o → Step σ α} (h : cls o = .env) (e : H.E) (s : H.S) :
    (Step.ask o k).stepAt H e s = (s, k (H.answer o h e)) := by
  simp only [stepAt, H.step_env h]

theorem stepAt_ask_store {o : σ.Op} {k : σ.Ret o → Step σ α} (h : cls o = .store) (e : H.E)
    (s : H.S) : (Step.ask o k).stepAt H e s = ((H.txn o h e s).2, k (H.txn o h e s).1) := by
  simp only [stepAt, H.step_store h]

@[simp] theorem runAt_nil (p : Step σ α) (s : H.S) : p.runAt H [] s = (s, p) := (rfl)

theorem runAt_cons (p : Step σ α) (e : H.E) (es : List H.E) (s : H.S) :
    p.runAt H (e :: es) s = (p.stepAt H e s).2.runAt H es (p.stepAt H e s).1 := (rfl)

theorem runAt_append (p : Step σ α) (es fs : List H.E) (s : H.S) :
    p.runAt H (es ++ fs) s = (p.runAt H es s).2.runAt H fs (p.runAt H es s).1 := by
  simp only [runAt, List.foldl_append]

@[simp] theorem runAt_single (p : Step σ α) (e : H.E) (s : H.S) :
    p.runAt H [e] s = p.stepAt H e s := (rfl)

@[simp] theorem runAt_done (a : α) (es : List H.E) (s : H.S) :
    (Step.done a : Step σ α).runAt H es s = (s, .done a) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [runAt_cons]; exact ih

/-- **A quiet run leaves the store alone, and where it ends does not depend
on the store.** The fact the commutation lemma rests on. -/
theorem runAt_quiet : ∀ (p : Step σ α) (es : List H.E), Quiet H p es →
    ∀ s t, (p.runAt H es s).1 = s ∧ (p.runAt H es s).2 = (p.runAt H es t).2
  | p, [], _, s, t => ⟨rfl, rfl⟩
  | .done a, _ :: _, _, s, t => by simp
  | .ask o k, e :: es, ⟨h, hq⟩, s, t => by
      rw [runAt_cons, runAt_cons, stepAt_ask_env H h, stepAt_ask_env H h]
      exact runAt_quiet _ es hq s t

theorem quiet_nil (p : Step σ α) : Quiet H p [] := by cases p <;> trivial

/-- One step from a step that is not about to touch the store is quiet. -/
theorem quiet_single {p : Step σ α} (h : p.isStore cls = false) (e : H.E) : Quiet H p [e] := by
  cases p with
  | done a => trivial
  | ask o k =>
    have hl : cls o = .env := Locus.eq_env_of_ne_store (by simpa [isStore] using h)
    exact ⟨hl, quiet_nil H _⟩

/-- A quiet run extends by one step, if where it ended is not a store step. -/
theorem quiet_snoc : ∀ (p : Step σ α) (es : List H.E) (s : H.S), Quiet H p es →
    (p.runAt H es s).2.isStore cls = false → ∀ e, Quiet H p (es ++ [e])
  | _, [], _, _, h, e => quiet_single H h e
  | .done _, _ :: _, _, _, _, _ => trivial
  | .ask o k, e' :: es, s, ⟨hl, hq⟩, h, e => by
      rw [runAt_cons, stepAt_ask_env H hl] at h
      exact ⟨hl, quiet_snoc _ es s hq h e⟩

theorem StoreFree.not_isStore {p : Step σ α} (h : StoreFree cls p) : p.isStore cls = false := by
  cases h with
  | done a => rfl
  | ask o k hl _ => simp [isStore, hl]

theorem StoreFree.stepAt {p : Step σ α} (h : StoreFree cls p) (e : H.E) (s : H.S) :
    StoreFree cls (p.stepAt H e s).2 := by
  cases h with
  | done a => exact .done a
  | ask o k hl hk => rw [stepAt_ask_env H hl]; exact hk _

theorem AtMostOne.stepAt {p : Step σ α} (h : AtMostOne cls p) (e : H.E) (s : H.S) :
    AtMostOne cls (p.stepAt H e s).2 := by
  cases h with
  | free hf => exact .free (hf.stepAt H e s)
  | env o k hl hk => rw [stepAt_ask_env H hl]; exact hk _
  | store o k hl hk => rw [stepAt_ask_store H hl]; exact .free (hk _)

/-! ### Inversion: reading the discipline off a step -/

theorem StoreFree.ask_inv {o : σ.Op} {k : σ.Ret o → Step σ α} (h : StoreFree cls (.ask o k)) :
    cls o = .env ∧ ∀ r, StoreFree cls (k r) := by
  cases h with
  | ask _ _ hl hk => exact ⟨hl, hk⟩

/-- Past an environment step, still at most one. -/
theorem AtMostOne.ask_env {o : σ.Op} {k : σ.Ret o → Step σ α} (h : AtMostOne cls (.ask o k))
    (hl : cls o = .env) (r : σ.Ret o) : AtMostOne cls (k r) := by
  cases h with
  | free hf => exact .free ((StoreFree.ask_inv hf).2 r)
  | env _ _ _ hk => exact hk r
  | store _ _ hs _ => exact absurd (hl.symm.trans hs) Locus.env_ne_store

/-- Past a store step, none. -/
theorem AtMostOne.ask_store {o : σ.Op} {k : σ.Ret o → Step σ α} (h : AtMostOne cls (.ask o k))
    (hl : cls o = .store) (r : σ.Ret o) : StoreFree cls (k r) := by
  cases h with
  | free hf => exact absurd ((StoreFree.ask_inv hf).1.symm.trans hl) Locus.env_ne_store
  | env _ _ he _ => exact absurd (he.symm.trans hl) Locus.env_ne_store
  | store _ _ _ hk => exact hk r

/-- **After its store operation, a disciplined request never touches the
store again.** -/
theorem AtMostOne.after_store {p : Step σ α} (h : AtMostOne cls p) (hp : p.isStore cls = true)
    (e : H.E) (s : H.S) : StoreFree cls (p.stepAt H e s).2 := by
  cases h with
  | free hf => rw [hf.not_isStore] at hp; cases hp
  | env o k hl _ => simp [isStore, hl] at hp
  | store o k hl hk => rw [stepAt_ask_store H hl]; exact hk _

end Step

/-! ## The discipline, for programs

A route author writes a `Program`; the host holds its `toStep`. These are the
structural rules for proving `AtMostOne` of one: a footprint with no store
kind gives `StoreFree` by `decide` (`Program.storeFree_toStep`), and the two
bind rules compose a three-phase handler — environment work, one transaction,
environment work — from its parts. -/

namespace Program

variable {σ : Sig.{u}} {ε : Footprint σ.Kind} {α β : Type}

/-- **A footprint with no store kind makes a store-free program.** -/
theorem storeFree_toStep {loc : σ.Kind → Locus} (hε : NoStore loc ε) (p : Program σ ε α) :
    Step.StoreFree (Locus.ofKind σ loc) p.toStep := by
  induction p with
  | done a => exact .done a
  | op o h k ih => exact .ask o _ (Locus.eq_env_of_ne_store (hε _ h)) ih

variable {cls : σ.Op → Locus}

/-- Store-free, then store-free. -/
theorem storeFree_bind {p : Program σ ε α} {f : α → Program σ ε β}
    (hp : Step.StoreFree cls p.toStep) (hf : ∀ a, Step.StoreFree cls (f a).toStep) :
    Step.StoreFree cls (p >>= f).toStep := by
  induction p with
  | done a => exact hf a
  | op o h k ih =>
    cases hp with
    | ask _ _ hl hk => exact .ask o _ hl fun r => ih r (hk r)

/-- **Environment work first**: store-free, then at most one. -/
theorem atMostOne_bind_left {p : Program σ ε α} {f : α → Program σ ε β}
    (hp : Step.StoreFree cls p.toStep) (hf : ∀ a, Step.AtMostOne cls (f a).toStep) :
    Step.AtMostOne cls (p >>= f).toStep := by
  induction p with
  | done a => exact hf a
  | op o h k ih =>
    cases hp with
    | ask _ _ hl hk => exact .env o _ hl fun r => ih r (hk r)

/-- **Environment work after**: at most one, then store-free. -/
theorem atMostOne_bind_right {p : Program σ ε α} {f : α → Program σ ε β}
    (hp : Step.AtMostOne cls p.toStep) (hf : ∀ a, Step.StoreFree cls (f a).toStep) :
    Step.AtMostOne cls (p >>= f).toStep := by
  induction p with
  | done a => exact .free (hf a)
  | op o h k ih =>
    cases hp with
    | free hfree =>
      exact .free (storeFree_bind hfree hf)
    | env _ _ hl hk => exact .env o _ hl fun r => ih r (hk r)
    | store _ _ hl hk => exact .store o _ hl fun r => storeFree_bind (hk r) hf

/-- **One operation is at most one store operation**, whatever its locus. -/
theorem atMostOne_perform (o : σ.Op) (h : σ.kind o ∈ ε) :
    Step.AtMostOne cls (Program.perform (ε := ε) o h).toStep := by
  cases hl : cls o with
  | store => exact .store o _ hl fun r => .done r
  | env => exact .free (.ask o _ hl fun r => .done r)

/-- **The three-phase handler** — environment work, one operation, environment
work — is disciplined, whatever the operation. The shape a route type could
make the only one. -/
theorem atMostOne_threePhase {γ δ : Type} {pre : Program σ ε γ} (o : γ → σ.Op)
    (h : ∀ x, σ.kind (o x) ∈ ε) {post : (x : γ) → σ.Ret (o x) → Program σ ε δ}
    (hpre : Step.StoreFree cls pre.toStep) (hpost : ∀ x r, Step.StoreFree cls (post x r).toStep) :
    Step.AtMostOne cls
      (pre >>= fun x => Program.perform (ε := ε) (o x) (h x) >>= post x).toStep :=
  atMostOne_bind_left hpre fun x =>
    atMostOne_bind_right (atMostOne_perform (o x) (h x)) (hpost x)

end Program

/-! ## The catalog: declared primitives are environment -/

/-- **A host's kind table, extended by the registered kinds**: a registered
kind (a declared or registered primitive's) is `env`. It talks to a peer,
never to this host's store. For `Sig.extend` and `Sig.declare` alike: their
kinds are the same type. -/
def declareLocus {κ : Type} (loc : κ → Locus) : Sig.ExtKind κ → Locus
  | .base k => loc k
  | .registered _ => .env

@[simp] theorem declareLocus_registered {κ : Type} (loc : κ → Locus) (k : Primitive.Kind) :
    declareLocus loc (.registered k) = .env := (rfl)

/-- **A declared footprint is store-free when its base kinds are.** -/
theorem NoStore.declare {κ : Type} {loc : κ → Locus} {ε : Footprint (Sig.ExtKind κ)}
    (h : ∀ k, .base k ∈ ε → loc k ≠ .store) : NoStore (declareLocus loc) ε := by
  intro k hk
  cases k with
  | base k => exact h k hk
  | registered k => exact Locus.env_ne_store

/-- Everything a declared primitive answers: an adversary's choice, per step. -/
@[expose] def Catalog.Answers (C : Catalog) : Type :=
  (i : Fin C.size) → (o : (C.get i).P.Op) → (C.get i).P.Ret o

namespace Sig.DeclOp

variable {σ : Sig.{u}} {C : Catalog}

/-- An operation-level table, extended to a declared signature: a declared
operation is `env`. -/
@[expose] def locus (cls : σ.Op → Locus) : Sig.DeclOp σ C → Locus
  | .base o => cls o
  | .prim _ _ => .env

/-- At a kind table, the extension is the kind table's extension. -/
theorem locus_ofKind (loc : σ.Kind → Locus) :
    (locus (C := C) (Locus.ofKind σ loc)) = Locus.ofKind (σ.declare C) (declareLocus loc) := by
  funext o; cases o <;> rfl

end Sig.DeclOp

namespace Host

variable {σ : Sig.{u}} {cls : σ.Op → Locus}

/-- **A host, extended by a catalog**: the same store; a declared operation is
answered from the environment's input alone. There is no way to write a
declared operation that reaches `H.S` — `txn` at one is refused by its
locus, by type. -/
@[expose] def declare (H : Host.{u, v} σ cls) (C : Catalog) : Host.{u, v} (σ.declare C) (Sig.DeclOp.locus cls) where
  S := H.S
  E := H.E × C.Answers
  answer
    | .base o, h, x => H.answer o h x.1
    | .prim i o, _, x => x.2 i o
  txn
    | .base o, h, x, s => H.txn o h x.1 s
    | .prim _ _, h, _, _ => absurd h Locus.env_ne_store

theorem declare_step_base (H : Host.{u, v} σ cls) (C : Catalog) (o : σ.Op) (x : (H.declare C).E)
    (s : H.S) : (H.declare C).step (.base o) x s = H.step o x.1 s := by
  cases hl : cls o with
  | store => rw [H.step_store hl]; exact (H.declare C).step_store (o := .base o) hl x s
  | env => rw [H.step_env hl]; exact (H.declare C).step_env (o := .base o) hl x s

/-- **A declared operation leaves the store as it was, whatever it answers.** -/
theorem declare_step_prim (H : Host.{u, v} σ cls) (C : Catalog) (i : Fin C.size)
    (o : (C.get i).P.Op) (x : (H.declare C).E) (s : H.S) :
    (H.declare C).step (.prim i o) x s = (x.2 i o, s) :=
  (H.declare C).step_env (o := .prim i o) rfl x s

end Host

/-! ## Checking a table against a richer description -/

/-- **A part of a store** — what a property mentions: the whole store, or one
table of it. A lawful lens. -/
structure Part (S : Type v) (A : Type v) where
  get : S → A
  set : S → A → S
  get_set : ∀ s a, get (set s a) = a
  set_get : ∀ s, set s (get s) = s

/-- The whole store. -/
def Part.whole (S : Type v) : Part S S := ⟨id, fun _ a => a, fun _ _ => rfl, fun _ => rfl⟩

/-- The first component of a pair, the second carried along. -/
def Part.onFst {S A Ω : Type v} (L : Part S A) : Part (S × Ω) A where
  get s := L.get s.1
  set s a := (L.set s.1 a, s.2)
  get_set s a := L.get_set s.1 a
  set_get s := by simp only [L.set_get]

/-- The second component of a pair. -/
def Part.snd (A B : Type v) : Part (A × B) B where
  get s := s.2
  set s b := (s.1, b)
  get_set _ _ := rfl
  set_get _ := rfl

/-- **The check.** Every operation `cls` calls `env` leaves the part `L` of
`H`'s store as it was. The one obligation a classification owes (module
docstring): reads are free — an `env` read's answer is the adversary's. -/
@[expose] def Keeps {σ : Sig.{u}} {c : σ.Op → Locus} (cls : σ.Op → Locus) (H : Host.{u, v} σ c)
    {A : Type v} (L : Part H.S A) : Prop :=
  ∀ o, cls o = .env → ∀ e s, L.get (H.step o e s).2 = L.get s

/-- **A model, as a host**: every operation a transaction on the whole state,
no environment input. A `Model` answers the clock from its state; this host
is what a concurrent run against one shared model state is. -/
@[expose] def Model.host {σ : Sig.{u}} (M : Model σ) : Host.{u, 0} σ (fun _ => .store) where
  S := M.State
  E := Unit
  answer _ h _ := absurd h.symm Locus.env_ne_store
  txn o _ _ s := M.step o s

theorem Model.host_step {σ : Sig.{u}} (M : Model σ) (o : σ.Op) (e : Unit) (s : M.State) :
    M.host.step o e s = M.step o s :=
  M.host.step_store (o := o) rfl e s

/-- **Located**: a model's kind table, checked against the model — every
operation of an `env` kind leaves the part `L` of the model's state as it
was. The premise `Effects.Serializable.model_serializable` takes; a web
framework discharges it for its model with `L` the rows. -/
@[expose] def Located {σ : Sig.{u}} (loc : σ.Kind → Locus) (M : Model σ) {A : Type} (L : Part M.State A) :
    Prop :=
  Keeps (Locus.ofKind σ loc) M.host L

theorem located_iff {σ : Sig.{u}} (loc : σ.Kind → Locus) (M : Model σ) {A : Type}
    (L : Part M.State A) :
    Located loc M L ↔ ∀ o, loc (σ.kind o) = .env → ∀ s, L.get (M.step o s).2 = L.get s := by
  simp only [Located, Keeps, Locus.ofKind]
  exact ⟨fun h o hl s => h o hl () s, fun h o hl _ s => h o hl s⟩

/-- **The catalog, checked in the framework's own model**: if a model's table
is located, the extended model's is — every registered operation is `env`
(`declareLocus`), and in `Model.extend` it leaves the host's state as it was,
whatever the outside does. -/
theorem Located.extend {σ : Sig.{u}} {loc : σ.Kind → Locus} {M : Model σ} {A : Type}
    {L : Part M.State A} (h : Located loc M L) (O : Outside) :
    Located (declareLocus loc) (M.extend O) (L.onFst (Ω := O.Ω)) := by
  rw [located_iff] at h
  refine (located_iff (σ := σ.extend) _ (M.extend O) _).mpr ?_
  intro o hl s
  cases o with
  | base o => exact h o hl s.1
  | registered P r o => rfl

end Effects
