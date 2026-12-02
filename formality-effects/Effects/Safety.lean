-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Program
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Program

public section

/-! **Exposed bodies**: `NoMutate`, `Environment.none`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Safety` — RFC 9110 §9.2.1, as a property of programs

> "Request methods are considered 'safe' if their defined semantics are
> essentially read-only; i.e., the client does not request, and does not
> expect, any state change on the origin server as a result of applying a
> safe method to a target resource." — RFC 9110 §9.2.1

and, in the same section, the sentence that makes this more than "no writes":

> "this definition of safe methods does not prevent an implementation from
> including behavior that is potentially harmful, that is not entirely
> read-only, or that causes side effects while invoking a safe method. […] For
> example, most servers append request information to access log files at the
> completion of every response, regardless of the method, and that is
> considered safe even though the log storage might become full […]"

So the RFC's line is not "writes nothing". It is "changes nothing the client
could be held to have asked for". An access log is a write the RFC itself calls
safe; a "mark as read" on GET is not. This module gives that line a statement
that a program can be checked against:

**A safe program is invisible**: after it runs, every later program — of any
footprint, safe or not — computes exactly what it would have computed had the
safe one never run (`safe_invisible`). Writes to state no operation can read
back (a log, a metric) are admitted, because they are invisible in exactly
that sense; a write anything can read is not.

## The classification

Each KIND of a signature is one of

* `observe` — leaves the state as it was (a `SELECT`, a clock read);
* `sink` — changes only state no operation's result depends on (an access log);
* `mutate` — anything else.

`NoMutate ε` is decidable, so a route's "my footprint is safe" obligation is
`by decide`. That is the type-level half. The semantic half is the premise
`WellClassified`: the model's `step` behaves as the classification says, and
operations' results depend only on the visible state. It is a PREMISE, exactly
as `Effects.Theory.wellClassified` is for `Eff`, because the model is a
specification of the real handler, not the real handler. For the database it
is not even an assumption at the model level: `Orm.Rows.execAll_reads` proves a
`SELECT` changes nothing in Orm's row model. What stays assumed is that SQLite
behaves like that model — an FFI fact, covered by a differential oracle and,
for a safe route, by a read-only connection (the handler design the README
states).

## The environment: time and randomness

A clock read and a CSPRNG draw are `observe` in the classification, but they
are not about the origin server's state: their results depend on the world. A
draw also CONSUMES — the next draw must answer differently — so a model in
which an observation leaves the whole state as it was (`WellClassified`'s
first clause) cannot hold one faithfully: either two draws answer alike, or the
draw changes state and its result depends on it.

The honest form separates the state into the server's part and an
**environment** (`Environment`): the clock and the entropy stream, which are
not origin state and are re-sampled between requests anyway — a later request
runs at another time, with other randomness. `WellClassifiedIn` lets an
`observe` operation change the environment and nothing else, and lets every
result depend on the environment as well as the visible state. The theorem
(`safe_invisible_env`) then says what RFC 9110 §9.2.1 asks, in the only form
that is true of a program that draws a nonce: **whatever environment the later
request is given, it computes what it would have computed had the safe
program never run.** `WellClassified` is the special case with no environment
(`WellClassified.toIn`), so the database-only signatures lose nothing.
-/

namespace Effects

universe u

/-- RFC 9110 §9.2.1's line, drawn per kind. See the module docstring. -/
inductive Safety where
  /-- Changes no state. -/
  | observe
  /-- Changes only state that no operation's result depends on. -/
  | sink
  /-- Anything else. Not permitted to a safe method's handler. -/
  | mutate
  deriving @[expose] DecidableEq, Repr

/-- **The footprint performs no `mutate` kind.** The obligation a route on a
safe method discharges, by `decide`. -/
@[expose] def NoMutate {κ : Type} (c : κ → Safety) (ε : Footprint κ) : Prop :=
  ∀ k ∈ ε, c k ≠ .mutate

instance {κ : Type} (c : κ → Safety) (ε : Footprint κ) : Decidable (NoMutate c ε) :=
  inferInstanceAs (Decidable (∀ k ∈ ε, c k ≠ .mutate))

/-- A narrower footprint is safe if a wider one is. -/
theorem NoMutate.of_subsumes {κ : Type} {c : κ → Safety} {ε δ : Footprint κ}
    (h : NoMutate c δ) (hs : Footprint.Subsumes ε δ) : NoMutate c ε :=
  fun k hk => h k (hs k hk)

variable {σ : Sig.{u}}

/-- **The classification premise.** `V` is the visible part of the model's
state — what a request's response can depend on.

1. an `observe` operation leaves the whole state as it was;
2. a `sink` operation leaves the visible state as it was;
3. every operation's result, and its effect on the visible state, depends
   only on the visible state — which is what makes a sink a sink: nothing
   can read it back.

Clause 3 is the one a "log" that some route later displays would break: then
the log is visible, and writing it is `mutate`. -/
structure WellClassified (c : σ.Kind → Safety) (M : Model σ) {O : Type}
    (V : M.State → O) : Prop where
  observe : ∀ o s, c (σ.kind o) = .observe → (M.step o s).2 = s
  sink : ∀ o s, c (σ.kind o) = .sink → V (M.step o s).2 = V s
  congr : ∀ o s t, V s = V t →
    (M.step o s).1 = (M.step o t).1 ∧ V (M.step o s).2 = V (M.step o t).2

namespace Program

variable {c : σ.Kind → Safety} {M : Model σ} {O : Type} {V : M.State → O}

/-- A non-`mutate` operation leaves the visible state as it was. -/
theorem step_visible (w : WellClassified c M V) (o : σ.Op) (h : c (σ.kind o) ≠ .mutate)
    (s : M.State) : V (M.step o s).2 = V s := by
  cases hc : c (σ.kind o) with
  | observe => rw [w.observe o s hc]
  | sink => exact w.sink o s hc
  | mutate => exact absurd hc h

/-- **A safe program leaves the visible state as it was.** -/
theorem run_preserves {ε : Footprint σ.Kind} (w : WellClassified c M V)
    (hε : NoMutate c ε) {α : Type} (p : Program σ ε α) (s : M.State) :
    V (p.run M s).2 = V s := by
  induction p generalizing s with
  | done _ => rfl
  | op o h k ih =>
    simp only [run]
    rw [ih, step_visible w o (hε _ h)]

/-- **Every program — of any footprint — computes the same thing from two
states that look the same.** -/
theorem run_congr {ε : Footprint σ.Kind} (w : WellClassified c M V)
    {α : Type} (p : Program σ ε α) {s t : M.State} (hst : V s = V t) :
    (p.run M s).1 = (p.run M t).1 ∧ V (p.run M s).2 = V (p.run M t).2 := by
  induction p generalizing s t with
  | done _ => exact ⟨rfl, hst⟩
  | op o h k ih =>
    simp only [run]
    obtain ⟨hr, hv⟩ := w.congr o s t hst
    rw [hr]
    exact ih _ hv

/--
**RFC 9110 §9.2.1, as a theorem: a safe program is invisible.** Whatever runs
after it — any program, of any footprint — computes exactly what it would
have computed had the safe program never run, and leaves the visible state
exactly as it would have.

This is the statement with teeth: a reverted implementation (a GET handler
that marks a message read) changes what a later `list` returns, which is an
observable difference in a result, not a claim about which helpers were
called. `EffectsExample.SafeRoute.safeSpec` exhibits that implementation and
proves the property rejects it.
-/
theorem safe_invisible {ε δ : Footprint σ.Kind} (w : WellClassified c M V)
    (hε : NoMutate c ε) {α β : Type} (p : Program σ ε α) (q : Program σ δ β) (s : M.State) :
    (q.run M (p.run M s).2).1 = (q.run M s).1 ∧
      V (q.run M (p.run M s).2).2 = V (q.run M s).2 :=
  run_congr w q (run_preserves w hε p s)

end Program

/-! ## With an environment -/

/-- **An environment**: a part of a model's state that is not the origin
server's — the clock, an entropy stream — and that the world re-samples
between requests. `get` reads it, `set` replaces it, and replacing it is all
`set` does (`get_set`). -/
structure Environment (M : Model σ) where
  E : Type
  get : M.State → E
  set : M.State → E → M.State
  get_set : ∀ s e, get (set s e) = e
  /-- Putting back what was read changes nothing: `set` replaces the
  environment and only the environment. Needed by `WellClassifiedIn.extend`
  (`Effects.Registry`): a registered operation leaves the host's state as it
  was, and that is `set s (get s)` in the `observe` clause. `rfl` for every
  structure-update environment, hence the default. -/
  set_get : ∀ s, set s (get s) = s := by intros; rfl

/-- No environment: the state is all server state. -/
@[expose] def Environment.none (M : Model σ) : Environment M where
  E := Unit
  get _ := ()
  set s _ := s
  get_set _ _ := rfl

/-- **The classification premise, relative to an environment.** As
`WellClassified`, except that

1. an `observe` operation may change the ENVIRONMENT (a draw consumes entropy)
   — its resulting state is the old one with only the environment replaced;
3. every operation's result, and its effect on the visible state and on the
   environment, depends only on the visible state and the environment;

and the environment is not visible (`set_visible`): replacing it leaves `V` as
it was. -/
structure WellClassifiedIn (c : σ.Kind → Safety) (M : Model σ) {O : Type}
    (V : M.State → O) (env : Environment M) : Prop where
  observe : ∀ o s, c (σ.kind o) = .observe → (M.step o s).2 = env.set s (env.get (M.step o s).2)
  sink : ∀ o s, c (σ.kind o) = .sink → V (M.step o s).2 = V s
  congr : ∀ o s t, V s = V t → env.get s = env.get t →
    (M.step o s).1 = (M.step o t).1 ∧ V (M.step o s).2 = V (M.step o t).2
      ∧ env.get (M.step o s).2 = env.get (M.step o t).2
  set_visible : ∀ s e, V (env.set s e) = V s

/-- A premise with no environment is one with the empty environment. -/
theorem WellClassified.toIn {c : σ.Kind → Safety} {M : Model σ} {O : Type} {V : M.State → O}
    (w : WellClassified c M V) :
    WellClassifiedIn c M V (Environment.none M) where
  observe o s h := w.observe o s h
  sink := w.sink
  congr o s t h _ := ⟨(w.congr o s t h).1, (w.congr o s t h).2, rfl⟩
  set_visible _ _ := rfl

namespace Program

variable {c : σ.Kind → Safety} {M : Model σ} {O : Type} {V : M.State → O}
  {env : Environment M}

/-- A non-`mutate` operation leaves the visible state as it was — the
environment may have moved. -/
theorem step_visibleIn (w : WellClassifiedIn c M V env) (o : σ.Op)
    (h : c (σ.kind o) ≠ .mutate) (s : M.State) : V (M.step o s).2 = V s := by
  cases hc : c (σ.kind o) with
  | observe => rw [w.observe o s hc, w.set_visible]
  | sink => exact w.sink o s hc
  | mutate => exact absurd hc h

/-- **A safe program leaves the visible state as it was**, whatever it drew
from the environment. -/
theorem run_preservesIn {ε : Footprint σ.Kind} (w : WellClassifiedIn c M V env)
    (hε : NoMutate c ε) {α : Type} (p : Program σ ε α) (s : M.State) :
    V (p.run M s).2 = V s := by
  induction p generalizing s with
  | done _ => rfl
  | op o h k ih =>
    simp only [run]
    rw [ih, step_visibleIn w o (hε _ h)]

/-- **Every program computes the same thing from two states that look the same
and share an environment.** -/
theorem run_congrIn {ε : Footprint σ.Kind} (w : WellClassifiedIn c M V env)
    {α : Type} (p : Program σ ε α) {s t : M.State} (hv : V s = V t)
    (he : env.get s = env.get t) :
    (p.run M s).1 = (p.run M t).1 ∧ V (p.run M s).2 = V (p.run M t).2
      ∧ env.get (p.run M s).2 = env.get (p.run M t).2 := by
  induction p generalizing s t with
  | done _ => exact ⟨rfl, hv, he⟩
  | op o h k ih =>
    simp only [run]
    obtain ⟨hr, hv', he'⟩ := w.congr o s t hv he
    rw [hr]
    exact ih _ hv' he'

/--
**RFC 9110 §9.2.1, with an environment: a safe program is invisible to every
later request, whatever environment that request is given.** The later program
`q` runs either after `p` or instead of it, in an environment `e` of its own —
a later time, fresh entropy — and computes the same result and leaves the same
visible state either way.

Not "the later program sees the environment `p` left": `p` consumed entropy,
so a later draw in THAT environment answers differently, and that is not a
state change anyone asked §9.2.1 about. Quantifying over `e` is the statement
that the safe request changed nothing a later request depends on.
-/
theorem safe_invisible_env {ε δ : Footprint σ.Kind} (w : WellClassifiedIn c M V env)
    (hε : NoMutate c ε) {α β : Type} (p : Program σ ε α) (q : Program σ δ β) (s : M.State)
    (e : env.E) :
    (q.run M (env.set (p.run M s).2 e)).1 = (q.run M (env.set s e)).1 ∧
      V (q.run M (env.set (p.run M s).2 e)).2 = V (q.run M (env.set s e)).2 := by
  have hv : V (env.set (p.run M s).2 e) = V (env.set s e) := by
    rw [w.set_visible, w.set_visible, run_preservesIn w hε p s]
  have he : env.get (env.set (p.run M s).2 e) = env.get (env.set s e) := by
    rw [env.get_set, env.get_set]
  obtain ⟨h1, h2, _⟩ := run_congrIn w q hv he
  exact ⟨h1, h2⟩

end Program

end Effects
