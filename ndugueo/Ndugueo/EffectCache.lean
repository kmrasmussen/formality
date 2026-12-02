-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Effect
public import Orm.TxnTheory
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section
@[expose] section

/-!
# `Ndugueo.EffectCache` — what a cached read computes, and what its memory owes

The cached-read rule (2026-11-12): a cached read
(`Effect.cachedRead`) is of kind `dbRead`, its model is **the read itself**
(`Derivation.reads`; `Effect.step_cachedRead` is `rfl`), and the host may
answer it from memory whose coherence is the INTERPRETER's obligation. This
module states that obligation and proves what follows from it.

## The chain

1. **The memory holds only derived values** (`Derived`): every entry
   `(k, a)` is what `derive` made of what `load k` returned at SOME snapshot
   whose key read `k`. A transaction that misses yields exactly such a value
   (`probe_miss_derived`), `remember` keeps the property (`derived_remember`),
   and since the WHOLE algorithm every host runs
   (`Derivation.runWith`: the memory read, the transaction, the re-check, the
   hold) keeps it, at a pure model of the memory (`runWith_derived`).
   `CacheMemory`'s private fields and `MemOp.perform`'s privacy make `runWith`
   the only writer on every host.
2. **The key determines the source** (`KeyDetermines`): two snapshots whose
   key reads the same have sources that read the same. THIS is the
   assumption, and it is the application's, stated per cache:
   * a version-keyed cache (a flashcard app's deck): true if every writer of the
     source raises the version in its own transaction — its `DeckWrite`
     type makes every writer IN THE PROCESS do so, and a hand edit of the file
     is outside Lean (its `CatalogueCache` docstring);
   * a memo of a pure function of a row (a photo app's census: a post's
     parsed facts, keyed by the post): the source reads nothing, so it is a
     THEOREM (`keyDetermines_of_const`) — no assumption at all.
3. Then the memory is **coherent at every snapshot** (`coherent_of_derived`),
   and at a coherent snapshot **the probe computes the model**
   (`probe_fresh`): the value is the read's, cached or not — and so does the
   whole algorithm (`runWith_fresh`, `runWith_model`).

`cacheSpec` is the teeth: the plausible wrong cache — serve what is held
without reading the key, "the version cannot have moved" — is refused at a
snapshot whose key moved on. `runWithSpec` is the same at the level of the
whole algorithm: serving the newest entry whatever the key is refused.

## What is not proved

* That a host's memory primitives ARE the pure model `runWith_model` is
  stated at: `MemOp.perform` is an `IO.Ref` read and `modify`, natively under
  the cell's lock (`Cached.runOn`), on a Worker in an isolate that runs one
  call at a time. That is the usual `IO.Ref` semantics, which no theorem
  here states; what IS proved is everything above it. And that nothing else
  writes a cell: `MemOp.perform` is private, reached only by the hosts.
* `KeyDetermines` for a version-keyed cache: a property of every process
  that can open the database file. TheoDD-comment-required: not provable — a
  statement about writers outside this program. Covered by the application's
  writer discipline (a flashcard app: `DeckWrite`, only `bumpDeckVersionT` mints one)
  and stated here as the hypothesis every theorem above takes.
* The Worker host caches since: `runWith` with its memory
  operations as module-local operations of the request's program
  (the Worker host's `handlersAt`), so the theorems above are
  about the function it runs too.
-/

namespace Ndugueo.Effect

open Orm Orm.TxnTheory

/-- **A database at one moment**, as a read sees it: what each statement
answers. -/
abbrev Snapshot := (s : Statement) → Except OrmErr s.Result

/-- A read, evaluated at a snapshot. -/
def evalR {α : Type} (ans : Snapshot) (r : Orm.Reads α) : Except Orm.ReadErr α :=
  Orm.TxnTheory.Txn.eval ans r.toTxn

/-- Evaluation through a bind. -/
theorem evalR_bind {α β : Type} (ans : Snapshot) (r : Orm.Reads α) (f : α → Orm.Reads β) :
    evalR ans (r >>= f) =
      match evalR ans r with
      | .ok a => evalR ans (f a)
      | .error e => .error e := by
  induction r with
  | done a => rfl
  | fail w => rfl
  | select s k ih =>
    show Txn.eval ans (Txn.step (.select s) fun rs => ((k rs).bind f).toTxn) =
      match Txn.eval ans (Txn.step (.select s) fun rs => (k rs).toTxn) with
      | .ok a => evalR ans (f a)
      | .error e => .error e
    simp only [Txn.eval]
    split
    · rfl
    · exact ih _

@[simp] theorem evalR_pure {α : Type} (ans : Snapshot) (a : α) :
    evalR ans (pure a : Orm.Reads α) = .ok a := rfl

namespace Derivation

variable {α : Type} (d : Derivation α)

/-- The source read, then the value derived: what an entry for `k` must be. -/
def at_ (k : d.Key) : Orm.Reads α := do
  let s ← d.load k
  pure (d.derive k s)

/-- **The memory agrees with the snapshot where it claims to**: an entry for
the key the snapshot reads is the value the snapshot's source derives. -/
def Coherent (ans : Snapshot) (memo : d.Key → Option α) : Prop :=
  ∀ k a, memo k = some a → evalR ans d.key = .ok k → evalR ans (d.at_ k) = .ok a

/-- **The cached-read rule's correctness: at a coherent snapshot, the transaction a host with
memory runs, finished after it, computes the read** — the derived value and
the uncached part `rest`, of one snapshot; hit or miss, error or not. So a
program's `cachedReadWith c rest` means `readsWith rest` whatever the host
held. -/
theorem probe_fresh {ρ : Type} (ans : Snapshot) (memo : d.Key → Option α) (rest : d.Key → Orm.Reads ρ)
    (h : d.Coherent ans memo) :
    d.finish <$> evalR ans (d.probe memo rest) = evalR ans (d.readsWith rest) := by
  unfold probe readsWith
  rw [evalR_bind, evalR_bind]
  cases hk : evalR ans d.key with
  | error e => rfl
  | ok k =>
    simp only
    cases hm : memo k with
    | some a =>
      have := h k a hm hk
      unfold at_ at this
      rw [evalR_bind] at this
      simp only
      rw [evalR_bind, evalR_bind]
      cases hs : evalR ans (d.load k) with
      | error e => rw [hs] at this; cases this
      | ok s =>
        rw [hs] at this
        simp only at this
        have ha : d.derive k s = a := by
          have : (Except.ok (d.derive k s) : Except Orm.ReadErr α) = .ok a := this
          cases this; rfl
        subst ha
        simp only
        rw [evalR_bind]
        cases evalR ans (rest k) <;> rfl
    | none =>
      simp only
      rw [evalR_bind, evalR_bind]
      cases evalR ans (d.load k) with
      | error e => rfl
      | ok s =>
        simp only
        rw [evalR_bind, evalR_bind]
        cases evalR ans (rest k) <;> rfl

/-- **A value is derived** when some snapshot read `k` as its key and
derived it from its source. -/
def Derived (k : d.Key) (a : α) : Prop :=
  ∃ ans, evalR ans d.key = .ok k ∧ evalR ans (d.at_ k) = .ok a

/-- **A miss yields a derived value**: what the transaction returned on a miss
is the key that snapshot read and its source, so the value `finish` makes of
it is `Derived` — the only kind of value `Cached.runOn` stores. -/
theorem probe_miss_derived {ρ : Type} (ans : Snapshot) (memo : d.Key → Option α)
    (rest : d.Key → Orm.Reads ρ) {k : d.Key} {s : d.Src} {b : ρ}
    (h : evalR ans (d.probe memo rest) = .ok (.miss k s b)) : d.Derived k (d.derive k s) := by
  unfold probe at h
  rw [evalR_bind] at h
  cases hk : evalR ans d.key with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    simp only at h
    cases hm : memo k' with
    | some a =>
      rw [hm] at h
      simp only at h
      rw [evalR_bind] at h
      cases hr : evalR ans (rest k') with
      | error e => rw [hr] at h; cases h
      | ok b' => rw [hr] at h; cases h
    | none =>
      rw [hm] at h
      simp only at h
      rw [evalR_bind] at h
      cases hs : evalR ans (d.load k') with
      | error e => rw [hs] at h; cases h
      | ok s' =>
        rw [hs] at h
        simp only at h
        rw [evalR_bind] at h
        cases hr : evalR ans (rest k') with
        | error e => rw [hr] at h; cases h
        | ok b' =>
          rw [hr] at h
          cases h
          refine ⟨ans, hk, ?_⟩
          unfold at_
          rw [evalR_bind, hs]
          rfl

/-- **The key determines the source** — the assumption a cache's coherence
rests on, per cache (module docstring, step 2). -/
def KeyDetermines : Prop :=
  ∀ (ans ans' : Snapshot) k, evalR ans d.key = .ok k → evalR ans' d.key = .ok k →
    evalR ans (d.load k) = evalR ans' (d.load k)

/-- **A source that reads nothing is determined by its key**, whatever the
database: a memo of a pure function of what the key read (a parsed row) is
coherent by theorem, not by assumption. -/
theorem keyDetermines_of_const (h : ∀ k (ans ans' : Snapshot), evalR ans (d.load k) = evalR ans' (d.load k)) :
    d.KeyDetermines := fun ans ans' k _ _ => h k ans ans'

/-- **Derived values, under `KeyDetermines`, are coherent at every
snapshot.** -/
theorem coherent_of_derived (hk : d.KeyDetermines) (memo : d.Key → Option α)
    (hm : ∀ k a, memo k = some a → d.Derived k a) (ans : Snapshot) : d.Coherent ans memo := by
  intro k a hka hkey
  obtain ⟨ans₀, hkey₀, hval₀⟩ := hm k a hka
  have hl := hk ans ans₀ k hkey hkey₀
  unfold at_ at hval₀ ⊢
  rw [evalR_bind] at hval₀ ⊢
  rw [hl]
  exact hval₀

/-- What a cell's memory answers, as a function. -/
abbrev memo (es : List (d.Key × α)) : d.Key → Option α := @memoOf _ _ d.keyEq es

/-- **A memory of derived entries answers only derived values.** -/
theorem memo_derived (es : List (d.Key × α)) (hes : ∀ e ∈ es, d.Derived e.1 e.2) :
    ∀ k a, d.memo es k = some a → d.Derived k a := by
  letI := d.keyEq
  intro k a h
  simp only [memo, memoOf, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some he
  have hk : (e.1 == k) = true := by
    have := List.find?_some he
    simpa using this
  have : e.1 = k := by simpa using hk
  subst this
  exact hes e hmem

/-- **`remember` keeps a memory derived**: a derived entry added, any entries
dropped. -/
theorem derived_remember (cap : Nat) (k : d.Key) (a : α) (hka : d.Derived k a)
    (es : List (d.Key × α)) (hes : ∀ e ∈ es, d.Derived e.1 e.2) :
    ∀ e ∈ @remember _ _ d.keyEq cap k a es, d.Derived e.1 e.2 := by
  intro e he
  simp only [remember] at he
  have he' := List.mem_of_mem_take he
  simp only [List.mem_cons, List.mem_filter] at he'
  rcases he' with rfl | ⟨hm, _⟩
  · exact hka
  · exact hes e hm

/-- **The whole chain**: a memory of derived entries, under `KeyDetermines`,
makes the host's probe compute the read at every snapshot. -/
theorem probe_model {ρ : Type} (hk : d.KeyDetermines) (es : List (d.Key × α))
    (hes : ∀ e ∈ es, d.Derived e.1 e.2) (rest : d.Key → Orm.Reads ρ) (ans : Snapshot) :
    d.finish <$> evalR ans (d.probe (d.memo es) rest) = evalR ans (d.readsWith rest) :=
  d.probe_fresh ans _ rest (d.coherent_of_derived hk _ (d.memo_derived es hes) ans)

/-- **A miss is a miss**: the transaction returns `.miss k s b` only for the
key the snapshot read and a memory holding nothing for it. -/
theorem probe_miss_none {ρ : Type} (ans : Snapshot) (memo : d.Key → Option α)
    (rest : d.Key → Orm.Reads ρ) {k : d.Key} {s : d.Src} {b : ρ}
    (h : evalR ans (d.probe memo rest) = .ok (.miss k s b)) : memo k = none := by
  unfold probe at h
  rw [evalR_bind] at h
  cases hk : evalR ans d.key with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    simp only at h
    cases hm : memo k' with
    | some a =>
      rw [hm] at h
      simp only at h
      rw [evalR_bind] at h
      cases hr : evalR ans (rest k') with
      | error e => rw [hr] at h; cases h
      | ok b' => rw [hr] at h; cases h
    | none =>
      rw [hm] at h
      simp only at h
      rw [evalR_bind] at h
      cases hs : evalR ans (d.load k') with
      | error e => rw [hs] at h; cases h
      | ok s' =>
        rw [hs] at h
        simp only at h
        rw [evalR_bind] at h
        cases hr : evalR ans (rest k') with
        | error e => rw [hr] at h; cases h
        | ok b' =>
          rw [hr] at h
          cases h
          exact hm

/-! ### The algorithm every host runs, at a pure memory -/

/-- **A cell's memory as a pure state**: the entry list; holding a value is
`remember` at the cell's capacity `cap`; a miss needs no lock (one state). -/
def stateMemory (cap : Nat) : Memory (StateM (List (d.Key × α))) d.Key α where
  held := get
  keep k a := modify (@remember _ _ d.keyEq cap k a)
  exclusive x := x

/-- **A read at one snapshot**, in the state monad: the memory untouched. -/
def readAt (ans : Snapshot) : {β : Type} → Orm.Reads β → StateM (List (d.Key × α)) (Except Orm.ReadErr β) :=
  fun r => pure (evalR ans r)

/-- **`runWith` at a pure memory and one snapshot, as an equation**: the probe
of what the memory holds; on a miss the derived value, held. -/
theorem runWith_state {ρ : Type} (cap : Nat) (ans : Snapshot) (es : List (d.Key × α))
    (rest : d.Key → Orm.Reads ρ) :
    (d.runWith (d.stateMemory cap) (d.readAt ans) rest).run es =
      match evalR ans (d.probe (d.memo es) rest) with
      | .error e => (.error e, es)
      | .ok (.hit a b) => (.ok (a, b), es)
      | .ok (.miss k s b) =>
        match d.memo es k with
        | some a => (.ok (a, b), es)
        | none => (.ok (d.derive k s, b), @remember _ _ d.keyEq cap k (d.derive k s) es) := by
  unfold runWith
  simp only [stateMemory, readAt, memo, StateT.run_bind, StateT.run_get, pure_bind]
  generalize evalR ans (d.probe (@memoOf _ _ d.keyEq es) rest) = r
  rcases r with e | ⟨a, b⟩ | ⟨k, s, b⟩
  · rfl
  · rfl
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases @memoOf _ _ d.keyEq es k <;> rfl

/-- **Every host's cached read computes the read** at every snapshot the
memory is coherent with — hit or miss, error or not: `probe_fresh`, carried
through the WHOLE algorithm (the memory read, the transaction, the re-check,
the derivation), not only its transaction. -/
theorem runWith_fresh {ρ : Type} (cap : Nat) (ans : Snapshot) (es : List (d.Key × α))
    (rest : d.Key → Orm.Reads ρ) (h : d.Coherent ans (d.memo es)) :
    ((d.runWith (d.stateMemory cap) (d.readAt ans) rest).run es).1 = evalR ans (d.readsWith rest) := by
  rw [runWith_state, ← d.probe_fresh ans _ rest h]
  cases hp : evalR ans (d.probe (d.memo es) rest) with
  | error e => rfl
  | ok p =>
    cases p with
    | hit a b => rfl
    | miss k s b =>
      dsimp only
      rw [d.probe_miss_none ans _ rest hp]
      rfl

/-- **Every host's cached read holds only derived values**: from a memory of
`Derived` entries, the memory after it is one too — the writer discipline the
native docstring could only read off the code, as a theorem about the
function every host runs. -/
theorem runWith_derived {ρ : Type} (cap : Nat) (ans : Snapshot) (es : List (d.Key × α))
    (rest : d.Key → Orm.Reads ρ) (hes : ∀ e ∈ es, d.Derived e.1 e.2) :
    ∀ e ∈ ((d.runWith (d.stateMemory cap) (d.readAt ans) rest).run es).2, d.Derived e.1 e.2 := by
  rw [runWith_state]
  cases hp : evalR ans (d.probe (d.memo es) rest) with
  | error e => exact hes
  | ok p =>
    cases p with
    | hit a b => exact hes
    | miss k s b =>
      dsimp only
      rw [d.probe_miss_none ans _ rest hp]
      exact d.derived_remember cap k _ (d.probe_miss_derived ans _ rest hp) es hes

/-- **The whole chain, for every host**: under `KeyDetermines`, from a memory
of derived entries, a cached read computes the read at EVERY snapshot and
leaves the memory derived — so by induction, any sequence of requests at any
sequence of snapshots is answered as the read answers it. -/
theorem runWith_model {ρ : Type} (hk : d.KeyDetermines) (cap : Nat) (ans : Snapshot)
    (es : List (d.Key × α)) (hes : ∀ e ∈ es, d.Derived e.1 e.2) (rest : d.Key → Orm.Reads ρ) :
    ((d.runWith (d.stateMemory cap) (d.readAt ans) rest).run es).1 = evalR ans (d.readsWith rest)
      ∧ ∀ e ∈ ((d.runWith (d.stateMemory cap) (d.readAt ans) rest).run es).2, d.Derived e.1 e.2 :=
  ⟨d.runWith_fresh cap ans es rest (d.coherent_of_derived hk _ (d.memo_derived es hes) ans),
   d.runWith_derived cap ans es rest hes⟩

end Derivation

/-! ## The teeth -/

/-- A one-table, no-column table: the demonstration's source. -/
@[reducible] def cacheSpecTable : Orm.Table := { name := "deck", columns := [] }

/-- The demonstration: the key is how many rows `deck` has (a stand-in for a
version), the source nothing, the value the key itself. -/
abbrev cacheSpecRecipe : Derivation Nat :=
  ⟨Nat, Unit, inferInstance,
    (·.size) <$> Orm.Reads.rows ({ project := [] } : Orm.Select cacheSpecTable),
    fun _ => pure (), fun k _ => k⟩

/-- A host's way of running the transaction, given what it holds. -/
abbrev Prober := (Nat → Option Nat) → Orm.Reads (Probe Nat Unit Nat Unit)

/-- **The plausible wrong cache: serve what is held for the version it last
saw, without reading the version** — "nothing can have changed since" — the
design a flashcard app's cache replaced, where correctness rested on
every writer emptying the cache in time. -/
def serveWithoutKey : Prober := fun memo =>
  match memo 1 with
  | some a => pure (.hit a ())
  | none => cacheSpecRecipe.probe memo (fun _ => pure ())

/-- An empty database: every SELECT answers no rows. -/
noncomputable def emptySnapshot : Snapshot := fun s => .ok (Orm.Statement.noRows s)

/-- **`Formality.Spec`: a host's cached transaction computes the read at every
coherent snapshot.** The real one (`probe`) does (`probe_fresh`); the counter
serves an entry held for version 1 to a snapshot at version 0, where the
entry is vacuously coherent (the snapshot is not at its version), so it is
refused by the property and not by an incoherent premise. -/
def cacheSpec : Formality.Spec Prober where
  prop look := ∀ ans memo, cacheSpecRecipe.Coherent ans memo →
    cacheSpecRecipe.finish <$> evalR ans (look memo) = evalR ans (cacheSpecRecipe.readsWith fun _ => pure ())
  impl memo := cacheSpecRecipe.probe memo (fun _ => pure ())
  satisfies ans memo h := cacheSpecRecipe.probe_fresh ans memo _ h
  counter := serveWithoutKey
  rejects h := by
    have coh : cacheSpecRecipe.Coherent emptySnapshot (fun k => if k = 1 then some 7 else none) := by
      intro k a hk hkey
      have : evalR emptySnapshot cacheSpecRecipe.key = .ok 0 := rfl
      rw [this] at hkey
      cases hkey
      simp at hk
    have := h emptySnapshot _ coh
    have h1 : cacheSpecRecipe.finish <$> evalR emptySnapshot
        (serveWithoutKey fun k => if k = 1 then some 7 else none) = .ok (7, ()) := rfl
    have h2 : evalR emptySnapshot (cacheSpecRecipe.readsWith fun _ => pure ()) = .ok (0, ()) := rfl
    rw [h1, h2] at this
    cases this

/-- **A host's whole cached-read algorithm**, at the demonstration's recipe:
given what the host does with the cell's memory and how it reads, the read's
answer. -/
abbrev Algorithm :=
  Memory (StateM (List (Nat × Nat))) Nat Nat →
    ({β : Type} → Orm.Reads β → StateM (List (Nat × Nat)) (Except Orm.ReadErr β)) →
    StateM (List (Nat × Nat)) (Except Orm.ReadErr (Nat × Unit))

/-- **The plausible wrong host: serve the newest entry, whatever the key** —
"one cell, one value: it is the current one" — the mutation the native suite
kills, and the shortcut a Worker cache that
keeps a single last value invites. -/
def serveNewest : Algorithm := fun mem read => do
  match ← mem.held with
  | (_, a) :: _ => pure (.ok (a, ()))
  | [] => cacheSpecRecipe.runWith mem read fun _ => pure ()

/-- **`Formality.Spec`: every host's algorithm computes the read at every
coherent memory and snapshot** — `runWith`, the one every host runs, does
(`runWith_fresh`); the counter serves an entry held for version 1 to a
snapshot at version 0 (coherent vacuously: the snapshot is not at its
version), and is refused by the property. -/
def runWithSpec : Formality.Spec Algorithm where
  prop alg := ∀ (cap : Nat) (ans : Snapshot) (es : List (Nat × Nat)),
    cacheSpecRecipe.Coherent ans (cacheSpecRecipe.memo es) →
    ((alg (cacheSpecRecipe.stateMemory cap) (cacheSpecRecipe.readAt ans)).run es).1
      = evalR ans (cacheSpecRecipe.readsWith fun _ => pure ())
  impl mem read := cacheSpecRecipe.runWith mem read fun _ => pure ()
  satisfies cap ans es h := cacheSpecRecipe.runWith_fresh cap ans es _ h
  counter := serveNewest
  rejects h := by
    have coh : cacheSpecRecipe.Coherent emptySnapshot (cacheSpecRecipe.memo [(1, 7)]) := by
      intro k a hk hkey
      have : evalR emptySnapshot cacheSpecRecipe.key = .ok 0 := rfl
      rw [this] at hkey
      cases hkey
      cases hk
    have := h 1 emptySnapshot [(1, 7)] coh
    have h1 : ((serveNewest (cacheSpecRecipe.stateMemory 1) (cacheSpecRecipe.readAt emptySnapshot)).run
        [(1, 7)]).1 = .ok (7, ()) := rfl
    have h2 : evalR emptySnapshot (cacheSpecRecipe.readsWith fun _ => pure ()) = .ok (0, ()) := rfl
    rw [h1, h2] at this
    cases this

/-! ## What each result rests on -/

/-- info: 'Ndugueo.Effect.Derivation.probe_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Derivation.probe_fresh
/-- info: 'Ndugueo.Effect.Derivation.probe_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Derivation.probe_model
/-- info: 'Ndugueo.Effect.cacheSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cacheSpec
/-- info: 'Ndugueo.Effect.Derivation.runWith_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Derivation.runWith_model
/-- info: 'Ndugueo.Effect.runWithSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runWithSpec

end Ndugueo.Effect

