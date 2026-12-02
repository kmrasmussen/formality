-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Footprint
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Footprint

public section

/-! **Exposed bodies**: `every`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Cap` — the capability vocabulary

The whole discipline is parameterised by this one inductive type. It is
deliberately small, flat and closed:

* **small**, because every extra capability is another dimension a reader of a
  signature has to hold in their head;
* **flat** (no hierarchy), because a lattice of capabilities is a second thing
  to get right and buys nothing the set-union order does not already give;
* **closed** (an `inductive`, not an open class), because `DecidableEq` on a
  closed enum is what makes subset-checking a `by decide` rather than a proof
  obligation the user has to discharge.

The set is the one the project's foundations name — the filesystem in both
directions, the network, the clock, randomness, the environment — plus `proc`,
because process spawning is the capability that makes every other restriction
moot (`Proc` can re-exec the program with the checks removed).
-/

namespace Effects

/--
A single effect capability.

**This enum is the security policy.** Everything else in the package is
bookkeeping over it. Adding a constructor is cheap; *reclassifying an existing
primitive* is the change that silently widens what a signature permits, so the
classification table in `Effects/Prim.lean` is the file to review, not this one.
-/
inductive Cap where
  /-- Observe the filesystem: read files, stat, list directories, resolve paths. -/
  | readsFS
  /-- Modify the filesystem: write, create, rename, delete, truncate. -/
  | writesFS
  /-- Any network access at all — connect, listen, resolve a name. Deliberately
      NOT split into read/write: a DNS query is an exfiltration channel, so
      "reads the network" is not a weaker permission than "writes" it. -/
  | net
  /-- Observe the clock. Separate from `readsFS` because time is the input that
      makes a computation non-reproducible without touching any resource, and it
      is already biting: `formality-crypto`'s token expiry depends on it. -/
  | time
  /-- Consume entropy. Separate from `time` because a deterministic replay wants
      to stub randomness while keeping a real clock, or vice versa. -/
  | random
  /-- Spawn or signal a process, or read the environment. **The escalation
      capability**: a computation with `proc` can start a program that has every
      other capability, so `proc` transitively implies all of them at the OS
      level even though the type system treats it as one more element. Say this
      out loud whenever a signature grants it. -/
  | proc
  /-- Read the process environment. Split from `proc` because reading
      `$DATABASE_URL` is a real capability (secrets) that does not need the
      power to fork. -/
  | env
deriving @[expose] DecidableEq, Repr, Inhabited

namespace Cap

/-- Human-readable name, used by the auditor's report. -/
def name : Cap → String
  | readsFS  => "ReadsFS"
  | writesFS => "WritesFS"
  | net      => "Net"
  | time     => "Time"
  | random   => "Random"
  | proc     => "Proc"
  | env      => "Env"

/-- Every capability (`universe` is a Lean keyword, hence `every`). -/
@[expose] def every : List Cap := [readsFS, writesFS, net, time, random, proc, env]

theorem mem_every (c : Cap) : c ∈ every := by
  cases c <;> simp [every]

end Cap

/--
A capability set: what a computation is permitted to do.

Represented as a `List Cap` rather than a `Finset` or a bitmask on purpose:

* it is the representation Lean's `decide` handles best (`∀ c ∈ s, c ∈ t`
  reduces by `List.all` on a `DecidableEq` enum);
* duplicates and ordering are irrelevant to the *meaning* because every
  statement quantifies over membership, and `Subsumes` is proved reflexive and
  transitive without any normalisation step;
* a signature like `Eff [.readsFS, .net] α` reads as prose in a way
  `Eff 0b010011 α` does not, and a discipline nobody can read is a discipline
  nobody adopts.

The cost is that `[.readsFS, .readsFS]` and `[.readsFS]` are different *values*.
`Subsumes` makes them equivalent for every purpose that matters — see
`Effects/Theory.lean`, `subsumes_antisymm_mem`.
-/
abbrev CapSet := Footprint Cap

namespace CapSet

/-- The empty capability set: a computation that may do nothing observable. -/
def pure : CapSet := []

/-- Everything. Used for the top-level `main`, where there is nothing left to
    restrict against. -/
def all : CapSet := Cap.every

/-- Union. Not deduplicating — see the note on `CapSet` about why that is fine. -/
def union (s t : CapSet) : CapSet := Footprint.union s t

end CapSet

/--
`Subsumes s t` — every capability required by `s` is permitted by `t`.

This is the **subtyping relation** of the discipline: an `Eff s α` may be used
where an `Eff t α` is wanted exactly when `Subsumes s t`. It is deliberately
`∀ c ∈ s, c ∈ t` (membership) rather than `List.Sublist` or `⊆` on a `Finset`:
membership is what `decide` discharges instantly, and it is insensitive to both
order and duplication, which is what makes `[.net, .readsFS]` and
`[.readsFS, .net]` interchangeable without a normalisation pass.
-/
-- Since 2026-10-18 this is `Footprint.Subsumes` at `Cap`: the same order the
-- authorization layer's effect-kind footprints use.
abbrev Subsumes (s t : CapSet) : Prop := Footprint.Subsumes s t

/-- Decidability is the ergonomic keystone: it is what lets `weaken`'s proof
    obligation default to `by decide` and vanish at every call site. It is
    `Footprint`'s instance, at `Cap`. -/
instance (s t : CapSet) : Decidable (Subsumes s t) := inferInstanceAs (Decidable (Footprint.Subsumes s t))

namespace Subsumes

-- The order theory is `Footprint`'s, instantiated at `Cap`; only `to_all`
-- (the top element) is about the vocabulary itself.

theorem refl (s : CapSet) : Subsumes s s := Footprint.Subsumes.refl s

theorem trans {s t u : CapSet} (h₁ : Subsumes s t) (h₂ : Subsumes t u) :
    Subsumes s u := Footprint.Subsumes.trans h₁ h₂

theorem empty (t : CapSet) : Subsumes [] t := Footprint.Subsumes.empty t

theorem to_all (s : CapSet) : Subsumes s CapSet.all := fun c _ => Cap.mem_every c

theorem left_union (s t : CapSet) : Subsumes s (CapSet.union s t) := Footprint.Subsumes.left_union s t

theorem right_union (s t : CapSet) : Subsumes t (CapSet.union s t) := Footprint.Subsumes.right_union s t

theorem union_least {s t u : CapSet} (h₁ : Subsumes s u) (h₂ : Subsumes t u) :
    Subsumes (CapSet.union s t) u := Footprint.Subsumes.union_least h₁ h₂

end Subsumes

end Effects
