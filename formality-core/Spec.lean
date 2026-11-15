-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Run-time Lean-free: pinned by `CoreAll`'s `#forbid_runtime_imports` walk
-- (FP-vqdaxvrk), not by `#lean_free_at_runtime` here. That guard's
-- `meta import LeanFree` would put `Lean` in the closure of every legacy
-- (non-`module`) importer, which holds its imports at every phase, so
-- that importer's initializer would call `lean_initialize()`
-- (formality-core/NOTES.md, "A legacy root is never slim").

/-!
# `Spec` — a property, and evidence that it has teeth

A shared shape for theorem-driven development, the proof-side counterpart to
`Check`. Deliberately small: it will be refined as it is used, and a general
abstraction invented ahead of its second use case is usually the wrong one.

## The problem it addresses

A theorem can be true, kernel-checked, and constrain nothing. `x = x` is a
theorem. So "this theorem pins down the implementation" needs its own evidence,
and the tempting form of that evidence is a mutation test: edit the code, watch
the build break.

That evidence cannot be stated in Lean. "Had this file been different,
elaboration would have failed" is a claim about the *elaborator* processing a
counterfactual source text, and Lean reasons about terms rather than about its
own compilation. Running the mutation by hand works, but it is an observation in
a build log — unrepeatable, uncheckable, and gone as soon as the session ends.

**But mutation is only a proxy.** The thing actually wanted is *this property
excludes the wrong implementations*, and that is an ordinary Lean statement once
the property is phrased as a predicate over implementations rather than as a
fact about one:

```lean
def RefusalValue (g : Dispatcher) : Prop := ∀ .., g .. = ..   -- the spec
theorem real_satisfies  : RefusalValue realRun                 -- positive
theorem broken_violates : ¬ RefusalValue brokenRun             -- negative
```

The **negative is the load-bearing part**. Anyone can write a true theorem;
being made to exhibit a specific *rejected* implementation is what shows the
spec has teeth. It is the proof-world analogue of a mutation test, except that
it is a theorem rather than a build observation, and it excludes a whole class
of implementations rather than the single perturbation someone thought to try.

## Using it

```lean
def mySpec (f : Impl) : Prop := ...

def myImplSpec : Spec Impl :=
  { prop      := mySpec
  , impl      := realImpl
  , satisfies := by ...        -- the real thing meets it
  , counter   := brokenImpl
  , rejects   := by ...        -- and this plausible one does not
  }
```

`counter` should be a *plausible* wrong implementation — the refactor someone
would actually make — not a strawman. A `counter` that no one would write proves
the spec rejects nothing anyone would do.

## What this does not do

It does not check that `prop` says anything *useful*, only that it distinguishes
`impl` from `counter`. A spec with a trivial `prop` and a wildly-different
`counter` will satisfy this structure and mean little. Judgement is still
required; what this removes is the ability to *forget* the question.
-/

public section

namespace Formality

/-- A property over implementations of type `α`, together with evidence that it
has teeth: one implementation that satisfies it, and one that provably does not.

Both witnesses are fields rather than separate theorems, so a `Spec` cannot be
constructed without supplying them — "this property is load-bearing" becomes
something the elaborator checks rather than a claim in a commit message. -/
structure Spec (α : Type u) where
  /-- The property, over implementations rather than about one. -/
  prop : α → Prop
  /-- The real implementation. -/
  impl : α
  /-- It satisfies the property. -/
  satisfies : prop impl
  /-- A *plausible* wrong implementation — the refactor someone would really
  make, not a strawman. -/
  counter : α
  /-- And it provably does not satisfy the property. This field is the point of
  the structure. -/
  rejects : ¬ prop counter

namespace Spec

variable {α : Type u}

/-- The two witnesses are different implementations. Trivial to prove and worth
having: it is the one thing about a `Spec` that follows from the structure
alone, and it is what rules out `counter := impl`. -/
theorem impl_ne_counter (s : Spec α) : s.impl ≠ s.counter := by
  intro h
  exact s.rejects (h ▸ s.satisfies)

/-- A `Spec` yields the positive fact for any implementation equal to `impl` —
the form usually wanted at a call site, where the implementation is named rather
than being the field. -/
theorem holds_of_eq (s : Spec α) {f : α} (h : f = s.impl) : s.prop f :=
  h ▸ s.satisfies

/-- And the negative, dually. -/
theorem fails_of_eq (s : Spec α) {f : α} (h : f = s.counter) : ¬ s.prop f :=
  h ▸ s.rejects

end Spec

end Formality
