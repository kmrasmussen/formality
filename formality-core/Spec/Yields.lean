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
# `Yields` — what an `IO` action's successes satisfy

An `IO` action cannot be run inside a proof, so "every connection `connect`
returns is authenticated" cannot be stated by quantifying over its results.
`Yields P act` states it by **how `act` is built**: from failures, from
successes that carry a proof of `P`, from an action mapped by a function that
always produces `P`, and from binds whose continuations yield `P` — every
continuation, or (`bindOk`) every continuation of a result the first action
could produce. Each constructor keeps "every success satisfies `P`" true, so
`Yields P act` implies it under any semantics of `IO` in which `pure`, `<$>`
and `>>=` mean what they say.

An inductive rather than "`act` forgets the proofs of some action": that
definition needs `f <$> g <$> x = (f ∘ g) <$> x` for `IO`, which Lean does not
ship (4.35: no `LawfulMonad` for `EST`) and which a `module` cannot prove,
because `EST.bind`'s body is not exposed to it.

**What it does not do.** `Yields` is only as strong as the `P` it is used
with. It cannot see into an action it is not told how was built (an FFI call,
a `Task`, a `for` loop's desugaring): of such an action it states nothing but
what `map`/`bind` give from outside. And a `P` that ordinary reasoning can
introduce — `fun _ => True` — makes a `Yields` say nothing. It earns its keep
when `P` can only be introduced by something that took evidence: formality-tls's
`Tls.PeerAuthenticated`, opaque, introduced only by the stated axiom about
OpenSSL for a connection only a verifying handshake mints. Then
`Yields (PeerAuthenticated · n) act` says the action's connections came from such
a handshake, and its `#print axioms` says it rests on that assumption.

Moved here from formality-tls (`Tls.Yields`, 2026-11-11) when its second use
— a response read over such a connection (`Http.exchange_authenticated`)
— needed `bindOk` and `mapOk`. A module of the `Spec` library (its globs
include `Spec.+`), so this package's own build produces and checks it. -/

public section

namespace Formality

/-- **Every successful result of the action satisfies `P`**, by construction.

The error and value types are indices, not parameters, because `bindOk` and
`mapOk` recur at the *first* action's types, which differ from the result's. -/
inductive Yields : {ε α : Type} → (α → Prop) → IO (Except ε α) → Prop where
  /-- A success that carries its proof. -/
  | ok {ε α : Type} {P : α → Prop} (a : α) (h : P a) : Yields (ε := ε) P (pure (.ok a))
  /-- A failure yields nothing. -/
  | error {ε α : Type} {P : α → Prop} (e : ε) : Yields (α := α) P (pure (.error e))
  /-- An action mapped by a function that always produces `P`. -/
  | map {ε α β : Type} {P : α → Prop} (x : IO (Except ε β)) (f : β → α) (h : ∀ b, P (f b)) :
      Yields P ((·.map f) <$> x)
  /-- An action whose successes satisfy `Q`, its result mapped by a function
  that sends a `Q`-success (or any failure) to a `P`-success or to a failure. -/
  | mapOk {ε α ε' β : Type} {P : α → Prop} {Q : β → Prop} (x : IO (Except ε' β))
      (hx : Yields Q x) (f : Except ε' β → Except ε α)
      (h : ∀ r : Except ε' β, (∀ b, r = .ok b → Q b) → ∀ a, f r = .ok a → P a) :
      Yields P (f <$> x)
  /-- A bind whose every continuation yields `P`. -/
  | bind {ε α γ : Type} {P : α → Prop} (x : IO γ) (g : γ → IO (Except ε α))
      (h : ∀ c, Yields P (g c)) : Yields P (x >>= g)
  /-- A bind whose continuation yields `P` on every result `x` can produce: any
  failure, and a success only if it satisfies `Q`, which `x` yields. -/
  | bindOk {ε α ε' β : Type} {P : α → Prop} {Q : β → Prop} (x : IO (Except ε' β))
      (hx : Yields Q x) (g : Except ε' β → IO (Except ε α))
      (h : ∀ r : Except ε' β, (∀ b, r = .ok b → Q b) → Yields P (g r)) :
      Yields P (x >>= g)

/-- Weakening: what yields `P` yields anything `P` implies. -/
theorem Yields.mono {ε α : Type} {P Q : α → Prop} {act : IO (Except ε α)} (h : Yields P act)
    (hq : ∀ a, P a → Q a) : Yields Q act := by
  induction h with
  | ok a h => exact .ok a (hq a h)
  | error e => exact .error e
  | map x f h => exact .map x f fun b => hq _ (h b)
  | mapOk x hx f h _ => exact .mapOk x hx f fun r hr a ha => hq _ (h r hr a ha)
  | bind x g _ ih => exact .bind x g fun c => ih c hq
  | bindOk x hx g _ _ ih => exact .bindOk x hx g fun r hr => ih r hr hq

end Formality
