-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Observable
public import Spec
import all Ndugueo.Reads
import all Ndugueo.Route
import all Ndugueo.Observable
import all Ndugueo.Effect

public section

/-!
# `Ndugueo.TimeTheory` — the time a handler sees is the dispatcher's reading

The theorems behind `Ndugueo.RequestTime`. Three facts, and
the honest wall:

1. **What the dispatcher builds carries the request's reading.** The context
   `AnyRoute.prepare` hands the guard and returns for the handler is
   `req.context` (`prepare_context`), whose `time?` is `req.time`
   (`context_time`); a stamped request's is `some t` (`stamp_context_time`).
   So a guard, an ambient `handlerWithCtx` and a program all see `t`
   (`prepare_time`) — stated about `prepare`'s output, so a dispatcher that
   built the context any other way (the time-less `capture`, say: mutation T1)
   fails the proof.
2. **The program's clock is the same reading** (`Caps.at_handlers_now`): a
   program's `Effect.now` answers `t.now`, as the model's `step` answers
   `World.clock` — one reading per request, one clock, two interpreters.
3. **A missing reading fails closed** (`isBefore_unstamped`): a context with no
   reading answers every deadline `false`. `expirySpec` makes it a
   `Formality.Spec` whose counter is the default-zero clock — the
   `now : Nat := 0` environment field, which compared a missing refresh with
   the Unix epoch and so accepted every token.

**The wall.** That `handleAdmitted` stamps the request with a reading it took
is one line of `ContextAsync` — *you cannot prove that a function is called*
(`Ndugueo.envFor`'s note). What changed is the direction of the failure: drop
that line and `raw.time = none`, so every `ctx.isBefore` refuses (fact 3), where
dropping the old `refresh` line accepted every token. `statustest`'s
`/t/time` is what fails (mutation T5).
-/

namespace Ndugueo

namespace TimeTheory

/-! ## 1. The context carries the request's reading -/

/-- The dispatcher's context has the request's time. -/
theorem context_time (req : RawRequest) (rs : Reads) : (req.context rs).time? = req.time :=
  captureAt_time _ _ _ _ _

/-- **The guard's context has the request's time too** — the reading, without
the body (`RawRequest.guardContext`). -/
theorem guardContext_time (req : RawRequest) (rs : Reads) : (req.guardContext rs).time? = req.time :=
  captureAt_time _ _ _ _ _

/-- A stamped request carries the reading it was stamped with. -/
theorem stamp_time (t : RequestTime) (req : RawRequest) : (req.stamp t).time = some t := rfl

theorem stamp_context_time (t : RequestTime) (req : RawRequest) (rs : Reads) :
    ((req.stamp t).context rs).time? = some t := by
  rw [context_time, stamp_time]

/-- **The context `prepare` returns for the handler is `req.context`** — the
one the guard was handed (`prepare` calls `provide env (req.context r.reads)`,
by definition). -/
theorem prepare_context {Env : Type} (route : AnyRoute Env) (env : Env) (req : RawRequest)
    {deps : route.Deps} {input : route.In} {ctx : RequestContext route.reads}
    (h : route.prepare env req = .ok (deps, input, ctx)) : ctx = req.context route.reads := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [AnyRoute.prepare_mk] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl

/-- **The time a handler sees is the dispatcher's reading for that request**:
whenever `prepare` admits a request stamped with `t`, the context the handler
(ambient or program — `AnyRoute.invoke`, by `run_factors`) receives carries
`some t`. -/
theorem prepare_time {Env : Type} (route : AnyRoute Env) (env : Env) (t : RequestTime)
    (req : RawRequest) {deps : route.Deps} {input : route.In} {ctx : RequestContext route.reads}
    (h : route.prepare env (req.stamp t) = .ok (deps, input, ctx)) : ctx.time? = some t := by
  rw [prepare_context route env (req.stamp t) h, stamp_context_time]

/-! ## 2. The program's clock is the same reading -/

/-- A program's `now`, under the capabilities at the request's time, is the
reading — not a second one. -/
theorem Caps.at_handlers_now (c : Effect.Caps) (t : RequestTime) :
    (c.at t).handlers.now = liftM (m := IO) (pure t.now : IO Nat) := rfl

theorem Caps.at_handlers_appNow (c : Effect.Caps) (t : RequestTime) :
    (c.at t).handlers.appNow = liftM (m := IO) (pure t.appNow : IO Nat) := rfl

/-- …and on a safe method, where only the read handlers are passed. -/
theorem Caps.at_readHandlers_now (c : Effect.Caps) (t : RequestTime) :
    (c.at t).readHandlers.now = liftM (m := IO) (pure t.now : IO Nat) := rfl

/-- **A program's `nowMs` is the same reading**: the reading's milliseconds,
whose second is `now`'s (`RequestTime.nowMs_div`) — not a second read of the
clock, which across a second boundary would lie in the next second. -/
theorem Caps.at_handlers_nowMs (c : Effect.Caps) (t : RequestTime) :
    (c.at t).handlers.nowMs = liftM (m := IO) (pure t.nowMs : IO Nat) := rfl

theorem Caps.at_readHandlers_nowMs (c : Effect.Caps) (t : RequestTime) :
    (c.at t).readHandlers.nowMs = liftM (m := IO) (pure t.nowMs : IO Nat) := rfl

/-- The model's `now` is the world's one reading, and changes nothing — the
model `Caps.at` makes the live interpreter agree with. -/
theorem model_now (ans : Effect.Answers) (O : Effects.Outside) (w : Effect.World O.Ω) :
    Effect.step ans O .now w = (w.clock, w) := rfl

/-! ## 3. A missing reading fails closed -/

/-- A stamped request's deadline check is the reading's. -/
theorem isBefore_stamped (t : RequestTime) (req : RawRequest) (rs : Reads) (deadline : Nat) :
    ((req.stamp t).context rs).isBefore deadline = decide (t.now < deadline) := by
  unfold RequestContext.isBefore
  rw [stamp_context_time]
  rfl

/-- **A request with no reading meets no deadline.** -/
theorem isBefore_unstamped (req : RawRequest) (rs : Reads) (h : req.time = none) (deadline : Nat) :
    (req.context rs).isBefore deadline = false := by
  unfold RequestContext.isBefore
  rw [context_time, h]

/-- A test's context (`capture`) meets no deadline either. -/
theorem isBefore_capture (rs : Reads) (q : Array (String × String))
    (f : Std.Http.Header.Name → List String) (b : String) (deadline : Nat) :
    (capture rs q f b).isBefore deadline = false := by
  unfold RequestContext.isBefore
  rw [capture_time]

/-- **What an expiry check must do with the context the dispatcher hands it**:
on a stamped request, compare with the stamped reading; on a request with no
reading, refuse. -/
def ExpiryFailsClosed (check : RequestContext [] → Nat → Bool) : Prop :=
  (∀ t req deadline, check ((RawRequest.stamp t req).context []) deadline = decide (t.now < deadline))
  ∧ (∀ (req : RawRequest) deadline, req.time = none → check (req.context []) deadline = false)

/-- **The default-zero clock** — the `now : Nat := 0` environment field, as an
expiry check sees it: the reading when there is one, and `0` (the Unix epoch)
when the refresh that should have set it is missing. On a stamped request it
agrees with `isBefore`; without a reading it accepts every deadline after
1970, i.e. every token. Written to be rejected. -/
def defaultZeroCheck (c : RequestContext []) (deadline : Nat) : Bool :=
  decide ((c.time?.map (·.now)).getD 0 < deadline)

/-- **`Formality.Spec`: an expiry check fails closed.** Property:
`ExpiryFailsClosed`. Implementation: `RequestContext.isBefore`. Counter: the
default-zero clock (`defaultZeroCheck`), the defect a relay's bearer rows
found — rejected on a request with no reading and a deadline of `1`, which it
accepts. -/
def expirySpec : Formality.Spec (RequestContext [] → Nat → Bool) where
  prop := ExpiryFailsClosed
  impl := fun c d => c.isBefore d
  satisfies :=
    ⟨fun t req d => isBefore_stamped t req [] d, fun req d h => isBefore_unstamped req [] h d⟩
  counter := defaultZeroCheck
  rejects := by
    intro ⟨_, hnone⟩
    have h := hnone {} 1 rfl
    unfold defaultZeroCheck at h
    rw [context_time] at h
    exact absurd h (by decide)

end TimeTheory

end Ndugueo
