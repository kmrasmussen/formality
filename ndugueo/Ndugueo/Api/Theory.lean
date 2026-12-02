-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Api.Diff -- shake: keep (`#print axioms` below names the Surface and Diff theorems)
import Spec

/-
  Ndugueo.Api.Theory — the theorems Ndugueo's API-surface gate adds to the
  model's, with their axiom footprints.

  The model's theorems — the checker's soundness and its teeth, composition
  along a chain of releases, adapters, publication — are
  formality-api-compat's, in one place in `ApiCompat.Theory`. What is
  Ndugueo's is the surface OF A ROUTE TABLE:

  | theorem | says |
  |---|---|
  | `mem_ofRoutes_iff` | the surface is exactly what `findRoute` serves |
  | `ofRoutes_eq_of_dispatch_eq` | route lists that dispatch alike have one surface (route ORDER is irrelevant unless it changes dispatch) |
  | `compareWith_none` | with no adapter declared, the gate's report is slice 1's |
  | `ofRoute_eventsThen` | an events route's endpoint carries its EVENT type's shape, beside its answer's |
  | `compareEvents_eq_compareWireAt` | the events are judged by the model's checker, in the response direction, at `response.events` |
  | `eventsSpec` | that judgement refuses a widened event type and passes an unchanged one, with the pre-fix behaviour (no events in the surface) as the counter |
-/

open ApiCompat

namespace Ndugueo.Api

/-! ## A change to the events of a response is judged

An events route (`EventsThen Ev A`) may stream `Ev`s before it answers `A`.
`Endpoint.events` records `Ev`'s shape, so the gate sees a change to it; these
say WHERE the judgement comes from (`compareWireAt .response`, the proved-sound
checker) and that it can fail (`eventsSpec`).

The event shapes below are the change the ordinary one demonstrates: an enum
case added, which an old client's decoder refuses — `apitest` runs the real
derived decoder on it, so the refusal is not only the model's. -/

/-- One event: `{"phase": <cases>}`. -/
def phaseEvent (cases : List String) : Wire :=
  .shape (.obj (.cons "phase" true (.str (some cases)) .nil) .closed)

/-- The events of the released route. -/
def eventsV1 : Wire := phaseEvent ["start", "stop"]

/-- The events of the new one: one case more. -/
def eventsV2 : Wire := phaseEvent ["start", "stop", "progress"]

/-- How the gate judges a change to the events a response may be preceded by:
the old events and the new, into findings. -/
abbrev EventsJudge := String → Events → Events → List Finding

/-- **The property**: a widened event type is a breaking finding on the
endpoint, and an unchanged one is no finding.

What is stated is only what the kernel can reduce: a finding's MESSAGE is
written with `s!"…"` and its PATH is built with `String.join`
(`renderPath`), and on 4.35 neither reduces to a literal (`("a" ++ "b") =
"ab"` is `rfl`; `String.join ["x", "y"] = "xy"` and `s!"{["p"]}" = "[p]"` are
not — measured). So the exact list of findings is not a definitional equality;
the ROOT is pinned by `compareEvents_eq_compareWireAt` (a definitional
equality of the judgement itself), and `apitest` checks the rendered words and
paths. -/
def JudgesEvents (f : EventsJudge) : Prop :=
  (f "/s" (.some eventsV1) (.some eventsV2)).map (fun g => (g.severity, g.endpoint)) =
      [(.breaking, "/s")] ∧
    f "/s" (.some eventsV1) (.some eventsV1) = []

theorem compareEvents_widening :
    (compareEvents "/s" (.some eventsV1) (.some eventsV2)).map
        (fun g => (g.severity, g.endpoint)) =
      [(.breaking, "/s")] := rfl

theorem compareEvents_unchanged : compareEvents "/s" (.some eventsV1) (.some eventsV1) = [] := rfl

/-- **The events are judged by the model's checker**, as a response. A change
to the event shape is a `problems` run over the same shapes `problems_sound`
covers — there is no second judgement that could pass what the checker
refuses. -/
theorem compareEvents_eq_compareWireAt (ep : String) (old new : Wire) :
    compareEvents ep (.some old) (.some new) = compareWireAt .response eventsPath ep old new :=
  rfl

/-- **The pre-fix judge**: until the surface recorded no events, so
there was nothing to compare — a change to what a route streams was invisible. -/
def eventsIgnored : EventsJudge := fun _ _ _ => []

/-- **The plausible mis-reading**: an absent `events` member means "no
events". It reports every endpoint of every surface recorded before the member
existed as newly streaming — a build refused on a change no client can
observe, whose only way through is `update --break`, which RETIRES the
release and drops the protection it was meant to keep. `.unrecorded` is the
third state for exactly this; `compareEvents` notes it and judges nothing. -/
def absentAsNone : EventsJudge := fun ep o n =>
  compareEvents ep (match o with | .unrecorded => .none | o => o) n

theorem absentAsNone_breaks_an_unrecorded_record :
    (absentAsNone "/s" .unrecorded (.some eventsV1)).any Finding.isBreaking = true := rfl

/-- **The `Spec`**: the judgement has the property above (`impl`), and the
behaviour that shipped before the events were recorded (`counter`) provably
does not — so the property separates "the surface sees what the route streams"
from "it sees only the answer", which is the defect. -/
def eventsSpec : Formality.Spec EventsJudge where
  prop := JudgesEvents
  impl := compareEvents
  satisfies := ⟨compareEvents_widening, compareEvents_unchanged⟩
  counter := eventsIgnored
  rejects := fun h => by
    have h1 := h.1
    simp only [eventsIgnored, List.map_nil] at h1
    cases h1

end Ndugueo.Api

#print axioms Ndugueo.Api.mem_ofRoutes_iff
#print axioms Ndugueo.Api.ofRoutes_eq_of_dispatch_eq
#print axioms Ndugueo.Api.compareWith_none
#print axioms Ndugueo.Api.ofRoute_eventsThen
#print axioms Ndugueo.Api.compareEvents_eq_compareWireAt
#print axioms Ndugueo.Api.absentAsNone_breaks_an_unrecorded_record
#print axioms Ndugueo.Api.eventsSpec
