-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route

public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.Outcome` — what a state-changing request did, and the response that says so

RFC 9110 ties the success response of `POST`, `PUT` and `DELETE` to what the
request *did*:

* §9.3.3 — a `POST` that created a resource "SHOULD send a 201 (Created)
  response containing a Location header field";
* §9.3.4 — a `PUT` that created its target "MUST … [send] a 201 (Created)",
  one that modified it "MUST send either a 200 (OK) or a 204 (No Content)",
  and one applied elsewhere "MUST send an appropriate 3xx (Redirection)";
* §9.3.5 — a `DELETE` "SHOULD send" `202` if enacted later, `204` if enacted
  with nothing to say, `200` if enacted with a representation of the result.

Until 2026-11-07 a route expressed these as an `Envelope` it built itself —
`{ status := some .ok }` after a creation compiled. `Outcome` names the result
instead, and `Outcome.envelope` is the one map from result to status and
`Location`, so the status **cannot disagree with the outcome the handler
names** (the theorems below, one per rule).

## What typing cannot carry

Which outcome is *true* — whether the handler's effect created a resource or
replaced one — is a fact about its storage. Handlers run in `ContextAsync`,
unrestricted `IO`; until effects are tracked (a stated gap of the effect
discipline) no
type relates the outcome named to the effect performed. So the RFC rows are
proved *relative to the outcome the handler declares*, and graded weak in
`RFC9110-MATRIX.md`: a route that builds its envelope by hand is not bound.
Making every `POST`/`PUT`/`DELETE` route return an `Outcome` (a method-indexed
handler result) is the remaining step — a change to every route constructor
and to the OpenAPI projection, which should then document `201`/`204` from the
same value.
-/

namespace Ndugueo

/-- What a state-changing request did, as its handler declares it. -/
inductive Outcome where
  /-- A resource was created; `location` identifies it (RFC 9110 §10.2.2). -/
  | created (location : String)
  /-- The request was enacted; the response carries a representation of the result. -/
  | done
  /-- The request was enacted; there is nothing to say. -/
  | doneEmpty
  /-- The request was accepted and will be enacted later. -/
  | accepted
  /-- The request applies to another resource, at `location`. -/
  | elsewhere (location : String) (status : RedirectStatus := .seeOther)
  deriving DecidableEq, Repr

/-- **The one map from outcome to response.** -/
def Outcome.envelope : Outcome → Envelope
  | .created loc => { status := some .created, location := some loc }
  | .done => { status := some .ok }
  | .doneEmpty => { status := some .noContent }
  | .accepted => { status := some .accepted }
  | .elsewhere loc s => Envelope.redirect loc s

/-- **A creation is a `201` whose first header on the wire is `Location`**
(RFC 9110 §9.3.3 for `POST`, §9.3.4 for `PUT`). -/
theorem Outcome.created_envelope (loc : String) :
    (Outcome.created loc).envelope.status = some .created ∧
      (responseHeaders (Outcome.created loc).envelope).head? = some (locationFieldName, loc) := by
  simp [Outcome.envelope, responseHeaders, Envelope.otherHeaders]

/-- **An enacted request is a `200` or a `204`** (§9.3.4's "MUST send either a
200 (OK) or a 204 (No Content)" for a modified target; §9.3.5's 200/204 for
`DELETE`). -/
theorem Outcome.done_envelope :
    Outcome.done.envelope.status = some .ok ∧ Outcome.doneEmpty.envelope.status = some .noContent :=
  ⟨rfl, rfl⟩

/-- **A deferred request is a `202`** (§9.3.5). -/
theorem Outcome.accepted_envelope : Outcome.accepted.envelope.status = some .accepted := rfl

/-- **A request applied elsewhere is a 3xx with `Location`** (§9.3.4: "the
origin server MUST send an appropriate 3xx (Redirection) response"): one of
the five redirect statuses of §15.4 (stated by constructor: `Status.toCode`'s
body is not visible here, so the numeric range is not). -/
theorem Outcome.elsewhere_envelope (loc : String) (s : RedirectStatus) :
    (Outcome.elsewhere loc s).envelope.status = some s.toStatus ∧
      s.toStatus ∈ [Status.movedPermanently, .found, .seeOther, .temporaryRedirect,
        .permanentRedirect] ∧
      (responseHeaders (Outcome.elsewhere loc s).envelope).head? = some (locationFieldName, loc) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases s <;> simp [RedirectStatus.toStatus]
  · simp [Outcome.envelope, Envelope.redirect, responseHeaders, Envelope.otherHeaders]

/-- **The status never contradicts the outcome**, as a `Spec`-shaped pair of
facts: a creation is never sent as `200`, and an enacted modification is never
sent as `201` — the two mistakes a hand-built envelope makes. -/
theorem Outcome.status_faithful (loc : String) :
    (Outcome.created loc).envelope.status ≠ some .ok ∧
      Outcome.done.envelope.status ≠ some .created := by
  simp [Outcome.envelope]

end Ndugueo
