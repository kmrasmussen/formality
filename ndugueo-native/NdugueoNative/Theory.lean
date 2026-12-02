-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import NdugueoNative.Server
public import Ndugueo.OriginTheory
import all NdugueoNative.Server

public section
@[expose] section

/-!
# `NdugueoNative.Theory` — what the native host's own output guarantees

The theorems about `handle`, the native server's request handler, that cannot
be stated in `ndugueo` because `handle` is not there. Moved from
`Ndugueo.OriginTheory` §3 on 2026-11-11, unchanged.

For every host, `Ndugueo.Dispatch.respondGated_refused` and
`respondGated_serve` already say that the gate decides first; these restate it
of the native host's `handle` itself, so a `handle` that skipped the gate —
calling `handleAdmitted` directly — breaks a proof here rather than only a
property of the value. The other native corollaries (`handleAdmitted_*`,
`sendDated_native`, `serverConfig_*`) sit beside their definitions in
`NdugueoNative.Server`.
-/

namespace Ndugueo

/-! ## 3. The dispatcher: `handle` itself refuses

`admit_serves_only_named` is about a helper. No property of a result can
distinguish a call that consulted it from one that did not, so it does not,
alone, say the server consults it. This
section states the fact about `handle`'s **own output**: for a refused request,
`handle app req` IS the refusal response. A dispatcher that skipped the gate
would return `handleAdmitted app req` instead, and this proof would break. -/

/-- **The dispatcher refuses before any handler.** For a request the gate does
not admit, `handle` is exactly the refusal, sent dated (`sendDatedNative`,
since 2026-11-11): `handleAdmitted`, and with it every route, `/openapi.json`,
`/docs` and the static server, does not appear in the result. -/
theorem handle_refuses_unnamed_origin {Env : Type} (app : App Env) (rec : Recorder)
    (req : Std.Http.Request Std.Http.Body.Stream) (a : Admission)
    (ha : admit app.deployment (ofStdMethod req.line.method) (requestTarget req)
      (requestHost? req) = a)
    (hns : a ≠ .serve) :
    handle app rec req = sendDatedNative app (envelopeResponse (refusalResult a)) := by
  unfold handle admitted
  rw [ha, respondGated_refused _ _ _ _ hns]
  exact sendDated_native app rec req _

/-- And for an admitted request, `handle` is the ordinary dispatcher, so the
gate changes nothing for the origins a deployment serves. -/
theorem handle_admits_named {Env : Type} (app : App Env) (rec : Recorder)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (ha : admit app.deployment (ofStdMethod req.line.method) (requestTarget req)
      (requestHost? req) = .serve) :
    handle app rec req = handleAdmitted app rec req := by
  unfold handle admitted
  rw [ha]
  exact respondGated_serve _ _ _

/-- **rfc9110-7.4-1, about the dispatcher's own output.** A request whose
target URI names no authority (`requestHost? req = none`: no absolute-form
target, no `Host` or an empty one) is answered with the `noAuthority`
refusal — `400`, no handler, no static file, no `/openapi.json` — by every
app, whatever its deployment. -/
theorem handle_noAuthority {Env : Type} (app : App Env) (rec : Recorder)
    (req : Std.Http.Request Std.Http.Body.Stream) (h : requestHost? req = none) :
    handle app rec req = sendDatedNative app (envelopeResponse (refusalResult .noAuthority)) :=
  handle_refuses_unnamed_origin app rec req .noAuthority
    (by rw [h]; exact admit_noAuthority _ _ _) (by decide)

end Ndugueo
