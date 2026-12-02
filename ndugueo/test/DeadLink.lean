-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Ndugueo.Link -- shake: keep (the `#guard`s evaluate `Mounted.href`)
import Ndugueo.Link

public section
@[expose] section

/-!
# The dead-link gate

**Building this file IS running the check** — the same discipline as
`test/StringlyTyped.lean` and the axiom audit in `formality-parse`. Nothing here
runs at runtime; every assertion is settled by the elaborator.

This pins the demonstration: a blog app's real route table
plus its real "Sign in" link does not elaborate. `#guard_msgs` captures the
*exact* error, so the check fails if the mechanism ever stops firing — a gate
that silently stopped refusing would be worse than no gate: *a check you have
never seen fail is not yet a check*.

TheoDD-comment-required: made unrepresentable — the link to an unmounted route
  has no well-typed form; `Ndugueo.Mounted` carries the membership proof. This
  file exists to prove the refusal is real rather than asserted, and to pin the
  error text a developer actually sees.
-/

namespace Ndugueo.Test.DeadLink

open Ndugueo

/-- A route with no interesting types, so the table below is about routing
rather than about schemas. -/
private def mk (m : Ndugueo.Method) (p : String) : AnyRoute Unit :=
  ⟨Unit, NoBody, NoBody, Empty, inferInstance, inferInstance, inferInstance, .api,
   { method := m, path := p, handler := fun _ _ => pure (.ok NoBody.mk) },
   fun _ _ => .ok (),
   fun _ => Envelope.plain, .undeclared, fun _ _ _ _ => trivial⟩

/-! ## The bug, as it shipped

a blog app's table on 2026-09-09: a timeline, and no `/login`. The views
rendered `<a href="/login">Sign in</a>` anyway, and clicking it returned 404. -/

private def microblogRoutes : List (AnyRoute Unit) := [mk .get "/"]

-- **The gate.** This is the link the timeline view rendered. It does not
-- compile, and this is the message a developer sees.
--
-- If this `#guard_msgs` ever fails because the errors vanished, the framework
-- has stopped catching dead links — the regression this file exists to prevent.
/--
error: could not synthesize default value for parameter 'mounted' using tactics
---
error: this link names a route the app does not serve — no GET route in the table has this path
⊢ servesRoute microblogRoutes Method.get "/login" = true
-/
#guard_msgs in
example : Mounted microblogRoutes := mkGet microblogRoutes "/login"

/-! ## The fix

`/login` lives in another package, so the app mounts that package's route list.
The same link now elaborates. -/

private def authRoutes : List (AnyRoute Unit) := [mk .get "/login", mk .get "/logout"]
private def allRoutes : List (AnyRoute Unit) := microblogRoutes ++ authRoutes

/-- Mounted, so the link exists. -/
private def signIn : Mounted allRoutes := mkGet allRoutes "/login"

-- ...and renders the URL the view needs.
#guard signIn.href == "/login"

/-! ## Cross-package composition

The case that caused the bug. A sign-in library proves membership in **its own**
list and exports the link; the app transports it into the combined table. An app
that never mounts those routes cannot obtain the link at all. -/

private def authsOwnLink : Mounted authRoutes := mkGet authRoutes "/logout"

private def transported : Mounted (microblogRoutes ++ authRoutes) :=
  mountedPrepend microblogRoutes authsOwnLink

#guard transported.href == "/logout"

-- A route in neither contribution is still refused after composition — so
-- appending tables does not quietly widen what is linkable.
/--
error: could not synthesize default value for parameter 'mounted' using tactics
---
error: this link names a route the app does not serve — no GET route in the table has this path
⊢ servesRoute allRoutes Method.get "/admin" = true
-/
#guard_msgs in
example : Mounted allRoutes := mkGet allRoutes "/admin"

-- **Method is part of the check.** A path served only for `POST` is not a valid
-- `GET` link — the 405-vs-404 distinction the dispatcher already makes,
-- enforced one layer earlier.
private def postOnly : List (AnyRoute Unit) := [mk .post "/post"]

/--
error: could not synthesize default value for parameter 'mounted' using tactics
---
error: this link names a route the app does not serve — no GET route in the table has this path
⊢ servesRoute postOnly Method.get "/post" = true
-/
#guard_msgs in
example : Mounted postOnly := mkGet postOnly "/post"

end Ndugueo.Test.DeadLink
