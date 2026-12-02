-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route

public section
@[expose] section

/-!
# The undeclared-read gate

**Building this file IS running the check**, like `test/DeadLink.lean`. Every
assertion is settled by the elaborator, and `#guard_msgs` pins the exact error a
developer sees — so if the mechanism ever stops refusing, this file stops
building.

TheoDD-comment-required: made unrepresentable — reading a header or cookie the
  route did not declare has no well-typed form: `RequestContext reads` is
  indexed by the declaration and every accessor demands a membership proof. This
  file proves the refusal is real (it has been seen to fire) rather than
  asserted. The same for an ill-formed declaration (`Route.readsOk`).
-/

namespace Ndugueo.Test.UndeclaredRead

open Ndugueo

def session : CookieName := { value := "session" }
def theme : CookieName := { value := "theme" }
def pending : CookiePrefix := { value := "oidc_state_" }
def other : CookiePrefix := { value := "other_" }
def ifNoneMatch : Std.Http.Header.Name := ⟨"if-none-match", by decide, by decide⟩
def acceptLanguage : Std.Http.Header.Name := ⟨"accept-language", by decide, by decide⟩
def xRequestId : Std.Http.Header.Name := ⟨"x-request-id", by decide, by decide⟩

/-- A missing session, refused as RFC 9110 §11.4 asks: `401` with a challenge.
Until 2026-11-11 this test refused it with `Refusal.badRequest` — a `400` with
no challenge, which the old `Need` admitted and `CredentialNeed` does not
(below). -/
def refuse : CredentialRefusal .cookie :=
  { fault := .missing, challenge := challenge cookieChallengeScheme "session", body := .null }

/-! ## Declared reads compile -/

def declared : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [ .session [session] (.required refuse) "the session", .plainCookie theme
             , .family pending "pending logins", .plainHeader ifNoneMatch
             , .plainHeader acceptLanguage (arity := .list) ]
  , handler := fun _ _ => pure (.ok {})
  , handlerWithCtx := some fun _ _ ctx => do
      let _ := ctx.cookie session
      let _ := ctx.cookie theme
      let _ := ctx.familyCookie pending "abc"
      let _ := ctx.header ifNoneMatch
      let _ := ctx.headerValues acceptLanguage
      pure (.ok {}) }

/-! ## An undeclared read does not -/

-- An undeclared cookie.
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: this route does not declare this cookie — add it to the route's `reads`
x✝¹ : Unit
x✝ : NoBody
ctx : RequestContext [Read.session [session] (CredentialNeed.required refuse ⋯) "the session" ⋯ ⋯]
⊢ Reads.declaresCookie [Read.session [session] (CredentialNeed.required refuse ⋯) "the session" ⋯ ⋯] theme = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.session [session] (.required refuse) "the session"]
  , handler := fun _ _ => pure (.ok {})
  , handlerWithCtx := some fun _ _ ctx => do
      let _ := ctx.cookie theme
      pure (.ok {}) }

-- An undeclared `Authorization`.
/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: this route does not declare `Authorization` — add `Read.auth` to the route's `reads`
x✝¹ : Unit
x✝ : NoBody
ctx : RequestContext [Read.session [session] (CredentialNeed.required refuse ⋯) "the session" ⋯ ⋯]
⊢ Reads.declaresAuthorization [Read.session [session] (CredentialNeed.required refuse ⋯) "the session" ⋯ ⋯] = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.session [session] (.required refuse) "the session"]
  , handler := fun _ _ => pure (.ok {})
  , handlerWithCtx := some fun _ _ ctx => do
      let _ := ctx.authorization
      pure (.ok {}) }

-- An undeclared cookie family.
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: this route does not declare this cookie family — add it to the route's `reads`
x✝¹ : Unit
x✝ : NoBody
ctx : RequestContext [Read.family pending "pending logins"]
⊢ Reads.declaresFamily [Read.family pending "pending logins"] other = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.family pending "pending logins"]
  , handler := fun _ _ => pure (.ok {})
  , handlerWithCtx := some fun _ _ ctx => do
      let _ := ctx.familyCookie other "abc"
      pure (.ok {}) }

-- An undeclared plain header.
/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: this route does not declare this header — add it to the route's `reads`
x✝¹ : Unit
x✝ : NoBody
ctx : RequestContext [Read.plainHeader ifNoneMatch Arity.singleton Need.optional none ⋯]
⊢ Reads.declaresHeader [Read.plainHeader ifNoneMatch Arity.singleton Need.optional none ⋯] xRequestId = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.plainHeader ifNoneMatch]
  , handler := fun _ _ => pure (.ok {})
  , handlerWithCtx := some fun _ _ ctx => do
      let _ := ctx.headerValues xRequestId
      pure (.ok {}) }

-- A list-valued header has no single-valued reading: two lines of it are one
-- value, not a duplicate.
/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: this route does not declare this header as a singleton — declare it, or read a list-valued header with `headerValues`
x✝¹ : Unit
x✝ : NoBody
ctx : RequestContext [Read.plainHeader acceptLanguage Arity.list Need.optional none ⋯]
⊢ Reads.declaresSingletonHeader [Read.plainHeader acceptLanguage Arity.list Need.optional none ⋯] acceptLanguage = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.plainHeader acceptLanguage (arity := .list)]
  , handler := fun _ _ => pure (.ok {})
  , handlerWithCtx := some fun _ _ ctx => do
      let _ := ctx.header acceptLanguage
      pure (.ok {}) }

/-! ## An ill-formed declaration does not compile -/

-- A family whose prefix aliases a declared name (`s` would read `session`).
/--
error: could not synthesize default value for field 'readsOk' of 'Ndugueo.Route' using tactics
---
error: this route's `reads` is not well-formed: a cookie or header is declared twice, a cookie family's prefix aliases a declared name or another family, or `Authorization` is declared twice
⊢ Reads.wellFormed [Read.plainCookie session, Read.family { value := "s", valid := ⋯ } "aliases session"] = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.plainCookie session, .family { value := "s" } "aliases session"]
  , handler := fun _ _ => pure (.ok {}) }

-- The same cookie as a parameter and as a credential.
/--
error: could not synthesize default value for field 'readsOk' of 'Ndugueo.Route' using tactics
---
error: this route's `reads` is not well-formed: a cookie or header is declared twice, a cookie family's prefix aliases a declared name or another family, or `Authorization` is declared twice
⊢ Reads.wellFormed [Read.plainCookie session, Read.session [session] CredentialNeed.optional "the session" ⋯ ⋯] = true
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/"
  , reads := [.plainCookie session, .session [session] .optional "the session"]
  , handler := fun _ _ => pure (.ok {}) }

/-! ## Names are checked where they are written -/

/--
error: could not synthesize default value for field 'valid' of 'Ndugueo.CookieName' using tactics
---
error: not a cookie name: RFC 6265 requires an RFC 9110 token (non-empty; letters, digits and !#$%&'*+-.^_`|~ only)
⊢ Rfc9110.isToken "se;ssion".toList = true
-/
#guard_msgs in
example : CookieName := { value := "se;ssion" }

-- A header name must be written lower-case: `Std.Http.Header.Name`'s canonical
-- form. A mixed-case literal is refused rather than normalised silently.
/--
error: Tactic `decide` proved that the proposition
  Std.Http.Internal.IsLowerCase "If-None-Match"
is false
-/
#guard_msgs in
example : Std.Http.Header.Name := ⟨"If-None-Match", by decide, by decide⟩

/--
error: could not synthesize default value for parameter 'plain' using tactics
---
error: this header is reserved (cookie, authorization, content negotiation, framing or hop-by-hop) and cannot be read as a plain string
⊢ plainHeaderOk authorizationFieldName = true
-/
#guard_msgs in
example : Read := .plainHeader authorizationFieldName

-- Framing headers are reserved too.
/--
error: could not synthesize default value for parameter 'plain' using tactics
---
error: this header is reserved (cookie, authorization, content negotiation, framing or hop-by-hop) and cannot be read as a plain string
⊢ plainHeaderOk { value := "transfer-encoding", isValidHeaderValue := ⋯, isLowerCase := ⋯ } = true
-/
#guard_msgs in
example : Read := .plainHeader ⟨"transfer-encoding", by decide, by decide⟩

/-! ## A missing credential is a `401` with a challenge that fits (rfc9110-11.4-1)

`CredentialNeed` takes a `CredentialRefusal` for the read's channel whose fault
is `missing`; `Read.auth`, the bridge for an `Authorization` read written with
a `Refusal`, decides that its refusal is one. Each refusal below compiled
until 2026-11-11. -/

-- A `400` for a missing bearer token.
/--
error: could not synthesize default value for parameter 'credential' using tactics
---
error: a required `Authorization` read is refused with a credential refusal (RFC 9110 §11.4): a 401 whose first challenge names one of the read's schemes, sent as written, with no other field — use `CredentialRefusal`
⊢ (Need.credential? (CredentialKind.authorization [AuthHeaders.Authorization.Scheme.bearer])
        (Need.required (Refusal.badRequest "authorization"))).isSome =
    true
-/
#guard_msgs in
example : Read := .auth [.bearer] (.required (Refusal.badRequest "authorization"))

-- A `403` for a missing credential: the fault is not `missing`.
/--
error: could not synthesize default value for parameter 'missing' using tactics
---
error: a required credential read refuses a MISSING credential (RFC 9110 §11.4): its refusal's fault is `.missing`, a 401
⊢ { fault := CredentialFault.insufficient, challenge := challenge cookieChallengeScheme "session",
        body := Rfc8259.JsonValue.null, fits := ⋯, sendable := ⋯ }.fault =
    CredentialFault.missing
-/
#guard_msgs in
example : Read :=
  .session [session]
    (.required { fault := .insufficient, challenge := challenge cookieChallengeScheme "session", body := .null })
    "the session"

-- A bearer read answered with a `Basic` challenge: it does not fit the channel.
/--
error: could not synthesize default value for field 'fits' of 'Ndugueo.CredentialRefusal' using tactics
---
error: Tactic `decide` proved that the proposition
  (CredentialKind.authorization [AuthHeaders.Authorization.Scheme.bearer]).fits (challenge "Basic" "api") = true
is false
-/
#guard_msgs in
example : CredentialRefusal (.authorization [.bearer]) :=
  { fault := .missing, challenge := challenge "Basic" "api", body := .null }

-- A `401` with a fitting challenge, written as a `Refusal` (a mock
-- authorization server's token endpoint, a load harness's fixture): still
-- compiles, through the bridge.
example : Read :=
  .auth [.basic] (.required (.uniform (.unauthorized (challenge "Basic" "token endpoint") .null)))

end Ndugueo.Test.UndeclaredRead
