-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Error
public import AuthHeaders.Authorization
public import AuthHeaders.WwwAuthenticate
import all Std.Http.Data.Status

public section
@[expose] section

/-!
# `Ndugueo.Credential` — a refused credential, by type

## The defect this closes (RFC 9110 §11.4's first row, 2026-11-11)

RFC 9110 §11.4: "Upon receipt of a request for a protected resource that omits
credentials, contains invalid credentials … an origin server SHOULD send a 401
(Unauthorized) response that contains a WWW-Authenticate header field with at
least one (possibly new) challenge applicable to the requested resource."

Until this module, a route declared a required credential read
(`Read.authorization`, `Read.credentialCookie`) with any `Refusal`. `Refusal`
is two `HttpErrorResponse`s, and an `HttpErrorResponse` can be a `400` or a
`403` with no challenge at all — so a protected route missing its credential
could answer `403` and tell the client nothing about how to authenticate. Every
`401` carried a challenge by type (`HttpErrorResponse.challenged`); nothing made
the refusal of a missing credential *be* a `401`.

## The table

The rule (2026-11-11), reconciling RFC 9110 §11.4 with RFC 6750 §3.1: a guard
refuses a credential for one of four reasons, and each has one status.

| `CredentialFault` | status | RFC 9110 | RFC 6750 §3.1 |
|---|---|---|---|
| `missing` | 401, a challenge with no error code | §11.4 "omits credentials" | no `error` |
| `malformed` | 400 | §15.5.1 | `invalid_request` |
| `invalid` | 401 | §11.4 "invalid credentials" | `invalid_token` |
| `insufficient` | 403 | §15.5.4 | `insufficient_scope` |

`CredentialFault.status` IS that table, total, and `CredentialRefusal.api`
sends it: its status is the fault's (`api_status`), and it carries the
challenge in every case — RFC 6750 §3 puts one on its `400` and `403` too.

## The challenge fits the credential

A `CredentialRefusal k` is indexed by the credential channel it refuses
(`CredentialKind`): an `Authorization` read's challenge names one of the
schemes the read accepts (a `Bearer` read is answered `Bearer …`, never
`Basic`), a credential cookie's names `cookieChallengeScheme`. The proof is a
field (`fits`), discharged by `decide` where the refusal is written.

`Cookie` is **not an IANA-registered scheme.** RFC 9110 §11.6.1 requires *a*
challenge on every `401`, and no registered scheme says "send your session
cookie", so the sign-in layer has sent `Cookie realm="session"` since 2026-09-27. This module keeps that behaviour and names
the scheme once; whether to keep it, register one, or answer a cookie-session
API with something other than `401` is left open.

## Sent as written

`sendable` is a second field: the rendered `WWW-Authenticate` value is one
`Std.Http` sends exactly (RFC 9110 §5.5's `field-value`, ASCII — the class
`Std.Http`'s `IsValidHeaderValue` checks), so the dispatcher never replaces a
credential refusal with its own `500` (`Ndugueo.CredentialTheory`). Stated over
the rendered characters with this module's own character classes, so `decide`
evaluates it in any package; `CredentialTheory.charsSendable_valid` ties it to
`Std.Http`'s predicate.

## The page form

A browser asking for a page does not read a challenge. A credential refusal
may name where to sign in (`signIn`); for a page route, a `missing` or
`invalid` credential is then a `303` there instead of the `401` — the redirect
a sign-in flow needs, and the only other status the type admits. A `malformed`
request or an `insufficient` credential is not fixed by signing in, so its page
form is the `401`/`400`/`403` itself.

TheoDD-comment-required: made unrepresentable — a credential read's refusal is
a `CredentialRefusal k` (its `api` is `fault.status` with a challenge that
`fits` the read's channel), so a `400` or `403` for a missing credential has no
inhabitant; `credentialSpec` (`Ndugueo.CredentialTheory`) pins the wire
consequence over the dispatcher's own output, whose counter answers `403`.
-/

namespace Ndugueo

open Std.Http
open AuthHeaders.WwwAuthenticate (Challenge)

/-! ## The table -/

/-- **Why a credential is refused** — RFC 9110 §11.4 and RFC 6750 §3.1, as
one type. -/
inductive CredentialFault where
  /-- No credential was presented (RFC 9110 §11.4 "omits credentials"; RFC
  6750 §3.1: a request that "lacks any authentication information" gets no
  error code). `401`. -/
  | missing
  /-- The request is malformed: a credential field that does not parse, or
  more than one (RFC 6750 §3.1 `invalid_request`; RFC 9110 §15.5.1). `400`. -/
  | malformed
  /-- A credential that does not verify — expired, forged, revoked, issued for
  another resource (RFC 9110 §11.4 "invalid credentials"; RFC 6750 §3.1
  `invalid_token`). `401`. -/
  | invalid
  /-- A valid credential without the authority this request needs (RFC 9110
  §15.5.4; RFC 6750 §3.1 `insufficient_scope`). `403`. -/
  | insufficient
  deriving DecidableEq, Repr

/-- **The table's status column.** Total: every fault has exactly one. -/
def CredentialFault.status : CredentialFault → Status
  | .missing => .unauthorized
  | .malformed => .badRequest
  | .invalid => .unauthorized
  | .insufficient => .forbidden

/-- The status codes, as a client reads them. -/
theorem CredentialFault.status_codes :
    CredentialFault.missing.status.toCode = 401 ∧ CredentialFault.malformed.status.toCode = 400 ∧
    CredentialFault.invalid.status.toCode = 401 ∧ CredentialFault.insufficient.status.toCode = 403 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A `401` is exactly a missing or an invalid credential** — RFC 9110
§11.4's two cases; a malformed request and an insufficient credential are not
answered "authenticate". -/
theorem CredentialFault.status_unauthorized_iff (f : CredentialFault) :
    f.status = .unauthorized ↔ f = .missing ∨ f = .invalid := by
  cases f <;> simp [CredentialFault.status]

/-- Does signing in (again) answer this fault? A missing or invalid
credential, yes; a malformed request or an insufficient credential, no. -/
def CredentialFault.signInHelps : CredentialFault → Bool
  | .missing | .invalid => true
  | .malformed | .insufficient => false

/-! ## The credential channel, and which challenges fit it -/

/-- **What a credential read reads**: the `Authorization` field under these
schemes, or a credential cookie. -/
inductive CredentialKind where
  | authorization (schemes : List AuthHeaders.Authorization.Scheme)
  | cookie

/-- **The auth-scheme a credential cookie's challenge names.** Not
IANA-registered (see the module docstring): today's behaviour, spelled once,
left open. -/
def cookieChallengeScheme : String := "Cookie"

/-- **Does this challenge fit the channel?** An `Authorization` read's names a
scheme the read accepts; a credential cookie's names `cookieChallengeScheme`.
Case-insensitive, as RFC 9110 §11.1 compares schemes. -/
def CredentialKind.fits : CredentialKind → Challenge → Bool
  | .authorization ss, c => ss.any fun s => c.isScheme s.name
  | .cookie, c => c.isScheme cookieChallengeScheme

/-! ## Sent as written -/

/-- RFC 9110 §5.5 `field-vchar`, ASCII (`VCHAR`): `Std.Http`'s class. -/
def isFieldVchar (c : Char) : Bool := '!' ≤ c && c ≤ '~'

/-- RFC 9110 §5.5 `field-content`'s characters, ASCII: a `VCHAR`, `SP` or `HTAB`. -/
def isFieldChar (c : Char) : Bool := isFieldVchar c || c == ' ' || c == '\t'

/-- **These characters are a field value `Std.Http` sends as written**: field
characters only, and neither end whitespace. The predicate `Std.Http`'s
`Header.IsValidHeaderValue` states, over a character list and with this
module's classes, so `decide` evaluates it anywhere
(`CredentialTheory.charsSendable_valid`). -/
def charsSendable (l : List Char) : Bool :=
  l.all isFieldChar && (l.head?.map isFieldVchar).getD true && (l.getLast?.map isFieldVchar).getD true

/-- **These challenges render to a `WWW-Authenticate` value sent as written.** -/
def challengesSendable (cs : List Challenge) : Bool :=
  charsSendable (AuthHeaders.WwwAuthenticate.renderList cs)

/-! ## The refusal -/

/-- Where a browser is sent to sign in: a `303` to `location`, and (when
`returnHere`) back to the refused request afterwards (`Ndugueo.withReturn`). -/
structure SignIn where
  location : String
  returnHere : Bool := true

/-- **A credential refusal**, for the channel `k`: the fault, the challenge,
and the body. There is no status field: the status is the fault's
(`CredentialFault.status`), and the challenge is always sent. -/
structure CredentialRefusal (k : CredentialKind) where
  /-- Why: the row of the table. -/
  fault : CredentialFault
  /-- The challenge (RFC 9110 §11.6.1), first of the `WWW-Authenticate` list. -/
  challenge : Challenge
  /-- Further challenges, after it. -/
  more : List Challenge := []
  /-- The machine-readable body. -/
  body : Rfc8259.JsonValue
  /-- For a page route: where to sign in, when signing in helps. -/
  signIn : Option SignIn := none
  /-- **The challenge fits the channel** (`CredentialKind.fits`). -/
  fits : k.fits challenge = true := by decide
  /-- **The challenges are sent as written** (`challengesSendable`). -/
  sendable : challengesSendable (challenge :: more) = true := by decide

namespace CredentialRefusal

variable {k : CredentialKind}

/-- **The refusal a program reads**: the fault's status, the challenges, the
body. -/
def api (r : CredentialRefusal k) : HttpErrorResponse :=
  { status := r.fault.status, body := r.body, challenges := r.challenge :: r.more
  , challenged := fun _ => rfl }

/-- **The refusal a browser reads**: a `303` to sign in, for a fault signing in
answers, when the refusal names where; otherwise `api`. -/
def page (r : CredentialRefusal k) : HttpErrorResponse :=
  match r.signIn with
  | some s =>
    if r.fault.signInHelps then
      { status := .seeOther, body := .null, location := some s.location, returnHere := s.returnHere }
    else r.api
  | none => r.api

/-- **The status is the table's.** -/
theorem api_status (r : CredentialRefusal k) : r.api.status = r.fault.status := rfl

/-- **The challenge is sent, first, and fits the channel.** -/
theorem api_challenges (r : CredentialRefusal k) :
    r.api.challenges = r.challenge :: r.more ∧ k.fits r.challenge = true := ⟨rfl, r.fits⟩

/-- **A missing credential is a `401` with a challenge that fits** (RFC 9110
§11.4) — by type: no `CredentialRefusal` answers it otherwise. -/
theorem api_missing (r : CredentialRefusal k) (h : r.fault = .missing) :
    r.api.status = .unauthorized ∧ r.api.challenges ≠ [] ∧
      ∃ c ∈ r.api.challenges, k.fits c = true := by
  refine ⟨by simp [api, h, CredentialFault.status], by simp [api], r.challenge, by simp [api], r.fits⟩

/-- **The page form is the API form, or a `303` to sign in** — and the `303`
only for a fault signing in answers. -/
theorem page_cases (r : CredentialRefusal k) :
    r.page = r.api ∨
      (r.fault.signInHelps = true ∧ ∃ s, r.signIn = some s ∧
        r.page = { status := .seeOther, body := .null, location := some s.location
                 , returnHere := s.returnHere }) := by
  unfold page
  cases hs : r.signIn with
  | none => exact .inl rfl
  | some s =>
    simp only
    cases hf : r.fault.signInHelps
    · exact .inl (by simp)
    · exact .inr ⟨rfl, s, rfl, by simp⟩

end CredentialRefusal

end Ndugueo
