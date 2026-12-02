-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import Rfc9110.Status
public import Spec
public meta import Spec
import all Std.Http.Data.Status

public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.Status` — the status a routed response is sent with, and what it may carry

`Envelope.status : Option Std.Http.Status` admits every code `Std.Http` does:
`1xx` (`Status.continue`, `.earlyHints`, …) and, through `Status.other`, any
number up to 999. Two consequences, both RFC 9110 MUSTs a route author would
not think about:

* **A `1xx` as the final response.** §15.2: a `1xx` is *interim*, and the
  client keeps waiting for a final response. A route that ends its exchange
  with one leaves the client to take the next exchange's response as this
  one's — response desynchronisation. A code past 599 is not a status code at
  all (§15: a client SHOULD treat it as a `5xx`).
* **Content in a `205`.** §15.3.6: "a server MUST NOT generate content in a
  205 response". `Std.Http` does not enforce it (`RFC9110-MATRIX.md`,
  `15.3.6-1`, probed: content is written); it suppresses only `204`, `304` and
  `1xx`.

`applyEnvelope` (`NdugueoNative.Server`) now sends `Envelope.wireStatus`, which is
the requested status when it is final and `500` otherwise, and generates no
content when `Envelope.generatesContent` is false (`204`, `205`, `304`).

TheoDD-comment-required: regression theorem added — `wireStatus_final` (no
routed response is sent with a non-final status) and `wireStatus_preserves`
(a final one is sent unchanged), pinned by `wireStatusSpec`, whose `counter`
is the pass-through `applyEnvelope` had; and `generatesContent_205`. Not yet
unrepresentable: making `Envelope.status` a final-status type is the better
fix and an API change for every route that sets a status. The other per-status
obligations (405 → `Allow`, 101/426 →
`Upgrade`, 206 → `Content-Range`) are likewise open. The 401 → challenge
obligation is done (2026-11-07, below): `Envelope.challenged`.

**Limit, as everywhere `applyEnvelope` is concerned** (`SecurityTheory`):
these are theorems about the pure functions `applyEnvelope` calls; that it
calls them, and sends what they return, is one `let` and one `if` in its body,
read rather than proved, because its result is a `Std.Http` builder in
`ContextAsync`.
-/

namespace Ndugueo

/-- The status a route asked for: its explicit one, else `303` for a
redirect, else `200`. -/
def Envelope.requestedStatus (env : Envelope) : Status :=
  match env.status, env.location with
  | some s, _ => s
  | none, some _ => Status.seeOther
  | none, none => Status.ok

/-- The status code as a number. -/
def Envelope.statusCode (s : Status) : Nat := s.toCode.toNat

/-- **The status a routed response is sent with.** The requested one if it is
final (`200`–`599`); otherwise `500`, because a route that asked for an
interim or invalid status is a server defect, and failing loudly is the only
answer that does not desynchronise the connection. -/
def Envelope.wireStatus (env : Envelope) : Status :=
  if Rfc9110.StatusCode.isFinal (Envelope.statusCode env.requestedStatus) then env.requestedStatus
  else Status.internalServerError

/-- Did the route ask for a status that cannot end an exchange? -/
def Envelope.statusRefused (env : Envelope) : Bool :=
  !Rfc9110.StatusCode.isFinal (Envelope.statusCode env.requestedStatus)

/-- May this response carry content? Not for `204`, `205` or `304`. -/
def Envelope.generatesContent (env : Envelope) : Bool :=
  Rfc9110.StatusCode.mayGenerateContent (Envelope.statusCode env.wireStatus)

/-- **Every routed response is sent with a final status.** -/
theorem wireStatus_final (env : Envelope) :
    Rfc9110.StatusCode.isFinal (Envelope.statusCode env.wireStatus) = true := by
  unfold Envelope.wireStatus
  split
  · assumption
  · decide

/-- **A final status is sent as asked.** The guard changes nothing a route
may legitimately ask for. -/
theorem wireStatus_preserves (env : Envelope)
    (h : Rfc9110.StatusCode.isFinal (Envelope.statusCode env.requestedStatus) = true) :
    env.wireStatus = env.requestedStatus := by
  simp [Envelope.wireStatus, h]

/-- An interim status asked for is refused, and the refusal is a `500`. -/
theorem wireStatus_earlyHints :
    Envelope.statusCode ({ status := some Status.earlyHints } : Envelope).wireStatus = 500 := by
  decide

/-- **No content in a `205`** (§15.3.6), whatever the route put in `body`. -/
theorem generatesContent_205 (env : Envelope) (h : Envelope.statusCode env.wireStatus = 205) :
    env.generatesContent = false := by
  simp [Envelope.generatesContent, h, Rfc9110.StatusCode.mayGenerateContent]

/-- Nor in a `204` or `304`. -/
theorem generatesContent_204_304 (env : Envelope)
    (h : Envelope.statusCode env.wireStatus = 204 ∨ Envelope.statusCode env.wireStatus = 304) :
    env.generatesContent = false := by
  rcases h with h | h <;> simp [Envelope.generatesContent, h, Rfc9110.StatusCode.mayGenerateContent]

/-- The property the status `applyEnvelope` sends is held to: final, and the
route's own when the route's is final. -/
def SendsFinal (f : Envelope → Status) : Prop :=
  ∀ env, Rfc9110.StatusCode.isFinal (Envelope.statusCode (f env)) = true ∧
    (Rfc9110.StatusCode.isFinal (Envelope.statusCode env.requestedStatus) = true →
      f env = env.requestedStatus)

/-- **`wireStatus` sends final statuses; passing the requested one through
does not.** The `counter` is what `applyEnvelope` did until 2026-11-07. -/
def wireStatusSpec : Formality.Spec (Envelope → Status) where
  prop := SendsFinal
  impl := Envelope.wireStatus
  satisfies := fun env => ⟨wireStatus_final env, wireStatus_preserves env⟩
  counter := Envelope.requestedStatus
  rejects := fun h => by
    have := (h { status := some Status.earlyHints }).1
    revert this
    decide

/-! ## A `401` carries its challenge (RFC 9110 §11.6.1, §15.5.2)

Until then `Envelope.status` admitted `.unauthorized` with no challenge, and
the protocol layer sent its 401s that way (the challenge a string in `headers`,
and none at all on its event-stream and unprotected paths). Now `Envelope` has a
typed `challenges` channel, `www-authenticate` is reserved from the untyped one,
and `Envelope.challenged` makes a challenge-less 401 unrepresentable. The
theorem below states the wire consequence for every envelope; the `Spec` shows
it has teeth against the `responseHeaders` that had no challenge channel.

TheoDD-comment-required: made unrepresentable — `Envelope.challenged`
(`status = some .unauthorized → challenges.isEmpty = false`), with
`www-authenticate` in `reservedHeaderNames`; regression theorem
`wireStatus_401_challenge`, pinned by `challengeSpec`. -/

/-- **Every response sent with the code 401 carries `WWW-Authenticate` with at
least one challenge**, for every envelope: the status on the wire is
`wireStatus` (so a 401 is the route's own `.unauthorized`, since `Status.other`
cannot be 401, `toCode_eq_401`), and `responseHeaders` — what `applyEnvelope`
writes — holds the envelope's challenges, rendered, in one field. -/
theorem wireStatus_401_challenge (env : Envelope) (h : env.wireStatus.toCode = 401) :
    env.challenges ≠ [] ∧
      (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render env.challenges) ∈ responseHeaders env := by
  have hs : env.status = some .unauthorized := by
    unfold Envelope.wireStatus at h
    split at h
    · have hu := toCode_eq_401 h
      unfold Envelope.requestedStatus at hu
      split at hu
      · subst hu; assumption
      · cases hu
      · cases hu
    · cases h
  have hne := env.challenged hs
  refine ⟨fun h0 => by simp [h0] at hne, ?_⟩
  simp [responseHeaders, Envelope.otherHeaders, Envelope.challengeHeaders, hne]

/-- The property, over implementations of "the headers an envelope is sent with". -/
def ChallengesEvery401 (f : Envelope → List (String × String)) : Prop :=
  ∀ env, env.wireStatus.toCode = 401 →
    ∃ cs, cs ≠ [] ∧ (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render cs) ∈ f env

/-- The plausible wrong one: `responseHeaders` as it was until 2026-11-07, with
no challenge channel — a 401 got a challenge only if its handler remembered to
write one into `headers`. -/
def headersWithoutChallenges (env : Envelope) : List (String × String) :=
  (match env.location with
    | some loc => [(locationFieldName, loc)]
    | none => [])
  ++ env.securityHeaders
  ++ safeHeaders env.headers
  ++ env.cookies.map (fun c => (setCookieFieldName, c.header))

/-- A challenge, for the counterexample. -/
def exampleChallenge : AuthHeaders.WwwAuthenticate.Challenge := challenge "Bearer" "api"

/-- **`responseHeaders` challenges every 401; the channel-less one does not.** -/
def challengeSpec : Formality.Spec (Envelope → List (String × String)) where
  prop := ChallengesEvery401
  impl := responseHeaders
  satisfies := fun env h => ⟨env.challenges, wireStatus_401_challenge env h⟩
  counter := headersWithoutChallenges
  rejects := fun h => by
    let env : Envelope := { status := some .unauthorized, challenges := [exampleChallenge] }
    obtain ⟨cs, -, hm⟩ := h env (by decide)
    have hn : ∀ p ∈ headersWithoutChallenges env, p.1 ≠ wwwAuthenticateHeader := by
      decide +kernel
    exact hn _ hm rfl

end Ndugueo
