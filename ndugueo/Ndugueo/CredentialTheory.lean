-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public import Ndugueo.Dispatch
public import Ndugueo.ResponseTheory
public import Ndugueo.WireFieldsTheory
public import Spec
public meta import Spec
public import KernelDecide
public meta import KernelDecide
import all Ndugueo.ResponseFields
import all Ndugueo.Reads
import all Ndugueo.Error
import all Ndugueo.Diagnostics
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Ndugueo.Route
import all Ndugueo.Status
import all Ndugueo.WireFields
import all Ndugueo.Event
import all Std.Http.Internal.Char
import all Std.Http.Internal.String
import all Std.Http.Internal.LowerCase
import all Std.Http.Data.Headers.Value
import all Std.Http.Data.Headers.Name
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
import Ndugueo.CspTheory


public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.CredentialTheory` — a refused credential, on the wire

`Ndugueo.Credential` made a credential refusal a type whose API form is the
table's status with a challenge that fits. This module states what the
dispatcher SENDS for one — over `envelopeResponse ∘ errorResult ∘ withReturn`,
the three functions `handleAdmitted` applies to every refusal `run` returns
(read in `Ndugueo.Dispatch`, `answerRoute`: `errorResult (withReturn e r.method head.target)`,
then `routedResponse`, which sends `envelopeResponse` dated) — not about a helper:

* `credential_response` — **the response, exactly**: the fault's status
  (`401`/`400`/`401`/`403`), `Envelope.plain`'s security headers, then one
  `WWW-Authenticate` with the challenges, the body as JSON. Never the `500`
  the dispatcher substitutes for a field it would not send as written: the
  refusal's `sendable` field rules that out.
* `missing_credential_wire` — RFC 9110 §11.4 on the wire: a missing credential
  is sent `401` with a challenge that fits the read.
* `credentialSpec` — the property over refusal planners, with teeth: its
  counter answers a missing credential `403` (and `forbiddenIsRejected` shows
  a `400` fails it too).

TheoDD-comment-required: made unrepresentable — `CredentialNeed` /
`CredentialRefusal` (`Ndugueo.Reads`, `Ndugueo.Credential`); regression
theorem added — `missing_credential_wire` and `credentialSpec` over the
dispatcher's output, each failing under mutation (checked: C1–C3).
-/

open Rfc8259 (jsonText)

namespace Ndugueo

/-! ## Sent as written -/

theorem isFieldChar_eq (c : Char) : isFieldChar c = Internal.Char.fieldContent c := by
  unfold isFieldChar isFieldVchar Internal.Char.fieldContent Internal.Char.fieldVchar Internal.Char.vchar
  by_cases ha : c = ' '
  · subst ha; rfl
  · by_cases hb : c = '\t'
    · subst hb; rfl
    · have h1 : (c == ' ') = false := by simpa using ha
      have h2 : (c == '\t') = false := by simpa using hb
      simp only [h1, h2, Bool.or_false]
      simp [ge_iff_le]

theorem isFieldVchar_eq (c : Char) : isFieldVchar c = Internal.Char.fieldVchar c := by
  unfold isFieldVchar Internal.Char.fieldVchar Internal.Char.vchar
  by_cases h1 : '!' ≤ c <;> by_cases h2 : c ≤ '~' <;> simp [h1, h2]

/-- **`charsSendable` is `Std.Http`'s field-value predicate**, over the
string the characters make. -/
theorem charsSendable_valid {l : List Char} (h : charsSendable l = true) :
    Header.IsValidHeaderValue (String.ofList l) := by
  unfold charsSendable at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hh⟩, hl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [String.toList_ofList]
    have : l.all isFieldChar = l.all Internal.Char.fieldContent := by
      congr 1; funext c; exact isFieldChar_eq c
    rw [← this]; exact ha
  · rw [String.toList_ofList]
    cases hc : l.head? with
    | none => rfl
    | some c => simp only [hc, Option.map_some, Option.getD_some] at hh ⊢; rw [← isFieldVchar_eq]; exact hh
  · rw [String.toList_ofList]
    cases hc : l.getLast? with
    | none => rfl
    | some c => simp only [hc, Option.map_some, Option.getD_some] at hl ⊢; rw [← isFieldVchar_eq]; exact hl

private theorem wa_name :
    Header.IsValidHeaderName wwwAuthenticateHeader.toLower ∧ Internal.IsLowerCase wwwAuthenticateHeader.toLower := by
  kernel_decide

/-- **Sendable challenges are sent as written**: the `WWW-Authenticate` line
`exactField?` accepts unchanged. -/
theorem challengeLine_exact {cs : List AuthHeaders.WwwAuthenticate.Challenge} (h : challengesSendable cs = true) :
    fieldExact (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render cs) = true :=
  fieldExact_of_valid _ _ wa_name (charsSendable_valid h)

/-! ## The response -/

variable {k : CredentialKind}

/-- The API form is not sent anywhere else: it has no location, so
`withReturn` leaves it as it is. -/
theorem withReturn_api (r : CredentialRefusal k) (method : Method) (target : String) :
    withReturn r.api method target = r.api := by
  simp [withReturn, CredentialRefusal.api]

theorem CredentialFault.status_final (f : CredentialFault) :
    Rfc9110.StatusCode.isFinal (Envelope.statusCode f.status) = true := by
  cases f <;> decide

theorem CredentialFault.status_generatesContent (f : CredentialFault) :
    Rfc9110.StatusCode.mayGenerateContent (Envelope.statusCode f.status) = true := by
  cases f <;> decide

/-- **What the dispatcher sends for a credential refusal, exactly**: the
fault's status, one `WWW-Authenticate` carrying the refusal's challenges, the
body as JSON, under `Envelope.plain`'s security (its `X-Frame-Options`,
`Content-Security-Policy` and `nosniff`, rendered by `WireResponse.lines`) —
for every refusal and every request target. Never the dispatcher's own `500`. -/
theorem credential_response (r : CredentialRefusal k) (method : Method) (target : String) :
    envelopeResponse (errorResult (withReturn r.api method target)) =
      { status := r.fault.status
      , fields := [(wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render (r.challenge :: r.more))]
      , content := .bytes .json (jsonText r.body)
      , security := Envelope.plain.security } := by
  rw [withReturn_api]
  have hreq : (errorResult r.api).envelope.requestedStatus = r.fault.status := rfl
  have hws : (errorResult r.api).envelope.wireStatus = r.fault.status := by
    rw [wireStatus_preserves _ (by rw [hreq]; exact r.fault.status_final), hreq]
  have hgc : (errorResult r.api).envelope.generatesContent = true := by
    unfold Envelope.generatesContent; rw [hws]; exact r.fault.status_generatesContent
  have hplan : (errorResult r.api).envelope.bodyPlan (jsonText r.body) = .bytes .json (jsonText r.body) := by
    unfold Envelope.bodyPlan
    rw [hgc]
    simp [errorResult, CredentialRefusal.api]
  have hoh : (errorResult r.api).envelope.otherHeaders
      = [(wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render (r.challenge :: r.more))] := by
    simp [Envelope.otherHeaders, errorResult, CredentialRefusal.api, Envelope.challengeHeaders,
      safeHeaders]
  have htf : (errorResult r.api).envelope.typedFields (.bytes .json (jsonText r.body)) = [] := by
    simp [Envelope.typedFields, Envelope.cacheControlFields, errorResult, CredentialRefusal.api,
      BodyPlan.isStream]
  have hall : ((errorResult r.api).envelope.wireFields (jsonText r.body)).all fieldExact = true := by
    rw [List.all_eq_true]
    intro f hf
    unfold Envelope.wireFields responseHeaders at hf
    rw [hplan, htf, hoh] at hf
    simp only [List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | hs) | rfl
    · exact challengeLine_exact r.sendable
    · exact CspTheory.ResponseSecurity.lines_exact _ f hs
    · show fieldExact (contentTypeFieldName.value, Rfc9110.MediaType.json.render) = true
      kernel_decide
  unfold envelopeResponse
  rw [show (errorResult r.api).body = (jsonText r.body) from rfl]
  rw [Envelope.response_lines _ _ (by simp [Envelope.statusRefused, hreq, r.fault.status_final])
    (typedFields_never_refused _ _ rfl) rfl rfl hall, hws, hplan, htf, hoh]
  rfl

/-- **rfc9110-11.4-1 on the wire: a missing credential is a `401` with a
challenge that fits the read** — the dispatcher's own output for every
credential refusal a required credential read can carry
(`Read.credential_refusal`), at every request target. -/
theorem missing_credential_wire (r : CredentialRefusal k) (h : r.fault = .missing) (method : Method) (target : String) :
    let w := envelopeResponse (errorResult (withReturn r.api method target))
    w.status = .unauthorized ∧
      (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render (r.challenge :: r.more)) ∈ w.lines ∧
      k.fits r.challenge = true := by
  intro w
  refine ⟨?_, ?_, r.fits⟩
  · show (envelopeResponse _).status = _
    rw [credential_response, h]; rfl
  · show _ ∈ (envelopeResponse _).lines
    rw [credential_response]; simp [WireResponse.lines]

/-- **The table on the wire**: every credential refusal is sent with its
fault's status — `401`, `400`, `401`, `403` — and the challenge. -/
theorem credential_wire_status (r : CredentialRefusal k) (method : Method) (target : String) :
    (envelopeResponse (errorResult (withReturn r.api method target))).status = r.fault.status ∧
      (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render (r.challenge :: r.more))
        ∈ (envelopeResponse (errorResult (withReturn r.api method target))).lines := by
  rw [credential_response]; simp [WireResponse.lines]

/-! ## The `Spec` -/

/-- The property, over planners from a credential refusal to the refusal the
dispatcher sends: a missing credential goes out `401`, with a
`WWW-Authenticate` line. Stated over `envelopeResponse ∘ errorResult`, the
dispatcher's own output. -/
def MissingIs401 (plan : CredentialRefusal .cookie → HttpErrorResponse) : Prop :=
  ∀ r : CredentialRefusal .cookie, r.fault = .missing →
    let w := envelopeResponse (errorResult (plan r))
    w.status = .unauthorized ∧ ∃ v, (wwwAuthenticateHeader, v) ∈ w.lines

/-- A sample missing session. -/
def sampleMissing : CredentialRefusal .cookie :=
  { fault := .missing, challenge := challenge cookieChallengeScheme "session", body := .null }

/-- **The plausible wrong planner**: "you may not have this", a `403` — what
`Refusal` admitted for a missing credential until 2026-11-11, and the answer a
developer reaches for when they think of the page as forbidden rather than as
needing a sign-in. No challenge, so a client cannot tell how to authenticate. -/
def forbiddenPlanner (r : CredentialRefusal .cookie) : HttpErrorResponse :=
  { status := .forbidden, body := r.body }

/-- …and the other: `Refusal.badRequest`'s `400`, which `test/UndeclaredRead`
itself used for a missing session until 2026-11-11. -/
def badRequestPlanner (r : CredentialRefusal .cookie) : HttpErrorResponse :=
  { status := .badRequest, body := r.body }

private theorem planner_status (s : Status) (hs : s ≠ .unauthorized)
    (hf : Rfc9110.StatusCode.isFinal (Envelope.statusCode s) = true) (body : Rfc8259.JsonValue) :
    (envelopeResponse (errorResult { status := s, body, challenged := fun h => absurd h hs })).status
      ≠ .unauthorized := by
  unfold envelopeResponse
  have hreq : (errorResult { status := s, body, challenged := fun h => absurd h hs }).envelope.requestedStatus
      = s := rfl
  have hws : (errorResult { status := s, body, challenged := fun h => absurd h hs }).envelope.wireStatus
      = s := by
    rw [wireStatus_preserves _ (by rw [hreq]; exact hf), hreq]
  simp only [Envelope.response]
  repeat' split
  all_goals first | (simp [WireResponse.text]; done) | (rw [hws]; exact hs)

theorem forbiddenIsRejected : ¬ MissingIs401 forbiddenPlanner := by
  intro h
  exact planner_status .forbidden (by intro h; cases h) (by decide) _ (h sampleMissing rfl).1

theorem badRequestIsRejected : ¬ MissingIs401 badRequestPlanner := by
  intro h
  exact planner_status .badRequest (by intro h; cases h) (by decide) _ (h sampleMissing rfl).1

/-- **rfc9110-11.4-1, with teeth.** The implementation is the dispatcher's
own path — `CredentialRefusal.api`, then `withReturn` (as `handleAdmitted`
applies it) — and the counter answers a missing credential `403`. -/
def credentialSpec : Formality.Spec (CredentialRefusal .cookie → HttpErrorResponse) where
  prop := MissingIs401
  impl := fun r => withReturn r.api .get ""
  satisfies := fun r h => by
    obtain ⟨h1, h2, _⟩ := missing_credential_wire r h .get ""
    exact ⟨h1, _, h2⟩
  counter := forbiddenPlanner
  rejects := forbiddenIsRejected

end Ndugueo
