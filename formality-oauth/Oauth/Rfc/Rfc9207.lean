-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.SelfIdentifier
public import Oauth.Rfc.Rfc6749
public import Oauth.Rfc.Rfc9207Metadata
import Std.Data.DTreeMap.Internal.Operations

public section
@[expose] section

/-!
# RFC 9207 — the `iss` authorization-response parameter

The text is `spec/rfc9207-iss-parameter.txt`, fetched from
`https://www.rfc-editor.org/rfc/rfc9207.txt` on 2026-10-16 (SHA-256
`c9c17b98…09b705fd`, 447 lines). Quotes below are from it.

The mix-up attack (RFC 9207 §1, RFC 9700 §4.4): a client talking to several
authorization servers receives an authorization code at its redirect URI and
cannot tell which server issued it, so an attacker's AS can make the client
redeem an honest AS's code at the attacker's token endpoint. The defence is
for the AS to say who it is in the response (`iss`), and for the client to
compare that against the AS it **sent the request to**.

That is `Oauth.bindToExpected` again — the fourth standard to state it — with
the response's `iss` as the self-declared identifier and the issuer of the
pending request as the expected one. The plausible wrong version (comparing to
an issuer read from the response's own context) is `bindingSpec`'s counter.

## The rules, clause by clause

| clause | the text | here |
|---|---|---|
| §2.4 ¶1 | "Clients … MUST extract the value of the iss parameter from authorization responses they receive if the parameter is present. Clients MUST then decode the value … and compare the result to the issuer identifier of the authorization server where the authorization request was sent to. This comparison MUST use simple string comparison … If the value does not match … clients MUST reject the authorization response and MUST NOT proceed with the authorization grant." | `attributeResponse` (the response's `state` to its request, then `checkIssParam` → `Oauth.bindToExpected` against that request's issuer); `readAttributed_ok`, `checkIssParam_ok`, `checkIssParam_foreign`. The *expected* issuer is the request's, never read from the response. A repeated `iss` is `readCallback`'s refusal (RFC 6749 §3.1). |
| §2.4 ¶1 | "For error responses, clients MUST NOT assume that the error originates from the intended authorization server." | An error response passes the same `attributeResponse` gate as a success (`readAttributed_failure`); `attributionSpec`'s counter reads the error first. |
| §2.4 ¶3 | "Clients MUST reject authorization responses without the iss parameter from authorization servers that do support the parameter according to the client's configuration." | `checkIssParam`'s `advertised` argument — `PendingLogin.issParameterRequired`, retained per request as the same paragraph requires ("MUST retain state about whether each authorization server supports the iss parameter"). |
| §2.4 ¶3 | "Clients SHOULD discard authorization responses with the iss parameter from authorization servers that do not indicate their support … Local policy or configuration can determine whether to accept such responses." | **Accepted when it matches** — local policy, `checkIssParam_unadvertised_match` (a declared decision). A correct `iss` from a server that did not advertise is still the right server, and refusing it would refuse a conforming peer. A *wrong* `iss` is refused whatever was advertised. |
| §2.4 ¶3 | "In general, clients that support this specification MAY accept authorization responses that do not contain the iss parameter" | Taken for a server that never promised `iss`: `checkIssParam_absent`; refused from one that did, `checkIssParam_missing`. |
| §3 | "`authorization_response_iss_parameter_supported` … If omitted, the default value is false." | `issParameterSupported`, the reader of that member; `OAuthConfig.issParameterSupported` defaults to `false` for the same reason. |
| §4 | "Clients … MUST NOT allow multiple authorization servers to use the same issuer identifier … the client MUST ensure that the accepted iss values are unique for each authorization server." | A property of the client's provider registry, so not here: a registry refuses an issuer two configured providers share. |
| §4 | "if a client receives an authorization response that contains multiple issuer identifiers, the client MUST reject the response if these issuer identifiers do not match." | Follows in the sign-in layer's hybrid leg: the front-channel ID token is validated against the same recorded issuer the `iss` parameter was compared to, so both pass only by being equal. |

RFC 6749 §3.1 adds the duplicate rule: "Request and response parameters MUST
NOT be included more than once." A repeated `iss` is refused by
`Oauth.readCallback` rather than resolved, as a repeated `code` is: two values
are two claims, and picking one is picking which attacker to believe.

## What this module does not establish

That the response's `iss` is *authentic*. §4: "The issuer identifier contained
in the authorization response is not cryptographically protected against
tampering", and the RFC argues why that suffices against mix-up (an attacker
who can tamper with the response already holds the code). What this module
establishes is the comparison. What makes the comparison mean anything is that
the expected value comes from the per-request, signed record and not from the
response — the sign-in layer's callback plan.
-/

namespace Oauth

open Jose (JsonValue)

/-- Why an authorization response's `iss` was refused. -/
inductive IssParamError where
  | mismatch (m : IdentifierMismatch)
  /-- The AS advertises the parameter and the response omitted it. -/
  | missing
  /-- The response carried `iss` more than once (RFC 6749 §3.1). -/
  | repeated
  deriving Repr, DecidableEq

/-- Check a response's `iss` against the issuer the request was sent to.

`expected` is an `Oauth.Issuer`: the
request's issuer, which is a value that cannot be arbitrary text — so
there is no caller that asks whether a response names something that is not an
issuer identifier. `iss` is the **wire value** and stays a `String`: RFC 9207
§2.4 compares it "using simple string comparison", and a value that is not an
issuer's spelling matches no issuer (`bindToExpected`), which is the refusal
§2.4 asks for. -/
def checkIssParam (expected : Issuer) (advertised : Bool) (iss : Option String) :
    Except IssParamError Unit :=
  match iss with
  | none => if advertised then .error .missing else .ok ()
  | some i =>
    match bindToExpected id expected.toString i with
    | .ok _ => .ok ()
    | .error m => .error (.mismatch m)

/-- **§2.4 as a theorem**: an accepted response either names the expected issuer
or omits `iss` from an AS that never promised it. -/
theorem checkIssParam_ok {expected : Issuer} {adv : Bool} {iss : Option String}
    (h : checkIssParam expected adv iss = .ok ()) :
    iss = some expected.toString ∨ (iss = none ∧ adv = false) := by
  unfold checkIssParam at h
  cases iss with
  | none => cases adv <;> simp_all
  | some i =>
    simp only at h
    split at h
    · rename_i d hb
      left
      have := bindToExpected_ok hb
      rw [← this.1]; exact congrArg some this.2
    · cases h

/-- **The mix-up case**: a response naming any other issuer is refused,
whatever the AS advertised. Stated on its own so that `checkIssParam_ok` is not
satisfied by a checker that refuses everything. -/
theorem checkIssParam_foreign {expected : Issuer} {i : String} (adv : Bool)
    (hne : i ≠ expected.toString) :
    checkIssParam expected adv (some i) = .error (.mismatch ⟨expected.toString, i⟩) := by
  simp [checkIssParam, bindToExpected, hne]

/-! ## The local policy, as theorems (RFC 9207 §2.4 ¶3)

`checkIssParam_ok` permits both choices below; it does not require them, so a
checker that refused them would satisfy it too. Stated on their own so that
the choices are pinned, and a change to either is a deleted theorem rather
than a silent change of policy (a declared decision). -/

/-- **A matching `iss` from a server that did not advertise the parameter is
accepted** — §2.4's SHOULD "discard", declined as its next sentence permits
("Local policy or configuration can determine whether to accept such
responses"). A correct `iss` names the right server whatever the metadata said;
refusing it would refuse a conforming peer that sends the parameter without the
metadata member. The comparison still runs (`checkIssParam_foreign`, whatever
was advertised). -/
theorem checkIssParam_unadvertised_match (expected : Issuer) :
    checkIssParam expected false (some expected.toString) = .ok () := by
  simp [checkIssParam, bindToExpected]

/-- **A response without `iss` from a server that never promised it is
accepted** — §2.4's MAY, taken: "clients … MAY accept authorization responses
that do not contain the iss parameter". A statically configured provider
whose server does not advertise it is such a server. From one that did promise it, the same response is refused
(`checkIssParam_missing`). -/
theorem checkIssParam_absent (expected : Issuer) :
    checkIssParam expected false none = .ok () := rfl

/-- …and from a server that promised `iss`, its absence is refused (§2.4 ¶3
"MUST reject"). -/
theorem checkIssParam_missing (expected : Issuer) :
    checkIssParam expected true none = .error .missing := rfl

/-! ## §2.4 over a whole response: attributing it to a request

RFC 9207 §2.4 is about "authorization responses they receive" — successes and
errors alike (§2: "In authorization responses to the client, including error
responses"; MCP: "This validation applies equally to error responses - on
mismatch the client MUST NOT act on or display `error`, `error_description`,
or `error_uri`"). So a client may act on a response, or show it, only once it
knows which of its requests the response answers and that the response names
the server that request went to.

`attributeResponse` is that step, once, for both clients the stack provides. Its input
is `Oauth.readCallback`'s reading; its output is an `Attributed` certificate —
the pending request, the response, and proofs that the response's `state` is
the request's and its `iss` passed `checkIssParam` against the request's
issuer. Neither client has another way to reach a response's `code` or
`error`:

* the relying party (the sign-in layer's callback planner) finds the pending
  login by `state` in the request's signed cookie, and its provider-error
  outcome takes an `Attributed` failure, so an unattributed error is not a
  value it can construct;
* the resource client (`Oauth.PendingAuthorization.readResponse`) has one
  pending request, and finds it by comparing `state`.

The two clients could read in opposite orders: the resource client checked `iss` and `state` before `error`, and the
relying party reported an error before looking at either. And this module had
a third reader, `checkResponseIss` — read `iss` once, refuse a repeat, compare
— that no client called but three documents cited. It is deleted: its repeat
rule is `readCallback`'s (`iss` is in `callbackNames`), and its comparison is
the `issAccepted` field here.

TheoDD-comment-required: made unrepresentable — the relying party's
`Auth.Outcome.providerError` holds a `ProviderRefusal`, built only from an
`Attributed` failure, so an error
response whose `state` matched no pending login or whose `iss` failed RFC 9207
§2.4 has no inhabitant of the outcome that displays it; `attributionSpec`
(counter: `attributeErrorFirst`, the order the relying party used) and
`readAttributed_ok` state the reader's half. -/

/-- **What a client retained about one authorization request** that a
response must match: the `state` it sent, the issuer it sent the request to
(RFC 9700 §4.4.2: "clients MUST store, for each authorization request, the
issuer they sent the authorization request to"), and whether that issuer
promised `iss` (RFC 9207 §2.4: "MUST retain state about whether each
authorization server supports the iss parameter"). -/
structure RequestRecord where
  state : StateToken
  /-- The issuer the request was sent to, as a value: an `Oauth.Issuer`, so no record can hold text that is not an issuers'
  spelling and no comparison is a comparison of arbitrary strings. -/
  issuer : Issuer
  issRequired : Bool

/-- A client's per-request record, as what a response is checked against. The
relying party's `PendingLogin` and the resource client's
`PendingAuthorization` are the two instances. -/
class RetainsRequest (π : Type) where
  record : π → RequestRecord

/-- A bare record retains itself (tests, and a client whose record is nothing
more). -/
instance : RetainsRequest RequestRecord := ⟨id⟩

instance : RetainsRequest PendingLogin :=
  ⟨fun l => { state := l.state, issuer := l.issuer, issRequired := l.issParameterRequired }⟩

open RetainsRequest (record)

/-- **An authorization response attributed to the request it answers** — a
certificate, not a record. `stateMatches` and `issAccepted` are proofs, so no
`Attributed` exists for a response whose `state` is not its request's, or
whose `iss` names another server, repeats (`readCallback`), or is missing where
it was promised. What a client acts on — a code to redeem, an error to show —
is read from `params` of one of these. -/
structure Attributed (π : Type) [RetainsRequest π] where
  pending : π
  params : CallbackParams
  stateMatches : params.state = (record pending).state
  issAccepted : checkIssParam (record pending).issuer (record pending).issRequired params.iss = .ok ()

/-- Why a response could not be attributed. `ε` is the client's own reason a
`state` found no request (the relying party's: no or a bad pending cookie). -/
inductive AttributionError (ε : Type) where
  /-- Not a well-formed response (`readCallback`: repeats, no `state`, an
  `error` outside §A.7's set, bad percent-encoding). -/
  | unread (e : CallbackError)
  /-- No pending request has this `state`. -/
  | unknownState (e : ε)
  /-- The request found for this `state` is not one with this `state`. -/
  | stateMismatch
  /-- RFC 9207 §2.4: the response's `iss` is wrong, or missing where promised.
  Its `error`, if any, was not read. -/
  | iss (e : IssParamError)
  deriving Repr

/-- **Attribute a read response to a request**: find the request by the
response's `state`, check that it is that request's `state`, then RFC 9207
§2.4 against that request's issuer. Only then is the response — code or error
— returned, inside the certificate. -/
def attributeResponse {π ε : Type} [RetainsRequest π] (find : StateToken → Except ε π)
    (read : Except CallbackError CallbackParams) : Except (AttributionError ε) (Attributed π) :=
  match read with
  | .error e => .error (.unread e)
  | .ok params =>
    match find params.state with
    | .error e => .error (.unknownState e)
    | .ok p =>
      if hs : params.state = (record p).state then
        match hi : checkIssParam (record p).issuer (record p).issRequired params.iss with
        | .error e => .error (.iss e)
        | .ok () => .ok ⟨p, params, hs, hi⟩
      else .error .stateMismatch

/-- `attributeResponse` over the decoded pairs of a response: `readCallback`, then
`attributeResponse`. -/
def readAttributed {π ε : Type} [RetainsRequest π] (find : StateToken → Except ε π)
    (ps : List (String × String)) : Except (AttributionError ε) (Attributed π) :=
  attributeResponse find (readCallback ps)

/-- What `attributeResponse` returns is what it read and what `find` gave for its
`state`. -/
theorem attributeResponse_ok {π ε : Type} [RetainsRequest π] {find : StateToken → Except ε π}
    {read : Except CallbackError CallbackParams} {a : Attributed π}
    (h : attributeResponse find read = .ok a) :
    read = .ok a.params ∧ find a.params.state = .ok a.pending := by
  unfold attributeResponse at h
  split at h
  · cases h
  · rename_i params
    split at h
    · cases h
    · rename_i p hp
      split at h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, hp⟩
      · cases h

/-- **§2.4 over the response's own parameters**: an attributed response's
`state` — the first and only one — is its request's, and its `iss` passed the
comparison against its request's issuer; and its request is the one `find`
gave for that `state`. Stated over the pairs, not over the certificate's
`params`, so a reader that attributed a doctored reading would fail it. -/
theorem readAttributed_ok {π ε : Type} [RetainsRequest π] {find : StateToken → Except ε π}
    {ps : List (String × String)} {a : Attributed π} (h : readAttributed find ps = .ok a) :
    readCallback ps = .ok a.params
      ∧ find a.params.state = .ok a.pending
      ∧ lookupParam ps "state" = some (record a.pending).state.value
      ∧ checkIssParam (record a.pending).issuer (record a.pending).issRequired
          (lookupParam ps "iss") = .ok () := by
  have ⟨hr, hf⟩ := attributeResponse_ok (π := π) (find := find) (read := readCallback ps) h
  refine ⟨hr, hf, ?_, ?_⟩
  · rw [readCallback_state hr, a.stateMatches]
  · rw [← readCallback_iss hr]; exact a.issAccepted

/-- **An error response is attributed only by its own `state` and `iss`** —
the relying party's half of RFC 9207 §2.4's error-response rule, directly: an
attributed failure carries the response's `error`, and that response named its
request's `state` and passed its request's `iss` check. -/
theorem readAttributed_failure {π ε : Type} [RetainsRequest π] {find : StateToken → Except ε π}
    {ps : List (String × String)} {a : Attributed π} {r : ErrorResponse}
    (h : readAttributed find ps = .ok a) (hf : a.params = .failure r) :
    lookupParam ps "error" = some r.error.value
      ∧ lookupParam ps "state" = some (record a.pending).state.value
      ∧ checkIssParam (record a.pending).issuer (record a.pending).issRequired
          (lookupParam ps "iss") = .ok () := by
  have ⟨hr, _, hs, hi⟩ := readAttributed_ok h
  rw [hf] at hr
  exact ⟨readCallback_error hr, hs, hi⟩

/-- **A response naming another server is refused, error or not** —
whatever was advertised and whatever `find` returns. -/
theorem readAttributed_foreign {π ε : Type} [RetainsRequest π] {find : StateToken → Except ε π}
    {ps : List (String × String)} {i : String} (hiss : lookupParam ps "iss" = some i)
    (a : Attributed π) (hne : i ≠ (record a.pending).issuer.toString) :
    readAttributed find ps ≠ .ok a := by
  intro h
  have := (readAttributed_ok h).2.2.2
  rw [hiss, checkIssParam_foreign _ hne] at this
  cases this

/-! ### With teeth: the reader that looks at `error` first -/

/-- A response attributor, forgetting the certificate: what it returns is the
request and the response it would act on. The type the counter below can be
written in — under `Attributed` it cannot. -/
abbrev ResponseAttributor (π ε : Type) :=
  (StateToken → Except ε π) → List (String × String) → Except (AttributionError ε) (π × CallbackParams)

/-- **The property**: whatever an attributor returns to be acted on — code or
error — came in a response whose `state` is the request's and whose `iss`
passed RFC 9207 §2.4 against the request's issuer. -/
def AttributesBeforeActing {π ε : Type} [RetainsRequest π] (rd : ResponseAttributor π ε) : Prop :=
  ∀ find ps p params, rd find ps = .ok (p, params) →
    lookupParam ps "state" = some (record p).state.value ∧
      checkIssParam (record p).issuer (record p).issRequired (lookupParam ps "iss") = .ok ()

/-- `readAttributed`, forgetting the certificate. -/
def readAttributedPlain {π ε : Type} [RetainsRequest π] : ResponseAttributor π ε := fun find ps =>
  (readAttributed find ps).map fun a => (a.pending, a.params)

theorem readAttributedPlain_attributes {π ε : Type} [RetainsRequest π] :
    AttributesBeforeActing (readAttributedPlain (π := π) (ε := ε)) := by
  intro find ps p params h
  unfold readAttributedPlain at h
  cases ha : readAttributed find ps with
  | error e => rw [ha] at h; cases h
  | ok a =>
    rw [ha] at h
    cases h
    exact (readAttributed_ok ha).2.2

/-- **The plausible wrong attributor** — the relying party's order until
2026-11-11, and `Oauth.readErrorFirst` for a client that finds its request by
`state`: an error response is taken as soon as it is read ("an error is not a
credential, so why check who sent it?"), and `iss` is checked only on the
success path. That is how anyone with a link gets a client to display an error
of their choosing as the provider's. -/
def attributeErrorFirst {π ε : Type} [RetainsRequest π] : ResponseAttributor π ε := fun find ps =>
  match readCallback ps with
  | .ok (.failure r) =>
    match find r.state with
    | .ok p => .ok (p, .failure r)
    | .error e => .error (.unknownState e)
  | _ => readAttributedPlain find ps

/-- **RFC 9207 §2.4 for error responses, with teeth**, for any client whose
pending record is a `π`: `readAttributed` attributes before it acts, and the
error-first attributor does not — on an `access_denied` naming
`https://evil.example`, against any request `w` that was not sent there. -/
def attributionSpec (π ε : Type) [RetainsRequest π] (w : π)
    (hw : (record w).issuer ≠ Issuer.ofLiteral "https://evil.example") :
    Formality.Spec (ResponseAttributor π ε) where
  prop := AttributesBeforeActing
  impl := readAttributedPlain
  satisfies := readAttributedPlain_attributes
  counter := attributeErrorFirst
  rejects := by
    intro h
    let ps : List (String × String) :=
      [("error", "access_denied"), ("state", (record w).state.value), ("iss", "https://evil.example")]
    have hread : readCallback ps = .ok (.failure
        { error := ⟨"access_denied", by decide, by decide⟩, description := none
        , state := ⟨(record w).state.value⟩, iss := some "https://evil.example" }) := by
      simp (config := { decide := true }) [ps, readCallback, callbackNames, countParam, lookupParam,
        NqsText.parse?]
    have := h (fun _ => .ok w) ps w _ (by
      show attributeErrorFirst (fun _ => .ok w) ps = _
      simp only [attributeErrorFirst, hread]
      rfl)
    have hl : lookupParam ps "iss" = some "https://evil.example" := by
      simp (config := { decide := true }) [ps, lookupParam]
    have hne : "https://evil.example" ≠ (record w).issuer.toString := by
      intro he
      exact hw (Issuer.toString_injective (by simpa using he.symm))
    have hiss := this.2
    rw [hl, checkIssParam_foreign _ hne] at hiss
    cases hiss

/-! ## §3: the metadata member

`issParameterSupportedIn` and `issParameterSupported` live in
`Oauth.Rfc.Rfc9207Metadata` : the AS-metadata
reader (`Oauth.Rfc8414`) needs them and nothing else of this module, whose
closure reaches the relying party's flow (`Oauth.Rfc6749` → `Oauth.State` →
`Crypto.Random`). Every name unchanged; this module imports that one. -/

end Oauth
