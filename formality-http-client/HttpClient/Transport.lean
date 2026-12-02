-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Wire
public import HttpClient.Exchange

public section
@[expose] section

/-!
# `HttpClient.Transport` — the seam, the request policy, and `send`

A **transport** is one exchange for a prepared `Wire`, in some monad:
`Transport M := Wire → M Outcome`. Clients are written against `Transport M`
for any `M`, and there are three:

* **live** (`HttpClient.Live`): `IO`, formality-tls — dial the endpoint's
  `DialPlan`, then run the exchange program with `Effects.Program.interp`;
* **scripted** (`scripted`, here): pure — the same exchange program run with
  `Effects.Program.run` against `scriptModel`, a peer as a function of the
  bytes it received;
* **recording** (`Recording.wrap`): any transport, with every wire it is
  given appended to a log — what makes "how many requests were sent" part of
  the result, so a theorem can count them (`send_calls`).

Live and scripted are both `Transport.ofDialer`: render the wire with the one
builder, hand the dialer **the exchange program for exactly those bytes**
(`ofDialer_program`), and classify what came back. So the `HttpClient.Exchange`
theorems are about every transport, and a transport differs from another only
in how it dials and how it answers the connection operations — which is what
the differential harness compares.

## The request policy

* **No automatic redirects.** `send` makes one exchange. A 3xx is
  `Reply.redirect` with its `Location` resolved against the request's URL
  (RFC 9110 §10.2.2, RFC 3986 §5.2) and parsed as an `Endpoint .peer` — so a
  follow-up the caller makes is https, dialled through the SSRF vet, and its
  credential re-derived (`Wire.retarget`, `redirectSpec`).
* **Bounds required**: `Request.limits` (`HttpClient.Limits`); the parsed body
  is also held to `maxBodyBytes`.
* **No automatic retry, except a request of which no byte was written — and
  that once.** RFC 9110 §9.2.2: a client "SHOULD NOT automatically retry a
  request with a non-idempotent method unless it has some means to know that
  the request semantics are actually idempotent, regardless of the method, or
  some means to detect that the original request was never applied", and
  "SHOULD NOT automatically retry a failed automatic retry". A dial that never
  connected applied nothing. `retrySpec`; `send_calls` counts.
* **A certificate failure is never retried, and is its own failure class.**
  RFC 9110 §4.3.4: "If the certificate is not valid for the target URI's
  origin, a user agent MUST either obtain confirmation from the user before
  proceeding … or terminate the connection with a bad certificate error.
  Automated clients MUST log the error to an appropriate audit log (if
  available) and SHOULD terminate the connection". The connection is never
  established (formality-tls fails the handshake); the failure is
  `DialFailure.certificate` with formality-tls's typed `Tls.CertFailure`,
  `sendOnce` does not dial again (`certificateSpec`, whose counter is the
  retry-every-`notSent` rule this module had until 2026-11-10), and a caller
  receives `Failure.untrusted` — the value an audit log records. This client
  has no audit log of its own ("if available"): logging is the caller's, and
  now possible, because the failure is no longer a string beside a refused TCP
  connection.

* **An address refusal is never retried either, and is its own class.** A
  peer's URL whose name resolved to an address the client's `AddressPolicy`
  forbids (`Fetch.vet`, the SSRF table) is `DialFailure.address`; until
  2026-11-10 it was retryable, so `sendOnce` resolved the name again and
  vetted again. Harmless — every attempt is vetted and only vetted addresses
  are dialled — but the rule was unstated, and it was the wrong one: under
  the same resolver, within the same call, the answer is not transient, and a
  name that resolves inward is the URL's author pointing this client at the
  inside of its network. A second resolution is a second chance for a
  rebinding resolver that alternates its answers, and a success on it turns
  the security signal into an intermittent fault nobody sees. So it is not
  retried (`addressSpec`, whose counter `retryUnlessCertificate` is this
  module's `sendOnce` from the certificate change until this one), and a
  caller receives `Failure.forbidden` — record it, like `untrusted`; never
  retry it with a laxer policy. A caller that knows its resolver's answer
  changed (a DNS fix deployed) makes a new request; that is a decision, not a
  retry.

TheoDD-comment-required: regression theorem added — `retrySpec` (counter:
`retryOnFailure`, which double-submits a POST whose first copy arrived) and
`send_calls`; mutation-checked by retrying `failed` in `sendOnce`
(`sendOnce_noUnsafeRetry` fails).

TheoDD-comment-required: regression theorem added — `certificateSpec`
(counter: `retryNotSent`, this module's `sendOnce` before 2026-11-10, which
dialled an untrusted peer twice) and `reply_certificate`; mutation-checked by
making `DialFailure.retryable` true for `certificate`
(`sendOnce_certificateOnce` fails).

TheoDD-comment-required: regression theorem added — `addressSpec` (counter:
`retryUnlessCertificate`, which resolved and vetted a refused peer name
twice) and `reply_address`; mutation-checked by making
`DialFailure.retryable` true for `address` (`sendOnce_addressOnce` fails).
-/

namespace HttpClient

/-- Why nothing was sent: no connection was made, so no byte was written. -/
inductive DialFailure where
  /-- The name did not resolve. -/
  | resolve (why : String)
  /-- `Fetch.vet` refused an address a peer's URL resolved to (SSRF), or the
  name resolved to no address. Nothing was dialled. Never retried. -/
  | address (r : Fetch.AddressRefusal)
  /-- No connection was established (refused, unreachable, a handshake that
  failed for a reason other than the certificate). -/
  | connect (why : String)
  /-- **The peer's certificate was refused** (or there was no trust store to
  check it against): the server is not, as far as can be told, the one the
  URL names. Nothing was written. Never retried. -/
  | certificate (f : Tls.CertFailure)
  deriving Repr

def DialFailure.toString : DialFailure → String
  | .resolve w => s!"could not resolve: {w}"
  | .address r => s!"refused to dial {r.address}: {r.block}"
  | .connect w => s!"could not connect: {w}"
  | .certificate f => s!"the peer's certificate was refused: {f}"

/-- **Whether dialling again could change the answer, and should.** A
resolution that failed or a connection that was refused can come out
differently the second time. Two refusals cannot, and asking again only gives
the party that caused them a second chance: a certificate the handshake
refused, and an address the policy forbids — the same resolver, a moment
later, is not a different answer, and if it is, the resolver is the attacker
(DNS rebinding) and the first answer was the signal. -/
def DialFailure.retryable : DialFailure → Bool
  | .certificate _ | .address _ => false
  | .resolve _ | .connect _ => true

/-- formality-tls's error, as a dial failure: a certificate failure stays
typed; a resolution failure stays a resolution failure; the rest did not
connect. The one translation, used by every TLS plan (`HttpClient.Live.dial`). -/
def DialFailure.ofTls : Tls.TlsError → DialFailure
  | .certificate f => .certificate f
  | .resolve m => .resolve m
  | e => .connect (ToString.toString e)

theorem DialFailure.ofTls_certificate (f : Tls.CertFailure) :
    DialFailure.ofTls (.certificate f) = .certificate f := rfl

instance : ToString DialFailure := ⟨DialFailure.toString⟩

/-- What one exchange came to. -/
inductive Outcome where
  /-- The request was refused before rendering finished (`Draft.render`: the
  builder, or the head bound); nothing was dialled. -/
  | refused (r : Refusal)
  /-- No connection: no byte of the request was written. -/
  | notSent (f : DialFailure)
  /-- The connection failed after the write began: the request may have been
  applied. -/
  | failed (e : ConnError)
  /-- The response bytes, within the bound. -/
  | received (raw : ByteArray)

/-- **The seam.** -/
abbrev Transport (M : Type → Type) := Wire → M Outcome

/-! ## Every transport runs the exchange program -/

/-- What a dialer returns: no connection, or the program's result on one. -/
abbrev Dialed := Except DialFailure (Except ConnError ByteArray)

/-- How a transport dials and runs a connection program. -/
abbrev Dialer (M : Type → Type) :=
  Endpoint.DialPlan → Limits → ConnProgram (Except ConnError ByteArray) → M Dialed

/-- A transport from a dialer: render with the one builder (refusal: nothing
dialled), dial the endpoint's plan, run the exchange for exactly the rendered
bytes. -/
def Transport.ofDialer {M : Type → Type} [Monad M] (pa : Fetch.AddressPolicy) (dial : Dialer M) :
    Transport M := fun w =>
  match w.draft.render with
  | .error r => pure (.refused r)
  | .ok bytes => do
    match ← dial (w.draft.endpoint.dialPlan pa) w.draft.request.limits
        (exchange bytes w.draft.request.limits) with
    | .error f => pure (.notSent f)
    | .ok (.error e) => pure (.failed e)
    | .ok (.ok raw) => pure (.received raw)

/-- **The dialer is handed the exchange program for the rendered bytes, and
the endpoint's plan**, and nothing else: a transport built this way cannot
send other bytes, more requests, or dial elsewhere without changing this
equation. -/
theorem ofDialer_program {M : Type → Type} [Monad M] (pa : Fetch.AddressPolicy) (dial : Dialer M)
    (w : Wire) (bytes : ByteArray) (h : w.draft.render = .ok bytes) :
    Transport.ofDialer pa dial w = (do
      match ← dial (w.draft.endpoint.dialPlan pa) w.draft.request.limits
        (exchange bytes w.draft.request.limits) with
      | .error f => pure (.notSent f)
      | .ok (.error e) => pure (.failed e)
      | .ok (.ok raw) => pure (.received raw)) := by
  simp only [Transport.ofDialer, h]

/-! ## The scripted transport: a peer as a function of what it received -/

/-- A scripted peer. -/
structure Script where
  /-- Whether the dial connects. -/
  dial : Except DialFailure Unit := .ok ()
  /-- What the write reports. -/
  write : Except ConnError Unit := .ok ()
  /-- The response, as a function of the bytes the peer received. -/
  respond : ByteArray → Except ConnError ByteArray

/-- The scripted connection's state: what the peer received, and whether the
client closed. -/
structure ScriptState where
  received : ByteArray := .empty
  closed : Bool := false

/-- A read within the bound: the whole response, or `tooLarge` — the verdict
the live reader's chunked loop reaches on the same bytes (`Limits.step`). -/
def boundedRead (l : Limits) (r : ByteArray) : Except ConnError ByteArray :=
  if l.wireBytes < r.size then .error (.tooLarge l.wireBytes) else .ok r

/-- **The scripted connection, as an `Effects.Model`**: the specification the
live handler is differentially tested against. -/
def scriptModel (s : Script) : Effects.Model connSig where
  State := ScriptState
  step o st := match o with
    | .write b => (s.write, { st with received := st.received ++ b })
    | .readAll l => ((s.respond st.received).bind (boundedRead l), st)
    | .close => ((), { st with closed := true })

/-- The scripted dialer: the script's dial verdict, then `Effects.Program.run`
of the program against the model. -/
def scriptDialer (s : Script) : Dialer Id := fun _ _ prog =>
  match s.dial with
  | .error f => .error f
  | .ok () => .ok (prog.run (scriptModel s) {}).1

/-- **The scripted transport.** -/
def scripted (pa : Fetch.AddressPolicy) (s : Script) : Transport Id :=
  Transport.ofDialer pa (scriptDialer s)

/-- What the scripted peer received for a request: the rendered bytes, and
nothing else (the program writes once). -/
def scriptedReceived (s : Script) (bytes : ByteArray) (l : Limits) : ByteArray :=
  ((exchange bytes l).run (scriptModel s) {}).2.received

theorem scriptedReceived_eq (s : Script) (bytes : ByteArray) (l : Limits) :
    scriptedReceived s bytes l = bytes := by
  unfold scriptedReceived
  cases hw : s.write with
  | error e => simp [exchange, Effects.Program.run_op, Effects.Program.run_done, scriptModel, hw]
  | ok u => cases u; simp [exchange, Effects.Program.run_op, Effects.Program.run_done, scriptModel, hw]

/-! ## The recording transport -/

/-- Record every wire a transport is given, in order. -/
def Recording.wrap {M : Type → Type} [Monad M] (t : Transport M) : Transport (StateT (List Wire) M) :=
  fun w => do modify (· ++ [w]); StateT.lift (t w)

/-! ## Sending: at most one retry, and only of a request never sent -/

/-- A client step: given a transport, send `w` and report the outcome. -/
abbrev Sender := ∀ {M : Type → Type} [Monad M], Transport M → Wire → M Outcome

/-- **The client's exchange**: once; again only if nothing was sent and asking
again could change the answer (`DialFailure.retryable`), and then not again. -/
def sendOnce : Sender := fun t w => do
  match ← t w with
  | .notSent f => if f.retryable then t w else pure (.notSent f)
  | o => pure o

/-- A transport that answers from a list (the last answer repeats) and records
every wire it is given. -/
def replay (os : List Outcome) (last : Outcome) : Transport (StateM (List Wire)) := fun w => do
  let log ← get
  set (log ++ [w])
  pure (os.getD log.length last)

/-- **How many exchanges `sendOnce` makes**: two exactly when the first was
never sent for a retryable reason, otherwise one — whatever the outcomes
are. -/
theorem send_calls (w : Wire) (o₁ o₂ : Outcome) :
    ((sendOnce (replay [o₁, o₂] o₂) w).run []).2.length =
      match o₁ with
      | .notSent f => if f.retryable then 2 else 1
      | _ => 1 := by
  cases o₁ with
  | notSent f => cases f <;> rfl
  | _ => rfl

/-- A transport that fails after writing, and records every wire it is given. -/
def failingRecorder : Transport (StateM (List Wire)) := fun w => do
  modify (· ++ [w]); pure (.failed (.io "connection reset after the request was written"))

/-- The property: a non-idempotent request that failed after sending is sent
exactly once. Stated against the recorder, so a sender that retries records
two wires — the call count is part of the result. -/
def NoUnsafeRetry (s : Sender) : Prop :=
  ∀ w : Wire, w.draft.request.method.isIdempotent = false →
    ((s failingRecorder w).run []).2.length = 1

theorem sendOnce_noUnsafeRetry : NoUnsafeRetry sendOnce := fun _ _ => rfl

/-- **The plausible wrong client**: retry once on any failure, the way a
"resilient" wrapper does — which double-submits a POST whose first copy
arrived. -/
def retryOnFailure : Sender := fun t w => do
  match ← t w with
  | .received raw => pure (.received raw)
  | .refused r => pure (.refused r)
  | _ => t w

namespace RetryExample

def post : Request :=
  { method := .post, body := some .empty, limits := .tokenEndpoint, noCredential := by simp }

def wire : Wire := ⟨⟨.operator, .https { value := "as.example" } 443 ⟨"/token", by decide⟩, post, none⟩,
  fun _ h => by cases h⟩

end RetryExample

/-- **`Formality.Spec`: no automatic retry of a request that may have been
applied.** -/
def retrySpec : Formality.Spec Sender where
  prop := NoUnsafeRetry
  impl := sendOnce
  satisfies := sendOnce_noUnsafeRetry
  counter := retryOnFailure
  rejects := by
    intro h
    have := h RetryExample.wire rfl
    revert this
    decide

/-! ## A certificate failure is never retried -/

/-- A transport whose every dial is refused on the certificate, recording
every wire it is given. -/
def certRecorder (f : Tls.CertFailure) : Transport (StateM (List Wire)) := fun w => do
  modify (· ++ [w]); pure (.notSent (.certificate f))

/-- The property: a peer whose certificate is refused is dialled once. -/
def CertificateOnce (s : Sender) : Prop :=
  ∀ (w : Wire) (f : Tls.CertFailure), ((s (certRecorder f) w).run []).2.length = 1

theorem sendOnce_certificateOnce : CertificateOnce sendOnce := fun _ _ => rfl

/-- **This module's `sendOnce` until 2026-11-10**: retry anything not sent —
which is right for a refused TCP connection and wrong for a certificate,
which was then a `connect` string indistinguishable from one. -/
def retryNotSent : Sender := fun t w => do
  match ← t w with
  | .notSent _ => t w
  | o => pure o

/-- **`Formality.Spec`: a refused certificate is not dialled again.** -/
def certificateSpec : Formality.Spec Sender where
  prop := CertificateOnce
  impl := sendOnce
  satisfies := sendOnce_certificateOnce
  counter := retryNotSent
  rejects := by
    intro h
    have := h RetryExample.wire (.rejected 18 "self-signed")
    revert this
    decide

/-! ## An address refusal is never retried -/

/-- A transport whose every dial is refused by the address vet, recording
every wire it is given. -/
def addressRecorder (r : Fetch.AddressRefusal) : Transport (StateM (List Wire)) := fun w => do
  modify (· ++ [w]); pure (.notSent (.address r))

/-- The property: a peer name the address policy refused is resolved and
vetted once. -/
def AddressOnce (s : Sender) : Prop :=
  ∀ (w : Wire) (r : Fetch.AddressRefusal), ((s (addressRecorder r) w).run []).2.length = 1

theorem sendOnce_addressOnce : AddressOnce sendOnce := fun _ _ => rfl

/-- **This module's `sendOnce` from 2026-11-10 until the address rule**: retry
anything not sent except a certificate —
which resolved a name the policy had refused, and vetted it again. -/
def retryUnlessCertificate : Sender := fun t w => do
  match ← t w with
  | .notSent (.certificate f) => pure (.notSent (.certificate f))
  | .notSent _ => t w
  | o => pure o

/-- **`Formality.Spec`: an address refusal is not retried.** The counter
re-resolves the refused name, and is rejected. -/
def addressSpec : Formality.Spec Sender where
  prop := AddressOnce
  impl := sendOnce
  satisfies := sendOnce_addressOnce
  counter := retryUnlessCertificate
  rejects := by
    intro h
    have := h RetryExample.wire ⟨"203.0.113.5", "special-use"⟩
    revert this
    decide

/-! ## The reply -/

/-- Why a request did not come back as a reply — classified by what a caller
does differently (the rule the outbound clients of this stack share). -/
inductive Failure where
  /-- Refused before sending: the request itself is wrong. Fix the caller. -/
  | refused (r : Refusal)
  /-- **The peer's identity could not be established** (RFC 9110 §4.3.4).
  Nothing was sent. A security event: record it in an audit log, do not
  retry, never retry without verification. -/
  | untrusted (f : Tls.CertFailure)
  /-- **A URL a peer chose resolved to an address the client's policy
  forbids** (`Fetch.vet`: loopback, private, link-local, …), or to none.
  Nothing was dialled. A security event, like `untrusted`: record it, do not
  retry, never retry under a laxer `AddressPolicy`. -/
  | forbidden (r : Fetch.AddressRefusal)
  /-- Nothing was sent, for a reason a later attempt may not meet: safe to
  retry, with backoff. Never a certificate failure or an address refusal
  (`reply_notSent`). -/
  | notSent (f : DialFailure)
  | failed (e : ConnError)
  /-- The bytes are not an HTTP/1.1 response (`Http.parseResponseBytes`). -/
  | malformed (why : String)
  /-- The framed body exceeds `maxBodyBytes`. -/
  | tooLarge (limit : Nat)

def Failure.toString : Failure → String
  | .refused r => s!"request refused before sending: {r}"
  | .untrusted f => s!"not sent, the peer's certificate was refused: {f}"
  | .forbidden r => s!"not sent, the URL resolved to an address this client does not dial: {r.address}: {r.block}"
  | .notSent f => s!"not sent: {f}"
  | .failed e => s!"failed after sending: {e}"
  | .malformed w => s!"malformed response: {w}"
  | .tooLarge n => s!"response body exceeded {n} bytes"

instance : ToString Failure := ⟨Failure.toString⟩

/-- A response, or a redirect this client did not follow. -/
inductive Reply where
  /-- A final response that is not a redirect. -/
  | response (r : Http.RawResponse)
  /-- A 3xx, not followed. Its `Location`, resolved against the request's URL
  and parsed **as a peer endpoint** — or why it is not one. -/
  | redirect (status : Nat) (location : Option (Except Endpoint.Error (Endpoint .peer)))

/-- `Location`, as a peer endpoint: resolved against `base` (RFC 9110
§10.2.2, RFC 3986 §5.2), then `Endpoint.parse .peer`. -/
def locationEndpoint (base : String) (loc : String) : Except Endpoint.Error (Endpoint .peer) :=
  match Rfc3986.resolveString? base loc with
  | some target => Endpoint.parse .peer target
  | none => .error (.peer .notUri)

/-- **The one classification of a response**, whoever parsed it — this
client's reader (`classify`) or a platform's `fetch` (`HttpClient.Declared`):
the body held to its bound (`none`: over it), a 3xx turned into an
unfollowed redirect, anything else the response. -/
def Reply.ofResponse (w : Wire) (r : Http.RawResponse) : Option Reply :=
  if w.draft.request.limits.maxBodyBytes < r.body.size then none
  else if 300 ≤ r.status ∧ r.status < 400 then
    some (.redirect r.status ((r.header? "location").map (locationEndpoint w.draft.endpoint.url)))
  else some (.response r)

/-- Classify response bytes: parsed by the one reader, then `Reply.ofResponse`. -/
def classify (w : Wire) (raw : ByteArray) : Except Failure Reply :=
  match Http.parseResponseBytes w.draft.request.method raw with
  | .error e => .error (.malformed (toString e))
  | .ok r =>
    match Reply.ofResponse w r with
    | none => .error (.tooLarge w.draft.request.limits.maxBodyBytes)
    | some rp => .ok rp

/-- What an outcome is, to a caller. -/
def Outcome.reply (w : Wire) : Outcome → Except Failure Reply
  | .refused r => .error (.refused r)
  | .notSent (.certificate f) => .error (.untrusted f)
  | .notSent (.address r) => .error (.forbidden r)
  | .notSent f => .error (.notSent f)
  | .failed e => .error (.failed e)
  | .received raw => classify w raw

/-- **A certificate failure reaches the caller as `untrusted`**, its own
class, carrying formality-tls's typed failure. -/
theorem reply_certificate (w : Wire) (f : Tls.CertFailure) :
    (Outcome.notSent (.certificate f)).reply w = .error (.untrusted f) := rfl

/-- **An address refusal reaches the caller as `forbidden`**, its own class. -/
theorem reply_address (w : Wire) (r : Fetch.AddressRefusal) :
    (Outcome.notSent (.address r)).reply w = .error (.forbidden r) := rfl

/-- **`Failure.notSent` is never a certificate failure or an address
refusal**: what a caller may retry is never an untrusted peer, and never a
name that resolved inward. -/
theorem reply_notSent (w : Wire) (o : Outcome) (f : DialFailure) (h : o.reply w = .error (.notSent f)) :
    f.retryable = true := by
  cases o with
  | notSent g =>
    cases g <;> simp only [Outcome.reply, Except.error.injEq, Failure.notSent.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  | received raw =>
    simp only [Outcome.reply, classify] at h
    split at h
    · cases h
    · split at h <;> cases h
  | _ => simp [Outcome.reply] at h

/-- **Send a prepared request**: one exchange (two only if the first was never
sent), no redirect followed, the response bounded. -/
def send {M : Type → Type} [Monad M] (t : Transport M) (w : Wire) : M (Except Failure Reply) := do
  pure ((← sendOnce t w).reply w)

/-- **A redirect is never followed**: `send` calls its transport once for a
request that was sent, whatever the reply — a 3xx included. -/
theorem send_one_call (w : Wire) (o₁ o₂ : Outcome) (h : ∀ f, o₁ ≠ .notSent f) :
    ((send (replay [o₁, o₂] o₂) w).run []).2.length = 1 := by
  cases o₁ with
  | notSent f => exact absurd rfl (h f)
  | _ => rfl

end HttpClient
