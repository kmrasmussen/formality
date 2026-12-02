-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRsNdugueo.Guard
public import OauthOpenssl
public import Std.Sync.Mutex

public section
@[expose] section

/-!
# `Oauth.ResourceServer.DPoP` — a resource server that takes DPoP (RFC 9449 §7)

`Oauth.ResourceServer.verified` admits `Authorization: Bearer`. This module is the
guard for a route that takes **both** schemes: a bearer token that is bound to
nothing, or a DPoP-bound token with a proof under its key. The protocol decision is formality-oauth's
(`Oauth.DPoP.Resource`); here is what an Ndugueo route adds to it.

| RFC 9449 | rule | here |
|---|---|---|
| §7.1 | `Authorization: DPoP <token68>` | `AuthHeaders.Authorization.Credentials.dpop`, declared by `dualRead` |
| §4.3 step 1 | one `DPoP` field, never two | `dpopRead`, a declared singleton header: two lines are `repeated`, refused `invalid_request` (`presentedDual`) |
| §7.1 | a proof is checked for a bound token, under its key | `decideDual` over `Oauth.DPoP.DPoPAccess.verify` |
| §7.2 | a bound token presented as `Bearer` is refused | the bearer arm verifies with `VerifiedAccess.verifyPublishedBearer` |
| §7.1, §7.2 | both challenges; the error in the one for the scheme used | `DualChallenge` (Figures 17, 18, 19) |
| §4.3 step 9 | `htu` is the request's URI — the server's own | the target is the endpoint's origin and the ROUTE's path, at construction (`dpopRoute`); `Host` is reserved and unreadable by any route (`Ndugueo.reservedRequestHeaders`) |
| §4.3 step 8 | `htm` is the request's method | the ROUTE's method, the one the dispatcher matched |
| §11.1 | a proof is accepted once | `ReplayStore`: per process, in memory, behind a mutex, pruned at every record |

## Two stages, as introspection

Ndugueo's guard is pure, and a replay store is state. So, as
`Oauth.ResourceServer.Admission` under introspection:

* **The pure stage** (`guardDual`, in the route's guard): the structural
  refusals (no credential, a malformed or repeated `Authorization`, a `DPoP`
  token with no proof or two), the request's time, and — for `Bearer` — the
  whole decision: the bearer arm has no state.
* **The effectful stage** (`DualPending.establish`, at the top of the
  handler): for `DPoP`, `DPoPAccess.verify` under the store's mutex, with
  the log it holds; on acceptance the log becomes the certificate's
  `proof.after`. The check and the record are one critical section, so two
  requests carrying one proof cannot both be admitted by this process.

`decideDual` is the two composed, pure; its theorems are the admission's.
`establish` is `stepDual` run under the lock — that the IO wrapper runs it
is not statable (no property of a result can distinguish a run from a skip);
it is three lines.

Framework gap, stated as introspection's is: a `DPoP` request whose proof
will be refused gets its body decoded first (the IO stage runs after
`decodeInput`). Closing it needs an effectful guard stage in Ndugueo.
The route, its reads, the replay store and the time are Ndugueo's, and the
bearer arm runs the native check, so the module lives with the Ndugueo binding.
-/

open Lean Ndugueo Oauth Oauth.AccessToken Oauth.DPoP

/-! **This module's SHA-256 is the pure backend** (`Crypto.Sha256.Backend.pure`,
FIPS 180-4's definition), chosen locally because the protocol code it calls
now takes `[Crypto.Sha256.Backend]` and this package does not yet use the
interface. Not `.openssl`: OpenSSL's backend carries the axiom
`sha256_standard` as its proof, so every theorem stated here would rest on it
(measured: ~60 `#print axioms` pins elsewhere would rest on it too); the pure
backend's proof is `rfl`. The cost is speed — ~5 µs for a
32-byte message natively against ~0.6 µs — on
PKCE/`ath`/`jkt`/`at_hash`, never bulk data. Replacing this line with a
`[Crypto.Sha256.Backend]` binder, and the choice with the executable's, is
the migration this package has not had. -/
attribute [local instance] Crypto.Sha256.Backend.pure

namespace Oauth.ResourceServer

/-! ## The reads -/

/-- The `DPoP` request header (RFC 9449 §4.1). -/
def dpopFieldName : Std.Http.Header.Name := ⟨"dpop", by decide, by decide⟩

/-- **The `DPoP` header, declared** — a singleton (§4.3 step 1: "There is not
more than one DPoP HTTP request header field"), so a second line is
`repeated` and refused. Read as a string: the proof is a JWS in compact
serialization, parsed by `Oauth.DPoP.verifyProof` (`Jose.parseJwt`); a
`Read` constructor of its own would put RFC 9449 into Ndugueo, which stays
OAuth-free. -/
def dpopRead : Read :=
  Read.plainHeader dpopFieldName .singleton .optional
    (some "RFC 9449 DPoP proof: a JWT signed by the key the access token is bound to")

/-- **`Authorization`, under `Bearer` or `DPoP`** (RFC 6750 §2.1, RFC 9449
§7.1). Optional at the framework, so that its absence is answered with both
challenges (Figure 17), not Ndugueo's generic `401`. -/
def dualRead : Read := Read.auth [.bearer, .dpop] .optional

/-- The reads of a route that takes DPoP. -/
def dualReads : Reads := [dualRead, dpopRead]

theorem dualReads_auth : dualReads.declaresAuthorization = true := by decide
theorem dualReads_dpop : dualReads.declaresSingletonHeader dpopFieldName = true := by decide

/-! ## The challenges (§7.1, §7.2) -/

/-- **A refusal of a route taking both schemes**: a `Bearer` challenge and a
`DPoP` one (§7.2: "a protected resource … simultaneously supporting both the
DPoP and Bearer schemes"). -/
structure DualChallenge where
  bearer : BearerChallenge
  dpop : DPoPChallenge
  deriving DecidableEq, Repr

/-- `400` when either says `invalid_request` (RFC 6750 §3.1), `401`
otherwise. -/
def DualChallenge.status (c : DualChallenge) : Nat :=
  if c.bearer.status = 400 ∨ c.dpop.status = 400 then 400 else 401

/-- The challenges at this endpoint, with no error in either — the request
presented no credential (§7.2, Figure 17). -/
def Endpoint.dualPlain (e : Endpoint) (p : Policy) : DualChallenge :=
  ⟨e.challenge none none, { algs := p.algs, error := none, errorDescription := none }⟩

/-- **The mechanism was `Bearer`**: the error in the `Bearer` challenge
(Figure 18), `DPoP` offered without one. -/
def Endpoint.dualBearer (e : Endpoint) (p : Policy) (err : BearerError) (why : String) : DualChallenge :=
  ⟨e.challenge (some err) (some why), { algs := p.algs, error := none, errorDescription := none }⟩

/-- **The mechanism was `DPoP`**: the error in the `DPoP` challenge, `Bearer`
pointing at the metadata without one. -/
def Endpoint.dualDPoP (e : Endpoint) (p : Policy) (err : ChallengeError) (why : String) : DualChallenge :=
  ⟨e.challenge none none, { algs := p.algs, error := some err, errorDescription := some why }⟩

/-- **The mechanism is ambiguous** (Figure 19): both carry `invalid_request`. -/
def Endpoint.dualBoth (e : Endpoint) (p : Policy) (why : String) : DualChallenge :=
  ⟨e.challenge (some .invalidRequest) (some why),
   { algs := p.algs, error := some .invalidRequest, errorDescription := some why }⟩

/-- The HTTP response: the status, both challenges in `WWW-Authenticate`, an
RFC 6750-shaped body naming the error of whichever challenge carries one. -/
def dualResponse (c : DualChallenge) : HttpErrorResponse :=
  let code := match c.bearer.error, c.dpop.error with
    | some e, _ => e.wire
    | none, some e => e.wire
    | none, none => "unauthorized"
  let why := c.bearer.errorDescription <|> c.dpop.errorDescription
  { status := challengeStatus c.status
  , body := Ndugueo.strObj <| [("error", code)] ++ (match why with | some d => [("error_description", d)] | none => [])
  , challenges := [c.bearer.toChallenge, c.dpop.toChallenge] }

/-- A refusal decided after the pure guard, as a route's error type. -/
structure DualRefusal where
  challenge : DualChallenge

instance : ApiErrorLike DualRefusal where
  toHttpErrorResponse r := dualResponse r.challenge

instance {Err : Type} [ApiErrorLike Err] : ApiErrorLike (DualRefusal ⊕ Err) where
  toHttpErrorResponse
    | .inl r => ApiErrorLike.toHttpErrorResponse r
    | .inr e => ApiErrorLike.toHttpErrorResponse e

/-- **Every refusal carries both challenges**, `Bearer` first, rendered in
`WWW-Authenticate`. -/
theorem dualResponse_challenges (c : DualChallenge) :
    (dualResponse c).challenges = [c.bearer.toChallenge, c.dpop.toChallenge] := rfl

/-! ## The pure stage -/

/-- **What a request presented**, structurally: a bearer token, or a DPoP
token with exactly one proof. -/
inductive Presented where
  | bearer (t : AuthHeaders.Authorization.BearerToken)
  | dpop (t : AuthHeaders.Authorization.BearerToken) (proof : String)

/-- **The structural refusals** (RFC 6750 §3.1, RFC 9449 §4.3 step 1, §7.2):

* no credential, or a scheme the route does not take — both challenges, no
  error (Figure 17);
* a malformed or repeated `Authorization` — both `invalid_request`, `400`
  (Figure 19: which scheme was meant cannot be told);
* `DPoP` with no `DPoP` field, or two — `DPoP`'s `invalid_request`, `400`.

A `DPoP` field beside a `Bearer` credential is not read: the client chose
`Bearer`, and a bound token is refused there whatever else arrives. -/
def presentedDual (e : Endpoint) (p : Policy) :
    AuthHeaders.Authorization.Presentation → Single String → Except DualChallenge Presented
  | .present (.bearer t), _ => .ok (.bearer t)
  | .present (.dpop t), .one proof => .ok (.dpop t proof)
  | .present (.dpop _), .absent =>
    .error (e.dualDPoP p .invalidRequest "a DPoP-bound access token needs a DPoP proof (RFC 9449 §7.1)")
  | .present (.dpop _), .repeated _ =>
    .error (e.dualDPoP p .invalidRequest "more than one DPoP header field (RFC 9449 §4.3)")
  | .present (.dpop _), .malformed =>
    .error (e.dualDPoP p .invalidRequest "malformed DPoP header field")
  | .present (.basic _), _ | .undeclaredScheme _, _ | .absent, _ | .invalid .unsupportedScheme, _ =>
    .error (e.dualPlain p)
  | .invalid _, _ => .error (e.dualBoth p "malformed Authorization header")
  | .repeated _, _ => .error (e.dualBoth p "Authorization header sent more than once")

/-- **A caller admitted at a route taking both schemes.** -/
inductive DualCaller (x : Expected) (k : AsKeys x.issuer) (p : Policy) where
  /-- `Bearer`: a verified token bound to nothing (§7.2). -/
  | bearer (v : VerifiedAccess k.keys x) (unbound : v.claims.cnf = none)
  /-- `DPoP`: the token, its proof, and the binding (§7.1). -/
  | dpop (b : DPoPAccess k.keys x p)

/-- The access token's certificate, whichever scheme admitted it. -/
def DualCaller.access {x : Expected} {k : AsKeys x.issuer} {p : Policy} :
    DualCaller x k p → VerifiedAccess k.keys x
  | .bearer v _ => v
  | .dpop b => b.access

/-- **What the pure stage hands the handler**: a caller already admitted
(`Bearer`: no state), or a `DPoP` request whose proof is checked against the
replay store. The token string stays in the framework's code, as
introspection's `Pending.ask` holds it; the handler sees only `DualCaller`. -/
inductive DualPending (x : Expected) (k : AsKeys x.issuer) (p : Policy) where
  | done (c : DualCaller x k p)
  | prove (now : Nat) (tok proof : String)

/-- **The bearer arm** (RFC 6750 under RFC 9449 §7.2): the token verified
with the authorization server's keys, a bound token refused. -/
def bearerArm (x : Expected) (k : AsKeys x.issuer) (e : Endpoint) (p : Policy) (now : Nat)
    (t : AuthHeaders.Authorization.BearerToken) : Except DualChallenge (DualCaller x k p) :=
  match h : VerifiedAccess.verifyPublishedBearer x k t.value now with
  | .ok v => .ok (.bearer v (VerifiedAccess.verifyBearer_unbound h).1)
  | .error err => .error (e.dualBearer p .invalidToken err.describe)

/-- The bearer arm refuses exactly as the token check does. -/
theorem bearerArm_error {x : Expected} {k : AsKeys x.issuer} {e : Endpoint} {p : Policy} {now : Nat}
    {t : AuthHeaders.Authorization.BearerToken} {err : AccessTokenError}
    (h : VerifiedAccess.verifyPublishedBearer x k t.value now = .error err) :
    bearerArm x k e p now t = .error (e.dualBearer p .invalidToken err.describe) := by
  unfold bearerArm
  split
  · rename_i v hv; rw [h] at hv; cases hv
  · rename_i err' hv; rw [h] at hv; cases hv; rfl

/-- Why a presented token is refused when the request has no time. -/
def Presented.unstamped (e : Endpoint) (p : Policy) : Presented → DualChallenge
  | .bearer _ => e.dualBearer p .invalidToken noRequestTime
  | .dpop _ _ => e.dualDPoP p .invalidToken noRequestTime

/-- **The pure stage** at the request's time: the structural refusals, then
`Bearer` decided in full, `DPoP` handed on. With no reading of the clock, a
presented token is refused (`admitAt`'s rule). -/
def guardDual (x : Expected) (k : AsKeys x.issuer) (e : Endpoint) (p : Policy)
    (time? : Option RequestTime) (f : AuthHeaders.Authorization.Presentation) (h : Single String) :
    Except DualChallenge (DualPending x k p) :=
  match presentedDual e p f h with
  | .error c => .error c
  | .ok pr => match time?, pr with
    | none, pr => .error (pr.unstamped e p)
    | some t, .bearer tok => (bearerArm x k e p t.now tok).map .done
    | some t, .dpop tok proof => .ok (.prove t.now tok.value proof)

/-! ## The effectful stage, as a pure step -/

/-- The refusal of the `DPoP` arm, in the `DPoP` challenge (§7.1): the token
and the binding as `invalid_token` (Figure 16), the proof as
`invalid_dpop_proof`, a nonce as `use_dpop_nonce`. -/
def Endpoint.dpopRefusal (e : Endpoint) (p : Policy) (err : ResourceError) : DualChallenge :=
  e.dualDPoP p err.challengeError err.describe

/-- **The step the effectful stage runs** under the store's lock: the
pending request and the log, to the admission and the log to keep. A refusal
keeps the log as it was. -/
def stepDual (x : Expected) (k : AsKeys x.issuer) (e : Endpoint) (p : Policy) (method : String)
    (target : Rfc3986.AbsoluteUri) (log : ReplayLog) :
    DualPending x k p → Except DualChallenge (DualCaller x k p) × ReplayLog
  | .done c => (.ok c, log)
  | .prove now tok proof =>
    match DPoPAccess.verify k.keys x p method target now log tok proof with
    | .ok b => (.ok (.dpop b), b.proof.after)
    | .error err => (.error (e.dpopRefusal p err), log)

/-- **The whole admission, pure**: the guard's stage, then the step. -/
def decideDual (x : Expected) (k : AsKeys x.issuer) (e : Endpoint) (p : Policy) (method : String)
    (target : Rfc3986.AbsoluteUri) (log : ReplayLog) (time? : Option RequestTime)
    (f : AuthHeaders.Authorization.Presentation) (h : Single String) : Except DualChallenge (DualCaller x k p) × ReplayLog :=
  match guardDual x k e p time? f h with
  | .error c => (.error c, log)
  | .ok pending => stepDual x k e p method target log pending

/-! ## The theorems of the admission -/

section
variable {x : Expected} {k : AsKeys x.issuer} {e : Endpoint} {p : Policy} {method : String}
  {target : Rfc3986.AbsoluteUri} {log : ReplayLog} {time? : Option RequestTime}
  {f : AuthHeaders.Authorization.Presentation} {h : Single String}

/-- **Admission is exactly §7.1 or §7.2's bearer case.** Whatever
`decideDual` admits is, at the dispatcher's reading `t` for the request:

* a `Bearer` credential whose token verified, with the authorization
  server's keys, bound to nothing — and the log is untouched; or
* a `DPoP` credential with exactly one `DPoP` field, admitted by
  `DPoPAccess.verify` for the route's method and target — a certificate
  holding `VerifiedAccess`, `VerifiedDPoP` and `cnf.jkt = jkt` — and the
  log is the proof's `after`. -/
theorem decideDual_ok {c : DualCaller x k p} {log' : ReplayLog}
    (hd : decideDual x k e p method target log time? f h = (.ok c, log')) :
    ∃ t, time? = some t ∧
      ((∃ tok v hu, f = .present (.bearer tok) ∧
          VerifiedAccess.verifyPublishedBearer x k tok.value t.now = .ok v ∧ c = .bearer v hu ∧ log' = log) ∨
       (∃ tok proof b, f = .present (.dpop tok) ∧ h = .one proof ∧
          DPoPAccess.verify k.keys x p method target t.now log tok.value proof = .ok b ∧
          c = .dpop b ∧ log' = b.proof.after)) := by
  unfold decideDual at hd
  split at hd
  · cases hd
  · rename_i pending hg
    unfold guardDual at hg
    split at hg
    · cases hg
    · rename_i pr hp
      split at hg
      · cases hg
      · rename_i t tok
        refine ⟨t, rfl, Or.inl ?_⟩
        unfold presentedDual at hp
        split at hp <;> try cases hp
        rename_i tok' _
        unfold bearerArm at hg
        split at hg
        · rename_i v hv
          cases hg
          simp only [stepDual, Prod.mk.injEq, Except.ok.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          exact ⟨_, v, _, rfl, hv, rfl, rfl⟩
        · cases hg
      · rename_i t tok proof
        cases hg
        refine ⟨t, rfl, Or.inr ?_⟩
        unfold presentedDual at hp
        split at hp <;> try cases hp
        rename_i tok' proof'
        simp only [stepDual] at hd
        split at hd
        · rename_i b hb
          simp only [Prod.mk.injEq, Except.ok.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          exact ⟨_, _, b, rfl, rfl, hb, rfl, rfl⟩
        · simp at hd

/-- **A caller admitted as `Bearer` carries no binding** (§7.2), and one
admitted under `DPoP` is bound to its proof's key (§7.1) — by the
certificates' types. -/
theorem DualCaller.binding (c : DualCaller x k p) :
    (∃ v hu, c = .bearer v hu ∧ v.claims.cnf = none) ∨
      (∃ b, c = .dpop b ∧ b.access.claims.cnf = some b.proof.jkt) := by
  cases c with
  | bearer v hu => exact Or.inl ⟨v, hu, rfl, hu⟩
  | dpop b => exact Or.inr ⟨b, rfl, b.bound⟩

/-- **§7.2: a bound token presented as `Bearer` is refused**, at every
instant, whatever else the request carries, with the error in the `Bearer`
challenge. -/
theorem decideDual_bound_bearer {tok : AuthHeaders.Authorization.BearerToken} {t : RequestTime}
    (hb : VerifiedAccess.verifyPublishedBearer x k tok.value t.now = .error .boundToKey) :
    decideDual x k e p method target log (some t) (.present (.bearer tok)) h =
      (.error (e.dualBearer p .invalidToken AccessTokenError.boundToKey.describe), log) := by
  simp [decideDual, guardDual, presentedDual, bearerArm_error hb, Except.map]

/-- **§4.3 step 1: two `DPoP` fields are refused**, before any token is
verified, with `400 invalid_request` in the `DPoP` challenge. -/
theorem decideDual_repeated_proof {tok : AuthHeaders.Authorization.BearerToken} {n : Nat} :
    decideDual x k e p method target log time? (.present (.dpop tok)) (.repeated n) =
      (.error (e.dualDPoP p .invalidRequest "more than one DPoP header field (RFC 9449 §4.3)"), log) := by
  simp [decideDual, guardDual, presentedDual]

/-- **§7.1: a `DPoP` token without a proof is refused**, `400 invalid_request`. -/
theorem decideDual_missing_proof {tok : AuthHeaders.Authorization.BearerToken} :
    decideDual x k e p method target log time? (.present (.dpop tok)) .absent =
      (.error (e.dualDPoP p .invalidRequest "a DPoP-bound access token needs a DPoP proof (RFC 9449 §7.1)"), log) := by
  simp [decideDual, guardDual, presentedDual]

/-- **Figure 17: no credential, both challenges, no error.** -/
theorem decideDual_absent :
    decideDual x k e p method target log time? .absent h = (.error (e.dualPlain p), log) := by
  cases h <;> simp [decideDual, guardDual, presentedDual]

/-- **Figure 19: a repeated `Authorization` is ambiguous** — both
challenges carry `invalid_request`, `400`. -/
theorem decideDual_ambiguous {n : Nat} :
    decideDual x k e p method target log time? (.repeated n) h =
      (.error (e.dualBoth p "Authorization header sent more than once"), log) := by
  cases h <;> simp [decideDual, guardDual, presentedDual]

/-- **§7.2's which-challenge rule on the `DPoP` arm**: a refusal of a `DPoP`
request carries its error in the `DPoP` challenge, and the `Bearer` one
carries none (Figure 18's rule, the other way round). -/
theorem dpopRefusal_placement (err : ResourceError) :
    (e.dpopRefusal p err).bearer.error = none ∧ (e.dpopRefusal p err).dpop.error = some err.challengeError := ⟨rfl, rfl⟩

/-- **§7.1's `algs`, on every refusal**: the `DPoP` challenge names the
policy's algorithms, whatever was refused. -/
theorem decideDual_algs {c : DualChallenge} {log' : ReplayLog}
    (hd : decideDual x k e p method target log time? f h = (.error c, log')) : c.dpop.algs = p.algs := by
  unfold decideDual at hd
  split at hd
  · rename_i c' hg
    simp only [Prod.mk.injEq, Except.error.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    unfold guardDual at hg
    split at hg
    · rename_i c'' hp
      cases hg
      unfold presentedDual at hp
      split at hp <;> (try cases hp) <;>
        simp_all [Endpoint.dualDPoP, Endpoint.dualPlain, Endpoint.dualBoth]
    · rename_i pr _
      split at hg
      · cases hg
        cases pr <;> rfl
      · rename_i t tok
        unfold bearerArm at hg
        split at hg
        · cases hg
        · cases hg; rfl
      · cases hg
  · rename_i pending _
    cases pending with
    | done c' => simp [stepDual] at hd
    | prove now tok proof =>
      simp only [stepDual] at hd
      split at hd
      · simp at hd
      · simp only [Prod.mk.injEq, Except.error.injEq] at hd
        obtain ⟨rfl, -⟩ := hd
        rfl

/-- **A refusal never changes the log**, and the log changes only to record
the admitted proof. -/
theorem decideDual_log {r : Except DualChallenge (DualCaller x k p)} {log' : ReplayLog}
    (hd : decideDual x k e p method target log time? f h = (r, log')) :
    log' = log ∨ ∃ b, r = .ok (.dpop b) ∧ log' = b.proof.after := by
  unfold decideDual at hd
  split at hd
  · simp only [Prod.mk.injEq] at hd; exact Or.inl hd.2.symm
  · rename_i pending _
    cases pending with
    | done c => simp only [stepDual, Prod.mk.injEq] at hd; exact Or.inl hd.2.symm
    | prove now tok proof =>
      simp only [stepDual] at hd
      split at hd
      · rename_i b _
        simp only [Prod.mk.injEq] at hd
        exact Or.inr ⟨b, hd.1.symm, hd.2.symm⟩
      · simp only [Prod.mk.injEq] at hd; exact Or.inl hd.2.symm

/-- **A request with no time is never admitted.** -/
theorem decideDual_unstamped (c : DualCaller x k p) (log' : ReplayLog) :
    decideDual x k e p method target log none f h ≠ (.ok c, log') := by
  intro hd
  obtain ⟨_, ht, _⟩ := decideDual_ok hd
  cases ht

end

/-! ## The replay store (§11.1) -/

/-- **The resource server's record of accepted proofs**: one `ReplayLog`
per process, in memory, behind a mutex.

**The bound.** `ReplayLog.record` drops every entry whose proof could no
longer be accepted on age at the instant it records
(`Oauth.DPoP.ReplayLog.record_live`), and an entry's expiry is at most
`maxAge + leeway` ≤ 360 s after the instant its proof was accepted
(`Oauth.DPoP.VerifiedDPoP.expiry_le`). So after any admission the
log holds at most the proofs this process accepted in the last
`maxAge + leeway` seconds — memory proportional to the DPoP request rate
times six minutes at worst, and no more however long the process runs.

**What it does not do.** It is one process's memory: a resource server run
as several processes behind one endpoint needs a shared store, or each
process accepts a replayed proof once (§11.1 says so). That is decision
#121's question for the authorization server (default: the AS's SQLite);
this slice is a single-process resource server and does not take it. -/
structure ReplayStore where
  private mk ::
  private log : Std.Mutex ReplayLog

/-- A fresh, empty store. -/
@[no_expose] def ReplayStore.new : BaseIO ReplayStore := do
  return ⟨← Std.Mutex.new {}⟩

/-- **Run a step on the log, atomically**: the step reads the log and says
what to keep; nothing else touches the log meanwhile. -/
@[no_expose] def ReplayStore.atomically {α : Type} (s : ReplayStore) (step : ReplayLog → α × ReplayLog) : IO α :=
  s.log.atomically (m := IO) do
    let (a, log') := step (← get)
    set log'
    return a

/-- How many entries the store holds (for tests and metrics). -/
@[no_expose] def ReplayStore.size (s : ReplayStore) : IO Nat :=
  s.log.atomically (m := IO) do return (← get).entries.length

/-- **The effectful stage**: a `Bearer` caller handed over, a `DPoP` request
decided by `stepDual` under the store's lock. -/
def DualPending.establish {x : Expected} {k : AsKeys x.issuer} {p : Policy} (store : ReplayStore)
    (e : Endpoint) (method : String) (target : Rfc3986.AbsoluteUri) :
    DualPending x k p → IO (Except DualChallenge (DualCaller x k p))
  | .done c => pure (.ok c)
  | pending => store.atomically fun log => stepDual x k e p method target log pending

/-! ## The route -/

/-- **The target URI a proof must name** (§4.3 step 9): the endpoint's
origin — configuration — and the route's path. Never the `Host` header: no
route can read it (`Ndugueo.reservedRequestHeaders`). -/
def dpopTarget? (e : Endpoint) (path : String) : Option Rfc3986.AbsoluteUri :=
  Rfc3986.AbsoluteUri.parse? (e.origin ++ path)

/-- **A route taking `Bearer` and `DPoP`.** Its method and path are the ones
the proof is checked against, so the dispatcher's match and §4.3 steps 8 and
9 cannot disagree. Refused at construction — at boot — when the endpoint's
origin and the path do not make an absolute URI.

The handler receives a `DualCaller`, or is never called. -/
def dpopRoute {Env In Out Err : Type} [ApiType In] [ApiType Out] [ApiErrorLike Err] [ResponseKind Out]
    [Json.Schema.Conforms Out]
    (x : Expected) (k : AsKeys x.issuer) (e : Endpoint) (p : Policy) (store : ReplayStore)
    (method : Method) (path : String) (summary : Option String := none)
    (handler : DualCaller x k p → In → Std.Async.ContextAsync (Except Err Out)) :
    Except String (AnyRoute Env) :=
  match dpopTarget? e path with
  | none => .error s!"{e.origin}{path} is not an absolute URI: no DPoP proof could name it (RFC 9449 §4.2 htu)"
  | some target =>
    .ok <| anyRouteGuarded
      ({ method, path, summary, reads := dualReads
         handler := fun (pending : DualPending x k p) (i : In) => do
           match ← liftM (m := IO) (pending.establish store e method.httpName target) with
           | .error c => pure (.error (.inl (⟨c⟩ : DualRefusal)))
           | .ok caller => return (← handler caller i).mapError .inr }
        : Route (DualPending x k p) In Out (DualRefusal ⊕ Err))
      (fun _ ctx => (guardDual x k e p ctx.time? (ctx.authorization dualReads_auth)
          (ctx.header dpopFieldName dualReads_dpop)).mapError fun c => .uniform (dualResponse c))

end Oauth.ResourceServer
