-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A resource server admitting sender-constrained tokens links no libLean at
-- run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.SenderConstraint` — what every sender-constrained access token rests on

A **sender-constrained** access token (OAuth 2.1 §1.4.3; RFC 9700 §2.2.1,
§4.10.1) is one the resource server admits only from the party that holds
some secret beside it: the token carries a **confirmation** of that secret
(RFC 7800's `cnf`), and each request carries **evidence** of holding it. Two
registered mechanisms do this today, and this module is what they share:

| | DPoP (RFC 9449) | mutual TLS (RFC 8705) |
|---|---|---|
| confirmation method (`cnf` member) | `jkt`, a JWK thumbprint | `x5t#S256`, a certificate thumbprint |
| evidence | a proof JWT in the `DPoP` header | the TLS connection's client certificate |
| what the server reconstructs | method and target URI (and the token's hash) | nothing beyond the connection |
| state | a replay log (§11.1) | none |
| `Authorization` scheme | `DPoP` | `Bearer` (RFC 8705 §3) |
| `token_type` | `DPoP` (RFC 9449 §5, §6.2) | `Bearer` |

DPoP is the first instance (`Oauth.DPoP.senderConstraint`,
`Oauth.Rfc.Rfc9449.Resource`). Mutual TLS is the second and is not written:
it needs formality-tls to expose the peer certificate as a typed value.
The order is: the interface first, DPoP its first instance, a DPoP package
after it, mTLS the second.

## The rules, and what kind each is

| # | rule | kind | here |
|---|---|---|---|
| SC-1 | a token bound under ANY confirmation method is refused on a path that runs no constraint's check | **correctness** for the two registered methods — RFC 9449 §7.2 ("MUST reject a DPoP-bound access token received as a bearer token"), RFC 8705 §3 (the protected resource "MUST" obtain the certificate and verify it matches `cnf`); **declared strengthening D-SC-1** for a method whose standard is silent | `refuseBound`, `unconstrained` (`downgradeSpec`) |
| SC-2 | a token presented under a constraint's check that is bound to nothing is refused | **correctness**, RFC 9449 §7.1 (D-DPoP-RS-1); for mutual TLS the question does not arise as a refusal: an unbound token presented as `Bearer` takes the unconstrained path | `matchBinding` (`.unbound`) |
| SC-3 | the evidence's binding equals the token's | **correctness**: RFC 9449 §7.1 and §6 ("the public key of the DPoP proof matches the public key to which the access token is bound"), RFC 8705 §3 | `matchBinding` (`keyBindingSpec`) |
| SC-4 | the token is checked before the evidence | implementation order, not a rule: a token that does not verify is refused before any proof is parsed (cost) | `matchBinding` |
| SC-5 | the evidence is checked for THIS token | the instance's: the check receives the token, so an instance can bind its evidence to it — DPoP does (`ath`, RFC 9449 §4.3 step 12, `athBindingSpec`); mutual TLS binds the channel, not the token | `SenderConstraint.Check` |
| SC-6 | a token's confirmation is read under one method, any other member refused | **correctness (fail closed)**, now a law of every method | `Oauth.Cnf.Method.read_ok` |

**A declared strengthening, the unchecked confirmation**: RFC 7800 defines `cnf` and leaves what a
recipient does with a confirmation it does not check to the application. We
refuse: an unchecked confirmation is a token used as if it were not
sender-constrained, the downgrade RFC 9449 §7.2 forbids for its own method.
It refines every standard rather than contradicting one — each registered
method's own document requires the check — and costs only a token bound by a
method this server does not offer, which the `cnf` reader refuses first
anyway (SC-6).

**Not expert-reviewed.** Security-relevant code written and checked by the
project's own discipline (kernel-checked theorems, `Formality.Spec`s, attack
tests that the removing mutation makes succeed); no outside security review
has read it.

## Two levels: over verdicts, and over checks

* **Over verdicts** — `refuseBound` and `matchBinding` take the token
  check's result and the evidence check's result as values, with projections
  to the binding. A host's mint uses these over its CERTIFICATES
  (`VerifiedAccess`, `VerifiedDPoP`), so the rule that decides a real
  request is this one, not a restatement of it (`Oauth.DPoP.DPoPAccess.verify`,
  `VerifiedAccess.verifyBearer` in the OpenSSL host package).
* **Over checks** — `unconstrained` and `SenderConstraint.constrained` take
  the checks as functions, so the Specs (`Oauth.SenderConstraint.Specs`)
  quantify over every check and refute their counters on witnesses the
  kernel evaluates: no RSA, no ECDSA, no SHA-256.

## What is not here yet (stated, not hidden)

* **A token bound by one of SEVERAL methods.** A server offering DPoP and
  mutual TLS reads `cnf` under a method whose binding is the sum of theirs,
  and each constraint then needs a projection from that sum to its own
  binding. Not written: there is one instance.
* **Choosing the path.** For DPoP the `Authorization` scheme chooses
  (`DPoP` → the constraint, `Bearer` → `unconstrained`). For mutual TLS the
  scheme is `Bearer` either way and the binding must choose. The router is
  the route layer's (formality-oauth-rs's `Oauth.ResourceServer.decideDual` for DPoP), and
  a generic one waits for the second instance.
* ~~The certificate~~ — written: `ConstrainedAccess C spec
  jwks x`, below, over `VerifiedAccessOf C.method`; DPoP's instance is
  `Oauth.DPoP.Constrained`. Its consumers (an authorization layer's policy
  enforcement point, an MCP server's authority) still take a `VerifiedAccess`;
  moving them onto the generic certificate is a separate decision.
-/

namespace Oauth

/-! ## A sender constraint -/

/-- **A sender-constraint mechanism** — the vocabulary every instance
provides. Its check is NOT a field: a check is a parameter of the decisions
(`SenderConstraint.constrained`), so the Specs quantify over every check and
the real one is a host's (DPoP's runs a signature through a crypto host).

* `Binding` and `method` — the confirmation the token carries, as the
  registered `cnf` member it is read and written under (SC-6).
* `View` — what the server itself determined of the request, never read from
  the evidence (DPoP: the method and target URI).
* `State` — what the check remembers between requests (DPoP: the replay log,
  RFC 9449 §11.1; mutual TLS: `Unit`).
* `Evidence`, `Error` — what accompanies a request, and why it is refused.
* `scheme`, `tokenType` — the `Authorization` scheme a bound token is
  presented under, and the `token_type` a bound token is issued and
  introspected with. -/
structure SenderConstraint where
  Binding : Type
  [decEq : DecidableEq Binding]
  method : Cnf.Method Binding
  View : Type
  State : Type
  Evidence : Type
  Error : Type
  scheme : String
  tokenType : String

attribute [instance] SenderConstraint.decEq

end Oauth

namespace Oauth.SenderConstraint

open Oauth.AccessToken

/-! ## SC-1, over verdicts: a bound token never passes unconstrained -/

/-- **The downgrade rule, on a verdict** (SC-1): a token check's result,
with a token carrying a binding refused as `bound`. Generic in what the check
returns (claims, or a certificate) through `cnfOf`, and in the error type, so
every host's bearer path is this one function. -/
def refuseBound {ε α B : Type} (cnfOf : α → Option B) (bound : ε) : Except ε α → Except ε α
  | .error e => .error e
  | .ok a => match cnfOf a with
    | some _ => .error bound
    | none => .ok a

section
variable {ε α B : Type} {cnfOf : α → Option B} {bound : ε} {r : Except ε α}

/-- **What `refuseBound` admits**: the check's own verdict, unbound. -/
theorem refuseBound_ok {a : α} (h : refuseBound cnfOf bound r = .ok a) :
    r = .ok a ∧ cnfOf a = none := by
  unfold refuseBound at h
  split at h
  · cases h
  · rename_i a'
    split at h
    · cases h
    · rename_i hn; cases h; exact ⟨rfl, hn⟩

/-- **…every unbound token the check accepts.** -/
theorem refuseBound_unbound {a : α} (h : r = .ok a) (hn : cnfOf a = none) :
    refuseBound cnfOf bound r = .ok a := by
  subst h; simp [refuseBound, hn]

/-- **A bound token is refused**, with `bound`. -/
theorem refuseBound_bound {a : α} {b : B} (h : r = .ok a) (hb : cnfOf a = some b) :
    refuseBound cnfOf bound r = .error bound := by
  subst h; simp [refuseBound, hb]

/-- **A refused check stays refused**, with its own error. -/
theorem refuseBound_error {e : ε} (h : r = .error e) : refuseBound cnfOf bound r = .error e := by
  subst h; rfl

/-- **The rule commutes with forgetting**: decided over certificates and then
projected (`f`), it is the rule decided over the projections — so a host's
mint over `VerifiedAccess` and the Spec'd decision over claims are one rule,
not two that agree. -/
theorem refuseBound_map {α' : Type} {cnfOf' : α' → Option B} (f : α → α')
    (hf : ∀ a, cnfOf' (f a) = cnfOf a) (r : Except ε α) :
    (refuseBound cnfOf bound r).map f = refuseBound cnfOf' bound (r.map f) := by
  cases r with
  | error e => rfl
  | ok a =>
    simp only [refuseBound, Except.map, hf]
    cases cnfOf a <;> rfl

end

/-! ## SC-2, SC-3, over verdicts: a bound token, with its evidence -/

/-- **Why a request presenting a token under a sender constraint is
refused.** `E` is the constraint's evidence error (DPoP: `DPoPError`). -/
inductive Refusal (E : Type) where
  /-- The access token did not verify (RFC 9068 §4). -/
  | token (e : AccessTokenError)
  /-- SC-2: the token is bound to nothing, so the binding the evidence must
  match does not exist (RFC 9449 §7.1). -/
  | unbound
  /-- The evidence is refused by the constraint's own check (DPoP: §4.3). -/
  | proof (e : E)
  /-- SC-3: the evidence's binding is not the token's. -/
  | keyMismatch
  deriving Repr, DecidableEq

/-- **The constrained rule, on verdicts** (SC-2, SC-3, SC-4): the token's
verdict; its binding (`cnfOf`), refused if none; then — only then, the cost
order — the evidence's verdict, and its binding (`bindingOf`) compared with
the token's. -/
def matchBinding {E α β B : Type} [DecidableEq B] (cnfOf : α → Option B) (bindingOf : β → B)
    (token : Except AccessTokenError α) (evidence : Unit → Except E β) : Except (Refusal E) (α × β) :=
  match token with
  | .error e => .error (.token e)
  | .ok a => match cnfOf a with
    | none => .error .unbound
    | some k => match evidence () with
      | .error e => .error (.proof e)
      | .ok b => if bindingOf b = k then .ok (a, b) else .error .keyMismatch

section
variable {E α β B : Type} [DecidableEq B] {cnfOf : α → Option B} {bindingOf : β → B}
  {token : Except AccessTokenError α} {evidence : Unit → Except E β}

/-- **What `matchBinding` admits**: the token accepted, the evidence
accepted, and the token bound to the evidence's binding. -/
theorem matchBinding_ok {a : α} {b : β} (h : matchBinding cnfOf bindingOf token evidence = .ok (a, b)) :
    token = .ok a ∧ evidence () = .ok b ∧ cnfOf a = some (bindingOf b) := by
  unfold matchBinding at h
  split at h
  · cases h
  · rename_i a₀
    split at h
    · cases h
    · rename_i k hk
      split at h
      · cases h
      · rename_i b₀ hb
        split at h
        · rename_i he; cases h; exact ⟨rfl, hb, hk.trans (congrArg some he.symm)⟩
        · cases h

/-- **…and everything SC-2 and SC-3 allow** — the completeness half. -/
theorem matchBinding_complete {a : α} {b : β} (ht : token = .ok a) (he : evidence () = .ok b)
    (hk : cnfOf a = some (bindingOf b)) : matchBinding cnfOf bindingOf token evidence = .ok (a, b) := by
  subst ht; simp [matchBinding, hk, he]

/-- **The rule commutes with forgetting** (as `refuseBound_map`): decided
over certificates and projected, it is the rule over the projections. -/
theorem matchBinding_map {α' β' : Type} {cnfOf' : α' → Option B} {bindingOf' : β' → B}
    (f : α → α') (g : β → β') (hf : ∀ a, cnfOf' (f a) = cnfOf a) (hg : ∀ b, bindingOf' (g b) = bindingOf b)
    (token : Except AccessTokenError α) (evidence : Unit → Except E β) :
    (matchBinding cnfOf bindingOf token evidence).map (fun q => (f q.1, g q.2)) =
      matchBinding cnfOf' bindingOf' (token.map f) (fun u => (evidence u).map g) := by
  cases token with
  | error e => rfl
  | ok a =>
    simp only [matchBinding, Except.map, hf]
    cases cnfOf a with
    | none => rfl
    | some k =>
      simp only
      cases evidence () with
      | error e => rfl
      | ok b => by_cases h : bindingOf b = k <;> simp [h, hg]

/-- **SC-2**: an unbound token is refused, whatever the evidence. -/
theorem matchBinding_unbound {a : α} (ht : token = .ok a) (hn : cnfOf a = none) :
    matchBinding cnfOf bindingOf token evidence = .error .unbound := by
  subst ht; simp [matchBinding, hn]

/-- **SC-3**: evidence under another binding is refused. -/
theorem matchBinding_mismatch {a : α} {b : β} {k : B} (ht : token = .ok a) (hk : cnfOf a = some k)
    (he : evidence () = .ok b) (hne : bindingOf b ≠ k) :
    matchBinding cnfOf bindingOf token evidence = .error .keyMismatch := by
  subst ht; simp [matchBinding, hk, he, hne]

end


/-- A token check over claims bound under `B`: the access token's string and
the instant, to its claims. -/
abbrev TokenCheck (B : Type) := String → Nat → Except AccessTokenError (AccessClaimsOf B)

/-- **A constraint's evidence check**: what the server determined of the
request, the presented token (SC-5: so the evidence can be bound to it), the
instant, the state and the evidence, to the evidence's binding and the state
after. -/
abbrev Check (C : SenderConstraint) :=
  C.View → String → Nat → C.State → C.Evidence → Except C.Error (C.Binding × C.State)

/-! ## SC-1, over checks -/

/-- **A token presented without a constraint's check** (RFC 6750 §2.1 under
SC-1): the token check, then a bound token refused, `boundToKey`. -/
def unconstrained {B : Type} (check : TokenCheck B) (tok : String) (now : Nat) :
    Except AccessTokenError (AccessClaimsOf B) :=
  refuseBound AccessClaimsOf.cnf .boundToKey (check tok now)

section
variable {B : Type} {check : TokenCheck B} {tok : String} {now : Nat} {c : AccessClaimsOf B}

theorem unconstrained_ok (h : unconstrained check tok now = .ok c) : check tok now = .ok c ∧ c.cnf = none :=
  refuseBound_ok h

theorem unconstrained_unbound (h : check tok now = .ok c) (hn : c.cnf = none) :
    unconstrained check tok now = .ok c :=
  refuseBound_unbound h hn

theorem unconstrained_bound {k : B} (h : check tok now = .ok c) (hk : c.cnf = some k) :
    unconstrained check tok now = .error .boundToKey :=
  refuseBound_bound h hk

end

/-- **The property SC-1 states, over deciders**: what is admitted without a
constraint's check, the token check accepted, and it is bound to nothing. -/
def AdmitsOnlyUnbound {B : Type}
    (decide : TokenCheck B → String → Nat → Except AccessTokenError (AccessClaimsOf B)) : Prop :=
  ∀ check tok now c, decide check tok now = .ok c → c.cnf = none ∧ check tok now = .ok c

theorem unconstrained_admitsOnlyUnbound {B : Type} : AdmitsOnlyUnbound (B := B) unconstrained :=
  fun _ _ _ _ h => ⟨(unconstrained_ok h).2, (unconstrained_ok h).1⟩

/-! ## SC-2, SC-3, over checks -/

variable (C : SenderConstraint)

/-- **A request presenting a token under `C`, decided** (SC-2 – SC-5): the
token checked; bound; `C`'s check run for the request presenting THIS token;
its binding the token's. -/
def constrained (check : TokenCheck C.Binding) (pc : C.Check) (v : C.View) (now : Nat) (st : C.State)
    (tok : String) (ev : C.Evidence) :
    Except (Refusal C.Error) (AccessClaimsOf C.Binding × C.Binding × C.State) :=
  matchBinding AccessClaimsOf.cnf Prod.fst (check tok now) (fun _ => pc v tok now st ev)

/-- A decider of `C`'s path, as `constrained`. -/
abbrev Decider :=
  TokenCheck C.Binding → C.Check → C.View → Nat → C.State → String → C.Evidence →
    Except (Refusal C.Error) (AccessClaimsOf C.Binding × C.Binding × C.State)

/-- **The property SC-2 and SC-3 state, over deciders**: whatever is
admitted, the token check accepted the token, `C`'s check accepted the
evidence for the request presenting it, and the token is bound to the
evidence's binding. -/
def AdmitsOnlyBound (decide : C.Decider) : Prop :=
  ∀ check pc v now st tok ev c j st',
    decide check pc v now st tok ev = .ok (c, j, st') →
      check tok now = .ok c ∧ pc v tok now st ev = .ok (j, st') ∧ c.cnf = some j

variable {C} {check : TokenCheck C.Binding} {pc : C.Check} {v : C.View} {now : Nat} {st : C.State}
  {tok : String} {ev : C.Evidence} {c : AccessClaimsOf C.Binding} {j : C.Binding} {st' : C.State}

/-- **`constrained` admits only what SC-2 and SC-3 allow.** -/
theorem constrained_ok (h : C.constrained check pc v now st tok ev = .ok (c, j, st')) :
    check tok now = .ok c ∧ pc v tok now st ev = .ok (j, st') ∧ c.cnf = some j :=
  matchBinding_ok h

theorem constrained_admitsOnlyBound : C.AdmitsOnlyBound C.constrained :=
  fun _ _ _ _ _ _ _ _ _ _ h => constrained_ok h

/-- **…and everything they allow.** -/
theorem constrained_complete (hc : check tok now = .ok c) (hp : pc v tok now st ev = .ok (j, st'))
    (hk : c.cnf = some j) : C.constrained check pc v now st tok ev = .ok (c, j, st') :=
  matchBinding_complete (evidence := fun _ => pc v tok now st ev) hc hp hk

/-! ## The token type -/

variable (C)

/-- **The `token_type` of a token under `C`**: the constraint's own when
bound, `Bearer` (RFC 6750) when not. Written from the binding, never a
literal, so an issued or introspected token cannot be typed against its
`cnf`. DPoP's is `DPoP` (RFC 9449 §5, §6.2); mutual TLS's will be `Bearer`. -/
def tokenTypeOf : Option C.Binding → String
  | some _ => C.tokenType
  | none => "Bearer"

theorem tokenTypeOf_bound (b : C.Binding) : C.tokenTypeOf (some b) = C.tokenType := rfl
theorem tokenTypeOf_unbound : C.tokenTypeOf none = "Bearer" := rfl

end Oauth.SenderConstraint

namespace Oauth.SenderConstraint

open Oauth.AccessToken

/-! ## The certificate: a token admitted under a sender constraint -/

/--
**An access token admitted under the sender constraint `C`**:
the verified token, and the result of `C`'s evidence check for the request
that presented it — the binding the evidence proved and the state after —
with the two facts SC-2 – SC-5 require, each a field every value carries.

* `access` — the token verified (RFC 9068 §4), its `cnf` read under `C`'s
  method (SC-6);
* `checked` — **SC-5**: the evidence check `spec` accepted some evidence for
  the request presenting THIS token (the verified JWT whose claims `access`
  holds), at the instant the token was checked, from the state `before`,
  yielding `binding` and `after`. The token and the evidence are quantified
  existentially, as `VerifiedAccess.certified` quantifies the token, so no
  code holding the certificate recovers the credential (MCP's
  no-passthrough rule; RFC 9700 §4.10);
* `bound` — **SC-2, SC-3**: the token is bound, and to the evidence's
  binding (RFC 9449 §7.1/§6, RFC 8705 §3).

**The index `spec` is the SPECIFICATION of the evidence check**, not a
host's: DPoP's is `liftCheck (proofCheckSpec p)`, over the standards'
signature verification. A host mints with its own check (`ofJwt`), proves
that check equal to the specification, and recasts the certificate along the
equation (`cast`, which builds nothing: `cast_map`) — so the type a consumer
names is host-independent, as `VerifiedAccess`'s is (it is stated over
`Jose.VerifiedJwt`, not over OpenSSL). The recast is needed because a
specification is typically `noncomputable` (DPoP's is) and so cannot be
passed to a function that runs.

**Private constructor; one mint**, `ConstrainedAccess.ofJwt`, pinned by
`#mints` in `Oauth.All`. It is `matchBinding` — the rule the Specs are
stated about (`keyBindingSpec`) — over the two certificates, and the
certificate is assembled from `matchBinding_ok`: so the decision that admits
a request is the Spec'd one (`ofJwt_map`), not a copy related by a theorem.

**DPoP is the first instance** (`Oauth.DPoP.Constrained`). `DPoPAccess`
stays beside it as the richer DPoP certificate — it carries the whole
`VerifiedDPoP` (the proof's claims, its key, the replay log's facts) where
this carries only the check's result; the native mints of the two agree
(`Oauth.DPoP.constrainedVerify_eq_dpopAccess`, in the OpenSSL host package).

**Not expert-reviewed.** -/
structure ConstrainedAccess (C : SenderConstraint) (spec : C.Check) (jwks : Jose.JwkSet) (x : Expected) where
  private mk ::
  /-- The token, verified; its claims read under `C`'s method. -/
  access : VerifiedAccessOf C.method jwks x
  /-- What the server itself determined of the request (DPoP: method, URI). -/
  view : C.View
  /-- The check's state before (DPoP: the replay log)… -/
  before : C.State
  /-- …the binding the evidence proved… -/
  binding : C.Binding
  /-- …and the state after (DPoP: the log with the proof recorded). -/
  after : C.State
  /-- **SC-5**: the evidence check ran for the request presenting this token. -/
  checked : ∃ vj : Jose.VerifiedJwt jwks, ∃ ev : C.Evidence,
    accessOfWith C.method x vj access.verifiedAt = .ok access.claims ∧
      spec view vj.token access.verifiedAt before ev = .ok (binding, after)
  /-- **SC-2, SC-3**: the token is bound to the evidence's binding. -/
  bound : access.claims.cnf = some binding

namespace ConstrainedAccess

variable {C : SenderConstraint} {spec : C.Check} {jwks : Jose.JwkSet} {x : Expected}

/-- **Admit a request presenting a token under `C`** — the ONE mint, every
host's: the verified JWT (a host's `Jose.verify`, or `Jose.verifyBy` on a
Worker), the request's view, the instant, the state and the evidence, and
the host's evidence check `check`, which the certificate is indexed by
(recast to a specification with `cast` when the host proves them equal). The
decision is `matchBinding` (SC-2 – SC-4) over
`VerifiedAccessOf.ofJwt` and `check` run for the request presenting this
token (SC-5).

Its body applies the private constructor, so it is not exported
(`@[no_expose]`); `ofJwt_map` and `ofJwt_ok` are its equations. -/
@[no_expose] def ofJwt (C : SenderConstraint) (check : C.Check) (x : Expected)
    (vj : Jose.VerifiedJwt jwks) (v : C.View) (now : Nat) (st : C.State) (ev : C.Evidence) :
    Except (Refusal C.Error) (ConstrainedAccess C check jwks x) :=
  match hm : matchBinding (fun a : VerifiedAccessOf C.method jwks x => a.claims.cnf) Prod.fst
      (VerifiedAccessOf.ofJwt C.method x vj now) (fun _ => check v vj.token now st ev) with
  | .error e => .error e
  | .ok (a, (j, st')) =>
    have hok := matchBinding_ok hm
    have hacc := VerifiedAccessOf.ofJwt_ok hok.1
    .ok ⟨a, v, st, j, st',
      ⟨vj, ev, hacc.2 ▸ hacc.1, by rw [hacc.2]; exact hok.2.1⟩, hok.2.2⟩

private theorem map_self {ε α : Type} (e : Except ε α) : e.map (fun p => p) = e := by
  cases e <;> rfl

/-- **The mint is the Spec'd decision**: seen as claims, binding and state,
what it admits and refuses is `C.constrained` with the token check fixed to
this JWT's verdict and the host's evidence check — for every input. So
`constrained_admitsOnlyBound` and `keyBindingSpec` are statements about the
mint, not about a copy of it. -/
theorem ofJwt_map (check : C.Check) (vj : Jose.VerifiedJwt jwks) (v : C.View) (now : Nat)
    (st : C.State) (ev : C.Evidence) :
    (ofJwt C check x vj v now st ev).map (fun c => (c.access.claims, c.binding, c.after)) =
      C.constrained (fun _ _ => accessOfWith C.method x vj now) check v now st vj.token ev := by
  have hk := matchBinding_map (cnfOf' := AccessClaimsOf.cnf) (bindingOf' := Prod.fst)
    (VerifiedAccessOf.claims (m := C.method) (jwks := jwks) (x := x)) (fun p => p) (fun _ => rfl) (fun _ => rfl)
    (VerifiedAccessOf.ofJwt C.method x vj now) (fun _ => check v vj.token now st ev)
  rw [VerifiedAccessOf.ofJwt_claims] at hk
  simp only [map_self] at hk
  unfold constrained
  rw [← hk]
  unfold ofJwt
  split
  · rename_i e hm; rw [hm]; rfl
  · rename_i a j st' hm
    show Except.ok (a.claims, j, st') = _
    rw [hm]; rfl

/-- **What the mint admits**: the token's certificate as its own mint returns
it, the host's check's verdict on the evidence for the request presenting
this token, and the request's view and state as given. -/
theorem ofJwt_ok {check : C.Check} {vj : Jose.VerifiedJwt jwks} {v : C.View}
    {now : Nat} {st : C.State} {ev : C.Evidence} {c : ConstrainedAccess C check jwks x}
    (h : ofJwt C check x vj v now st ev = .ok c) :
    VerifiedAccessOf.ofJwt C.method x vj now = .ok c.access ∧
      check v vj.token now st ev = .ok (c.binding, c.after) ∧ c.view = v ∧ c.before = st := by
  unfold ofJwt at h
  split at h
  · cases h
  · rename_i a j st' hm
    cases h
    exact ⟨(matchBinding_ok hm).1, (matchBinding_ok hm).2.1, rfl, rfl⟩

/-- **Recasting along an equation of checks builds nothing**: a verdict over
certificates indexed by `check`, cast to the index `spec`, has the same
claims, binding and state. (`cast` is the identity at run time; this is its
statement for proofs.) -/
theorem cast_map {ε : Type} {check spec : C.Check} (h : check = spec)
    (e : Except ε (ConstrainedAccess C check jwks x)) :
    (cast (congrArg (fun s => Except ε (ConstrainedAccess C s jwks x)) h) e).map
        (fun c => (c.access.claims, c.binding, c.after)) =
      e.map (fun c => (c.access.claims, c.binding, c.after)) := by
  subst h; rfl

/-! ### What every value means -/

/-- **SC-2, SC-3: the token is bound to the evidence's binding** — for every
value of the type. -/
theorem key_binding (c : ConstrainedAccess C spec jwks x) : c.access.claims.cnf = some c.binding :=
  c.bound

/-- **SC-5: the evidence was checked for the request presenting THIS token**,
at the instant the token was checked — by the specification. -/
theorem evidence_for_token (c : ConstrainedAccess C spec jwks x) :
    ∃ vj : Jose.VerifiedJwt jwks, ∃ ev : C.Evidence,
      accessOfWith C.method x vj c.access.verifiedAt = .ok c.access.claims ∧
        spec c.view vj.token c.access.verifiedAt c.before ev = .ok (c.binding, c.after) :=
  c.checked

/-- **RFC 8707 / RFC 9068 §4: the token names this resource.** -/
theorem audience (c : ConstrainedAccess C spec jwks x) :
    Audience.ofResource x.resource ∈ c.access.claims.aud :=
  c.access.audience

end ConstrainedAccess

end Oauth.SenderConstraint
