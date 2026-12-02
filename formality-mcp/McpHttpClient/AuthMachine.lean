-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpHttpClient.Discovery
public import Oauth.ClientRefreshToken
public meta import McpHttpClient.Discovery -- shake: keep (the `#guard`s run `stepUpScopes`)

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpHttpClient.AuthMachine` — what the client does after a refusal, as a pure machine

MCP 2026-07-28, "Scope Selection Strategy" and "Step-Up Authorization Flow",
for a client. Every decision the HTTP channel (`McpHttpClient.channelWith`)
takes about authorization is taken HERE, by a total function of the machine's
state and the refusal; the channel is the `IO` shell that sends the request,
runs the flow this machine asks for, and reports the outcome back. So the
properties below are about the machine the channel uses — not about a helper
it may or may not call (`Discovery.stepUpSpec` once constrained `stepUpScopes`,
while the channel's `401` branch never called it).

| the spec | here |
|---|---|
| "the union of the client's previously requested scope set and the scopes from the current challenge" (re-authorization) | `onRefusal` asks `stepUpScopes requested challenged`, on the `401` path and the `403` path alike — `onRefusal_keeps`, `requested_monotone`, **`keepsSpec`** (counter: today's `401` path, which forgot what step-up had added) |
| challenged scopes are authoritative for the operation (MUST) | `onRefusal_keeps` (`.2`); **`authoritativeSpec`** (counter: a configured scope set overriding the challenge, `Auth.lean` until 2026-10-20) |
| "SHOULD track scope upgrade attempts per resource and operation … SHOULD implement retry limits" | `State.attempts`, keyed by `OpKey`; **`authorizations_bounded`**: between two successes of an operation, at most `limit` authorizations are run for it, whatever else happens |
| RFC 6749 §6: "The requested scope MUST NOT include any scope not originally granted" | a refresh asks for the current token's granted scope, never more — `refresh_scope_granted`, **`refreshNarrowSpec`** (counter: a refresh asking what an authorization would, the union of everything requested) |
| RFC 6749 §6: on a new refresh token "the client MUST discard the old refresh token"; RFC 9700 §4.14.2: a rotated-out token presented again revokes the family | `Custody`: a refresh token is `held`, then `inFlight` once sent, and is never sent again unless an authorization server hands it back — `retires_step`, **`rotationSpec`** (counter: the client that retries with the previous token after a rotation) and **`lostResponseSpec`** (counter: the client that retries the same token after a refresh whose outcome it did not learn) |

## The design

* **State**: the scopes asked for so far (`requested` — only ever grows), the
  scopes the current token was granted (`granted`, from the token response,
  RFC 6749 §5.1), and per `OpKey` the authorizations run since that
  operation last succeeded.
* **Inputs**: a refusal (`401` with an optional challenge, `403
  insufficient_scope`) for an operation; an operation's success; a token
  response (what the flow asked, what the AS granted).
* **Output** of a refusal: `authorize challenge ask`, `refresh ask`, or
  `giveUp why`.

## Refreshing (2026-11-12)

The machine holds the client's refresh token (`State.custody`) — opaque
(`Oauth.ClientRefreshToken`: no `Repr`, one eliminator), so the state can be
read and printed without it. A `401` that is not a step-up (the token expired
or was revoked, RFC 6750 §3.1 `invalid_token`), for an operation that has not
been authorized since it last succeeded, is answered with a **refresh** when
the machine holds a token, the challenge names nothing the current token was
not granted, and the operation has not already used its one refresh since it
last succeeded (`refreshFor`). A refresh that the authorization server
refuses with `invalid_grant` leaves no token (`refreshFailed`), so the next
`401` is answered with the full authorization — RFC 6749 §6's fallback. A
step-up (`403 insufficient_scope`, RFC 9470's `401`) is never a refresh: a
refresh cannot widen (§6), nor raise the authentication.

**A token is sent at most once per issue.** `refreshFor` moves the token from
`held` to `inFlight`; only the authorization server's answer puts a token back
in `held`: the rotated one (§6: "the client MUST discard the old refresh
token"), or, when the success carried none, the one sent (§6: the AS "MAY
issue a new refresh token" — without one, the old stays valid). A refresh
whose outcome the client did not learn — the connection dropped, a `5xx`, a
body it could not read — leaves nothing: the authorization server may have
rotated the token already, and presenting it again would be the replay RFC
9700 §4.14.2 answers by revoking the whole family. That costs one
re-authorization and is the declared choice.

`Ask` has a private constructor: the only declaration that makes one is
`onRefusal` (pinned by `#mints` in `test/McpGuards.lean`), and
`Auth.authorize` takes an `Ask`, so the scopes the flow requests cannot be
chosen by the channel — only passed on from this machine's decision.

## Seams, stated

* **Scope sufficiency is membership.** "The token already holds what the
  challenge names" (`notScope`) is `subsetOf challenged granted` over plain
  strings. A scope hierarchy (MCP "Servers MUST account for scope
  hierarchies", formality-authz's scope orders) is a SERVER rule; if a client
  should ever reason with one, it would replace `subsetOf` here and nothing
  else.
* **Scopes are `List String`** because the client's protocol layer
  (`Oauth.PendingAuthorization.scopes`, `BearerChallenge.scope`) carries them
  so; the properties are stated over membership, which a move to
  `Oauth.ScopeSet` keeps.
-/

namespace McpHttpClient.AuthMachine

open Oauth McpHttpClient.Discovery

/-- **One operation on one resource**: the unit MCP tracks step-up attempts by.
`name` is the tool, prompt or resource URI the request names
(`Mcp.Http.mirroredName`), `none` for a method that names none. -/
structure OpKey where
  resource : String
  method : String
  name : Option String
  deriving DecidableEq, Repr

/-- An RFC 6750 refusal the client acts on. -/
inductive Refusal where
  /-- `401`, with the `Bearer` challenge if the server sent a readable one. -/
  | unauthorized (c : Option BearerChallenge)
  /-- `403` with `error="insufficient_scope"`. -/
  | insufficientScope (c : BearerChallenge)
  /-- `401` with `error="insufficient_user_authentication"` (RFC 9470 §3): the
  token is fine, the resource owner must authenticate again — more strongly
  (`acr_values`) or more recently (`max_age`). -/
  | userAuthentication (c : BearerChallenge)
  deriving Repr

/-- The scopes the refusal names (RFC 6750 §3 `scope`). -/
def Refusal.challenged : Refusal → List String
  | .unauthorized c => (c.map (·.scope)).getD []
  | .insufficientScope c | .userAuthentication c => c.scope

def Refusal.challenge : Refusal → Option BearerChallenge
  | .unauthorized c => c
  | .insufficientScope c | .userAuthentication c => some c

/-- **What the refusal asks of the authentication** (RFC 9470 §4): the
`acr_values` and `max_age` a step-up challenge names, passed to the
authorization request unchanged; nothing for any other refusal. -/
def Refusal.authn : Refusal → List String × Option Nat
  | .userAuthentication c => (c.acrValues, c.maxAge)
  | _ => ([], none)

/-- **What the next authorization request asks for.** Made only by
`onRefusal`. `scopes = none` is MCP's default choice (the metadata's
`scopes_supported`, else omitted) and arises only when nothing has been asked
before and the challenge names nothing (`onRefusal_keeps`). -/
structure Ask where
  private mk ::
  scopes : Option (List String)
  /-- RFC 9470 §4: the `acr_values` the step-up challenge named. -/
  acrValues : List String
  /-- RFC 9470 §4: its `max_age`. -/
  maxAge : Option Nat

/-- By projection: a derived `Repr` would name the private constructor in an
exposed body. -/
instance : Repr Ask := ⟨fun a _ => "{ scopes := " ++ repr a.scopes ++ ", acrValues := " ++ repr a.acrValues
  ++ ", maxAge := " ++ repr a.maxAge ++ " }"⟩

/-- The scopes an `Ask` names explicitly. -/
def Ask.asked (a : Ask) : List String := a.scopes.getD []

/-- Why the client stops instead of authorizing. -/
inductive GiveUp where
  /-- This operation has had `limit` authorizations since it last succeeded. -/
  | exhausted (attempts : Nat)
  /-- A `401` right after authorizing for this operation: the server refuses
  what its authorization server just issued. Asking again cannot help. -/
  | rejectedFresh
  /-- A `403` naming nothing the current token was not already granted (a
  per-call policy refusal, e.g. a RAR grant that does not cover THIS request):
  no scope the client could add would change the answer. -/
  | notScope (description : Option String)
  deriving Repr, DecidableEq

/-- **Where the client's refresh token is.** -/
inductive Custody where
  /-- None: the authorization server issued none, or the last one was spent. -/
  | none
  /-- Held, and not yet sent. -/
  | held (t : ClientRefreshToken)
  /-- Sent in a refresh whose outcome is not known yet. Not usable: the
  authorization server may already have rotated it. -/
  | inFlight (t : ClientRefreshToken)

/-- Without the token: a state is printable, its secret is not. -/
instance : Repr Custody := ⟨fun c _ => match c with
  | .none => "none" | .held _ => "held <refresh token>" | .inFlight _ => "inFlight <refresh token>"⟩

/-- Does the custody hold `t`, held or in flight? -/
def Custody.Mentions (t : ClientRefreshToken) : Custody → Prop
  | .none => False
  | .held u | .inFlight u => u = t

/-- **What a refresh request asks for.** Made only by `refreshFor` (pinned by
`#mints` in `test/McpGuards.lean`): the token the machine took out of
`held`, and the scope — the current token's granted scope, so never wider
than what was granted (`refresh_scope_granted`). An empty `scope` is sent as
no `scope` parameter: "treated as equal to the scope originally granted"
(RFC 6749 §6). -/
structure RefreshAsk where
  private mk ::
  token : ClientRefreshToken
  scope : List String

instance : Repr RefreshAsk := ⟨fun a _ => "{ token := <refresh token>, scope := " ++ repr a.scope ++ " }"⟩

inductive Decision where
  | authorize (challenge : Option BearerChallenge) (ask : Ask)
  /-- Refresh the access token (RFC 6749 §6) with the token `ask` carries. -/
  | refresh (ask : RefreshAsk)
  | giveUp (why : GiveUp)
  deriving Repr

/-- The refresh token a decision sends, if it is a refresh. -/
def Decision.sends : Decision → Option ClientRefreshToken
  | .refresh a => some a.token
  | _ => none

structure State where
  /-- The retry limit per operation. Fixed at `init`. -/
  limit : Nat
  /-- Every scope asked for so far. Only grows (`requested_monotone`). -/
  requested : List String
  /-- What the current token was granted. -/
  granted : List String
  /-- Authorizations run per operation since it last succeeded; absent = 0. -/
  attempts : List (OpKey × Nat)
  /-- The refresh token (`Custody`). -/
  custody : Custody := .none
  /-- The operations that have used their one refresh since they last
  succeeded. -/
  refreshedFor : List OpKey := []
  deriving Repr

/-- A fresh machine. `seed` is the client's own least-privilege choice
(`Auth.Config.scopes`): the first request asks for it, and every challenge is
added to it — it never overrides one. -/
def init (limit : Nat) (seed : List String) : State :=
  { limit, requested := seed, granted := [], attempts := [] }

namespace State

def count (st : State) (k : OpKey) : Nat :=
  ((st.attempts.find? (·.1 == k)).map (·.2)).getD 0

def setCount (st : State) (k : OpKey) (n : Nat) : State :=
  { st with attempts := (k, n) :: st.attempts.filter (·.1 != k) }

def clear (st : State) (k : OpKey) : State :=
  { st with attempts := st.attempts.filter (·.1 != k) }

end State

/-- Is every element of `a` in `b`? -/
def subsetOf (a b : List String) : Bool := a.all (b.contains ·)

/-- **An authorization for `k`**: ask for everything asked before and
everything the refusal names, and count the attempt. The one mint of `Ask`. -/
@[no_expose] def authorizeFor (st : State) (k : OpKey) (r : Refusal) : Decision × State :=
  (.authorize r.challenge
     ⟨if (stepUpScopes st.requested r.challenged).isEmpty then none
      else some (stepUpScopes st.requested r.challenged), r.authn.1, r.authn.2⟩,
   { st.setCount k (st.count k + 1) with requested := stepUpScopes st.requested r.challenged })

/-- **A refresh for `k`, when one is possible**: the machine holds a token,
`k` has not used its refresh since it last succeeded, and the refusal names
no scope the current token was not granted (a refresh cannot widen, RFC 6749
§6). It asks for the granted scope, and takes the token out of `held`. The
one mint of `RefreshAsk`. -/
@[no_expose] def refreshFor (st : State) (k : OpKey) (r : Refusal) : Option (Decision × State) :=
  match st.custody with
  | .held t =>
    if st.refreshedFor.contains k || !subsetOf r.challenged st.granted then none
    else some (.refresh ⟨t, st.granted⟩,
      { st with custody := .inFlight t, refreshedFor := k :: st.refreshedFor })
  | _ => none

/-- **The decision after a refusal**, and the state after it. A `401` for an
operation not authorized since it last succeeded is refreshed when it can be
(`refreshFor`), and authorized otherwise. -/
def onRefusal (st : State) (k : OpKey) (r : Refusal) : Decision × State :=
  if st.limit ≤ st.count k then (.giveUp (.exhausted (st.count k)), st)
  else match r with
    | .unauthorized _ =>
      if 0 < st.count k then (.giveUp .rejectedFresh, st)
      else (refreshFor st k r).getD (authorizeFor st k r)
    | .insufficientScope c =>
      if subsetOf c.scope st.granted then (.giveUp (.notScope c.errorDescription), st)
      else authorizeFor st k r
    -- RFC 9470: authenticate again, as the challenge asks. Not `rejectedFresh`:
    -- a step-up after an authorization is the point; `limit` still bounds it.
    | .userAuthentication _ => authorizeFor st k r

/-- **The client's own clock says the token has expired** (its `expires_in`,
RFC 6749 §5.1, has run out): refresh before sending, if `refreshFor` can —
as a `401` naming nothing would be. Otherwise nothing: the request is sent,
and the server's answer decides. -/
def onExpiry (st : State) (k : OpKey) : Option Decision × State :=
  match refreshFor st k (.unauthorized none) with
  | some (d, st') => (some d, st')
  | none => (none, st)

/-- The operation was not refused: its attempt count starts over, and so
does its refresh. -/
def onSuccess (st : State) (k : OpKey) : State :=
  { st.clear k with refreshedFor := st.refreshedFor.filter (· != k) }

/-- A token response to an AUTHORIZATION: the flow asked `asked`; the AS
granted `granted`, and issued `refresh` or none — a new family, so whatever
was held before is dropped. -/
def onToken (st : State) (asked granted : List String) (refresh : Option ClientRefreshToken) : State :=
  { st with requested := stepUpScopes st.requested asked, granted
            custody := match refresh with | some t => .held t | none => .none }

/-- A token response to a REFRESH: the AS granted `granted`, and rotated the
token (`some`: the new one is held, RFC 6749 §6 "MUST discard the old") or
did not (`none`: the one sent stays valid and is held again). -/
def onRefreshed (st : State) (granted : List String) (refresh : Option ClientRefreshToken) : State :=
  { st with granted
            custody := match refresh, st.custody with
              | some n, _ => .held n
              | none, .inFlight t => .held t
              | none, c => c }

/-- A refresh that did not succeed — refused (`invalid_grant`, or any other
error), or whose outcome is unknown: the token sent is never sent again. -/
def onRefreshFailed (st : State) : State :=
  { st with custody := match st.custody with | .inFlight _ => .none | c => c }

/-! ## The machine as a transition system — what the theorems quantify over -/

inductive Event where
  | refused (k : OpKey) (r : Refusal)
  /-- The client's clock says the current token has expired, before `k`. -/
  | expired (k : OpKey)
  | succeeded (k : OpKey)
  | obtained (asked granted : List String) (refresh : Option ClientRefreshToken)
  | refreshed (granted : List String) (refresh : Option ClientRefreshToken)
  | refreshFailed

def step (st : State) : Event → Option Decision × State
  | .refused k r => let p := onRefusal st k r; (some p.1, p.2)
  | .expired k => onExpiry st k
  | .succeeded k => (none, onSuccess st k)
  | .obtained a g t => (none, onToken st a g t)
  | .refreshed g t => (none, onRefreshed st g t)
  | .refreshFailed => (none, onRefreshFailed st)

def run (st : State) : List Event → State
  | [] => st
  | e :: es => run (step st e).2 es

/-! ## Scopes never shrink, and the challenge is always asked -/

/-- **What a refresh decision is**: it asks for the granted scope with the
token the machine held, moves that token in flight, marks `k` refreshed, and
changes nothing else the other theorems read. -/
theorem refreshFor_some {st : State} {k : OpKey} {r : Refusal} {p : Decision × State}
    (h : refreshFor st k r = some p) :
    ∃ ask, p.1 = .refresh ask ∧ ask.scope = st.granted ∧ st.custody = .held ask.token ∧
      p.2.custody = .inFlight ask.token ∧ k ∉ st.refreshedFor ∧ p.2.refreshedFor = k :: st.refreshedFor ∧
      subsetOf r.challenged st.granted = true ∧
      p.2.requested = st.requested ∧ p.2.attempts = st.attempts ∧ p.2.limit = st.limit ∧
      p.2.granted = st.granted := by
  unfold refreshFor at h
  split at h
  · rename_i t ht
    split at h
    · cases h
    · rename_i hc
      cases h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      exact ⟨⟨t, st.granted⟩, rfl, rfl, ht, rfl, by simpa using hc.1, rfl, hc.2, rfl, rfl, rfl, rfl⟩
  · cases h

/-- A refusal either gives up, leaving the state as it was, or is an
authorization below the limit, or is a refresh. -/
theorem onRefusal_cases (st : State) (k : OpKey) (r : Refusal) :
    (∃ w, onRefusal st k r = (.giveUp w, st)) ∨
    (onRefusal st k r = authorizeFor st k r ∧ st.count k < st.limit) ∨
    refreshFor st k r = some (onRefusal st k r) := by
  unfold onRefusal
  by_cases hl : st.limit ≤ st.count k
  · exact .inl ⟨.exhausted (st.count k), by simp [hl]⟩
  · have hlt := Nat.lt_of_not_le hl
    simp only [hl, ite_false]
    cases r with
    | unauthorized c =>
      simp only
      split
      · exact .inl ⟨_, rfl⟩
      · cases hr : refreshFor st k (.unauthorized c) with
        | none => exact .inr (.inl ⟨rfl, hlt⟩)
        | some p => exact .inr (.inr rfl)
    | insufficientScope c =>
      simp only
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr (.inl ⟨rfl, hlt⟩)
    | userAuthentication c => exact .inr (.inl ⟨rfl, hlt⟩)

theorem onRefusal_requested (st : State) (k : OpKey) (r : Refusal) :
    (onRefusal st k r).2.requested = st.requested ∨
    (onRefusal st k r).2.requested = stepUpScopes st.requested r.challenged := by
  rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
  · rw [e]; exact .inl rfl
  · rw [e]; exact .inr rfl
  · obtain ⟨_, _, _, _, _, _, _, _, hq, _⟩ := refreshFor_some e
    exact .inl hq

/-- The expiry transition changes the requested scopes, attempts and limit
not at all. -/
theorem onExpiry_keeps (st : State) (k : OpKey) :
    (onExpiry st k).2.requested = st.requested ∧ (onExpiry st k).2.attempts = st.attempts ∧
      (onExpiry st k).2.limit = st.limit := by
  unfold onExpiry
  split
  · rename_i d st' h
    obtain ⟨_, _, _, _, _, _, _, _, hq, ha, hl, _⟩ := refreshFor_some h
    exact ⟨hq, ha, hl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- **One step never drops a requested scope** — on the `401` path, the `403`
path, a success and a token response alike. -/
theorem step_monotone (st : State) (e : Event) {s : String} (h : s ∈ st.requested) :
    s ∈ (step st e).2.requested := by
  cases e with
  | refused k r =>
    show s ∈ (onRefusal st k r).2.requested
    rcases onRefusal_requested st k r with e | e <;> rw [e]
    · exact h
    · exact (stepUpScopes_keeps _ _).1 s h
  | expired k => show s ∈ (onExpiry st k).2.requested; rw [(onExpiry_keeps st k).1]; exact h
  | succeeded k => exact h
  | obtained a g t => exact (stepUpScopes_keeps _ _).1 s h
  | refreshed g t => exact h
  | refreshFailed => exact h

/-- **Requested scopes never shrink**, over any run of the machine. -/
theorem requested_monotone (st : State) (es : List Event) {s : String} (h : s ∈ st.requested) :
    s ∈ (run st es).requested := by
  induction es generalizing st with
  | nil => exact h
  | cons e es ih => exact ih _ (step_monotone st e h)

/-- **What an authorization asks for**: every scope asked before and every
scope the challenge names; and the challenge passed on is the refusal's. -/
theorem onRefusal_keeps {st : State} {k : OpKey} {r : Refusal} {ch : Option BearerChallenge}
    {ask : Ask} {st' : State} (h : onRefusal st k r = (.authorize ch ask, st')) :
    (∀ s ∈ st.requested, s ∈ ask.asked) ∧ (∀ s ∈ r.challenged, s ∈ ask.asked) ∧ ch = r.challenge := by
  have key : ask = ⟨if (stepUpScopes st.requested r.challenged).isEmpty then none
      else some (stepUpScopes st.requested r.challenged), r.authn.1, r.authn.2⟩ ∧ ch = r.challenge := by
    rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
    · rw [e] at h; cases h
    · rw [e] at h
      simp only [authorizeFor, Prod.mk.injEq, Decision.authorize.injEq] at h
      exact ⟨h.1.2.symm, h.1.1.symm⟩
    · obtain ⟨_, hd, _⟩ := refreshFor_some e
      rw [h] at hd; cases hd
  obtain ⟨rfl, rfl⟩ := key
  have keeps := stepUpScopes_keeps st.requested r.challenged
  by_cases he : (stepUpScopes st.requested r.challenged).isEmpty
  · have nil : stepUpScopes st.requested r.challenged = [] := List.isEmpty_iff.mp he
    refine ⟨fun s hs => ?_, fun s hs => ?_, rfl⟩
    · have := keeps.1 s hs; rw [nil] at this; cases this
    · have := keeps.2 s hs; rw [nil] at this; cases this
  · simp only [Ask.asked, he, ite_false, Option.getD_some, Bool.false_eq_true]
    exact ⟨keeps.1, keeps.2, trivial⟩

/-- **A step-up asks for what the challenge named** (RFC 9470 §4): every
authorization the machine decides carries the refusal's `acr_values` and
`max_age` — so a client cannot answer `insufficient_user_authentication` with
an authorization request that would return the same token. -/
theorem onRefusal_authn {st : State} {k : OpKey} {r : Refusal} {ch : Option BearerChallenge}
    {ask : Ask} {st' : State} (h : onRefusal st k r = (.authorize ch ask, st')) :
    ask.acrValues = r.authn.1 ∧ ask.maxAge = r.authn.2 := by
  rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
  · rw [e] at h; cases h
  · rw [e] at h
    simp only [authorizeFor, Prod.mk.injEq, Decision.authorize.injEq] at h
    rw [← h.1.2]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, hd, _⟩ := refreshFor_some e
    rw [h] at hd; cases hd

/-- …and a step-up refusal is answered with an authorization while attempts
remain (never `rejectedFresh`). -/
theorem onRefusal_userAuthentication (st : State) (k : OpKey) (c : BearerChallenge)
    (hl : st.count k < st.limit) :
    onRefusal st k (.userAuthentication c) = authorizeFor st k (.userAuthentication c) := by
  unfold onRefusal; simp [Nat.not_le.mpr hl]

/-- The default choice (`Ask.scopes = none`) happens only when there is
nothing to keep: nothing asked before, nothing challenged. -/
theorem onRefusal_default {st : State} {k : OpKey} {r : Refusal} {ch : Option BearerChallenge}
    {ask : Ask} {st' : State} (h : onRefusal st k r = (.authorize ch ask, st'))
    (hn : ask.scopes = none) : st.requested = [] ∧ r.challenged = [] := by
  obtain ⟨h1, h2, _⟩ := onRefusal_keeps h
  have e : ask.asked = [] := by simp [Ask.asked, hn]
  rw [e] at h1 h2
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_,
          List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_⟩
  · exact List.not_mem_nil (h1 s hs)
  · exact List.not_mem_nil (h2 s hs)

/-! ## At most `limit` authorizations per operation -/

theorem count_setCount_self (st : State) (k : OpKey) (n : Nat) : (st.setCount k n).count k = n := by
  simp [State.setCount, State.count]

theorem count_setCount_other (st : State) {k k' : OpKey} (n : Nat) (hk : k' ≠ k) :
    (st.setCount k' n).count k = st.count k := by
  have hb : (k' == k) = false := by simp [hk]
  simp only [State.setCount, State.count, List.find?_cons, hb]
  congr 2
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : x.1 = k
  · simp [hx, Ne.symm hk]
  · simp [hx]

theorem count_clear_other (st : State) {k k' : OpKey} (hk : k' ≠ k) :
    (st.clear k').count k = st.count k := by
  simp only [State.clear, State.count]
  congr 2
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : x.1 = k
  · simp [hx, Ne.symm hk]
  · simp [hx]

/-- Does event `e`, with decision `d`, run an authorization for `k`? -/
def authorizesAt (k : OpKey) : Event → Option Decision → Bool
  | .refused k' _, some (.authorize _ _) => k' == k
  | _, _ => false

/-- How many authorizations a run performs for operation `k`. -/
def authorizations (k : OpKey) : State → List Event → Nat
  | _, [] => 0
  | st, e :: es => (if authorizesAt k e (step st e).1 then 1 else 0) + authorizations k (step st e).2 es

/-- Does `e` reset `k`'s attempts? Only `k`'s own success does. -/
def Event.resets (k : OpKey) : Event → Prop
  | .succeeded k' => k' = k
  | _ => False

theorem step_limit (st : State) (e : Event) : (step st e).2.limit = st.limit := by
  cases e with
  | refused k r =>
    show (onRefusal st k r).2.limit = st.limit
    rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
    · rw [e]
    · rw [e]; rfl
    · exact (refreshFor_some e).choose_spec.2.2.2.2.2.2.2.2.2.1
  | expired k => exact (onExpiry_keeps st k).2.2
  | succeeded => rfl
  | obtained => rfl
  | refreshed => rfl
  | refreshFailed => rfl

/-- One step, for operation `k`: either it authorizes for `k`, below the limit,
and `k`'s count goes up by one; or it does not, and `k`'s count is unchanged. -/
theorem step_count (st : State) (k : OpKey) (e : Event) (he : ¬ e.resets k) :
    (authorizesAt k e (step st e).1 = true ∧ st.count k < st.limit ∧
      (step st e).2.count k = st.count k + 1) ∨
    (authorizesAt k e (step st e).1 = false ∧ (step st e).2.count k = st.count k) := by
  cases e with
  | refused k' r =>
    show (authorizesAt k (.refused k' r) (some (onRefusal st k' r).1) = true ∧ _ ∧
        (onRefusal st k' r).2.count k = _) ∨
      (authorizesAt k (.refused k' r) (some (onRefusal st k' r).1) = false ∧
        (onRefusal st k' r).2.count k = _)
    rcases onRefusal_cases st k' r with ⟨w, e⟩ | ⟨e, hlt⟩ | e
    · rw [e]; exact .inr ⟨rfl, rfl⟩
    · by_cases hk : k' = k
      · subst hk
        rw [e]
        exact .inl ⟨by simp [authorizeFor, authorizesAt], hlt, count_setCount_self _ _ _⟩
      · right
        have hb : (k' == k) = false := by simp [hk]
        rw [e]
        exact ⟨by simp [authorizeFor, authorizesAt, hb], count_setCount_other st _ hk⟩
    · right
      obtain ⟨ask, hd, _, _, _, _, _, _, _, ha, _⟩ := refreshFor_some e
      refine ⟨by simp [authorizesAt, hd], ?_⟩
      simp only [State.count, ha]
  | expired k' =>
    right
    refine ⟨?_, ?_⟩
    · cases h : (onExpiry st k').1 with
      | none => simp [authorizesAt]
      | some d => simp [authorizesAt]
    · show (onExpiry st k').2.count k = st.count k
      simp only [State.count, (onExpiry_keeps st k').2.1]
  | succeeded k' =>
    right
    exact ⟨rfl, count_clear_other st (fun h => he h)⟩
  | obtained a g t => exact .inr ⟨rfl, rfl⟩
  | refreshed g t => exact .inr ⟨rfl, rfl⟩
  | refreshFailed => exact .inr ⟨rfl, rfl⟩

/-- **The retry limit, per (resource, operation)**: in any run in which `k`
does not succeed, the machine authorizes for `k` at most `limit − count k`
times — so at most `limit` times from a fresh count, and never again once the
limit is reached, across calls. Other operations' refusals, successes and
tokens do not raise it. -/
theorem authorizations_bounded (k : OpKey) (st : State) (es : List Event)
    (h : ∀ e ∈ es, ¬ e.resets k) : authorizations k st es ≤ st.limit - st.count k := by
  induction es generalizing st with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have ih' := ih (step st e).2 (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [step_limit] at ih'
    simp only [authorizations]
    rcases step_count st k e (h e (List.mem_cons_self ..)) with ⟨ha, hlt, hc⟩ | ⟨ha, hc⟩
    · rw [ha, ite_eq_left rfl]; rw [hc] at ih'; omega
    · rw [ha]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; rw [hc] at ih'; exact ih'

/-- From a fresh machine: at most `limit` authorizations for any operation
before it first succeeds. -/
theorem init_authorizations_bounded (limit : Nat) (seed : List String) (k : OpKey) (es : List Event)
    (h : ∀ e ∈ es, ¬ e.resets k) : authorizations k (init limit seed) es ≤ limit := by
  have := authorizations_bounded k (init limit seed) es h
  simpa [init, State.count] using this

/-! ## The properties have teeth -/

/-- An implementation of the refusal transition. -/
abbrev OnRefusal := State → OpKey → Refusal → Decision × State

/-- **What every re-authorization must ask for**: every scope asked before and
every scope the challenge names. -/
def Keeps (f : OnRefusal) : Prop :=
  ∀ st k r ch ask st', f st k r = (.authorize ch ask, st') →
    (∀ s ∈ st.requested, s ∈ ask.asked) ∧ (∀ s ∈ r.challenged, s ∈ ask.asked)

theorem onRefusal_keeps' : Keeps onRefusal := fun _ _ _ _ _ _ h =>
  ⟨(onRefusal_keeps h).1, (onRefusal_keeps h).2.1⟩

/-- **Today's `401` path, until 2026-10-20**: the channel ran
`Auth.authorize … ch` with no scopes after a `401`, i.e. the challenge's
scopes or the metadata default — whatever earlier step-ups had added was not
asked for. The `403` path did use the union, so the counter is the real
machine with the requested set forgotten on `401` only. -/
def forgetfulOn401 : OnRefusal := fun st k r =>
  match r with
  | .unauthorized _ => onRefusal { st with requested := [] } k r
  | .insufficientScope _ | .userAuthentication _ => onRefusal st k r

/-- A client that stepped up to `files:read files:write`, then got a `401`
naming nothing (its token expired). -/
def steppedUp : State :=
  { limit := 3, requested := ["files:read", "files:write"], granted := ["files:read", "files:write"]
    attempts := [] }

def opRead : OpKey := { resource := "https://mcp.example.com/mcp", method := "tools/call", name := some "read" }

/-- **The union has teeth on the `401` path**: the forgetful machine asks for
nothing explicit, dropping `files:write` — the regression this Spec pins. -/
def keepsSpec : Formality.Spec OnRefusal where
  prop := Keeps
  impl := onRefusal
  satisfies := onRefusal_keeps'
  counter := forgetfulOn401
  rejects := by
    intro h
    have e : forgetfulOn401 steppedUp opRead (.unauthorized none) =
        (.authorize none ⟨none, [], none⟩, { steppedUp with requested := [], attempts := [(opRead, 1)] }) := rfl
    have := (h _ _ _ _ _ _ e).1 "files:write" (by decide)
    cases this

/-- **`Auth.lean` until 2026-10-20**: a configured scope set (`Config.scopes`)
overrode a `401`'s challenge — `scopes?.getD (cfg.scopes.getD …)` — so a
least-privilege client asked for its own choice and not for what the server
said the operation needs. As a machine: a non-empty `requested` set wins over
the `401` challenge. -/
def configOverrides : OnRefusal := fun st k r =>
  match r with
  | .unauthorized c =>
    if st.requested.isEmpty then onRefusal st k r
    else onRefusal st k (.unauthorized (c.map ({ · with scope := [] })))
  | .insufficientScope _ | .userAuthentication _ => onRefusal st k r

def readOnlyClient : State := { limit := 3, requested := ["files:read"], granted := [], attempts := [] }

def writeChallenge : BearerChallenge :=
  { resourceMetadata := some "https://mcp.example.com/.well-known/oauth-protected-resource/mcp"
    scope := ["files:write"], error := none, errorDescription := none }

/-- **The challenge is authoritative**: the overriding client does not ask for
the `files:write` the `401` names. -/
def authoritativeSpec : Formality.Spec OnRefusal where
  prop := Keeps
  impl := onRefusal
  satisfies := onRefusal_keeps'
  counter := configOverrides
  rejects := by
    intro h
    have e : configOverrides readOnlyClient opRead (.unauthorized (some writeChallenge)) =
        (.authorize (some { writeChallenge with scope := [] }) ⟨some ["files:read"], [], none⟩,
         { readOnlyClient with attempts := [(opRead, 1)] }) := rfl
    have := (h _ _ _ _ _ _ e).2 "files:write" (by decide)
    revert this
    decide

/-! ## Nothing beyond the refusal (RFC 9728 §7.2, MCP least privilege)

RFC 9728 §7.2: "The client SHOULD … request tokens with as limited a scope as
possible for the given operation"; MCP: "requesting only the scopes necessary
for their intended operations". What the client knows of an operation's need
is what the server's challenge names, so the machine's half of the rule is
that it invents nothing: an authorization asks for what was asked before and
what this refusal names, and for nothing else. What was asked before is the
operator's seed (`Auth.Config.scopes`) and earlier challenges; the one wider
choice, all of `scopes_supported` when neither seed nor challenge names any,
is MCP's "Scope Selection Strategy" (`Discovery.initialScopes_sources`). -/

/-- **An authorization asks for nothing the client was not already asking
for or the refusal did not name.** With `onRefusal_keeps`, the asked set is
exactly the union. -/
theorem onRefusal_only {st : State} {k : OpKey} {r : Refusal} {ch : Option BearerChallenge}
    {ask : Ask} {st' : State} (h : onRefusal st k r = (.authorize ch ask, st')) :
    ∀ s ∈ ask.asked, s ∈ st.requested ∨ s ∈ r.challenged := by
  have key : ask = ⟨if (stepUpScopes st.requested r.challenged).isEmpty then none
      else some (stepUpScopes st.requested r.challenged), r.authn.1, r.authn.2⟩ := by
    rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
    · rw [e] at h; cases h
    · rw [e] at h
      simp only [authorizeFor, Prod.mk.injEq, Decision.authorize.injEq] at h
      exact h.1.2.symm
    · obtain ⟨_, hd, _⟩ := refreshFor_some e
      rw [h] at hd; cases hd
  subst key
  intro s hs
  have hs' : s ∈ stepUpScopes st.requested r.challenged := by
    by_cases he : (stepUpScopes st.requested r.challenged).isEmpty
    · simp [Ask.asked, he] at hs
    · simpa [Ask.asked, he] using hs
  rcases List.mem_append.mp hs' with h1 | h2
  · exact .inl h1
  · exact .inr (List.mem_filter.mp h2).1

/-! ## A new challenge is followed (RFC 9728 §5.2)

"At any point … the protected resource MAY respond with a new
WWW-Authenticate challenge that includes a value for the protected resource
metadata URL to indicate that its metadata may have changed. If the client
receives such a WWW-Authenticate response, it SHOULD retrieve the updated
protected resource metadata and use the new metadata values obtained, after
validating them as described in Section 3.3."

The machine's half: every authorization it decides is handed the challenge
of the refusal it answers (`FollowsChallenge`), and after an operation
succeeds the next `401` for it is answered with one (`onSuccess_refetches`).
The flow's half is `Discovery.prmCandidates_challenge`: with a challenge
naming a metadata URL, that URL is the one candidate, validated against the
request URL (`Oauth.parseResourceMetadata_resource`). There is no cache to
go stale: `Auth.authorize` takes no metadata, only the challenge (by its type),
so every authorization fetches the document the current challenge names. -/

/-- **Every authorization is handed the challenge of the refusal it answers.** -/
def FollowsChallenge (f : OnRefusal) : Prop :=
  ∀ st k r ch ask st', f st k r = (.authorize ch ask, st') → ch = r.challenge

theorem onRefusal_followsChallenge : FollowsChallenge onRefusal :=
  fun _ _ _ _ _ _ h => (onRefusal_keeps h).2.2

theorem count_clear_self (st : State) (k : OpKey) : (st.clear k).count k = 0 := by
  simp only [State.clear, State.count]
  rw [List.find?_filter, List.find?_eq_none.mpr (by simp)]
  rfl

/-- No refresh without a held token. -/
theorem refreshFor_unheld {st : State} (k : OpKey) (r : Refusal) (hn : ∀ t, st.custody ≠ .held t) :
    refreshFor st k r = none := by
  unfold refreshFor
  split
  · rename_i t ht; exact absurd ht (hn t)
  · rfl

/-- At most one refresh per operation between its successes. -/
theorem refreshFor_once {st : State} {k : OpKey} (r : Refusal) (hk : k ∈ st.refreshedFor) :
    refreshFor st k r = none := by
  unfold refreshFor
  split
  · have : st.refreshedFor.contains k = true := List.contains_iff_mem.mpr hk
    rw [this, Bool.true_or]; rfl
  · rfl

/-- **After an operation succeeds, a `401` for it is answered by fetching what
the challenge names** — when the client holds no refresh token: the machine
authorizes, handing on this challenge, and the flow's one candidate is the
challenge's metadata URL, bound to the request URL (RFC 9728 §3.3). Nothing
about the previous document survives the call. When it holds one, the first
`401` is a refresh (`refreshFor`) and the next is this
(`afterRefresh_refetches`). -/
theorem onSuccess_refetches (st : State) (k : OpKey) (e : ResourceIndicator) {c : BearerChallenge}
    {u : String} (hl : 0 < st.limit) (hu : c.resourceMetadata = some u) (hn : ∀ t, st.custody ≠ .held t) :
    (∃ ask st', onRefusal (onSuccess st k) k (.unauthorized (some c)) = (.authorize (some c) ask, st'))
      ∧ prmCandidates e (some c) = [⟨u, e, true⟩] := by
  refine ⟨?_, prmCandidates_challenge hu⟩
  have h0 : (onSuccess st k).count k = 0 := count_clear_self st k
  have hlim : (onSuccess st k).limit = st.limit := rfl
  have hnr : refreshFor (onSuccess st k) k (.unauthorized (some c)) = none :=
    refreshFor_unheld k _ (fun t h => hn t h)
  have hr : onRefusal (onSuccess st k) k (.unauthorized (some c))
      = authorizeFor (onSuccess st k) k (.unauthorized (some c)) := by
    unfold onRefusal; rw [h0, hlim]; simp [Nat.not_le.mpr hl, hnr]
  rw [hr]
  exact ⟨_, _, rfl⟩

/-- **…and after a refresh, the next `401` for that operation is an
authorization following its challenge** (RFC 9728 §5.2): the refreshed token
was refused too, so the metadata the server names is fetched again. A refresh
precedes re-discovery by one round trip — the declared order. -/
theorem afterRefresh_refetches {st : State} {k : OpKey} {r : Refusal} {d : Decision} {st' : State}
    (h : refreshFor st k r = some (d, st')) (c : Option BearerChallenge) (hz : st'.count k = 0)
    (hl : 0 < st'.limit) :
    ∃ ask st'', onRefusal st' k (.unauthorized c) = (.authorize c ask, st'') := by
  obtain ⟨_, _, _, _, _, _, hrf, _⟩ := refreshFor_some h
  have hnr : refreshFor st' k (.unauthorized c) = none := refreshFor_once _ (by rw [hrf]; simp)
  have hr : onRefusal st' k (.unauthorized c) = authorizeFor st' k (.unauthorized c) := by
    unfold onRefusal; rw [hz]; simp [Nat.not_le.mpr hl, hnr]
  rw [hr]
  exact ⟨_, _, rfl⟩

/-- **The client that discovers once, the counter**: it re-authorizes without
the new challenge, so it goes back to the well-known URLs rather than the
metadata URL the resource server just named — the document §5.2 says may have
changed. -/
def discoverOnce : OnRefusal := fun st k r =>
  match onRefusal st k r with
  | (.authorize _ ask, st') => (.authorize none ask, st')
  | d => d

/-- **The challenge is followed, with teeth**: the counter drops the
`resource_metadata` a fresh `401` names. -/
def refetchSpec : Formality.Spec OnRefusal where
  prop := FollowsChallenge
  impl := onRefusal
  satisfies := onRefusal_followsChallenge
  counter := discoverOnce
  rejects := by
    intro h
    obtain ⟨ask, st', e⟩ : ∃ ask st', discoverOnce readOnlyClient opRead (.unauthorized (some writeChallenge))
        = (.authorize none ask, st') := ⟨_, _, rfl⟩
    have := h _ _ _ _ _ _ e
    cases this

/-! ## A refresh never widens (RFC 6749 §6)

"The requested scope MUST NOT include any scope not originally granted by the
resource owner." The machine's refresh asks for the current token's granted
scope — what the authorization server's last token response said it granted
(`Discovery.grantedScopes`) — and is not decided at all when the refusal
names a scope outside it (a step-up is an authorization, never a refresh). -/

/-- **Every refresh the machine decides asks for nothing the current token was
not granted** — on a `401` and on the client's own expiry alike. -/
theorem refresh_scope_granted {st : State} {k : OpKey} {r : Refusal} {ask : RefreshAsk} {st' : State}
    (h : onRefusal st k r = (.refresh ask, st')) : ∀ s ∈ ask.scope, s ∈ st.granted := by
  rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
  · rw [h] at e; cases e
  · rw [h] at e; simp [authorizeFor] at e
  · rw [h] at e
    obtain ⟨a, hd, hs, _⟩ := refreshFor_some e
    cases hd
    rw [hs]; exact fun _ h => h

theorem expiry_scope_granted {st : State} {k : OpKey} {ask : RefreshAsk} {st' : State}
    (h : onExpiry st k = (some (.refresh ask), st')) : ∀ s ∈ ask.scope, s ∈ st.granted := by
  unfold onExpiry at h
  split at h
  · rename_i d st'' hr
    cases h
    obtain ⟨a, hd, hs, _⟩ := refreshFor_some hr
    cases hd
    rw [hs]; exact fun _ h => h
  · cases h

/-- **…and a refusal naming a scope the token was not granted is never
answered with a refresh.** -/
theorem refresh_not_widening {st : State} {k : OpKey} {r : Refusal} {ask : RefreshAsk} {st' : State}
    (h : onRefusal st k r = (.refresh ask, st')) : subsetOf r.challenged st.granted = true := by
  rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
  · rw [h] at e; cases e
  · rw [h] at e; simp [authorizeFor] at e
  · rw [h] at e; exact (refreshFor_some e).choose_spec.2.2.2.2.2.2.1

/-- **The property**: every refresh a transition decides asks for scopes the
current token was granted. -/
def RefreshNarrows (f : OnRefusal) : Prop :=
  ∀ st k r ask st', f st k r = (.refresh ask, st') → ∀ s ∈ ask.scope, s ∈ st.granted

/-- **The plausible wrong refresh**: ask for what an authorization would — the
union of everything requested and the challenge (`stepUpScopes`) — reusing
the step-up's scope computation. When the authorization server granted less
than was asked (RFC 6749 §3.3 lets it), that asks for a scope "not originally
granted". -/
@[no_expose] def refreshAsksRequested : OnRefusal := fun st k r =>
  match onRefusal st k r with
  | (.refresh ask, st') => (.refresh ⟨ask.token, stepUpScopes st.requested r.challenged⟩, st')
  | d => d

/-- Two refresh tokens for the fixtures (never sent anywhere). -/
def tokenA : ClientRefreshToken := .ofValid "rt-a" (by decide)
def tokenB : ClientRefreshToken := .ofValid "rt-b" (by decide)

theorem tokenB_ne_tokenA : tokenB ≠ tokenA := ClientRefreshToken.ofValid_ne (by decide)

/-- A client that asked for `files:read files:write`, was granted only
`files:read`, holds a refresh token, and has just been told its token
expired. -/
def grantedLess : State :=
  { limit := 3, requested := ["files:read", "files:write"], granted := ["files:read"], attempts := []
    custody := .held tokenA }

/-- **A refresh never widens, with teeth**: the counter asks for `files:write`,
which the authorization server never granted. -/
def refreshNarrowSpec : Formality.Spec OnRefusal where
  prop := RefreshNarrows
  impl := onRefusal
  satisfies := fun _ _ _ _ _ h => refresh_scope_granted h
  counter := refreshAsksRequested
  rejects := by
    intro h
    have e : refreshAsksRequested grantedLess opRead (.unauthorized none) =
        (.refresh ⟨tokenA, ["files:read", "files:write"]⟩,
         { grantedLess with custody := .inFlight tokenA, refreshedFor := [opRead] }) := rfl
    have := h _ _ _ _ _ e "files:write" (by simp)
    revert this; decide

/-! ## A refresh token is sent at most once per issue (RFC 6749 §6, RFC 9700 §4.14.2)

After a refresh the client sent with `t`, the authorization server's answer
**retires** `t` when it rotated (`refreshed _ (some n)`, `n ≠ t`), and the
client retires it itself when the refresh did not succeed (`refreshFailed`).
From then on — until an authorization server hands `t` back, which none
that rotates will — the machine neither holds `t` nor decides a refresh
that sends it, whatever happens: other operations' refusals, successes,
expiries, authorizations and refreshes. -/

/-- An event in which an authorization server hands the client `t`. -/
def Supplies (t : ClientRefreshToken) : Event → Prop
  | .obtained _ _ (some u) | .refreshed _ (some u) => u = t
  | _ => False

/-- An event that retires `t`, sent and in flight. -/
def Retiring (t : ClientRefreshToken) : Event → Prop
  | .refreshed _ (some n) => n ≠ t
  | .refreshFailed => True
  | _ => False

/-- A transition function, over events (`step` is one). -/
abbrev Step := State → Event → Option Decision × State

/-- The decisions a run takes. -/
def decisions (f : Step) : State → List Event → List (Option Decision)
  | _, [] => []
  | st, e :: es => (f st e).1 :: decisions f (f st e).2 es

/-- The state after a run. -/
def runWith (f : Step) : State → List Event → State
  | st, [] => st
  | st, e :: es => runWith f (f st e).2 es

/-- **One step keeps `t` out**: a state that does not hold `t`, given an event
that does not supply it, decides nothing that sends `t` and ends holding
nothing of `t`. -/
theorem step_keeps_out {st : State} {t : ClientRefreshToken} (hs : ¬ st.custody.Mentions t) (e : Event)
    (he : ¬ Supplies t e) :
    ((step st e).1.bind Decision.sends ≠ some t) ∧ ¬ (step st e).2.custody.Mentions t := by
  -- A refresh decision sends the token `held`, which is not `t`; its state holds it in flight.
  have viaRefresh : ∀ (k : OpKey) (r : Refusal) (p : Decision × State), refreshFor st k r = some p →
      p.1.sends ≠ some t ∧ ¬ p.2.custody.Mentions t := by
    intro k r p hp
    obtain ⟨ask, hd, _, hh, hf, _⟩ := refreshFor_some hp
    rw [hh] at hs
    refine ⟨by rw [hd]; intro h; apply hs; exact Option.some.inj h, ?_⟩
    rw [hf]; exact hs
  cases e with
  | refused k r =>
    show (some (onRefusal st k r).1).bind Decision.sends ≠ some t ∧ ¬ (onRefusal st k r).2.custody.Mentions t
    rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
    · rw [e]; exact ⟨by simp [Decision.sends], hs⟩
    · rw [e]; exact ⟨by simp [authorizeFor, Decision.sends], hs⟩
    · have := viaRefresh k r _ e
      exact ⟨by simpa using this.1, this.2⟩
  | expired k =>
    show (onExpiry st k).1.bind Decision.sends ≠ some t ∧ ¬ (onExpiry st k).2.custody.Mentions t
    unfold onExpiry
    split
    · rename_i d st' hr
      have := viaRefresh k _ _ hr
      exact ⟨by simpa using this.1, this.2⟩
    · exact ⟨by simp, hs⟩
  | succeeded k => exact ⟨by simp [step], hs⟩
  | obtained a g u =>
    refine ⟨by simp [step], ?_⟩
    cases u with
    | none => simp [step, onToken, Custody.Mentions]
    | some u => simpa [step, onToken, Custody.Mentions, Supplies] using he
  | refreshed g u =>
    refine ⟨by simp [step], ?_⟩
    cases u with
    | some u => simpa [step, onRefreshed, Custody.Mentions, Supplies] using he
    | none =>
      show ¬ (onRefreshed st g none).custody.Mentions t
      unfold onRefreshed
      cases hc : st.custody with
      | none => simp [Custody.Mentions]
      | held u => rw [hc] at hs; simpa [Custody.Mentions] using hs
      | inFlight u => rw [hc] at hs; simpa [Custody.Mentions] using hs
  | refreshFailed =>
    refine ⟨by simp [step], ?_⟩
    show ¬ (onRefreshFailed st).custody.Mentions t
    unfold onRefreshFailed
    cases hc : st.custody with
    | none => simp [Custody.Mentions]
    | held u => rw [hc] at hs; simpa [Custody.Mentions] using hs
    | inFlight u => simp [Custody.Mentions]

/-- **Over a run**: from a state that does not hold `t`, through events none
of which supplies `t`, no decision sends `t` and the final state holds nothing
of `t`. -/
theorem run_keeps_out {st : State} {t : ClientRefreshToken} (hs : ¬ st.custody.Mentions t) (es : List Event)
    (he : ∀ e ∈ es, ¬ Supplies t e) :
    (∀ d ∈ decisions step st es, d.bind Decision.sends ≠ some t) ∧ ¬ (runWith step st es).custody.Mentions t := by
  induction es generalizing st with
  | nil => exact ⟨by simp [decisions], hs⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := step_keeps_out hs e (he e (List.mem_cons_self ..))
    obtain ⟨ih1, ih2⟩ := ih h2 (fun e' h' => he e' (List.mem_cons_of_mem _ h'))
    refine ⟨?_, ih2⟩
    intro d hd
    simp only [decisions, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h1
    · exact ih1 d hd

/-- **The property**: a refresh token in flight, once retired — rotated away,
or its refresh failed — is never sent again and never held again, until an
authorization server hands it back. -/
def Retires (f : Step) : Prop :=
  ∀ st t e es, st.custody = .inFlight t → Retiring t e → (∀ e' ∈ es, ¬ Supplies t e') →
    (∀ d ∈ decisions f (f st e).2 es, d.bind Decision.sends ≠ some t) ∧
      ¬ (runWith f (f st e).2 es).custody.Mentions t

/-- **The machine retires**: after the retiring event the state holds nothing
of `t` (`onRefreshed` holds the rotated token; `onRefreshFailed` none), and
`run_keeps_out` does the rest. -/
theorem retires_step : Retires step := by
  intro st t e es hf hr he
  apply run_keeps_out _ es he
  cases e with
  | refreshed g u =>
    cases u with
    | some n => simpa [step, onRefreshed, Custody.Mentions, Retiring] using hr
    | none => cases hr
  | refreshFailed => simp [step, onRefreshFailed, hf, Custody.Mentions]
  | refused => cases hr
  | expired => cases hr
  | succeeded => cases hr
  | obtained => cases hr

/-- **The client that retries with the previous token**: on a rotation it
keeps the token it sent instead of the new one — the shell that stores the
new token in one place and refreshes from a variable captured before the
refresh. Its next refresh replays a rotated-out token, which RFC 9700
§4.14.2 answers by revoking the family. -/
def keepsPrevious : Step := fun st e =>
  match e with
  | .refreshed g (some _) => step st (.refreshed g none)
  | e => step st e

/-- **The client that retries after a lost answer**: a refresh whose outcome it
did not learn (a dropped connection, a `5xx`) is treated as not having
happened, and the token sent is used again — the AS may have rotated it
already, and then that is the replay. -/
def retriesAfterFailure : Step := fun st e =>
  match e with
  | .refreshFailed => step st (.refreshed st.granted none)
  | e => step st e

/-- A refresh with `tokenA` in flight. -/
def sentA : State :=
  { limit := 3, requested := ["files:read"], granted := ["files:read"], attempts := []
    custody := .inFlight tokenA, refreshedFor := [] }

/-- **Rotation retires the old token, with teeth**: after the AS rotated
`tokenA` to `tokenB`, the counter's next expiry sends `tokenA` again. -/
def rotationSpec : Formality.Spec Step where
  prop := Retires
  impl := step
  satisfies := retires_step
  counter := keepsPrevious
  rejects := by
    intro h
    have e : decisions keepsPrevious (keepsPrevious sentA (.refreshed ["files:read"] (some tokenB))).2
        [.expired opRead] = [some (.refresh ⟨tokenA, ["files:read"]⟩)] := rfl
    have := (h sentA tokenA (.refreshed ["files:read"] (some tokenB)) [.expired opRead] rfl
      tokenB_ne_tokenA (by simp [Supplies])).1
    rw [e] at this
    exact this _ (List.mem_singleton_self _) rfl

/-- **A refresh whose answer was lost retires its token, with teeth**: the
counter sends `tokenA` again on the next expiry. -/
def lostResponseSpec : Formality.Spec Step where
  prop := Retires
  impl := step
  satisfies := retires_step
  counter := retriesAfterFailure
  rejects := by
    intro h
    have e : decisions retriesAfterFailure (retriesAfterFailure sentA .refreshFailed).2
        [.expired opRead] = [some (.refresh ⟨tokenA, ["files:read"]⟩)] := rfl
    have := (h sentA tokenA .refreshFailed [.expired opRead] rfl trivial (by simp [Supplies])).1
    rw [e] at this
    exact this _ (List.mem_singleton_self _) rfl

/-! ## The client does not assume a refresh token (D-7)

MCP: "MUST NOT assume refresh tokens will be issued" (Refresh Tokens). A token
response without `refresh_token` leaves `Custody.none` (`onToken`), and
`refreshFor` makes a `RefreshAsk` only out of a `held` token, so there is no
decision that refreshes without one: the refusal is answered with an
authorization. -/

/-- An implementation of the decision after a refusal. -/
abbrev Refuser := State → OpKey → Refusal → Decision × State

/-- **Not assuming**: with no refresh token held, the decision sends none, and a
`401` for an operation with attempts left is answered with an authorization —
not a give-up (which would treat the missing token as an error) and not a
refresh. -/
def NoAssume (f : Refuser) : Prop :=
  ∀ st k r, st.custody = .none →
    (f st k r).1.sends = none ∧
    ∀ c, st.count k = 0 → 0 < st.limit →
      ∃ ch ask st', f st k (.unauthorized c) = (.authorize ch ask, st')

/-- With no token held, `refreshFor` has nothing to refresh with. -/
theorem refreshFor_none_of_custody {st : State} (h : st.custody = .none) (k : OpKey) (r : Refusal) :
    refreshFor st k r = none := by
  unfold refreshFor; rw [h]

theorem onRefusal_noAssume : NoAssume onRefusal := by
  intro st k r hc
  refine ⟨?_, fun c h0 hl => ?_⟩
  · rcases onRefusal_cases st k r with ⟨w, e⟩ | ⟨e, _⟩ | e
    · rw [e]; rfl
    · rw [e]; rfl
    · rw [refreshFor_none_of_custody hc] at e; cases e
  · have hn : ¬ st.limit ≤ 0 := by omega
    unfold onRefusal
    simp only [h0, hn, ite_false, Nat.lt_irrefl, refreshFor_none_of_custody hc]
    exact ⟨_, _, _, rfl⟩

/-- **After a token response with no `refresh_token`, the machine holds none
and answers an expired-token refusal with `authorize`, never `refresh`**: the
custody is `none`; the client's own expiry decides nothing (no pre-emptive
refresh); and any refusal's decision sends no refresh token, with a `401` for an
operation with attempts left an authorization. -/
theorem noRefresh_reauthorizes (st : State) (asked granted : List String) (k : OpKey) :
    let st1 := (step st (.obtained asked granted none)).2
    st1.custody = .none ∧ (onExpiry st1 k).1 = none ∧
    (∀ r, (onRefusal st1 k r).1.sends = none) ∧
    (st1.count k = 0 → 0 < st1.limit →
      ∀ c, ∃ ch ask st', onRefusal st1 k (.unauthorized c) = (.authorize ch ask, st')) := by
  intro st1
  have hc : st1.custody = .none := rfl
  refine ⟨hc, ?_, fun r => (onRefusal_noAssume st1 k r hc).1, fun h0 hl c => ?_⟩
  · unfold onExpiry; rw [refreshFor_none_of_custody hc]
  · exact (onRefusal_noAssume st1 k (.unauthorized c) hc).2 c h0 hl

/-- **The client that treats a missing refresh token as an error**: an
expired-token `401` with no token to refresh with is a give-up, not the
authorization MCP's client must fall back to. -/
def errorsOnMissing : Refuser := fun st k r =>
  match r with
  | .unauthorized _ => (.giveUp .rejectedFresh, st)
  | _ => onRefusal st k r

/-- A machine that holds no refresh token and has authorized nothing. -/
def noTokenState : State :=
  { limit := 3, requested := ["files:read"], granted := ["files:read"], attempts := [] }

/-- **Not assuming refresh tokens, with teeth**: the counter gives up where
no token is held. -/
def noAssumeSpec : Formality.Spec Refuser where
  prop := NoAssume
  impl := onRefusal
  satisfies := onRefusal_noAssume
  counter := errorsOnMissing
  rejects := by
    intro h
    obtain ⟨ch, ask, st', e⟩ := (h noTokenState opRead (.unauthorized none) rfl).2 none rfl (by decide)
    simp [errorsOnMissing] at e

/-! ## Examples, evaluated -/

-- A 401 with no challenge, nothing asked: MCP's default choice.
#guard match (onRefusal (init 3 []) opRead (.unauthorized none)).1 with
  | .authorize none a => a.scopes == none | _ => false
-- A least-privilege seed is asked for, and the challenge is added to it.
#guard match (onRefusal (init 3 ["files:read"]) opRead (.unauthorized (some writeChallenge))).1 with
  | .authorize _ a => a.scopes == some ["files:read", "files:write"] | _ => false
-- A 403 naming only what the token holds: not a scope problem.
#guard match (onRefusal { steppedUp with granted := ["files:write"] } opRead
    (.insufficientScope writeChallenge)).1 with
  | .giveUp (.notScope none) => true | _ => false
-- A 401 right after authorizing for the same operation: stop.
#guard match (onRefusal (steppedUp.setCount opRead 1) opRead (.unauthorized none)).1 with
  | .giveUp .rejectedFresh => true | _ => false
-- The limit is per operation, and holds across calls until it succeeds.
#guard match (onRefusal (steppedUp.setCount opRead 3) opRead (.insufficientScope writeChallenge)).1 with
  | .giveUp (.exhausted 3) => true | _ => false
#guard match (onRefusal (steppedUp.setCount opRead 3) { opRead with name := some "write" }
    (.insufficientScope { writeChallenge with scope := ["files:admin"] })).1 with
  | .authorize _ _ => true | _ => false
-- A 401 with a refresh token held: a refresh, for the granted scope.
#guard match (onRefusal grantedLess opRead (.unauthorized none)).1 with
  | .refresh a => a.scope == ["files:read"] | _ => false
-- …but not when the challenge names a scope the token was not granted: authorize.
#guard match (onRefusal grantedLess opRead (.unauthorized (some writeChallenge))).1 with
  | .authorize _ a => a.scopes == some ["files:read", "files:write"] | _ => false
-- A 403 step-up is never a refresh.
#guard match (onRefusal grantedLess opRead (.insufficientScope writeChallenge)).1 with
  | .authorize _ _ => true | _ => false
-- After the refresh, the next 401 for the same operation authorizes.
#guard match (onRefusal (onRefusal grantedLess opRead (.unauthorized none)).2 opRead (.unauthorized none)).1 with
  | .authorize _ _ => true | _ => false
-- The client's own clock: a refresh if a token is held, nothing otherwise.
#guard (onExpiry grantedLess opRead).1 matches some (.refresh _)
#guard (onExpiry steppedUp opRead).1 matches none

end McpHttpClient.AuthMachine
