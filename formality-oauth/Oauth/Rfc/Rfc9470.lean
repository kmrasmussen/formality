-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
public import Oauth.Rfc.Rfc6750

public section
@[expose] section

/-!
# `Oauth.Rfc9470` — how strongly, and how recently, the resource owner authenticated

RFC 9470 (OAuth 2.0 Step Up Authentication Challenge Protocol) lets a resource
server say that a token is fine *except* for how its user authenticated: too
weakly (`acr_values`) or too long ago (`max_age`). Its vocabulary is OpenID
Connect Core 1.0 §2's: `acr` (the authentication context class achieved),
`amr` (the methods used; values registered by RFC 8176) and `auth_time` (when
the user last actively authenticated).

OAuth itself is silent on *how* a user authenticates, and so is this module.
It states what an authorization server and a resource server need to agree
on, and nothing about passkeys, passwords or providers:

* `AuthContext` — what an authentication established: `acr`, `amr`,
  `auth_time`. Something else (a sign-in layer, its passkey step)
  produces one; nothing here can.
* `AcrLadder` — **the order of the deployment's levels.** RFC 9470 and OIDC
  treat `acr` values as opaque strings; that `mfa` is stronger than `sfa` is
  a deployment's policy, and this is where it is written down.
* `Requirement` — "at least level L, at most `max_age` seconds ago". A
  resource server states one per route or tool; an authorization server has a
  floor (its deployment policy) and honours a client's request on top.
* `Requirement.met` — the one decision, used by both sides: the AS over the
  context it holds, the RS over a token's claims (RFC 9068 §2.2.1: `acr` and
  `auth_time` are OPTIONAL claims, so both are `Option`s here, and an absent
  claim never satisfies a requirement that names it — fail closed).

## The ladder and the wire

RFC 9470 §3's `acr_values` is "a space-separated string listing the
authentication context class reference values in order of preference. The
protected resource requires one of these values". A requirement here is a
*minimum* on the ladder, so on the wire it is every level at or above it
(`AcrLadder.atOrAbove`), and `mem_atOrAbove` proves the two readings agree:
a value is listed exactly when it meets the minimum. A client that knows
nothing about our ladder and reads only the wire gets the same answer.

## Unknown levels fail closed

A level the ladder does not list has no rank, so `meets` is `false` for it
on either side: a token carrying an `acr` this deployment never defined
satisfies no requirement, and a requirement naming an unknown level is
satisfied by nothing (`meets_unknown_left`, `meets_unknown_right`). `join`
keeps that: the stricter of an unknown level and anything is the unknown one.
-/

namespace Oauth.Rfc9470

/-! ## The vocabulary (OIDC Core §2, RFC 8176) -/

/-- **An authentication context class reference** (OIDC Core §2 `acr`): an
opaque string the deployment defines. Wrapped so it cannot be compared with
a scope, a subject or a client id by mistake. -/
structure Acr where
  wire : String
  deriving DecidableEq, Repr, Hashable

/-- **An authentication method reference** (OIDC Core §2 `amr`), the values
RFC 8176 §2 registers, and the extension a peer may send. -/
inductive Amr where
  | face | fpt | geo | hwk | iris | kba | mca | mfa | otp | pin | pwd | rba
  | retina | sc | sms | swk | tel | user | vbm | wia
  /-- A value RFC 8176 does not register. Read, never produced here. -/
  | other (value : String)
  deriving DecidableEq, Repr

/-- RFC 8176 §2's spelling. -/
def Amr.wire : Amr → String
  | .face => "face" | .fpt => "fpt" | .geo => "geo" | .hwk => "hwk" | .iris => "iris"
  | .kba => "kba" | .mca => "mca" | .mfa => "mfa" | .otp => "otp" | .pin => "pin"
  | .pwd => "pwd" | .rba => "rba" | .retina => "retina" | .sc => "sc" | .sms => "sms"
  | .swk => "swk" | .tel => "tel" | .user => "user" | .vbm => "vbm" | .wia => "wia"
  | .other v => v

/-- **What an authentication established** (OIDC Core §2): the class achieved,
the methods used, and when the user last actively authenticated (seconds
since the epoch). Plain data: what makes one evidence is where it was built
(the sign-in layer's authenticator), not this type. -/
structure AuthContext where
  acr : Acr
  amr : List Amr
  authTime : Nat
  deriving DecidableEq, Repr

/-! ## The ladder -/

/-- **The deployment's assurance levels, weakest first.** -/
structure AcrLadder where
  levels : List Acr
  nodup : levels.Nodup

/-- A level's rank: its position on the ladder; `none` if the ladder does not
list it. -/
def AcrLadder.rank? (l : AcrLadder) (a : Acr) : Option Nat := l.levels.idxOf? a

/-- **`got` is at least `want`**: both are on the ladder and `got` is not
below `want`. An unknown level meets nothing and is met by nothing. -/
def AcrLadder.meets (l : AcrLadder) (got want : Acr) : Bool :=
  match l.rank? got, l.rank? want with
  | some h, some w => w ≤ h
  | _, _ => false

/-- **Meeting a level is being at or above it** — the statement "never below
L", over ranks. -/
theorem AcrLadder.meets_rank {l : AcrLadder} {a w : Acr} (h : l.meets a w = true) :
    ∃ i j, l.rank? a = some i ∧ l.rank? w = some j ∧ j ≤ i := by
  unfold AcrLadder.meets at h
  split at h
  · rename_i i j hi hj; exact ⟨i, j, hi, hj, by simpa using h⟩
  · cases h

theorem AcrLadder.meets_unknown_left {l : AcrLadder} {a w : Acr} (h : l.rank? a = none) :
    l.meets a w = false := by
  unfold AcrLadder.meets; rw [h]

theorem AcrLadder.meets_unknown_right {l : AcrLadder} {a w : Acr} (h : l.rank? w = none) :
    l.meets a w = false := by
  unfold AcrLadder.meets; cases l.rank? a <;> simp [h]

theorem AcrLadder.meets_trans {l : AcrLadder} {a b c : Acr} (h₁ : l.meets a b = true) (h₂ : l.meets b c = true) :
    l.meets a c = true := by
  obtain ⟨i, j, hi, hj, hij⟩ := AcrLadder.meets_rank h₁
  obtain ⟨j', k, hj', hk, hjk⟩ := AcrLadder.meets_rank h₂
  rw [hj] at hj'; cases hj'
  simp only [AcrLadder.meets, hi, hk, decide_eq_true_eq]; omega

/-- **RFC 9470 §3's `acr_values` for a minimum**: every level at or above it,
in the ladder's order. -/
def AcrLadder.atOrAbove (l : AcrLadder) (want : Acr) : List Acr :=
  l.levels.filter (l.meets · want)

/-- **The wire and the minimum agree**: a level is listed exactly when it is a
level of the ladder meeting the minimum. -/
theorem AcrLadder.mem_atOrAbove {l : AcrLadder} {a want : Acr} :
    a ∈ l.atOrAbove want ↔ a ∈ l.levels ∧ l.meets a want = true := by
  simp [AcrLadder.atOrAbove]

/-- The stricter of two levels. An unknown one is the stricter: it is met by
nothing, so a requirement naming it is never satisfied. -/
def AcrLadder.stricter (l : AcrLadder) (a b : Acr) : Acr :=
  match l.rank? a, l.rank? b with
  | some i, some j => if j ≤ i then a else b
  | none, _ => a
  | some _, none => b

theorem AcrLadder.meets_stricter {l : AcrLadder} {x a b : Acr} (h : l.meets x (l.stricter a b) = true) :
    l.meets x a = true ∧ l.meets x b = true := by
  unfold AcrLadder.stricter at h
  split at h
  · rename_i i j hi hj
    have hab : ∀ (hc : j ≤ i), l.meets a b = true := fun hc => by simp [AcrLadder.meets, hi, hj, hc]
    have hba : ∀ (hc : ¬ j ≤ i), l.meets b a = true := fun hc => by
      simp [AcrLadder.meets, hi, hj]; omega
    split at h
    · rename_i hc; exact ⟨h, AcrLadder.meets_trans h (hab hc)⟩
    · rename_i hc; exact ⟨AcrLadder.meets_trans h (hba hc), h⟩
  · rename_i ha; rw [AcrLadder.meets_unknown_right ha] at h; cases h
  · rename_i hb; rw [AcrLadder.meets_unknown_right hb] at h; cases h

/-! ## The requirement and the one decision -/

/-- **What a route, a tool or a deployment requires of an authentication**
(RFC 9470 §3): at least `acr`, and at most `maxAge` seconds since
`auth_time`. `{}` requires nothing. -/
structure Requirement where
  acr : Option Acr := none
  maxAge : Option Nat := none
  deriving DecidableEq, Repr

/-- The level half: no minimum, or an `acr` meeting it. -/
def levelOk (l : AcrLadder) (want : Option Acr) (acr : Option Acr) : Bool :=
  match want, acr with
  | none, _ => true
  | some w, some a => l.meets a w
  | some _, none => false

/-- The age half: no `max_age`, or an `auth_time` at most that old. -/
def ageOk (maxAge : Option Nat) (authTime : Option Nat) (now : Nat) : Bool :=
  match maxAge, authTime with
  | none, _ => true
  | some m, some t => decide (now ≤ t + m)
  | some _, none => false

/-- **The decision**: does an authentication with class `acr` at `authTime`
meet `r` at `now`? Both optional because a token's claims are (RFC 9068
§2.2.1); a requirement naming a claim the token lacks is not met.

`max_age` is "the allowable elapsed time in seconds since the last active
authentication event" (§3): elapsed is `now - authTime`, written
`now ≤ authTime + maxAge` so a clock that puts `auth_time` slightly in the
future is not mistaken for an ancient authentication. -/
def Requirement.met (l : AcrLadder) (r : Requirement) (acr : Option Acr) (authTime : Option Nat) (now : Nat) : Bool :=
  levelOk l r.acr acr && ageOk r.maxAge authTime now

/-- …over a context, which always carries both. -/
def Requirement.metBy (l : AcrLadder) (r : Requirement) (c : AuthContext) (now : Nat) : Bool :=
  r.met l (some c.acr) (some c.authTime) now

/-- **Never below the level**: a met requirement naming `w` was met by an
`acr` that is on the ladder at or above `w`. -/
theorem Requirement.met_acr {l : AcrLadder} {r : Requirement} {acr : Option Acr} {t : Option Nat} {now : Nat}
    {w : Acr} (h : r.met l acr t now = true) (hw : r.acr = some w) :
    ∃ a, acr = some a ∧ l.meets a w = true := by
  simp only [Requirement.met, hw, Bool.and_eq_true] at h
  obtain ⟨h, _⟩ := h
  cases acr with
  | none => simp [levelOk] at h
  | some a => exact ⟨a, rfl, by simpa [levelOk] using h⟩

/-- **Never older than `max_age`**: a met requirement naming `m` was met by an
`auth_time` at most `m` seconds before `now`. -/
theorem Requirement.met_maxAge {l : AcrLadder} {r : Requirement} {acr : Option Acr} {t : Option Nat} {now : Nat}
    {m : Nat} (h : r.met l acr t now = true) (hm : r.maxAge = some m) :
    ∃ at_, t = some at_ ∧ now ≤ at_ + m := by
  simp only [Requirement.met, hm, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  cases t with
  | none => simp [ageOk] at h
  | some a => exact ⟨a, rfl, by simpa [ageOk] using h⟩

/-- An empty requirement is met by anything. -/
theorem Requirement.met_none (l : AcrLadder) (acr : Option Acr) (t : Option Nat) (now : Nat) :
    ({} : Requirement).met l acr t now = true := rfl

/-- **The stricter of two requirements**: the stricter level, the shorter age.
An authorization server honours a client's `acr_values`/`max_age` by joining
them onto its own floor, so honouring a request can only tighten. -/
def Requirement.join (l : AcrLadder) (r s : Requirement) : Requirement :=
  { acr := match r.acr, s.acr with
      | some a, some b => some (l.stricter a b)
      | some a, none => some a
      | none, b => b
    maxAge := match r.maxAge, s.maxAge with
      | some a, some b => some (min a b)
      | some a, none => some a
      | none, b => b }

/-- **Meeting the join meets both** — in particular the floor: whatever a
client asks for, the deployment's own requirement still holds. -/
theorem Requirement.met_join {l : AcrLadder} {r s : Requirement} {acr : Option Acr} {t : Option Nat} {now : Nat}
    (h : (r.join l s).met l acr t now = true) : r.met l acr t now = true ∧ s.met l acr t now = true := by
  simp only [Requirement.met, Bool.and_eq_true] at h ⊢
  obtain ⟨ha, hm⟩ := h
  have hA : levelOk l r.acr acr = true ∧ levelOk l s.acr acr = true := by
    obtain ⟨ra, _⟩ := r; obtain ⟨sa, _⟩ := s
    cases ra <;> cases sa <;> cases acr <;> simp_all [Requirement.join, levelOk]
    exact AcrLadder.meets_stricter ha
  have hM : ageOk r.maxAge t now = true ∧ ageOk s.maxAge t now = true := by
    obtain ⟨_, rm⟩ := r; obtain ⟨_, sm⟩ := s
    cases rm <;> cases sm <;> cases t <;> simp_all [Requirement.join, ageOk] <;> omega
  exact ⟨⟨hA.1, hM.1⟩, ⟨hA.2, hM.2⟩⟩

/-! ## The challenge (RFC 9470 §3) -/

/-- **`acr_values` for a requirement**: every level at or above its minimum
(`AcrLadder.mem_atOrAbove`), by their wire names; empty when it names none. -/
def Requirement.acrValues (l : AcrLadder) (r : Requirement) : List String :=
  match r.acr with
  | some w => (l.atOrAbove w).map (·.wire)
  | none => []

/-- **The refusal a resource server sends for a requirement its token does
not meet**: `401`, `error="insufficient_user_authentication"`, `acr_values`
and `max_age` (RFC 9470 §3), beside whatever the resource always says
(`resource_metadata`, RFC 9728 §5.1). -/
def Requirement.challenge (l : AcrLadder) (r : Requirement) (base : BearerChallenge)
    (why : String := "the authentication behind this token is not sufficient for this request") :
    BearerChallenge :=
  { base with error := some .insufficientUserAuthentication, errorDescription := some why
              acrValues := r.acrValues l, maxAge := r.maxAge }

/-- RFC 9470 §3: the step-up challenge is a `401`. -/
theorem Requirement.challenge_status (l : AcrLadder) (r : Requirement) (base : BearerChallenge) (why : String) :
    (r.challenge l base why).status = 401 := rfl

/-! ## With teeth -/

/-- The shape of a requirement check, as the RS runs it on a token's claims. -/
abbrev Check := AcrLadder → Requirement → Option Acr → Option Nat → Nat → Bool

/-- **The plausible mistake**: check the level, forget the age. A token minted
from a step-up an hour ago still says `acr=mfa`, and this check admits it to
a route that asked for an authentication within five minutes. -/
def metIgnoringAge : Check := fun l r acr _ _ => Requirement.met l { r with maxAge := none } acr none 0

/-- The two levels this stack's deployments use (REFEDS Assurance profiles:
single- and multi-factor), for the counterexample. -/
def sampleLadder : AcrLadder :=
  ⟨[⟨"https://refeds.org/profile/sfa"⟩, ⟨"https://refeds.org/profile/mfa"⟩], by decide⟩

/-- **`max_age` with teeth**: whatever a check admits for a requirement naming
`max_age = m`, it admitted an `auth_time` at most `m` seconds old. Counter:
`metIgnoringAge`, which admits a five-minute requirement with an
authentication from an hour (3600 s) before. -/
def freshnessSpec : Formality.Spec Check where
  prop f := ∀ l r acr t now m, f l r acr t now = true → r.maxAge = some m → ∃ at_, t = some at_ ∧ now ≤ at_ + m
  impl := Requirement.met
  satisfies := fun _ _ _ _ _ _ h hm => Requirement.met_maxAge h hm
  counter := metIgnoringAge
  rejects := by
    intro h
    obtain ⟨a, ha, hle⟩ := h sampleLadder { acr := some ⟨"https://refeds.org/profile/mfa"⟩, maxAge := some 300 }
      (some ⟨"https://refeds.org/profile/mfa"⟩) (some 0) 3600 300 (by decide) rfl
    cases ha; omega

/-- **The level with teeth**: whatever a check admits for a requirement
naming `w`, it admitted an `acr` meeting `w`. Counter: a check that reads
only `max_age` — a fresh single-factor sign-in passes a route that asked for
two factors. -/
def levelSpec : Formality.Spec Check where
  prop f := ∀ l r acr t now w, f l r acr t now = true → r.acr = some w → ∃ a, acr = some a ∧ l.meets a w = true
  impl := Requirement.met
  satisfies := fun _ _ _ _ _ _ h hw => Requirement.met_acr h hw
  counter := fun l r acr t now => Requirement.met l { r with acr := none } acr t now
  rejects := by
    intro h
    obtain ⟨a, ha, hm⟩ := h sampleLadder { acr := some ⟨"https://refeds.org/profile/mfa"⟩ }
      (some ⟨"https://refeds.org/profile/sfa"⟩) (some 0) 0 ⟨"https://refeds.org/profile/mfa"⟩ (by decide) rfl
    cases ha; revert hm; decide

end Oauth.Rfc9470
