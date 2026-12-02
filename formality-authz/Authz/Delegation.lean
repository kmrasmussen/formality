-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Attenuation
public import Authz.Prog

public section
@[expose] section

/-!
# `Authz.Delegation` — token exchange as a row: the act chain, the depth cap, family revocation

Since 2026-11-11: RFC 8693 token exchange for sub-agents,
with five rules — **never wider; an act chain; family revocation down the
delegation depth; a child expires no later than its parent; a configured
depth cap**. This module is the authorization core of all five, generic in the
application's detail type `D` (and so in every `Rar.Registry D`, `Registry.sum`
included). The token endpoint that calls it is a separate package's.

## One fact: `GrantRow.derivedFrom`

An exchange mints a grant ROW whose `derivedFrom` is the subject token's row.
Everything delegation needs is computed from that one column — never stored
beside it, so it cannot disagree with it:

* **the lineage** (`GrantTable.lineage`): the row, its parent, …, back to a
  row a consent minted;
* **the act chain** (`GrantTable.actChain`, RFC 8693 §4.1): the clients along
  the lineage, current actor first, consecutive repeats collapsed (a refresh,
  or an exchange to the same client, is not a new actor);
* **the depth**: the lineage's length less one — derivations of either kind
  (exchange or narrowing refresh), since revocation must follow both;
* **the family** (`GrantTable.family`): the rows whose lineage passes through
  a given row, level by level.

## What is proved

| rule | theorem | `Formality.Spec` (counter) |
|---|---|---|
| never wider | `exchange_attenuates`; `exchange_grant`: the grant is `derive`'s, with the REQUESTED scopes | `deriveSpec`, `deriveRequestSpec` (`Authz.Attenuation`) |
| shared ledger | `exchange_attenuates` (`.ledger`) | the first application's `exchangeSpec` (fresh ledger) |
| act chain only grows; no splicing | `exchange_lineage`, `exchange_actChain`, `exchange_actChain_suffix` | `lineageSpec` (an exchange that replaces the chain) |
| the PEP decides on the current actor alone | `loadGrant_congr`, `run_congr_grants`, `loadGrant_current_actor` | `currentActorSpec` (a loader that checks the root's client) |
| same audience | `exchange_resource`, refused as `.target` | `audienceSpec` (re-audiencing to the requested target) |
| depth ≤ cap | `exchange_bounded`, `Descends.le_cap` | `depthSpec` (no depth check) |
| child exp ≤ parent exp | `exchange_exp_le` | `expSpec` (the AS's fresh lifetime) |
| family revocation | `revokeFamily_revokes`, `revokeFamily_inactive` | `familySpec` (revoke direct children only) |

The SQL that implements family revocation, and its tie to `revokeFamily`, is
`Authz.Sql.revokeFamilyTxn` (`Authz.FamilySql`).

## Why the cap counts derivations, not actors

The rule says "delegation depth at most 3". The cap here bounds the
LINEAGE — every `derive`, a narrowing refresh included — because that is what
revocation has to walk: a refresh child of an exchanged row is a descendant
like any other. Counting actors only would let a refresh hop add a level the
bounded closure does not reach. The cost: a token minted by a narrowing
refresh has one level of delegation fewer. A recorded design decision
(2026-11-11), pending confirmation by the project lead.
-/

namespace Authz

/-! ## The depth cap: a configured parameter -/

/-- **How deep delegation may go** — configured, never a hidden
constant. `maxDepth` bounds a row's derivation depth: a consent's row is depth
0, a row derived from a depth-`d` row is `d + 1`. An exchange whose subject
row is already at `maxDepth` is refused (`ExchangeRefusal.depth`).

Configured by whoever runs the exchange: the token endpoint takes it from
the AS's deployment configuration, `default` unless the deployment says
otherwise; a deployment that deviates names the setting in its conformance
report. `maxDepth := 0` turns exchange off. -/
structure DelegationPolicy where
  maxDepth : Nat
  deriving DecidableEq, Repr

/-- **The configured value**: delegation depth at most 3. -/
def DelegationPolicy.default : DelegationPolicy := ⟨3⟩

section
variable {D : Type}

/-! ## Lookups that survive appending a row -/

theorem GrantTable.grant?_append {t : GrantTable D} {p : Nat} {q : GrantRow D} (u : GrantTable D)
    (h : t.grant? p = some q) : (t ++ u).grant? p = some q := by
  unfold GrantTable.grant? at *
  rw [List.find?_append, h]; rfl

theorem GrantTable.grant?_id {t : GrantTable D} {p : Nat} {q : GrantRow D} (h : t.grant? p = some q) :
    q.id = p := by
  have := List.find?_some h
  simpa using this

theorem GrantTable.grant?_mem {t : GrantTable D} {p : Nat} {q : GrantRow D} (h : t.grant? p = some q) :
    q ∈ t :=
  List.mem_of_find?_eq_some h

/-- **Row ids are a key** — SQLite's `INTEGER PRIMARY KEY`, as a hypothesis on
the model table. -/
def GrantTable.Keyed (t : GrantTable D) : Prop := (t.map (·.id)).Nodup

instance (t : GrantTable D) : Decidable t.Keyed := inferInstanceAs (Decidable (List.Nodup _))

theorem GrantTable.grant?_of_mem {t : GrantTable D} (hk : t.Keyed) {q : GrantRow D} (hq : q ∈ t) :
    t.grant? q.id = some q := by
  induction t with
  | nil => cases hq
  | cons a t ih =>
    simp only [GrantTable.Keyed, List.map_cons, List.nodup_cons, List.mem_map] at hk
    unfold GrantTable.grant? at *
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp
    · have hne : a.id ≠ q.id := fun he => hk.1 ⟨q, hq', he.symm⟩
      have hb : (a.id == q.id) = false := by simp [hne]
      rw [List.find?_cons, hb]
      exact ih hk.2 hq'

/-! ## Lineage: the row and its ancestors -/

/-- **The lineage of `r`**: `r`, the row it was derived from, that row's
parent, …, ending at a row a consent minted (`derivedFrom = none`) — if that
row is reached within `fuel` derivations and every parent is in the table.
`none` otherwise: deeper than the fuel, or a dangling `derived_from`. -/
def GrantTable.lineage (t : GrantTable D) : Nat → GrantRow D → Option (List (GrantRow D))
  | 0, r => match r.derivedFrom with
    | none => some [r]
    | some _ => none
  | n + 1, r => match r.derivedFrom with
    | none => some [r]
    | some p => match t.grant? p with
      | none => none
      | some q => (t.lineage n q).map (r :: ·)

theorem GrantTable.lineage_root (t : GrantTable D) (n : Nat) {r : GrantRow D} (h : r.derivedFrom = none) :
    t.lineage n r = some [r] := by
  cases n <;> simp [GrantTable.lineage, h]

theorem GrantTable.lineage_derived (t : GrantTable D) (n : Nat) {r : GrantRow D} {p : Nat}
    (h : r.derivedFrom = some p) :
    t.lineage (n + 1) r = (t.grant? p).bind fun q => (t.lineage n q).map (r :: ·) := by
  simp only [GrantTable.lineage, h]
  cases t.grant? p <;> rfl

/-- A lineage starts at its row. -/
theorem GrantTable.lineage_head {t : GrantTable D} :
    ∀ {n : Nat} {r : GrantRow D} {l : List (GrantRow D)}, t.lineage n r = some l → ∃ l', l = r :: l'
  | 0, r, l, h => by
    unfold GrantTable.lineage at h
    split at h
    · cases h; exact ⟨[], rfl⟩
    · cases h
  | n + 1, r, l, h => by
    unfold GrantTable.lineage at h
    split at h
    · cases h; exact ⟨[], rfl⟩
    · split at h
      · cases h
      · rename_i q _
        cases hq : t.lineage n q with
        | none => rw [hq] at h; cases h
        | some l' => rw [hq] at h; cases h; exact ⟨l', rfl⟩

/-- A lineage found with `n` fuel has at most `n + 1` rows. -/
theorem GrantTable.lineage_length {t : GrantTable D} :
    ∀ {n : Nat} {r : GrantRow D} {l : List (GrantRow D)}, t.lineage n r = some l → l.length ≤ n + 1
  | 0, r, l, h => by
    unfold GrantTable.lineage at h
    split at h
    · cases h; simp
    · cases h
  | n + 1, r, l, h => by
    unfold GrantTable.lineage at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · rename_i q _
        cases hq : t.lineage n q with
        | none => rw [hq] at h; cases h
        | some l' =>
          rw [hq] at h; cases h
          have := GrantTable.lineage_length hq
          simp; omega

/-- **Fuel is only a bound**: a lineage found with some fuel is found with any
fuel that covers its length. -/
theorem GrantTable.lineage_fuel {t : GrantTable D} :
    ∀ {n m : Nat} {r : GrantRow D} {l : List (GrantRow D)}, t.lineage n r = some l → l.length ≤ m + 1 →
      t.lineage m r = some l
  | 0, m, r, l, h, _ => by
    unfold GrantTable.lineage at h
    split at h
    · rename_i hr; cases h; exact t.lineage_root m hr
    · cases h
  | n + 1, m, r, l, h, hm => by
    unfold GrantTable.lineage at h
    split at h
    · rename_i hr; cases h; exact t.lineage_root m hr
    · rename_i p hr
      split at h
      · cases h
      · rename_i q hq
        cases hl : t.lineage n q with
        | none => rw [hl] at h; cases h
        | some l' =>
          rw [hl] at h; cases h
          obtain ⟨_, rfl⟩ := GrantTable.lineage_head hl
          cases m with
          | zero => simp at hm
          | succ m =>
            rw [t.lineage_derived m hr, hq]
            simp only [Option.bind_some]
            rw [GrantTable.lineage_fuel hl (by simp at hm ⊢; omega)]
            rfl

/-- **Appending rows never changes a lineage the table already had** — the
lookups it made all succeeded, and `grant?` finds the first row. -/
theorem GrantTable.lineage_append {t : GrantTable D} (u : GrantTable D) :
    ∀ {n : Nat} {r : GrantRow D} {l : List (GrantRow D)}, t.lineage n r = some l →
      (t ++ u).lineage n r = some l
  | 0, r, l, h => by
    unfold GrantTable.lineage at h ⊢
    exact h
  | n + 1, r, l, h => by
    unfold GrantTable.lineage at h ⊢
    split at h
    · simp [h]
    · rename_i p hr
      split at h
      · cases h
      · rename_i q hq
        cases hl : t.lineage n q with
        | none => rw [hl] at h; cases h
        | some l' =>
          rw [hl] at h
          simp only [GrantTable.grant?_append u hq, GrantTable.lineage_append u hl]
          exact h

/-- **A lineage is a function of the row**: found twice, with any fuels, it
is the same list. -/
theorem GrantTable.lineage_det {t : GrantTable D} :
    ∀ {n m : Nat} {r : GrantRow D} {l l' : List (GrantRow D)}, t.lineage n r = some l →
      t.lineage m r = some l' → l = l'
  | n, m, r, l, l', h, h' => by
    cases hr : r.derivedFrom with
    | none =>
      rw [t.lineage_root n hr] at h; rw [t.lineage_root m hr] at h'
      cases h; cases h'; rfl
    | some p =>
      cases n with
      | zero => simp [GrantTable.lineage, hr] at h
      | succ n =>
        cases m with
        | zero => simp [GrantTable.lineage, hr] at h'
        | succ m =>
          rw [t.lineage_derived n hr] at h; rw [t.lineage_derived m hr] at h'
          cases hq : t.grant? p with
          | none => rw [hq] at h; cases h
          | some q =>
            rw [hq, Option.bind_some] at h h'
            cases h1 : t.lineage n q with
            | none => rw [h1] at h; cases h
            | some k =>
              cases h2 : t.lineage m q with
              | none => rw [h2] at h'; cases h'
              | some k' =>
                rw [h1] at h; rw [h2] at h'
                cases h; cases h'
                rw [GrantTable.lineage_det h1 h2]

/-- **A row whose lineage the table has keeps it, at EVERY fuel, when rows
are appended** — the lineage it lacked at too small a fuel it still lacks. -/
theorem GrantTable.lineage_append_eq {t : GrantTable D} (u : GrantTable D) {m : Nat} {r : GrantRow D}
    {l : List (GrantRow D)} (hl : t.lineage m r = some l) (n : Nat) :
    (t ++ u).lineage n r = t.lineage n r := by
  cases hn : t.lineage n r with
  | some l' => exact GrantTable.lineage_append u hn
  | none =>
    cases hn' : (t ++ u).lineage n r with
    | none => rfl
    | some l'' =>
      have := GrantTable.lineage_det (GrantTable.lineage_append u hl) hn'
      subst this
      rw [GrantTable.lineage_fuel hl (GrantTable.lineage_length hn')] at hn
      cases hn

/-! ## The act chain (RFC 8693 §4.1) -/

/-- **Prepend an actor** unless it is already the current one: a refresh, or
an exchange to the same client, does not make the client a new actor. -/
def prependActor (a : Oauth.ClientId) (l : List Oauth.ClientId) : List Oauth.ClientId :=
  if l.head? = some a then l else a :: l

/-- Collapse consecutive repeats: the actors of a lineage's clients. -/
def collapseActors : List Oauth.ClientId → List Oauth.ClientId
  | [] => []
  | a :: l => prependActor a (collapseActors l)

/-- **The act chain of `r`** (RFC 8693 §4.1): the clients along its lineage,
the current actor first — "the outermost `act` claim represents the current
actor"; the rest are prior actors, informational only. -/
def GrantTable.actChain (t : GrantTable D) (n : Nat) (r : GrantRow D) : Option (List Oauth.ClientId) :=
  (t.lineage n r).map fun l => collapseActors (l.map (·.grant.client))

/-- The current actor heads the chain. -/
theorem prependActor_head (a : Oauth.ClientId) (l : List Oauth.ClientId) :
    (prependActor a l).head? = some a := by
  unfold prependActor; split <;> simp_all

/-- **No splicing**: prepending keeps the old chain as the tail, or keeps it
whole when the actor is already current. -/
theorem prependActor_cases (a : Oauth.ClientId) (l : List Oauth.ClientId) :
    prependActor a l = a :: l ∨ (prependActor a l = l ∧ l.head? = some a) := by
  unfold prependActor; split
  · exact .inr ⟨rfl, by assumption⟩
  · exact .inl rfl

/-- **The chain only grows**: the old chain is a suffix of the new. -/
theorem prependActor_suffix (a : Oauth.ClientId) (l : List Oauth.ClientId) : l <:+ prependActor a l := by
  rcases prependActor_cases a l with h | ⟨h, _⟩
  · rw [h]; exact List.suffix_cons a l
  · rw [h]; exact List.suffix_refl l

/-- The current actor of a row is its grant's client. -/
theorem GrantTable.actChain_head {t : GrantTable D} {n : Nat} {r : GrantRow D} {c : List Oauth.ClientId}
    (h : t.actChain n r = some c) : c.head? = some r.grant.client := by
  unfold GrantTable.actChain at h
  cases hl : t.lineage n r with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h; cases h
    obtain ⟨l', rfl⟩ := GrantTable.lineage_head hl
    exact prependActor_head _ _

/-! ## Exchange -/

/-- **What the verified subject token supplies** (RFC 8693 §2.1
`subject_token`): the grant row its `grant_id` names, and its `exp`. -/
structure SubjectToken where
  grantId : Nat
  exp : Nat
  deriving DecidableEq, Repr

/-- **An exchange request**, as the token endpoint resolves it: the
authenticated client asking (the actor — in this stack the caller, never an
`actor_token` naming someone else), the scopes and entries asked for, the
target if the request named one (`resource`/`audience`, RFC 8693 §2.1), and
the expiry the AS would give a fresh token now. -/
structure ExchangeRequest (D : Type) where
  actor : Oauth.ClientId
  scopes : Oauth.ScopeSet
  details : List D
  target : Option String
  exp : Nat
  deriving DecidableEq, Repr

/-- **What an exchange mints**: the child's grant row, and its token's expiry. -/
structure Exchanged (D : Type) where
  row : GrantRow D
  exp : Nat
  deriving DecidableEq, Repr

/-- Why an exchange is refused. On the wire (RFC 8693 §2.2.2): `target` is
`invalid_target`; every other is `invalid_request` ("unacceptable based on
policy"). -/
inductive ExchangeRefusal where
  /-- The subject token's row is absent or not active. -/
  | subject
  /-- The request names a target other than the subject's. -/
  | target
  /-- The subject row is at the depth cap, or its lineage cannot be traced
  within it. -/
  | depth
  /-- The request is not below the subject's grant (`derive` refused). -/
  | widens
  deriving DecidableEq, Repr

/-- Whether a requested target is the parent's resource (or none was named). -/
def targetOk (target : Option String) (resource : String) : Bool :=
  target.all (· == resource)

variable (o : Rar.Order D) (pol : DelegationPolicy)

/-- **Token exchange (RFC 8693), as the row it mints.** The subject token's
row must be active; a named target must be its resource (3a); its lineage
must be shorter than the cap (3b); the grant is `derive`'s — narrowed to the
REQUESTED scopes and entries, sharing the ledger — or nothing (1, 2). The
child row is `rid` (SQLite's `RETURNING id`), keeps the parent's resource,
records the parent in `derivedFrom` (the act chain), and its token expires no
later than the subject token. -/
def exchange (t : GrantTable D) (s : SubjectToken) (req : ExchangeRequest D) (rid : Nat) :
    Except ExchangeRefusal (Exchanged D) :=
  match t.grant? s.grantId with
  | none => .error .subject
  | some parent =>
    if parent.status ≠ .active then .error .subject
    else if !targetOk req.target parent.resource then .error .target
    else match t.lineage pol.maxDepth parent with
      | none => .error .depth
      | some l =>
        if pol.maxDepth < l.length then .error .depth
        else match derive o parent.grant req.actor req.scopes req.details with
          | none => .error .widens
          | some g => .ok ⟨⟨rid, g, parent.resource, .active, some parent.id⟩, min req.exp s.exp⟩

variable {o pol}

/-- **What an issued exchange is**, every condition and every field. -/
theorem exchange_ok {t : GrantTable D} {s : SubjectToken} {req : ExchangeRequest D} {rid : Nat} {e : Exchanged D}
    (h : exchange o pol t s req rid = .ok e) :
    ∃ parent l g, t.grant? s.grantId = some parent ∧ parent.status = .active ∧
      targetOk req.target parent.resource = true ∧ t.lineage pol.maxDepth parent = some l ∧
      l.length ≤ pol.maxDepth ∧ derive o parent.grant req.actor req.scopes req.details = some g ∧
      e = ⟨⟨rid, g, parent.resource, .active, some parent.id⟩, min req.exp s.exp⟩ := by
  unfold exchange at h
  split at h
  · cases h
  · rename_i parent hp
    split at h; · cases h
    rename_i hact
    split at h; · cases h
    rename_i htgt
    split at h
    · cases h
    · rename_i l hl
      split at h; · cases h
      rename_i hlen
      split at h
      · cases h
      · rename_i g hg
        cases h
        exact ⟨parent, l, g, hp, by simpa using hact, by simpa using htgt, hl, by omega, hg, rfl⟩

/-- **Careful in what it refuses**: an exchange is issued exactly when the
subject row is active, the target is its own, its lineage is under the cap,
and the request is below its grant. -/
theorem exchange_isOk_iff {t : GrantTable D} {s : SubjectToken} {req : ExchangeRequest D} {rid : Nat}
    {parent : GrantRow D} (hp : t.grant? s.grantId = some parent) :
    (∃ e, exchange o pol t s req rid = .ok e) ↔
      parent.status = .active ∧ targetOk req.target parent.resource = true ∧
      (∃ l, t.lineage pol.maxDepth parent = some l ∧ l.length ≤ pol.maxDepth) ∧
      req.scopes ⊆ parent.grant.scopes ∧ o.AllLe req.details parent.grant.details := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨parent', l, g, hp', hact, htgt, hl, hlen, hg, -⟩ := exchange_ok h
    rw [hp] at hp'; cases hp'
    have := derive_isSome_iff.mp (by rw [hg]; rfl)
    exact ⟨hact, htgt, ⟨l, hl, hlen⟩, this⟩
  · rintro ⟨hact, htgt, ⟨l, hl, hlen⟩, hle⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (derive_isSome_iff (a := req.actor).mpr hle)
    refine ⟨⟨⟨rid, g, parent.resource, .active, some parent.id⟩, min req.exp s.exp⟩, ?_⟩
    unfold exchange
    rw [hp]
    simp only [hact, ne_eq, not_true_eq_false, ↓reduceIte, htgt, Bool.not_true, Bool.false_eq_true, hl,
      Nat.not_lt.mpr hlen, hg]

variable {t : GrantTable D} {s : SubjectToken} {req : ExchangeRequest D} {rid : Nat} {e : Exchanged D}

/-- **Exchange calls `derive`**: the child's grant is exactly
what `derive` mints from the parent's for the actor, the requested scopes and
the requested entries. -/
theorem exchange_grant (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧
      derive o parent.grant req.actor req.scopes req.details = some e.row.grant := by
  obtain ⟨parent, _, g, hp, -, -, -, -, hg, rfl⟩ := exchange_ok h
  exact ⟨parent, hp, hg⟩

/-- **Never wider, and the same ledger**. -/
theorem exchange_attenuates (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧ Attenuates o e.row.grant parent.grant := by
  obtain ⟨parent, hp, hg⟩ := exchange_grant h
  exact ⟨parent, hp, derive_attenuates hg⟩

/-- An exchanged grant is the actor's, holding exactly what was asked. -/
theorem exchange_fields (h : exchange o pol t s req rid = .ok e) :
    e.row.grant.client = req.actor ∧ e.row.grant.scopes = req.scopes ∧ e.row.grant.details = req.details := by
  obtain ⟨_, _, hg⟩ := exchange_grant h
  exact derive_fields hg

/-- A delegation chain, at any length, attenuates its root. -/
theorem exchange_derivedFrom {root : Grant D} (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧
      (DerivedFrom o root parent.grant → DerivedFrom o root e.row.grant) := by
  obtain ⟨parent, hp, hg⟩ := exchange_grant h
  exact ⟨parent, hp, fun hr => .step _ _ _ hr hg⟩

/-- **The same audience**: the child's tokens are for the
parent's resource. -/
theorem exchange_resource (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧ e.row.resource = parent.resource := by
  obtain ⟨parent, _, _, hp, -, -, -, -, -, rfl⟩ := exchange_ok h
  exact ⟨parent, hp, rfl⟩

/-- **A named target other than the parent's resource is refused**, and as
`.target` (`invalid_target`). -/
theorem exchange_target_refused {parent : GrantRow D} (hp : t.grant? s.grantId = some parent)
    (hact : parent.status = .active) {r : String} (ht : req.target = some r) (hr : r ≠ parent.resource) :
    exchange o pol t s req rid = .error .target := by
  unfold exchange
  rw [hp]
  have : targetOk req.target parent.resource = false := by simp [targetOk, ht, hr]
  simp [hact, this]

/-- **The child expires no later than its parent** (a recorded decision). -/
theorem exchange_exp_le (h : exchange o pol t s req rid = .ok e) : e.exp ≤ s.exp := by
  obtain ⟨_, _, _, -, -, -, -, -, -, rfl⟩ := exchange_ok h
  exact Nat.min_le_right _ _

/-- The minted row is active, has row id `rid`, and is derived from the
subject's row. -/
theorem exchange_row (h : exchange o pol t s req rid = .ok e) :
    e.row.id = rid ∧ e.row.status = .active ∧ e.row.derivedFrom = some s.grantId := by
  obtain ⟨parent, _, _, hp, -, -, -, -, -, rfl⟩ := exchange_ok h
  exact ⟨rfl, rfl, by rw [GrantTable.grant?_id hp]⟩

/-! ### The act chain only grows, and never splices -/

/-- **The child's lineage is the parent's with the child prepended** — at
every fuel, in the table with the child appended. Nothing else is possible: no
lineage whose tail is not the parent's can come out of `exchange`. -/
theorem exchange_lineage (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧
      ∀ n, (t ++ [e.row]).lineage (n + 1) e.row = (t.lineage n parent).map (e.row :: ·) := by
  obtain ⟨parent, l, _, hp, -, -, hl, -, -, he⟩ := exchange_ok h
  refine ⟨parent, hp, fun n => ?_⟩
  have hd : e.row.derivedFrom = some parent.id := by rw [he]
  have hp' : t.grant? parent.id = some parent := by rw [GrantTable.grant?_id hp]; exact hp
  rw [GrantTable.lineage_derived _ n hd, GrantTable.grant?_append _ hp', Option.bind_some,
    GrantTable.lineage_append_eq _ hl]

/-- **The act chain only grows**: the child's chain is the parent's with the
actor prepended (unless the actor is already current) — at every fuel. -/
theorem exchange_actChain (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧
      ∀ n, (t ++ [e.row]).actChain (n + 1) e.row = (t.actChain n parent).map (prependActor req.actor) := by
  obtain ⟨parent, hp, hl⟩ := exchange_lineage h
  refine ⟨parent, hp, fun n => ?_⟩
  unfold GrantTable.actChain
  rw [hl n]
  cases t.lineage n parent <;> simp [collapseActors, (exchange_fields h).1]

/-- **No splicing, as a statement about chains**: the parent's act chain is a
suffix of the child's, and the child's current actor is the requesting
client. -/
theorem exchange_actChain_suffix (h : exchange o pol t s req rid = .ok e) :
    ∃ parent, t.grant? s.grantId = some parent ∧ ∀ n c, t.actChain n parent = some c →
      ∃ c', (t ++ [e.row]).actChain (n + 1) e.row = some c' ∧ c <:+ c' ∧ c'.head? = some req.actor := by
  obtain ⟨parent, hp, hc⟩ := exchange_actChain h
  refine ⟨parent, hp, fun n c h' => ⟨prependActor req.actor c, by rw [hc n, h']; rfl,
    prependActor_suffix _ _, prependActor_head _ _⟩⟩

/-! ### The depth cap -/

/-- **Every row's lineage is traceable within the cap** — the invariant the
bounded family revocation relies on. A consent's row satisfies it trivially;
`exchange_bounded` is that exchange keeps it. -/
def GrantTable.Bounded (pol : DelegationPolicy) (t : GrantTable D) : Prop :=
  ∀ r ∈ t, (t.lineage pol.maxDepth r).isSome

instance (pol : DelegationPolicy) (t : GrantTable D) [DecidableEq D] : Decidable (t.Bounded pol) := by
  unfold GrantTable.Bounded; infer_instance

/-- **Exchange keeps every lineage within the cap.** -/
theorem exchange_bounded (hb : t.Bounded pol) (h : exchange o pol t s req rid = .ok e) :
    (t ++ [e.row]).Bounded pol := by
  obtain ⟨parent, l, _, hp, -, -, hl, hlen, -, he⟩ := exchange_ok h
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp (hb r hr)
    rw [GrantTable.lineage_append _ hl']; rfl
  · rw [List.mem_singleton.mp hr]
    obtain ⟨parent', hp', hlin⟩ := exchange_lineage h
    rw [hp] at hp'; cases hp'
    obtain ⟨m, hm⟩ : ∃ m, pol.maxDepth = m + 1 := by
      obtain ⟨l', rfl⟩ := GrantTable.lineage_head hl
      exact ⟨pol.maxDepth - 1, by simp at hlen; omega⟩
    rw [hm, hlin m, GrantTable.lineage_fuel hl (by omega)]
    rfl

/-- A row appended with a fresh id keeps the table keyed. -/
theorem GrantTable.keyed_append {t : GrantTable D} {r : GrantRow D} (hk : t.Keyed)
    (hr : r.id ∉ t.map (·.id)) : (t ++ [r]).Keyed := by
  unfold GrantTable.Keyed at *
  rw [List.map_append, List.nodup_append]
  exact ⟨hk, by simp, by simpa using fun a ha he => hr (List.mem_map.mpr ⟨a, ha, he⟩)⟩

/-! ## Never wider, as a property of the TABLE

`exchange_attenuates` is a fact about one exchange: the row it mints is below
the row it was minted from. What a resource server needs is the fact about the
table it READS: whichever row a token names, that row is below every row of
its lineage — so an authority minted from it (`McpDelegation.Authority`)
holds no scope a prior actor's grant did not, and answers to the same grantor.
`GrantTable.Attenuated` is that invariant; `exchange_attenuated` is that the
one writer of derived rows in this model keeps it.

Who else writes the table, and why each keeps it — stated, not all proved: a
consent appends a row with `derivedFrom = none`, which the invariant does not
constrain (`attenuated_append_root`); revocation flips `status` and leaves
every `grant` and `derivedFrom` as it was; a refresh mints its child through
`derive` exactly as exchange does (`Authz.refresh`), but its row writer is the
authorization server's (a separate package's) and is not stated over this table
here. -/

/-- **Every derived row is below the row it was derived from** — the same
ledger, account and grantor, no scope or entry the parent lacked
(`Attenuates`). A row a consent minted (`derivedFrom = none`) is
unconstrained: it IS the user's decision. -/
def GrantTable.Attenuated (o : Rar.Order D) (t : GrantTable D) : Prop :=
  ∀ r ∈ t, ∀ p, r.derivedFrom = some p → ∃ q, t.grant? p = some q ∧ Attenuates o r.grant q.grant

/-- **A row is below every row of its lineage**, in an attenuated table — at
any delegation depth. -/
theorem GrantTable.Attenuated.lineage {o : Rar.Order D} {t : GrantTable D} (ht : t.Attenuated o) :
    ∀ {n : Nat} {r : GrantRow D} {l : List (GrantRow D)}, r ∈ t → t.lineage n r = some l →
      ∀ a ∈ l, Attenuates o r.grant a.grant
  | 0, r, l, _, h => by
    unfold GrantTable.lineage at h
    split at h
    · cases h; intro a ha; rw [List.mem_singleton.mp ha]; exact Attenuates.refl o _
    · cases h
  | n + 1, r, l, hr, h => by
    unfold GrantTable.lineage at h
    split at h
    · cases h; intro a ha; rw [List.mem_singleton.mp ha]; exact Attenuates.refl o _
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        cases hl : t.lineage n q with
        | none => rw [hl] at h; cases h
        | some l' =>
          rw [hl] at h; cases h
          obtain ⟨q', hq', hrq⟩ := ht r hr p hp
          rw [hq] at hq'; cases hq'
          have ih := GrantTable.Attenuated.lineage ht (GrantTable.grant?_mem hq) hl
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Attenuates.refl o _
          · exact hrq.trans o (ih a ha)

/-- **A consent's row keeps the table attenuated** — it is derived from
nothing. -/
theorem GrantTable.attenuated_append_root {o : Rar.Order D} {t : GrantTable D} {r : GrantRow D}
    (ht : t.Attenuated o) (hr : r.derivedFrom = none) : (t ++ [r]).Attenuated o := by
  intro x hx p hp
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, hq, hxq⟩ := ht x hx p hp
    exact ⟨q, GrantTable.grant?_append _ hq, hxq⟩
  · rw [List.mem_singleton.mp hx, hr] at hp; cases hp

/-- **Exchange keeps the table attenuated** — the one writer of derived rows
in this model mints only rows below their parent (`derive_attenuates`), and
appending never changes the row an existing `derivedFrom` names. -/
theorem exchange_attenuated (ht : t.Attenuated o) (h : exchange o pol t s req rid = .ok e) :
    (t ++ [e.row]).Attenuated o := by
  obtain ⟨parent, l, g, hp, -, -, -, -, hg, he⟩ := exchange_ok h
  intro x hx p hpx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, hq, hxq⟩ := ht x hx p hpx
    exact ⟨q, GrantTable.grant?_append _ hq, hxq⟩
  · rw [List.mem_singleton.mp hx, he] at hpx ⊢
    cases hpx
    have hp' : t.grant? parent.id = some parent := by rw [GrantTable.grant?_id hp]; exact hp
    exact ⟨parent, GrantTable.grant?_append _ hp', derive_attenuates hg⟩

/-! ## The PEP decides on the current actor alone (RFC 8693 §4.1)

The prior actors of a row are the clients of OTHER rows — its ancestors. The
PEP reads one row: the one the token's `grant_id` names (`loadGrant`), and
admits the token only if its `client_id` is that row's client — the head of
the row's act chain, the current actor. So no prior actor can change a
decision: `run_congr_grants` says the whole PEP's outcome is a function of
the named row (and the application's tables), whatever every other row says.
This is the type carrying the rule rather than a check remembering it: the
chain is not in `Grant`, so no application's `Covered`, `denote` or policy can
consult it. -/

/-- **`loadGrant` reads one row**: tables that agree on the row a token names
load alike. -/
theorem loadGrant_congr {t t' : GrantTable D} {x : Oauth.AccessToken.Expected}
    {c : Oauth.AccessToken.AccessClaims} (h : t.grant? c.grantId = t'.grant? c.grantId) :
    loadGrant t x c = loadGrant t' x c := by
  unfold loadGrant; rw [h]

/-- **The token's client is the current actor** of the row it names. -/
theorem loadGrant_current_actor {t : GrantTable D} {x : Oauth.AccessToken.Expected}
    {c : Oauth.AccessToken.AccessClaims} {g : Grant D} (h : loadGrant t x c = .ok g) :
    ∃ row, t.grant? c.grantId = some row ∧ row.grant = g ∧
      ∀ n ch, t.actChain n row = some ch → ch.head? = some c.clientId := by
  obtain ⟨row, hrow, hg, -, -, hc, -⟩ := loadGrant_ok h
  exact ⟨row, hrow, hg, fun n ch hch => by rw [GrantTable.actChain_head hch, ← hc, hg]⟩

end

open Oauth.AccessToken in
/-- **The PEP's outcome depends on the named row alone** — not on its
ancestors, so not on any prior actor. -/
theorem run_congr_grants {A : App} {ε : Effects.Footprint A.Kind} {α : Type} {jwks : Jose.JwkSet}
    {x : Expected} (v : VerifiedAccess jwks x) {s s' : Store A}
    (hg : s.grants.grant? v.claims.grantId = s'.grants.grant? v.claims.grantId) (hd : s.data = s'.data)
    (body : Body A ε α) : run v s body = run v s' body := by
  unfold run; rw [loadGrant_congr hg, hd]

section
variable {D : Type}

/-! ## Family revocation, down to the cap (the RFC 8693 matrix's revocation fork) -/

/-- **`r` descends from row `rid` at depth `k`**: `r` was derived from `rid`
(`k = 1`), or from a row that descends from `rid` at `k - 1`. -/
inductive GrantTable.Descends (t : GrantTable D) (rid : Nat) : GrantRow D → Nat → Prop where
  | child {r : GrantRow D} : r ∈ t → r.derivedFrom = some rid → GrantTable.Descends t rid r 1
  | grand {q r : GrantRow D} {k : Nat} : GrantTable.Descends t rid q k → r ∈ t →
      r.derivedFrom = some q.id → GrantTable.Descends t rid r (k + 1)

theorem GrantTable.Descends.mem {t : GrantTable D} {rid : Nat} {r : GrantRow D} {k : Nat}
    (h : t.Descends rid r k) : r ∈ t := by
  cases h with
  | child hr _ => exact hr
  | grand _ hr _ => exact hr

/-- A descendant at depth `k` has a lineage of more than `k` rows. -/
theorem GrantTable.Descends.lt_length {t : GrantTable D} (hk : t.Keyed) {rid : Nat} :
    ∀ {r : GrantRow D} {k : Nat}, t.Descends rid r k → ∀ {n : Nat} {l : List (GrantRow D)},
      t.lineage n r = some l → k < l.length
  | _, _, .child _ hd, n, l, h => by
    cases n with
    | zero => simp [GrantTable.lineage, hd] at h
    | succ n =>
      rw [t.lineage_derived n hd] at h
      cases hq : t.grant? rid with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq, Option.bind_some] at h
        cases hl : t.lineage n q with
        | none => rw [hl] at h; cases h
        | some l' =>
          rw [hl] at h; cases h
          obtain ⟨_, rfl⟩ := GrantTable.lineage_head hl
          simp
  | _, _, .grand (q := q) hq hr hd, n, l, h => by
    cases n with
    | zero => simp [GrantTable.lineage, hd] at h
    | succ n =>
      rw [t.lineage_derived n hd, GrantTable.grant?_of_mem hk hq.mem, Option.bind_some] at h
      cases hl : t.lineage n q with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h; cases h
        have := GrantTable.Descends.lt_length hk hq hl
        simp; omega

/-- **In a table within the cap, every descendant is within the cap.** -/
theorem GrantTable.Descends.le_cap {pol : DelegationPolicy} {t : GrantTable D} (hk : t.Keyed)
    (hb : t.Bounded pol) {rid : Nat} {r : GrantRow D} {k : Nat} (h : t.Descends rid r k) :
    k ≤ pol.maxDepth := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hb r h.mem)
  have := h.lt_length hk hl
  have := GrantTable.lineage_length hl
  omega

/-- The rows derived from any of `f`, by id. -/
def GrantTable.children (t : GrantTable D) (f : List Nat) : List Nat :=
  (t.filter fun r => r.derivedFrom.any f.contains).map (·.id)

/-- **The family of `f`, `n` levels down**: `f`, their children, …, their
`n`-th generation — the frontier walk `Authz.Sql.familyTxn` issues as SELECTs. -/
def GrantTable.family (t : GrantTable D) : Nat → List Nat → List Nat
  | 0, f => f
  | n + 1, f => f ++ t.family n (t.children f)

/-- Two id lists with the same members. -/
def SameIds (f g : List Nat) : Prop := ∀ x, x ∈ f ↔ x ∈ g

theorem GrantTable.children_congr (t : GrantTable D) {f g : List Nat} (h : SameIds f g) :
    t.children f = t.children g := by
  unfold GrantTable.children
  congr 2
  funext r
  cases r.derivedFrom <;> simp [h _]

theorem GrantTable.children_nil (t : GrantTable D) : t.children [] = [] := by
  simp only [GrantTable.children, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro a _; cases a.derivedFrom <;> simp

theorem GrantTable.family_nil (t : GrantTable D) : ∀ n, t.family n [] = []
  | 0 => rfl
  | n + 1 => by simp [GrantTable.family, GrantTable.children_nil t, GrantTable.family_nil t n]

theorem GrantTable.family_congr (t : GrantTable D) {f g : List Nat} (h : SameIds f g) :
    ∀ n, SameIds (t.family n f) (t.family n g)
  | 0 => h
  | n + 1 => by
    intro x
    simp only [GrantTable.family, List.mem_append, GrantTable.children_congr t h, h x]

/-- Revoke every row whose id is listed — a status change, never a deletion
(F12). -/
def GrantTable.revokeIds (t : GrantTable D) (ids : List Nat) : GrantTable D :=
  t.map fun r => if ids.contains r.id then { r with status := .revoked } else r

/-- `revokeIds` reads its list as a set. -/
theorem GrantTable.revokeIds_congr (t : GrantTable D) {f g : List Nat} (h : SameIds f g) :
    t.revokeIds f = t.revokeIds g := by
  unfold GrantTable.revokeIds
  congr 1; funext r
  have : f.contains r.id = g.contains r.id := by simp [h r.id]
  rw [this]

/-- Every id in a family is the root's or a row's. -/
theorem GrantTable.mem_family (t : GrantTable D) : ∀ (n : Nat) (f : List Nat) (x : Nat),
    x ∈ t.family n f → x ∈ f ∨ ∃ r ∈ t, r.id = x
  | 0, _, _, h => .inl h
  | n + 1, f, x, h => by
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · rcases GrantTable.mem_family t n _ x h with h | h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        exact .inr ⟨r, (List.mem_filter.mp hr).1, rfl⟩
      · exact .inr h

/-- **Revoke a row and its family, down to the cap.** -/
def GrantTable.revokeFamily (pol : DelegationPolicy) (t : GrantTable D) (rid : Nat) : GrantTable D :=
  t.revokeIds (t.family pol.maxDepth [rid])

/-- The `k`-th generation of `f`. -/
def GrantTable.level (t : GrantTable D) : Nat → List Nat → List Nat
  | 0, f => f
  | k + 1, f => t.children (t.level k f)

theorem GrantTable.mem_children {t : GrantTable D} {f : List Nat} {r : GrantRow D} {p : Nat} (hr : r ∈ t)
    (hd : r.derivedFrom = some p) (hp : p ∈ f) : r.id ∈ t.children f := by
  unfold GrantTable.children
  exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hd, hp]⟩, rfl⟩

theorem GrantTable.level_succ' (t : GrantTable D) : ∀ (k : Nat) (f : List Nat),
    t.level (k + 1) f = t.level k (t.children f)
  | 0, _ => rfl
  | k + 1, f => by
    show t.children (t.level (k + 1) f) = t.children (t.level k (t.children f))
    rw [GrantTable.level_succ' t k f]

theorem GrantTable.level_family (t : GrantTable D) : ∀ (n j : Nat) (f : List Nat) (x : Nat),
    x ∈ t.level j f → j ≤ n → x ∈ t.family n f
  | 0, j, f, x, hx, hj => by
    have : j = 0 := by omega
    subst this; exact hx
  | n + 1, 0, f, x, hx, _ => List.mem_append_left _ hx
  | n + 1, j + 1, f, x, hx, hj => by
    rw [GrantTable.level_succ'] at hx
    exact List.mem_append_right _ (GrantTable.level_family t n j _ x hx (by omega))

theorem GrantTable.Descends.mem_level {t : GrantTable D} {rid : Nat} :
    ∀ {r : GrantRow D} {k : Nat}, t.Descends rid r k → r.id ∈ t.level k [rid]
  | _, _, .child hr hd => GrantTable.mem_children hr hd (List.mem_singleton_self _)
  | _, _, .grand hq hr hd => GrantTable.mem_children hr hd hq.mem_level

/-- **A descendant within `n` generations is in the family `n` levels down.** -/
theorem GrantTable.Descends.mem_family {t : GrantTable D} {rid : Nat} {r : GrantRow D} {k n : Nat}
    (h : t.Descends rid r k) (hk : k ≤ n) : r.id ∈ t.family n [rid] :=
  t.level_family n k [rid] r.id h.mem_level hk

theorem GrantTable.revokeIds_revokes {t : GrantTable D} {ids : List Nat} {i : Nat} (hi : i ∈ ids) :
    ∀ r' ∈ t.revokeIds ids, r'.id = i → r'.status = .revoked := by
  intro r' hr' he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr'
  have : ids.contains r.id = true := by
    simp only [List.contains_iff_mem]
    split at he
    · exact he ▸ hi
    · exact he ▸ hi
  simp only [this, ↓reduceIte]

/-- **Careful in what it revokes**: a row outside the listed ids is left as it was. -/
theorem GrantTable.revokeIds_other {t : GrantTable D} {ids : List Nat} {r : GrantRow D} (hr : r ∈ t)
    (hi : r.id ∉ ids) : r ∈ t.revokeIds ids :=
  List.mem_map.mpr ⟨r, hr, by simp [hi]⟩

/-- **Revoking a row revokes every descendant** — child, grandchild, … down
to the cap — in a keyed table within the cap. -/
theorem GrantTable.revokeFamily_revokes {pol : DelegationPolicy} {t : GrantTable D} (hk : t.Keyed)
    (hb : t.Bounded pol) {rid : Nat} {r : GrantRow D} {k : Nat} (h : t.Descends rid r k) :
    ∀ r' ∈ t.revokeFamily pol rid, r'.id = r.id → r'.status = .revoked :=
  GrantTable.revokeIds_revokes (h.mem_family (h.le_cap hk hb))

/-- And the row itself. -/
theorem GrantTable.revokeFamily_revokes_self {pol : DelegationPolicy} {t : GrantTable D} {rid : Nat} :
    ∀ r' ∈ t.revokeFamily pol rid, r'.id = rid → r'.status = .revoked := by
  apply GrantTable.revokeIds_revokes
  cases pol.maxDepth <;> simp [GrantTable.family]

/-- **No token of the family loads after the revocation** — the statement
F5 asked for: a revoked agent's sub-sub-agent's token is refused by the PEP. -/
theorem GrantTable.revokeFamily_inactive {pol : DelegationPolicy} {t : GrantTable D} (hk : t.Keyed)
    (hb : t.Bounded pol) {rid : Nat} {r : GrantRow D} (h : r.id = rid ∨ ∃ k, t.Descends rid r k)
    {x : Oauth.AccessToken.Expected} {c : Oauth.AccessToken.AccessClaims} (hc : c.grantId = r.id)
    (g : Grant D) : loadGrant (t.revokeFamily pol rid) x c ≠ .ok g := by
  intro hl
  obtain ⟨row, hrow, hid, -, hact⟩ := loadGrant_mem hl
  have hrev : row.status = .revoked := by
    rcases h with h | ⟨k, hd⟩
    · exact GrantTable.revokeFamily_revokes_self row hrow (by rw [hid, hc, h])
    · exact GrantTable.revokeFamily_revokes hk hb hd row hrow (by rw [hid, hc])
  rw [hrev] at hact; cases hact

/-! ### Several families at once

A step-up re-consent supersedes every active row of its key (D3), and each of
those rows may have delegated children. `revokeFamilies` revokes the families
of a whole frontier — the model of `Authz.Sql.revokeFamiliesTxn`, which is
ONE frontier walk and ONE UPDATE however many rows the frontier holds.
`revokeFamily` is its one-row case, definitionally. -/

/-- **Revoke the rows `f` and their families, down to the cap.** -/
def GrantTable.revokeFamilies (pol : DelegationPolicy) (t : GrantTable D) (f : List Nat) : GrantTable D :=
  t.revokeIds (t.family pol.maxDepth f)

theorem GrantTable.revokeFamily_eq_revokeFamilies (pol : DelegationPolicy) (t : GrantTable D) (rid : Nat) :
    t.revokeFamily pol rid = t.revokeFamilies pol [rid] := rfl

/-- The frontier is in its own family. -/
theorem GrantTable.mem_family_self (t : GrantTable D) {f : List Nat} {x : Nat} (hx : x ∈ f) :
    ∀ n, x ∈ t.family n f
  | 0 => hx
  | _ + 1 => List.mem_append_left _ hx

theorem GrantTable.children_mono (t : GrantTable D) {f g : List Nat} (h : ∀ x ∈ f, x ∈ g) {x : Nat}
    (hx : x ∈ t.children f) : x ∈ t.children g := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hr, hd⟩ := List.mem_filter.mp hr
  refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
  cases hp : r.derivedFrom with
  | none => simp [hp] at hd
  | some p =>
    simp only [hp, Option.any_some, List.contains_iff_mem] at hd ⊢
    exact h p hd

theorem GrantTable.level_mono (t : GrantTable D) {f g : List Nat} (h : ∀ x ∈ f, x ∈ g) :
    ∀ (k : Nat) {x : Nat}, x ∈ t.level k f → x ∈ t.level k g
  | 0, _, hx => h _ hx
  | k + 1, _, hx => t.children_mono (fun _ hy => GrantTable.level_mono t h k hy) hx

/-- **A descendant of any frontier row, within the cap, is in the frontier's
family.** -/
theorem GrantTable.Descends.mem_families {t : GrantTable D} {f : List Nat} {i : Nat} (hi : i ∈ f)
    {r : GrantRow D} {k n : Nat} (h : t.Descends i r k) (hk : k ≤ n) : r.id ∈ t.family n f :=
  t.level_family n k f r.id
    (t.level_mono (fun _ hx => (List.mem_singleton.mp hx) ▸ hi) k h.mem_level) hk

/-- **In the family of a frontier**: a frontier row itself, or a descendant
of one. -/
def GrantTable.InFamilies (t : GrantTable D) (f : List Nat) (r : GrantRow D) : Prop :=
  r.id ∈ f ∨ ∃ i ∈ f, ∃ k, t.Descends i r k

/-- **Every row of every family is revoked**, in a keyed table within the cap. -/
theorem GrantTable.revokeFamilies_revokes {pol : DelegationPolicy} {t : GrantTable D} (hk : t.Keyed)
    (hb : t.Bounded pol) {f : List Nat} {r : GrantRow D} (h : t.InFamilies f r) :
    ∀ r' ∈ t.revokeFamilies pol f, r'.id = r.id → r'.status = .revoked := by
  apply GrantTable.revokeIds_revokes
  rcases h with h | ⟨i, hi, k, hd⟩
  · exact t.mem_family_self h _
  · exact hd.mem_families hi (hd.le_cap hk hb)

/-- **No token of any of the families loads afterwards**: whatever the
token, if its `grant_id` names a frontier row or a descendant of one, the PEP
refuses it. -/
theorem GrantTable.revokeFamilies_inactive {pol : DelegationPolicy} {t : GrantTable D} (hk : t.Keyed)
    (hb : t.Bounded pol) {f : List Nat} {r : GrantRow D} (h : t.InFamilies f r)
    {x : Oauth.AccessToken.Expected} {c : Oauth.AccessToken.AccessClaims} (hc : c.grantId = r.id)
    (g : Grant D) : loadGrant (t.revokeFamilies pol f) x c ≠ .ok g := by
  intro hl
  obtain ⟨row, hrow, hid, -, hact⟩ := loadGrant_mem hl
  rw [GrantTable.revokeFamilies_revokes hk hb h row hrow (by rw [hid, hc])] at hact
  cases hact

end

/-! ## What the token endpoint reads, and what it writes

The endpoint does not load the grant table. It reads **the slice**: the
subject token's row and its ancestors, `pol.maxDepth` levels up — one SELECT
by row id per row, `pol.maxDepth + 1` at most (`slice_length`) — and runs
`exchange` on that. `exchange_slice` is why that is the same decision: every
row `exchange` looks up is in the slice, and every row of the slice is the
table's answer to the lookup that fetched it (`LookedUp`). -/

section
variable {D : Type}

/-- **The ancestors the lineage walk looks up**, `n` levels above `r`: its
parent, the parent's parent, …, stopping at a consent's row or a missing
one. Exactly the lookups `GrantTable.lineage n r` makes. -/
def GrantTable.above (t : GrantTable D) : Nat → GrantRow D → GrantTable D
  | 0, _ => []
  | n + 1, r => match r.derivedFrom with
    | none => []
    | some p => match t.grant? p with
      | none => []
      | some q => q :: t.above n q

/-- **The slice an exchange reads**: the subject row `sid` and its ancestors,
`n` levels up. -/
def GrantTable.slice (t : GrantTable D) (n sid : Nat) : GrantTable D :=
  match t.grant? sid with
  | none => []
  | some r => r :: t.above n r

/-- **`S` was read from `t` by lookups**: each of its rows is `t`'s answer to
the lookup of its own id. -/
def GrantTable.LookedUp (S t : GrantTable D) : Prop := ∀ q ∈ S, t.grant? q.id = some q

theorem GrantTable.above_length (t : GrantTable D) : ∀ (n : Nat) (r : GrantRow D), (t.above n r).length ≤ n
  | 0, _ => by simp [GrantTable.above]
  | n + 1, r => by
    unfold GrantTable.above
    split
    · simp
    · split
      · simp
      · rename_i q _
        have := GrantTable.above_length t n q
        simp; omega

/-- **At most `n + 1` rows — so at most `n + 1` SELECTs.** -/
theorem GrantTable.slice_length (t : GrantTable D) (n sid : Nat) : (t.slice n sid).length ≤ n + 1 := by
  unfold GrantTable.slice
  split
  · simp
  · rename_i r _
    have := t.above_length n r
    simp; omega

theorem GrantTable.above_lookedUp (t : GrantTable D) :
    ∀ (n : Nat) (r : GrantRow D), (t.above n r).LookedUp t
  | 0, _, q, h => by simp [GrantTable.above] at h
  | n + 1, r, q, h => by
    unfold GrantTable.above at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i q' hq'
        rcases List.mem_cons.mp h with rfl | h
        · rw [GrantTable.grant?_id hq']; exact hq'
        · exact GrantTable.above_lookedUp t n q' q h

theorem GrantTable.slice_lookedUp (t : GrantTable D) (n sid : Nat) : (t.slice n sid).LookedUp t := by
  intro q hq
  unfold GrantTable.slice at hq
  split at hq
  · simp at hq
  · rename_i r hr
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [GrantTable.grant?_id hr]; exact hr
    · exact t.above_lookedUp n r q hq

theorem GrantTable.grant?_lookedUp_some {S t : GrantTable D} (H : S.LookedUp t) {k : Nat} {q : GrantRow D}
    (h : S.grant? k = some q) : t.grant? k = some q := by
  rw [← GrantTable.grant?_id h]
  exact H q (GrantTable.grant?_mem h)

theorem GrantTable.grant?_lookedUp_mem {S t : GrantTable D} (H : S.LookedUp t) {k : Nat} {q : GrantRow D}
    (hq : q ∈ S) (hk : t.grant? k = some q) : S.grant? k = some q := by
  have hid : q.id = k := GrantTable.grant?_id hk
  cases hS : S.grant? k with
  | none =>
    exfalso
    unfold GrantTable.grant? at hS
    have := List.find?_eq_none.mp hS q hq
    simp [hid] at this
  | some q' =>
    have := GrantTable.grant?_lookedUp_some H hS
    rw [hk] at this
    cases this; rfl

/-- **A lineage is read from the rows it looks up**: a table read by lookups
that holds them has the same lineage. -/
theorem GrantTable.lineage_lookedUp {S t : GrantTable D} (H : S.LookedUp t) :
    ∀ (n : Nat) (r : GrantRow D), (∀ q ∈ t.above n r, q ∈ S) → S.lineage n r = t.lineage n r
  | 0, r, _ => by cases hr : r.derivedFrom <;> simp [GrantTable.lineage, hr]
  | n + 1, r, hs => by
    cases hr : r.derivedFrom with
    | none => simp [GrantTable.lineage, hr]
    | some p =>
      rw [S.lineage_derived n hr, t.lineage_derived n hr]
      cases hp : t.grant? p with
      | none =>
        cases hSp : S.grant? p with
        | none => rfl
        | some q => exact absurd (GrantTable.grant?_lookedUp_some H hSp) (by rw [hp]; simp)
      | some q =>
        have habove : t.above (n + 1) r = q :: t.above n q := by simp [GrantTable.above, hr, hp]
        rw [habove] at hs
        rw [GrantTable.grant?_lookedUp_mem H (hs q (List.mem_cons_self ..)) hp, Option.bind_some,
          Option.bind_some,
          GrantTable.lineage_lookedUp H n q (fun q' hq' => hs q' (List.mem_cons_of_mem _ hq'))]

/-- **The act chain, too, is the slice's.** -/
theorem GrantTable.actChain_slice (t : GrantTable D) (n : Nat) {sid : Nat} {r : GrantRow D}
    (hr : t.grant? sid = some r) : (t.slice n sid).actChain n r = t.actChain n r := by
  unfold GrantTable.actChain
  rw [GrantTable.lineage_lookedUp (t.slice_lookedUp n sid) n r
    (fun q hq => by simp [GrantTable.slice, hr, hq])]

variable (o : Rar.Order D) (pol : DelegationPolicy)

/-- **Slice congruence: exchange on the slice IS exchange on the table** —
for every table, subject token, request and row id. The endpoint reads
`pol.maxDepth + 1` rows and decides exactly as if it had read them all. -/
theorem exchange_slice (t : GrantTable D) (s : SubjectToken) (req : ExchangeRequest D) (rid : Nat) :
    exchange o pol (t.slice pol.maxDepth s.grantId) s req rid = exchange o pol t s req rid := by
  have H := t.slice_lookedUp pol.maxDepth s.grantId
  unfold exchange
  cases hp : t.grant? s.grantId with
  | none =>
    have : (t.slice pol.maxDepth s.grantId).grant? s.grantId = none := by
      unfold GrantTable.slice; rw [hp]; rfl
    rw [this]
  | some parent =>
    have hmem : parent ∈ t.slice pol.maxDepth s.grantId := by simp [GrantTable.slice, hp]
    rw [GrantTable.grant?_lookedUp_mem H hmem hp]
    simp only
    rw [GrantTable.lineage_lookedUp H pol.maxDepth parent (fun q hq => by simp [GrantTable.slice, hp, hq])]

/-- **The row id is only a label**: SQLite's `RETURNING id` decides it after
the decision, so deciding with a placeholder and relabelling is deciding with
the real id. -/
theorem exchange_rid (t : GrantTable D) (s : SubjectToken) (req : ExchangeRequest D) (rid rid' : Nat) :
    exchange o pol t s req rid' =
      (exchange o pol t s req rid).map fun e => { e with row := { e.row with id := rid' } } := by
  unfold exchange
  rcases t.grant? s.grantId with _ | parent
  · rfl
  · dsimp only
    by_cases h1 : parent.status ≠ .active
    · simp [h1, Except.map]
    · by_cases h2 : (!targetOk req.target parent.resource) = true
      · simp [h1, h2, Except.map]
      · rcases t.lineage pol.maxDepth parent with _ | l
        · simp [h1, h2, Except.map]
        · by_cases h3 : pol.maxDepth < l.length
          · simp [h1, h2, h3, Except.map]
          · rcases derive o parent.grant req.actor req.scopes req.details with _ | g <;>
              simp [h1, h2, h3, Except.map]

end

/-! ## The `act` claim a delegated token carries (RFC 8693 §4.1)

The row's act chain (`GrantTable.actChain`) is the clients of its lineage,
the current actor first, the root grant's client last. Whether that last
client is NAMED in the token is an open question (2026-11-11):
the root's client is the party the resource owner consented to, which is an
actor in the delegation sense only if one reads consent as the first
delegation. A deployment setting, so the answer is one line: `RootActor`,
default `included`. Either way the current actor is never dropped, and the
choice is invisible to every access decision (`AccessClaims` has no chain:
`Oauth.AccessToken.AccessClaims.toJsonWith`). -/

/-- **Whether the root grant's client appears as the innermost actor** of a
delegated token's `act` claim. -/
inductive RootActor where
  /-- The whole chain, the root grant's client innermost. -/
  | included
  /-- Without the root grant's client — unless it is the current actor. -/
  | omitted
  deriving DecidableEq, Repr

/-- The actors a token's `act` names, from its row's act chain. -/
def RootActor.actors : RootActor → List Oauth.ClientId → List Oauth.ClientId
  | .included, c => c
  | .omitted, [] => []
  | .omitted, a :: rest => a :: rest.dropLast

/-- **The current actor is always named**, under either setting. -/
theorem RootActor.actors_head (r : RootActor) (c : List Oauth.ClientId) : (r.actors c).head? = c.head? := by
  cases r <;> cases c <;> rfl

/-- **Only the root may be left out**: the named actors are a prefix of the chain. -/
theorem RootActor.actors_prefix (r : RootActor) (c : List Oauth.ClientId) : r.actors c <+: c := by
  cases r with
  | included => exact List.prefix_refl c
  | omitted =>
    cases c with
    | nil => exact List.prefix_refl _
    | cons a rest => exact List.prefix_cons_inj a |>.mpr (List.dropLast_prefix rest)

/-! ## The `Formality.Spec`s

Stated at `Rar.none`'s order (`D := Empty`, `noDetails`) and the default
policy, with `Authz.Attenuation`'s catalogue-shaped fixture: a property stated
for every `D` that one `D` refutes is refuted. Each counter is the exchange
(or revoker, or loader) someone would write, differing from the real one in
exactly the rule its Spec is about. -/

/-- An exchanger, as a token endpoint would implement one. -/
abbrev Exchanger (D : Type) :=
  GrantTable D → SubjectToken → ExchangeRequest D → Nat → Except ExchangeRefusal (Exchanged D)

/-- A family revoker. -/
abbrev Revoker (D : Type) := GrantTable D → Nat → GrantTable D

namespace DelegationFixture
open Fixture

/-- Results compared by `decide` in the fixtures below. Core has no
`DecidableEq (Except ε α)`; a local instance, not an orphan. -/
local instance decEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

def rs : String := "https://rs.example/mcp"
def subAgent : Oauth.ClientId := .ofOpaque "sub-agent"
def rootRow : GrantRow Empty := ⟨1, specParent, rs, .active, none⟩
/-- `rootRow`'s chain, three derivations deep: rows 2, 3, 4. -/
def chainRow (i : Nat) : GrantRow Empty := ⟨i, specParent, rs, .active, some (i - 1)⟩
def deep : GrantTable Empty := [rootRow, chainRow 2, chainRow 3, chainRow 4]
def subject (i : Nat) : SubjectToken := ⟨i, 100⟩
/-- The sub-agent asks for nothing beyond the parent, for one hour past the
parent's expiry, naming no target. -/
def ask : ExchangeRequest Empty := ⟨subAgent, ∅, [], none, 500⟩
/-- The row the real exchange mints from `rootRow`. -/
def childRow : GrantRow Empty := ⟨2, { specParent with client := subAgent, scopes := ∅ }, rs, .active, some 1⟩

theorem exchange_root : exchange noDetails .default [rootRow] (subject 1) ask 2 = .ok ⟨childRow, 100⟩ := by
  decide

end DelegationFixture
open DelegationFixture Fixture

attribute [local instance] DelegationFixture.decEqExcept

/-! ### The chain is prepended to, never replaced -/

/-- **The issued row's lineage is the parent's, with the row prepended.** -/
def ChainsOnto (x : Exchanger D) : Prop :=
  ∀ t s req rid e, x t s req rid = .ok e → ∃ parent, t.grant? s.grantId = some parent ∧
    ∀ n, (t ++ [e.row]).lineage (n + 1) e.row = (t.lineage n parent).map (e.row :: ·)

/-- **The mutation the design names: an exchange that replaces the chain** —
the child is minted correctly and attached to nothing, as the model did until
2026-11-11 (`Grant.client` simply replaced). A resource server could not tell
the sub-agent from an agent the user consented to directly: RFC 8693 §1.1's
impersonation, where delegation was meant. -/
def exchangeReplacingChain : Exchanger Empty := fun t s req rid =>
  (exchange noDetails .default t s req rid).map fun e => { e with row := { e.row with derivedFrom := none } }

def lineageSpec : Formality.Spec (Exchanger Empty) where
  prop := ChainsOnto
  impl := exchange noDetails .default
  satisfies := fun _ _ _ _ _ h => exchange_lineage h
  counter := exchangeReplacingChain
  rejects := by
    intro h
    have hx : exchangeReplacingChain [rootRow] (subject 1) ask 2 = .ok ⟨{ childRow with derivedFrom := none }, 100⟩ := by
      simp only [exchangeReplacingChain, exchange_root]; rfl
    obtain ⟨parent, hp, hl⟩ := h _ _ _ _ _ hx
    have : parent = rootRow := Option.some.inj (hp.symm.trans (by decide))
    subst this
    exact absurd (hl 0) (by decide)

/-! ### The PEP decides on the current actor alone -/

/-- **The PEP's grant is a function of the named row** — so of the current
actor, never of a prior one. -/
def DecidesOnNamedRow (load : Loader D) : Prop :=
  ∀ t t' x c, GrantTable.grant? t c.grantId = GrantTable.grant? t' c.grantId → load t x c = load t' x c

/-- **The mistake: the authority is the ROOT's** — "the user consented to the
root grant; the exchanged row only points at it", so the loader takes the
scopes from the lineage's root. A sub-agent's token then holds everything the
agent's did: the prior actor's grant decides. -/
def loadAsRoot : Loader Empty := fun t x c =>
  match loadGrant t x c, (t.grant? c.grantId).bind (t.lineage DelegationPolicy.default.maxDepth) with
  | .ok g, some l => .ok { g with scopes := ((l.getLast?.map (·.grant.scopes)).getD g.scopes) }
  | r, _ => r

/-- The expectation of the resource server `rs` names. -/
def rsExpected : Oauth.AccessToken.Expected := .ofRemote Oauth.AccessToken.sampleIssuer (.ofLiteral "https://rs.example/mcp")

/-- The sub-agent's token for `childRow`. -/
def childClaims : Oauth.AccessToken.AccessClaims :=
  ⟨Oauth.AccessToken.sampleIssuer, tenantSubject 10, [.ofWire rs], subAgent, 0, 1000, "j", 2, ∅, none, none, none⟩

def currentActorSpec : Formality.Spec (Loader Empty) where
  prop := DecidesOnNamedRow
  impl := loadGrant
  satisfies := fun _ _ _ _ h => loadGrant_congr h
  counter := loadAsRoot
  rejects := by
    intro h
    -- Two tables that agree on the sub-agent's row and differ only in what
    -- the ROOT holds.
    have hl : ∀ t : GrantTable Empty, t.grant? 2 = some childRow →
        loadGrant t rsExpected childClaims = .ok childRow.grant := by
      intro t ht
      simp [loadGrant, childClaims, ht, childRow, specParent, rsExpected, Oauth.AccessToken.Expected.ofRemote, rs,
        tenantSubject]
    let wide : GrantTable Empty := [{ rootRow with grant := { specParent with scopes := readWrite } }, childRow]
    have e1 : loadAsRoot [rootRow, childRow] rsExpected childClaims =
        .ok { childRow.grant with scopes := readOnly } := by
      unfold loadAsRoot; rw [hl _ (by decide)]; rfl
    have e2 : loadAsRoot wide rsExpected childClaims =
        .ok { childRow.grant with scopes := readWrite } := by
      unfold loadAsRoot; rw [hl wide (by decide)]; rfl
    have := h [rootRow, childRow] wide rsExpected childClaims (by decide)
    rw [e1, e2] at this
    exact absurd this (by decide)

/-! ### The same audience -/

/-- **The issued row is for the parent's resource.** -/
def KeepsAudience (x : Exchanger D) : Prop :=
  ∀ t s req rid e, x t s req rid = .ok e → ∃ parent, t.grant? s.grantId = some parent ∧ e.row.resource = parent.resource

/-- **The mistake: honour the requested target** — RFC 8693 §2.1 lets the
client name a `resource`, and an AS that issues for it re-audiences the
parent's authority to a server the user never consented for. -/
def exchangeReaudiencing : Exchanger Empty := fun t s req rid =>
  (exchange noDetails .default t s { req with target := none } rid).map fun e =>
    { e with row := { e.row with resource := req.target.getD e.row.resource } }

def audienceSpec : Formality.Spec (Exchanger Empty) where
  prop := KeepsAudience
  impl := exchange noDetails .default
  satisfies := fun _ _ _ _ _ h => exchange_resource h
  counter := exchangeReaudiencing
  rejects := by
    intro h
    have hx : exchangeReaudiencing [rootRow] (subject 1) { ask with target := some "https://evil.example/mcp" } 2 =
        .ok ⟨{ childRow with resource := "https://evil.example/mcp" }, 100⟩ := by
      simp only [exchangeReaudiencing]
      rw [show ({ ({ ask with target := some "https://evil.example/mcp" } : ExchangeRequest Empty) with target := none } : ExchangeRequest Empty) = ask from rfl, exchange_root]
      rfl
    obtain ⟨parent, hp, hr⟩ := h _ _ _ _ _ hx
    have : parent = rootRow := Option.some.inj (hp.symm.trans (by decide))
    subst this
    exact absurd hr (by decide)

/-! ### The depth cap -/

/-- **Exchange keeps the table within the cap.** -/
def CapsDepth (pol : DelegationPolicy) (x : Exchanger D) : Prop :=
  ∀ t s req rid e, t.Bounded pol → x t s req rid = .ok e → (t ++ [e.row]).Bounded pol

/-- **The mistake: no cap** — an exchange that never consults the depth (here:
one whose cap no table reaches). Delegation chains grow without bound, and a
bounded family revocation stops short of their tails. -/
def exchangeUncapped : Exchanger Empty := fun t s req rid =>
  exchange noDetails ⟨t.length + DelegationPolicy.default.maxDepth + 1⟩ t s req rid

def depthSpec : Formality.Spec (Exchanger Empty) where
  prop := CapsDepth .default
  impl := exchange noDetails .default
  satisfies := fun _ _ _ _ _ hb h => exchange_bounded hb h
  counter := exchangeUncapped
  rejects := by
    intro h
    -- Row 4 is three derivations deep; the uncapped exchange mints a fourth.
    have hx : exchangeUncapped deep (subject 4) ask 5 =
        .ok ⟨⟨5, { specParent with client := subAgent, scopes := ∅ }, rs, .active, some 4⟩, 100⟩ := by
      decide
    exact absurd (h _ _ _ _ _ (by decide) hx) (by decide)

/-! ### The table stays attenuated -/

/-- **Exchange keeps every derived row below its parent** — the table
invariant a resource server's authority rests on (`GrantTable.Attenuated`). -/
def KeepsAttenuated (x : Exchanger Empty) : Prop :=
  ∀ t s req rid e, t.Attenuated noDetails → x t s req rid = .ok e → (t ++ [e.row]).Attenuated noDetails

/-- **The mistake: check the request against what the client may ask for** —
`deriveAgainstRegistered` (`Authz.deriveSpec`'s counter) in the exchange's
place; the subject, target and depth checks are `exchange`'s (their refusal
reasons merged). The obvious check at a token endpoint, where the client's
registration is in hand: a sub-agent registered for `catalogue:write` is
issued it under an agent's `catalogue:read` grant, and the table now holds a
child wider than its parent. -/
def exchangeAgainstRegistered (registered : Oauth.ScopeSet) : Exchanger Empty := fun t s req rid =>
  match t.grant? s.grantId, (t.grant? s.grantId).bind (t.lineage DelegationPolicy.default.maxDepth) with
  | some p, some l =>
    if p.status = .active ∧ targetOk req.target p.resource ∧ l.length ≤ DelegationPolicy.default.maxDepth then
      match deriveAgainstRegistered registered p.grant req.actor req.scopes req.details with
      | some g => .ok ⟨⟨rid, g, p.resource, .active, some p.id⟩, min req.exp s.exp⟩
      | none => .error .widens
    else .error .subject
  | _, _ => .error .subject

def attenuatedSpec : Formality.Spec (Exchanger Empty) where
  prop := KeepsAttenuated
  impl := exchange noDetails .default
  satisfies := fun _ _ _ _ _ ht h => exchange_attenuated ht h
  counter := exchangeAgainstRegistered readWrite
  rejects := by
    intro h
    -- The sub-agent asks for `catalogue:write` under the root's read-only grant.
    let wide : GrantRow Empty := ⟨2, { specParent with client := subAgent, scopes := readWrite }, rs, .active, some 1⟩
    have hx : exchangeAgainstRegistered readWrite [rootRow] (subject 1) { ask with scopes := readWrite } 2 =
        .ok ⟨wide, 100⟩ := by decide
    have hroot : GrantTable.Attenuated noDetails [rootRow] := by
      intro r hr p hp
      rw [List.mem_singleton.mp hr] at hp; cases hp
    obtain ⟨q, hq, hwq⟩ := h _ _ _ _ _ hroot hx wide (by simp) 1 rfl
    have : q = rootRow := Option.some.inj (hq.symm.trans (by decide))
    subst this
    exact absurd (hwq.scopes tWrite (by decide)) (by decide)

/-! ### The child expires no later than its parent -/

/-- **The issued token expires no later than the subject token.** -/
def ExpiresWithParent (x : Exchanger D) : Prop :=
  ∀ t s req rid e, x t s req rid = .ok e → e.exp ≤ s.exp

/-- **The mistake: a fresh lifetime** — the AS's usual `now + lifetime`, as
for any token it issues; the sub-agent outlives the agent that delegated. -/
def exchangeFreshLifetime : Exchanger Empty := fun t s req rid =>
  (exchange noDetails .default t s req rid).map fun e => { e with exp := req.exp }

def expSpec : Formality.Spec (Exchanger Empty) where
  prop := ExpiresWithParent
  impl := exchange noDetails .default
  satisfies := fun _ _ _ _ _ h => exchange_exp_le h
  counter := exchangeFreshLifetime
  rejects := by
    intro h
    have hx : exchangeFreshLifetime [rootRow] (subject 1) ask 2 = .ok ⟨childRow, 500⟩ := by
      simp only [exchangeFreshLifetime, exchange_root]; rfl
    exact absurd (h _ _ _ _ _ hx) (by decide)

/-! ### Revocation reaches the whole family -/

/-- **Revoking a row revokes every descendant**, in a keyed table within the cap. -/
def RevokesFamily (pol : DelegationPolicy) (rv : Revoker D) : Prop :=
  ∀ t rid r k, t.Keyed → t.Bounded pol → t.Descends rid r k → ∀ r' ∈ rv t rid, r'.id = r.id → r'.status = .revoked

/-- **The mistake: revoke the row and its direct children** — exactly
`Authz.Sql.revokeFamilyUpdate`, which is right while only a refresh derives
(from its anchor, never from a child) and wrong once an exchange derives from
a child. -/
def revokeChildrenOnly : Revoker Empty := fun t rid => t.revokeIds (t.family 1 [rid])

def familySpec : Formality.Spec (Revoker Empty) where
  prop := RevokesFamily .default
  impl := fun t rid => t.revokeFamily .default rid
  satisfies := fun _ _ _ _ hk hb hd => GrantTable.revokeFamily_revokes hk hb hd
  counter := revokeChildrenOnly
  rejects := by
    intro h
    -- Revoke the root: row 3 is its grandchild.
    have hd : deep.Descends 1 (chainRow 3) 2 :=
      .grand (q := chainRow 2) (.child (by decide) rfl) (by decide) rfl
    have := h deep 1 (chainRow 3) 2 (by decide) (by decide) hd ⟨3, specParent, rs, .active, some 2⟩
      (by decide) rfl
    exact absurd this (by decide)

end Authz
