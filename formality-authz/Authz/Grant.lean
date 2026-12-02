-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
public import Authz.Ident
public import BoundedId
import all Init.Data.Repr
import Std.Data.String.ToNat

public section
@[expose] section

/-!
# `Authz.Grant` — the grant, generic in the application's detail type

What a tenant consented to — OAuth scopes and RAR `authorization_details` in
one row — and the loader that turns a VERIFIED token into the
row it names. Nothing here knows an application: the RAR entry type is a
parameter `D` (the first application's `ContactLandlord`, a card-writing app's filter).
Since 2026-10-18 this is the half of formality-authz every application
shares; `Authz.App` and `Authz.Prog` are the other half (the effects).

Every statement here is quantified over `D`, so it holds for every
application. The `Formality.Spec`s need concrete counterexamples, which are
built at `D := Unit`: a property stated for all `D` that one `D` refutes is
refuted.
-/

namespace Authz

/-- The exclusive bound on an account number: `2^63`, the signed 64-bit range of
a SQL `INTEGER`. -/
abbrev tenantBound : Nat := 2 ^ 63

/-- **A grant's id** — the ledger key every message is charged to, and what a
SQL `grant_id` column holds. A `Formality.BoundedId`: below `2^53`, so it is
exact on every boundary it crosses (SQLite's `INTEGER`, a JSON number, a
JavaScript `Number`), and an id that would wrap in `Int64.ofNat` — the
`2^64 + 1` that aliased grant `1`'s ledger (`Authz.Sql`'s old `ofNat_wraps`) —
has no inhabitant. Decoded at the boundary by `BoundedId.ofNat?`/`ofInt64?`,
which refuse rather than reduce. A row id (`GrantRow.id`, what a token names)
is not one: it stays a `Nat` bounded by the grant table's storability.

TheoDD-comment-required: made unrepresentable — `Grant.id : GrantId` (was an
unbounded `Nat`), so the ledger alias has no inhabitant. -/
declare_id GrantId

/-- **A grant: what the tenant consented to** — OAuth scopes AND RAR
`authorization_details` of the application's type `D`, in one row
(2026-10-18).

`id` is the GRANT's id, not a row's: the ledger key. It is stable across
re-consent: a consent for a client, principal and
resource that already hold a grant writes a NEW row (`GrantRow.id`, which
tokens name) that continues the old row's `id` (`Authz.Supersede`), so every
budget an application keys by it counts across step-ups. A token derived by
exchange keeps it too (`Authz.Exchange`). For a first consent the two ids are
equal.

The two kinds are a product, not a sum, because their algebra differs:
`scopes` is a SET (membership; it gates WHICH effects are reachable,
`Authz.App.need`), `details` an indexed LIST (RFC 9396 §2 allows repeats; an
application may charge `(grant, index)`; it gates an effect's PARAMETERS). -/
structure Grant (D : Type) where
  id : GrantId
  /-- The AS account the grant was issued on: the token's `sub` is
  `toString tenant`. An ACCOUNT NUMBER, not a person — the policy is never
  asked about it (`Authz.interpAsTokenSubject` is the PEP that does, and
  `Authz.Cards.grantorSpec` rejects it). -/
  tenant : Nat
  /-- **The account number fits a signed 64-bit column** (`< 2^63`). A store that
  keys accounts by a SQL `INTEGER` (the SQLite binding's `Int64.ofNat`) would
  WRAP a larger one and read another tenant's row; a grant naming such an
  account has no inhabitant. Literals discharge it by `decide`. -/
  tenant_lt : tenant < tenantBound := by decide
  /-- **Who consented**: the OIDC identity `(issuer,
  subject)` of the signed-in user who answered the consent screen, recorded by
  the authorization server at consent time (`decideConsent_grantor`) and read from the
  row, never from the token. This is the principal every application's policy
  is asked about (`Authz.Policy`). -/
  grantor : Formality.Ownership.Ident
  /-- The OAuth client (the agent) the grant was issued to — typed, CIMD fork 2. -/
  client : Oauth.ClientId
  /-- The consented `authorization_details` entries, of the application's type. -/
  details : List D
  /-- The consented OAuth scopes (RFC 6749 §3.3). -/
  scopes : Oauth.ScopeSet
  deriving DecidableEq, Repr

/-- **No decimal numeral contains `:`** — so a tenant id is a StringOrURI with
no parser run (RFC 7519 §2 constrains only values *with* a colon). -/
theorem repr_no_colon (t : Nat) : ':' ∉ (Nat.repr t).toList := by
  intro h
  rw [Nat.toList_repr] at h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

/-- **The subject an access token names for an account** (RFC 9068 §2.2
`sub`): the account number in decimal, as an `Oauth.Subject`.
One definition, read by the authorization server when it mints and by the
PEP when it compares (`loadGrant`, `grantOf`), so the two cannot spell an
account two ways. -/
def tenantSubject (t : Nat) : Oauth.Subject := .ofNoColon (Nat.repr t) (repr_no_colon t)

/-- Two accounts are one subject only if they are one account. -/
theorem tenantSubject_injective {a b : Nat} (h : tenantSubject a = tenantSubject b) : a = b := by
  have := congrArg Oauth.Subject.wire h
  simp only [tenantSubject, Oauth.Subject.wire_ofNoColon] at this
  exact Nat.repr_injective this

/-- Whether a grant still stands. Revocation is a status change, never a
deletion: the ledger rows charged to a revoked grant stay (F12). -/
inductive GrantStatus where
  | active | revoked
  deriving DecidableEq, Repr

/-- **A grant row**: what was consented, for which resource server, and whether
it still stands. The authorization server writes these; the PEP reads one at
the start of every transaction (F6(b)).

`id` is the ROW's: what an access token's `grant_id` claim names, what the
token endpoint's code points at, and what revocation flips. `grant.id` is the
grant's — the ledger key, shared by every row of a supersession chain
(`Authz.Supersede`). Keeping them apart is the fix for that defect: a
step-up's new consent must stop the old row's tokens (a new row id) without
resetting the budget (the same grant id). -/
structure GrantRow (D : Type) where
  id : Nat
  grant : Grant D
  /-- The resource (RFC 8707) the grant's tokens are for. -/
  resource : String
  status : GrantStatus
  /-- **The row this row was minted from by `Authz.derive`** — a narrowing
  refresh's anchor or a token exchange's subject-token row
  (`Authz.exchange`). `none`: the row was minted by a consent. It is
  the model of the SQL `derived_from` column, which existed before the model
  held it (until 2026-11-11 the decoder dropped it), and it is the ONE fact
  delegation is recorded in: the act chain and the delegation depth are
  computed from it (`Authz.Delegation`), never stored beside it, so they
  cannot disagree with it. -/
  derivedFrom : Option Nat
  deriving DecidableEq, Repr

/-- The grant table. -/
abbrev GrantTable (D : Type) := List (GrantRow D)

/-- The row with this ROW id, if any — the row a token's `grant_id` names. -/
def GrantTable.grant? {D : Type} (t : GrantTable D) (id : Nat) : Option (GrantRow D) :=
  t.find? (·.id == id)

/-- `find?` of a predicate over a list filtered by the same predicate. -/
theorem find?_filter_self {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).find? p = l.find? p
  | [] => rfl
  | a :: l => by
    by_cases h : p a
    · simp [h]
    · simp [h, find?_filter_self p l]

/-! ## Loading the grant a verified token names (F6(b), F11) -/

/-- Why the grant a token names cannot be acted under. -/
inductive GrantRefusal where
  | noGrant
  | revoked
  /-- The row does not match the token: another client, tenant, resource or
  scope set. -/
  | mismatch
  deriving DecidableEq, Repr

section
variable {D : Type}

/-- **Load the grant a token's claims name**, from THIS table: the row must
exist, be active, and agree with the token on client, tenant (`sub`),
resource (the audience the token was checked for) and scopes. Nothing here
builds a `Grant` from the request; the only grants that come out are rows.

**Scopes must be EQUAL, not ⊆** (2026-10-18): the PEP decides on the row's
scopes, so a narrowed token would be re-widened here; until narrowing is
designed (fork K2) it is refused. -/
def loadGrant (t : GrantTable D) (x : Oauth.AccessToken.Expected) (c : Oauth.AccessToken.AccessClaims) :
    Except GrantRefusal (Grant D) :=
  match t.grant? c.grantId with
  | none => .error .noGrant
  | some row =>
    if row.status ≠ .active then .error .revoked
    else if row.grant.client ≠ c.clientId ∨ tenantSubject row.grant.tenant ≠ c.sub ∨
        row.resource ≠ x.resource.toString ∨ row.grant.scopes ≠ c.scope then .error .mismatch
    else .ok row.grant

theorem loadGrant_ok {t : GrantTable D} {x : Oauth.AccessToken.Expected}
    {c : Oauth.AccessToken.AccessClaims} {g : Grant D} (h : loadGrant t x c = .ok g) :
    ∃ row, t.grant? c.grantId = some row ∧ row.grant = g ∧ row.status = .active ∧
      row.resource = x.resource.toString ∧ g.client = c.clientId ∧ tenantSubject g.tenant = c.sub ∧
      g.scopes = c.scope := by
  unfold loadGrant at h
  split at h
  · cases h
  · rename_i row hrow
    split at h; · cases h
    rename_i hact
    split at h; · cases h
    rename_i hm
    cases h
    simp only [not_or, Decidable.not_not] at hm hact
    exact ⟨row, hrow, rfl, hact, hm.2.2.1, hm.1, hm.2.1, hm.2.2.2⟩

/-- The loaded grant is that of a row the table holds, under the ROW id the
token names. (Its `id` is the grant's — the ledger key — which since D3 need
not be the token's `grant_id`: a superseding row continues an older grant.) -/
theorem loadGrant_mem {t : GrantTable D} {x : Oauth.AccessToken.Expected}
    {c : Oauth.AccessToken.AccessClaims} {g : Grant D} (h : loadGrant t x c = .ok g) :
    ∃ row ∈ t, row.id = c.grantId ∧ row.grant = g ∧ row.status = .active := by
  obtain ⟨row, hrow, hg, hact, _⟩ := loadGrant_ok h
  have := List.find?_some hrow
  exact ⟨row, List.mem_of_find?_eq_some hrow, by simpa using this, hg, hact⟩

/-! ### Revocation, with teeth -/

/-- A grant loader, as an implementation. -/
abbrev Loader (D : Type) :=
  GrantTable D → Oauth.AccessToken.Expected → Oauth.AccessToken.AccessClaims → Except GrantRefusal (Grant D)

/-- **The property**: a revoked row never loads. -/
def RespectsRevocation (load : Loader D) : Prop :=
  ∀ t x c row, GrantTable.grant? t c.grantId = some row → row.status = .revoked → ∀ g, load t x c ≠ .ok g

theorem loadGrant_respects_revocation : RespectsRevocation (D := D) loadGrant := by
  intro t x c row hrow hrev g h
  obtain ⟨row', hrow', _, hact, _⟩ := loadGrant_ok h
  rw [hrow] at hrow'; cases hrow'; rw [hrev] at hact; cases hact

/-- The loader that trusts the token until it expires: it finds the row and
ignores its status — the self-contained-JWT habit. -/
def loadIgnoringStatus : Loader D := fun t x c =>
  match t.grant? c.grantId with
  | none => .error .noGrant
  | some row => loadGrant [{ row with status := .active }] x c

/-! ### Scopes come from the row, with teeth -/

/-- **The property**: a grant loads only with the scopes of the row the token
names — never with scopes the token merely claims. -/
def ScopesFromRow (load : Loader D) : Prop :=
  ∀ t x c g, load t x c = .ok g → ∃ row, GrantTable.grant? t c.grantId = some row ∧ g.scopes = row.grant.scopes

theorem loadGrant_scopes_from_row : ScopesFromRow (D := D) loadGrant := by
  intro t x c g h
  obtain ⟨row, hrow, rfl, _⟩ := loadGrant_ok h
  exact ⟨row, hrow, rfl⟩

/-- The loader that takes the grant's scopes from the token's `scope` claim
(RFC 9068 read as self-contained). Everything else it checks as `loadGrant`. -/
def loadTrustingClaim : Loader D := fun t x c =>
  match t.grant? c.grantId with
  | none => .error .noGrant
  | some row => loadGrant [{ row with grant := { row.grant with scopes := c.scope } }] x c

end

/-! ### The Specs, at `D := Unit` -/

private def fixClient : Oauth.ClientId := .ofOpaque "c"
private def fixGrantor : Formality.Ownership.Ident := ⟨"https://op.example", "alice"⟩

private def revokedRow : GrantRow Unit := ⟨7, ⟨id% 7, 1, by decide, fixGrantor, fixClient, [], ∅⟩, "https://rs.example/mcp", .revoked, none⟩

private def revokedClaims : Oauth.AccessToken.AccessClaims :=
  ⟨Oauth.AccessToken.sampleIssuer, .ofNoColon "1" (by decide), [.ofWire "https://rs.example/mcp"], fixClient, 0, 1000, "j", 7, ∅, none, none, none⟩

/-- **Revocation, with teeth** (S3). -/
@[no_expose] def revocationSpec : Formality.Spec (Loader Unit) where
  prop := RespectsRevocation
  impl := loadGrant
  satisfies := loadGrant_respects_revocation
  counter := loadIgnoringStatus
  rejects := by
    intro h
    exact h [revokedRow] Oauth.AccessToken.sampleExpected revokedClaims
      revokedRow (by rfl) rfl ⟨id% 7, 1, by decide, fixGrantor, fixClient, [], ∅⟩
      (by simp [loadIgnoringStatus, loadGrant, GrantTable.grant?, revokedRow, revokedClaims]; decide)

private def adminScope : Oauth.ScopeToken := ⟨"admin", by decide⟩
private def adminOnly : Oauth.ScopeSet := ⟨[adminScope], by decide⟩

@[no_expose] def scopelessRow : GrantRow Unit := ⟨7, ⟨id% 7, 1, by decide, fixGrantor, fixClient, [], ∅⟩, "https://rs.example/mcp", .active, none⟩

/-- A token claiming `admin` for a grant that holds no scope at all. -/
@[no_expose] def widenedClaims : Oauth.AccessToken.AccessClaims :=
  ⟨Oauth.AccessToken.sampleIssuer, .ofNoColon "1" (by decide), [.ofWire "https://rs.example/mcp"], fixClient, 0, 1000, "j", 7, adminOnly, none, none, none⟩

/-- **A token carrying a scope its grant does not hold, with teeth.** -/
@[no_expose] def scopeAgreementSpec : Formality.Spec (Loader Unit) where
  prop := ScopesFromRow
  impl := loadGrant
  satisfies := loadGrant_scopes_from_row
  counter := loadTrustingClaim
  rejects := by
    intro h
    obtain ⟨row, hrow, hs⟩ := h [scopelessRow] Oauth.AccessToken.sampleExpected
      widenedClaims ⟨id% 7, 1, by decide, fixGrantor, fixClient, [], adminOnly⟩
      (by simp [loadTrustingClaim, loadGrant, GrantTable.grant?, scopelessRow, widenedClaims]; decide)
    have : row = scopelessRow := by
      have h' : GrantTable.grant? [scopelessRow] 7 = some scopelessRow := by rfl
      exact Option.some.inj (hrow.symm.trans h')
    subst this
    exact absurd (congrArg (fun t : Oauth.ScopeSet => t.toList.length) hs) (by decide)

/-- And the real loader refuses that token outright. -/
theorem loadGrant_refuses_widened :
    loadGrant [scopelessRow] Oauth.AccessToken.sampleExpected widenedClaims =
      .error .mismatch := by
  simp [loadGrant, GrantTable.grant?, scopelessRow, widenedClaims]
  decide

/-! ## The loaded grant, as a certificate (for `McpDelegation.Authority`)

`Loaded v t` is the grant row a VERIFIED token names, loaded from table `t`,
with the proof that `loadGrant` produced it. Its grantor, client and scopes
are the row's.

| `Authority` field | from `Loaded` |
|---|---|
| `grantor` | `l.grant.grantor` — the ROW's recorded consenting identity (`Loaded.grantor_row`) |
| (account) | `l.grant.tenant` (`tenantSubject _ = v.claims.sub`, `Loaded.tenant`) |
| `grantClient` | `l.grant.client` |
| `tokenClient` | `v.claims.clientId` (`= grantClient`, `Loaded.client`) |
| `scopes` | `l.grant.scopes` (`= the row's`, `Loaded.scopes_row`) | -/

open Oauth.AccessToken in
structure Loaded {D : Type} {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (t : GrantTable D) where
  grant : Grant D
  loaded : loadGrant t x v.claims = .ok grant

namespace Loaded
open Oauth.AccessToken
variable {D : Type} {jwks : Jose.JwkSet} {x : Expected} {v : VerifiedAccess jwks x} {t : GrantTable D}

/-- Load, or say why not. The only constructor a caller needs. -/
def load? (v : VerifiedAccess jwks x) (t : GrantTable D) : Except GrantRefusal (Loaded v t) :=
  match h : loadGrant t x v.claims with
  | .ok g => .ok ⟨g, h⟩
  | .error e => .error e

/-- The account the grant was issued on is the one the token is about. -/
theorem tenant (l : Loaded v t) : tenantSubject l.grant.tenant = v.claims.sub := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := loadGrant_ok l.loaded; exact h

/-- **Who consented is the active row's recorded grantor** — the identity the
AS wrote at consent time, not anything the token says. -/
theorem grantor_row (l : Loaded v t) :
    ∃ row, t.grant? v.claims.grantId = some row ∧ row.status = .active ∧
      l.grant.grantor = row.grant.grantor := by
  obtain ⟨row, hrow, hg, hact, _⟩ := loadGrant_ok l.loaded
  exact ⟨row, hrow, hact, hg ▸ rfl⟩

/-- The token's client is the grant's client. -/
theorem client (l : Loaded v t) : l.grant.client = v.claims.clientId := by
  obtain ⟨_, _, _, _, _, h, _⟩ := loadGrant_ok l.loaded; exact h

/-- The scopes are the ACTIVE row's, not the token's say-so. -/
theorem scopes_row (l : Loaded v t) :
    ∃ row, t.grant? v.claims.grantId = some row ∧ row.status = .active ∧
      l.grant.scopes = row.grant.scopes := by
  obtain ⟨row, hrow, hg, hact, _⟩ := loadGrant_ok l.loaded
  exact ⟨row, hrow, hact, hg ▸ rfl⟩

end Loaded

end Authz
