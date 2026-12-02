-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Detail
public import Authz.Grant

public section
@[expose] section

/-!
# `Authz.Pdp` — the decision, as a proposition over an AuthZEN-shaped request

## The AuthZEN shape

OpenID AuthZEN Authorization API 1.0 (Final, 2026-01-11) fixes the
PEP→PDP request as four parts — `subject` (`type`, `id`, `properties`),
`action` (`name`), `resource` (`type`, `id`), `context` — and the answer as a
REQUIRED boolean `decision` (§5). `AccessRequest` is that shape, typed. A JSON
codec for it is the wire to a remote PDP and is not built here.

## The decision is a `Prop`, decided — not a function that returns a Bool

`Covered g s q` is the specification: what the tenant's grant `g` permits, in
store `s`, for request `q`. Its `Decidable` instance is what the PEP runs.
Theorems downstream are stated against `Covered`, so "the PDP said yes" and
"the grant permits it" are one fact, not two that agree by testing.

`Covered` is where the two halves of a RAR detail meet:

* the **stateless** half — `Allows d act` (`Authz.Detail`), about one action;
* the **stateful** half — `used s g.id i < d.maxMessages`, the budget, which is
  a COUNT OVER THE DATABASE and therefore only meaningful inside the
  transaction that writes. `Authz.Pep` is where that is made true.

## The model store

`Tables` is the slice of the first application's database this decision reads: listings
(who owns it, district, rent), accounts' secrets, and messages. It is a MODEL;
the real one is a SQL database behind the SQL binding. "The real database answers like
this model" is a stated assumption of the SQLite binding's — every
theorem in this package is relative to it, and none pretends otherwise.
-/

namespace Authz

/-! ## The model's numbers are bounded, as the columns holding them are

Every number below lands in a SQL `INTEGER` column (`Authz.Sql`). An unbounded
`Nat` there was a defect with two faces: `Int64.ofNat` wraps at `2^64`, so a
stored `2^64 + 1` aliased `1`; and a number at or above `2^63` reads back
negative, so the database could hold a model value it cannot return. Since
2026-11-29 (v0.6.3, "the delegated-write theorem is true on the deployed
app") every such field has no inhabitant out of range: ids are
`Formality.BoundedId`s (phantom-tagged, so a listing id is not an account
id), the other numbers carry a bound below `Formality.idBound` as their LAST
field, so a literal discharges it by `decide` and anonymous constructors keep
their shape.

TheoDD-comment-required: made unrepresentable — `Listing`, `Account` and
`Message` hold no number at or above `2^53`, so the `Int64` wrap the old
`Authz.Sql.ofNat_wraps` exhibited has no inhabitant in the model. -/

/-- A listing's id. -/
declare_id ListingId

/-- An account's id (a listing's landlord, a message's sender and recipient). -/
declare_id AccountId

/-- A listing, as stored. -/
structure Listing where
  id : ListingId
  landlord : AccountId
  district : District
  rentDkk : Nat
  /-- The rent fits the `rent_dkk` column exactly. -/
  rentDkk_lt : rentDkk < Formality.idBound := by decide
  deriving DecidableEq, Repr

/-- An account: its secrets, and **whose it is** — the OIDC identity the
account belongs to, or `none` for an account no identity has
been linked to (every account that predates the link: the migration adds the
column empty, a migration). An unlinked account is nobody's, so
the application's policy admits no write to it. -/
structure Account where
  id : AccountId
  secrets : Secrets
  owner : Option Formality.Ownership.Ident
  deriving DecidableEq, Repr

/-- A stored message. `grant` and `detail` are the LEDGER: which grant (its
root id) and which `authorization_details` entry the message was charged to.
The budget is a count over exactly these two columns. -/
structure Message where
  grant : GrantId
  detail : Nat
  listing : ListingId
  sender : AccountId
  recipient : AccountId
  body : String
  sentAt : Nat
  /-- The entry index fits the `detail` column exactly. -/
  detail_lt : detail < Formality.idBound := by decide
  /-- The timestamp fits the `sent_at` column exactly. -/
  sentAt_lt : sentAt < Formality.idBound := by decide
  deriving DecidableEq, Repr

/-- **The first application's tables**: the slice of its database the decision reads
— listings, accounts' secrets, and the messages (whose `grant`/`detail`
columns are the ledger). The grant table is the framework's
(`Authz.Store`), not here: since K1 a body cannot write it, structurally. -/
structure Tables where
  listings : List Listing
  accounts : List Account
  messages : List Message
  deriving Repr

/-- The listing with this id. Looked up by the number a request carries: a
number no listing id can be (at or above the bound) finds nothing. -/
def Tables.listing? (s : Tables) (id : Nat) : Option Listing := s.listings.find? (·.id.val == id)
def Tables.secrets? (s : Tables) (id : Nat) : Option Secrets :=
  (s.accounts.find? (·.id.val == id)).map (·.secrets)

/-- Whose account `id` is: the identity linked to it, if any. -/
def Tables.owner? (s : Tables) (id : Nat) : Option Formality.Ownership.Ident :=
  (s.accounts.find? (·.id.val == id)).bind (·.owner)

/-- **The grant's account is the grantor's**: the AS account the token names
(`tenant`) is linked to the identity that consented (`grantor`). The
application's policy admits a message exactly when this holds of its sender — and its sender
is always the tenant (`messageOf`). -/
def Linked {D : Type} (g : Grant D) (s : Tables) : Prop := s.owner? g.tenant = some g.grantor

instance {D : Type} (g : Grant D) (s : Tables) : Decidable (Linked g s) :=
  inferInstanceAs (Decidable (_ = _))

/-- Append one message. The ONLY write in this model. -/
def Tables.insert (s : Tables) (m : Message) : Tables := { s with messages := s.messages ++ [m] }

/-- Append several, in order. -/
def Tables.insertAll (s : Tables) (ms : List Message) : Tables := { s with messages := s.messages ++ ms }

/-- How many messages are charged to entry `i` of grant `gid`. -/
def used (s : Tables) (gid : GrantId) (i : Nat) : Nat :=
  (s.messages.filter (fun m => m.grant == gid && m.detail == i)).length

/-! ## The AuthZEN request -/

/-- AuthZEN `subject`: the agent, acting for a tenant, under a grant. -/
structure Subject where
  client : Oauth.ClientId
  actingFor : Nat
  grant : GrantId
  deriving DecidableEq, Repr

/-- AuthZEN `resource`: a listing (type `"listing"`, id). -/
structure Resource where
  listing : Nat
  deriving DecidableEq, Repr

/-- AuthZEN `context`: the facts of THIS attempt the decision depends on. -/
structure Context where
  /-- The `authorization_details` entry the attempt is exercised under. -/
  detail : Nat
  body : String
  time : Nat
  /-- The canonical URI of the resource server the PEP runs at (RFC 8707). -/
  resourceServer : String
  deriving DecidableEq, Repr

/-- **The PEP→PDP request**, AuthZEN §6.1: subject, action, resource, context. -/
structure AccessRequest where
  subject : Subject
  action : Action
  resource : Resource
  context : Context
  deriving DecidableEq, Repr

/-! ## The decision -/

/-- The action, fully resolved against the store. -/
def actOf (q : AccessRequest) (l : Listing) (sec : Secrets) : Act :=
  { location := q.context.resourceServer, action := q.action, district := l.district,
    rentDkk := l.rentDkk, time := q.context.time, body := q.context.body, secrets := sec }

/-- **What the grant permits.** The subject must be this grant's client, acting
for this grant's tenant; the named entry must exist; the listing and the
tenant's secrets must be in the store (absent is a DENIAL, never "nothing to
check"); the entry must allow the resolved action; and the entry's budget must
not be spent. -/
def Covered (g : Grant ContactLandlord) (s : Tables) (q : AccessRequest) : Prop :=
  match g.details[q.context.detail]?, s.listing? q.resource.listing, s.secrets? g.tenant with
  | some d, some l, some sec =>
      q.subject.grant = g.id ∧ q.subject.client = g.client ∧ q.subject.actingFor = g.tenant ∧
      Allows d (actOf q l sec) ∧ used s g.id q.context.detail < d.maxMessages
  | _, _, _ => False

instance (g : Grant ContactLandlord) (s : Tables) (q : AccessRequest) : Decidable (Covered g s q) := by
  -- `cases`, not `split`: `split` builds on `Covered`'s private match
  -- splitter, which a module's importers cannot unfold when they `decide`.
  unfold Covered
  cases g.details[q.context.detail]? <;> cases s.listing? q.resource.listing <;>
    cases s.secrets? g.tenant <;> infer_instance

/-- **The numbers a message takes from the request and the grant fit its
columns**: the entry index and the time (the request's), and the tenant (the
grant's, bounded only by `tenantBound = 2^63` — an `AccountId` is below
`2^53`). Out of range, the PEP REFUSES the send (`messageFor?` is `none`, so
`Call.denote` is): a clock past `2^53` seconds, or an entry index no grant
has, is a refusal, never a wrapped row. -/
def Fits (g : Grant ContactLandlord) (q : AccessRequest) : Prop :=
  q.context.detail < Formality.idBound ∧ q.context.time < Formality.idBound ∧ g.tenant < Formality.idBound

instance (g : Grant ContactLandlord) (q : AccessRequest) : Decidable (Fits g q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The message a permitted request writes, given that its numbers fit. Its
recipient is the LISTING'S LANDLORD and its listing the LISTING'S id, both read
from the store — the agent names neither (the listing it names is only looked
up; what is written is the stored row's id). -/
def messageOf (g : Grant ContactLandlord) (q : AccessRequest) (l : Listing) (h : Fits g q) : Message :=
  { grant := g.id, detail := q.context.detail, listing := l.id,
    sender := ⟨g.tenant, h.2.2⟩, recipient := l.landlord, body := q.context.body,
    sentAt := q.context.time, detail_lt := h.1, sentAt_lt := h.2.1 }

/-- **The message a permitted request writes**, or `none` when its numbers do
not fit (`Fits`) — the PEP's refusal. -/
def messageFor? (g : Grant ContactLandlord) (q : AccessRequest) (l : Listing) : Option Message :=
  if h : Fits g q then some (messageOf g q l h) else none

end Authz
