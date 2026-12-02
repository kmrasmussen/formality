-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Pdp
public import Authz.Prog

public section
@[expose] section

/-!
# `Authz.Pep` — the first application, the first instance of the operation layer

Since 2026-10-18 the effect language, the PEP and their theorems are
generic (`Authz.App`, `Authz.Prog`). This file is what the first application
DECLARES — its effect kinds and their needs, its calls, its decision, its
writes, its ownership — plus the theorems about its own semantics (consent,
budget), proved FROM the generic trace theorem rather than by a second
induction over bodies.

## The target, first half: "nothing else"

A handler acting under a grant does not get `IO`, a connection, or an ORM
handle. Its body is a `Prog roomie ε g α` — ordinary Lean, `do`-notation,
loops and helpers (`contactCheapNorrebro`) — whose only contact with the world
is `perform` on one of two calls:

    | readListing id      -- needs the scope `listings:read`
    | send (i : Intent g) -- needs an `authorization_details` entry

and whose footprint `ε` names which of the two it may use at all.

1. **There is no other write.** `Call` is closed; an S3 call, an e-mail, or a
   raw SQL string is not a call. `AuthzExample/Negative.lean` pins it.
2. **The write capability is minted from the grant.** `Intent g` carries
   `detail : Fin g.details.length`: a grant with no `ContactLandlord` entry
   makes `Intent g` empty (`Intent.nonempty_details`), so `send` cannot be
   written at all.

What the type cannot carry is the part that depends on the database — is the
listing in Nørrebro *today*, how many messages are already charged. The
generic PEP decides it when the call runs, against the live tables
(`Authz.interp_trace`), and `run_sound` states the consequence for every body.

## Why the runner decides, and the body does not carry a permit

A permit proved against facts read at the start of the body is stale after
the body's own first write (two "valid" permits, count 6), and is a proof
about whatever `Listing` value the body passes (forged facts). The runner
re-decides against the live tables, reading the listing itself.

## Transaction semantics

`run` is all-or-nothing; in the real system that is a database transaction's
`BEGIN IMMEDIATE … COMMIT/ROLLBACK`, and the budget check is
sound only because the count is read and the row written inside the same
write transaction (the SQLite binding states that assumption).
-/

namespace Authz

open Effects

/-- **The write capability**: which consented entry of THIS grant the write is
exercised under, and what is being asked. The listing is a claim — the runner
looks it up; the recipient is not here at all — the runner derives it. -/
structure Intent (g : Grant ContactLandlord) where
  detail : Fin g.details.length
  listing : Nat
  body : String

/-- **No consented entry, no intent.** -/
theorem Intent.nonempty_details {g : Grant ContactLandlord} (i : Intent g) : g.details ≠ [] := by
  intro h
  have := i.detail.isLt
  simp [h] at this

/-! ## What each effect needs from the grant -/

/-- `listings:read`: the scope reading a listing needs. -/
def listingsRead : Oauth.ScopeToken := ⟨"listings:read", by decide⟩

/-- The application's effect kinds. -/
inductive Effect where
  | readListing
  | send
  deriving DecidableEq, Repr

/-- **The needs table** — the one place reachability is declared. -/
def Effect.need : Effect → Need
  | .readListing => .scope listingsRead
  | .send => .detail

def Effect.all : List Effect := [.readListing, .send]

theorem Effect.mem_all (k : Effect) : k ∈ Effect.all := by cases k <;> decide

/-- **PEP/PDP agreement**: the AuthZEN request is computed from the intent and
the PEP's own context — never assembled by the handler. -/
def Intent.request {g : Grant ContactLandlord} (ctx : Ctx) (i : Intent g) : AccessRequest :=
  { subject := ⟨g.client, g.tenant, g.id⟩, action := .sendMessage, resource := ⟨i.listing⟩,
    context := ⟨i.detail.val, i.body, ctx.now, ctx.resourceServer⟩ }

/-! ## The calls -/

/-- **The application's effect calls**, under grant `g`. -/
inductive Call (g : Grant ContactLandlord) where
  | readListing (id : Nat)
  | send (i : Intent g)

def Call.kind {g : Grant ContactLandlord} : Call g → Effect
  | .readListing _ => .readListing
  | .send _ => .send

def Call.Ret {g : Grant ContactLandlord} : Call g → Type
  | .readListing _ => Option Listing
  | .send _ => Unit

/-- What a call is decided on: a listing read is identified by its id (it is
scope-gated, so `Covered` never sees it); a send by its AuthZEN request. -/
inductive Req where
  | listing (id : Nat)
  | message (q : AccessRequest)
  deriving DecidableEq, Repr

def Call.request {g : Grant ContactLandlord} (ctx : Ctx) : Call g → Req
  | .readListing id => .listing id
  | .send i => .message (i.request ctx)

/-- The app's decision, over its requests: only a message is `.detail`-gated. -/
def Req.Covered (g : Grant ContactLandlord) (s : Tables) : Req → Prop
  | .listing _ => False
  | .message q => Authz.Covered g s q

instance (g : Grant ContactLandlord) (s : Tables) (q : Req) : Decidable (q.Covered g s) := by
  cases q <;> unfold Req.Covered <;> infer_instance

/-- **What a permitted call does.** A read returns the listing and writes
nothing; a send writes the message to the listing's landlord — or names no
listing, or carries a number its row cannot hold (`Fits`), and is refused. -/
def Call.denote (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) :
    (e : Call g) → Option (e.Ret × List Message)
  | .readListing id => some (s.listing? id, [])
  | .send i =>
    match s.listing? (i.request ctx).resource.listing with
    | none => none
    | some l => (messageFor? g (i.request ctx) l).map fun m => ((), [m])

/-- **The application's policy — chosen explicitly: `ownerOnly`.** A message is
written into its SENDER's outbox, and account `a`'s outbox belongs to the
identity linked to account `a` (`Tables.owner?`). So every write must be into
an outbox the CONSENTING identity owns — the agent cannot send as anybody
else, and a grant whose account is not linked to the person who consented
sends nothing. (The recipient's inbox is not a touched resource: being
messaged is what a landlord's listing invites.) -/
def policy : Policy Tables Message :=
  Formality.Ownership.ownerOnly (fun m => [m.sender.val]) Tables.owner?

/-- **The first application, declared.** Reducible, so `roomie.Kind` IS `Effect` to
instance search (a footprint `[.readListing, .send]` is a `Footprint
roomie.Kind`, and `Prog roomie ε g` finds its `Monad`). -/
abbrev roomie : App where
  Detail := ContactLandlord
  Data := Tables
  Kind := Effect
  kinds := Effect.all
  mem_kinds := Effect.mem_all
  need := Effect.need
  -- One scope, so no hierarchy: declared FLAT, explicitly (D2). Under it a
  -- scope is held exactly when it is in the grant (`ScopeOrder.flat_held_iff`).
  scopeOrder := .flat
  Eff := Call
  kind := Call.kind
  Ret := Call.Ret
  Req := Req
  request := fun _ ctx e => e.request ctx
  Covered := fun g s q => q.Covered g s
  Write := Message
  apply := Tables.insert
  denote := Call.denote
  policy := policy

/-! ### Unification hints: `ContactLandlord`, `Tables`, `Message` ARE this application's

The generic layer's functions take the app implicitly, from types like
`Grant A.Detail` and `A.Data`. Lean cannot invert a projection, so given a
`Grant ContactLandlord` it cannot find `A` by itself; these hints tell it
`roomie` is the app whose detail type is `ContactLandlord` (and so on), so
the application's code calls the generic theorems without naming the app. -/

unif_hint (A : App) where A =?= roomie ⊢ A.Detail =?= ContactLandlord
unif_hint (A : App) where A =?= roomie ⊢ A.Data =?= Tables
unif_hint (A : App) where A =?= roomie ⊢ A.Write =?= Message
unif_hint (A : App) where A =?= roomie ⊢ A.Kind =?= Effect
unif_hint (A : App) where A =?= roomie ⊢ A.Req =?= Req

/-- **`scopes_supported`** for the application's resource server: generated from
the needs table. -/
def scopesSupported : List Oauth.ScopeToken := roomie.scopesSupported

example : scopesSupported = [listingsRead] := rfl

/-- A send-only footprint needs no scope: nothing is ever missing. -/
theorem missing_send (g : Grant ContactLandlord) : (missing g [Effect.send]).toList = [] := rfl

/-! ## Operations read like ordinary Lean -/

section Ops
variable {ε : Footprint Effect} {g : Grant ContactLandlord}

/-- Read a listing. -/
def readListing (id : Nat) (h : Effect.readListing ∈ ε := by decide) :
    Prog roomie ε g (Option Listing) :=
  Prog.perform (A := roomie) (Call.readListing id) h

/-- Message a listing's landlord under an entry of the grant. -/
def sendMessage (i : Intent g) (h : Effect.send ∈ ε := by decide) : Prog roomie ε g Unit :=
  Prog.perform (A := roomie) (Call.send i) h

/-- **An operation, written as ordinary Lean**: message the landlord of every
listing in `ids` that is in Nørrebro and at most `maxRent`, under entry `i` —
a `for` loop, a mutable counter, an `if`, `do`-notation. Every read needs
`listings:read`, every send is decided against the live tables, and the
footprint declares both up front. -/
def contactCheapNorrebro (i : Fin g.details.length) (ids : List Nat) (maxRent : Nat) (body : String) :
    Prog roomie [.readListing, .send] g Nat := do
  let mut sent := 0
  for id in ids do
    match ← readListing id with
    | some l =>
      if l.district = .norrebro ∧ l.rentDkk ≤ maxRent then
        sendMessage ⟨i, id, body⟩
        sent := sent + 1
    | none => pure ()
  return sent

end Ops

/-! ## The specification the application's runs meet -/

/-- **A stored message the tenant consented to**: charged to this grant and to
an entry that exists; from the tenant; to the landlord of the listing it is
about; and that entry allows it — resolved against tables `s`, at resource
server `rs`, at the time the message records. -/
def Consented (g : Grant ContactLandlord) (s : Tables) (rs : String) (m : Message) : Prop :=
  ∃ d l sec, g.details[m.detail]? = some d ∧ s.listing? m.listing.val = some l ∧
    s.secrets? g.tenant = some sec ∧
    m.grant = g.id ∧ m.sender.val = g.tenant ∧ m.recipient = l.landlord ∧
    Allows d ⟨rs, .sendMessage, l.district, l.rentDkk, m.sentAt, m.body, sec⟩

/-- **No entry of the grant is overspent.** -/
def WithinBudget (g : Grant ContactLandlord) (s : Tables) : Prop :=
  ∀ i d, g.details[i]? = some d → used s g.id i ≤ d.maxMessages

/-! ### Lemmas: a message insert changes only the messages -/

@[simp] theorem Tables.listing?_insert (s : Tables) (m : Message) :
    (s.insert m).listing? = s.listing? := rfl
@[simp] theorem Tables.secrets?_insert (s : Tables) (m : Message) :
    (s.insert m).secrets? = s.secrets? := rfl
@[simp] theorem Tables.listing?_insertAll (s : Tables) (ms : List Message) :
    (s.insertAll ms).listing? = s.listing? := rfl
@[simp] theorem Tables.secrets?_insertAll (s : Tables) (ms : List Message) :
    (s.insertAll ms).secrets? = s.secrets? := rfl

theorem consented_insert (g : Grant ContactLandlord) (s : Tables) (rs : String) (m m' : Message) :
    Consented g (s.insert m) rs m' ↔ Consented g s rs m' := Iff.rfl

theorem consented_insertAll (g : Grant ContactLandlord) (s : Tables) (rs : String) (ms : List Message)
    (m : Message) : Consented g (s.insertAll ms) rs m ↔ Consented g s rs m := Iff.rfl

@[simp] theorem Tables.insertAll_nil (s : Tables) : s.insertAll [] = s := by
  simp [Tables.insertAll]

theorem Tables.insertAll_cons (s : Tables) (m : Message) (ms : List Message) :
    s.insertAll (m :: ms) = (s.insert m).insertAll ms := by
  simp [Tables.insertAll, Tables.insert, List.append_assoc]

/-- The generic `applyAll` is this application's append. -/
theorem roomie_applyAll (s : Tables) (ms : List Message) : roomie.applyAll s ms = s.insertAll ms := by
  induction ms generalizing s with
  | nil => simp [App.applyAll]
  | cons m ms ih =>
    show roomie.applyAll (s.insert m) ms = _
    rw [ih, Tables.insertAll_cons]

/-- Committing to the application's store appends the messages. -/
@[simp] theorem commit_data (s : Store roomie) (ms : List Message) :
    (s.commit ms).data = s.data.insertAll ms := roomie_applyAll s.data ms

theorem used_insert (s : Tables) (m : Message) (gid : GrantId) (i : Nat) :
    used (s.insert m) gid i = used s gid i + (if m.grant = gid ∧ m.detail = i then 1 else 0) := by
  unfold used Tables.insert
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : m.grant = gid ∧ m.detail = i
  · simp [h]
  · have : (m.grant == gid && m.detail == i) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hg : m.grant = gid
      · exact Or.inr (fun hd => h ⟨hg, hd⟩)
      · exact Or.inl hg
    simp [this, h]

/-- One permitted insert keeps every entry within budget. -/
theorem budget_insert {g : Grant ContactLandlord} {s : Tables} {m : Message} {d : ContactLandlord}
    (hb : WithinBudget g s) (hd : g.details[m.detail]? = some d) (hg : m.grant = g.id)
    (hlt : used s g.id m.detail < d.maxMessages) : WithinBudget g (s.insert m) := by
  intro j e hj
  rw [used_insert]
  by_cases h : m.grant = g.id ∧ m.detail = j
  · obtain ⟨_, rfl⟩ := h
    rw [hd] at hj
    cases hj
    simp only [hg, and_self, ite_true]
    omega
  · simp only [h, ite_false, Nat.add_zero]
    exact hb j e hj

/-- The listing `listing?` finds carries the id it was asked for. -/
theorem Tables.listing?_id {s : Tables} {n : Nat} {l : Listing} (h : s.listing? n = some l) : l.id.val = n := by
  have := List.find?_some h
  simpa using this

/-- …so the stored id finds it again. -/
theorem Tables.listing?_self {s : Tables} {n : Nat} {l : Listing} (h : s.listing? n = some l) :
    s.listing? l.id.val = some l := by
  rw [Tables.listing?_id h]; exact h

/-- What `messageFor?` returns, when it returns. -/
theorem messageFor?_eq_some {g : Grant ContactLandlord} {q : AccessRequest} {l : Listing} {m : Message}
    (h : messageFor? g q l = some m) : ∃ hf, m = messageOf g q l hf := by
  unfold messageFor? at h
  split at h
  · rename_i hf; cases h; exact ⟨hf, rfl⟩
  · cases h

/-- Unpack a positive decision. -/
theorem covered_elim {g : Grant ContactLandlord} {s : Tables} {q : AccessRequest} {l : Listing}
    (hl : s.listing? q.resource.listing = some l) (hc : Covered g s q) :
    ∃ d sec, g.details[q.context.detail]? = some d ∧ s.secrets? g.tenant = some sec ∧
      q.subject.grant = g.id ∧ Allows d (actOf q l sec) ∧
      used s g.id q.context.detail < d.maxMessages := by
  unfold Covered at hc
  split at hc
  · rename_i d l' sec hd hl' hsec
    rw [hl] at hl'
    cases hl'
    obtain ⟨hgid, _, _, hallow, hlt⟩ := hc
    exact ⟨d, sec, hd, hsec, hgid, hallow, hlt⟩
  · exact hc.elim

/-- **What a permitted call is here**: a read (no writes), or a send
whose request is covered, writing exactly the request's message. -/
theorem permitted_cases {g : Grant ContactLandlord} {ctx : Ctx} {s : Tables} {e : Call g}
    {r : e.Ret} {ws : List Message} (hp : Permitted (A := roomie) g ctx s e r ws) :
    ws = [] ∨ ∃ i l hf, e = .send i ∧ s.listing? (i.request ctx).resource.listing = some l ∧
      Covered g s (i.request ctx) ∧ ws = [messageOf g (i.request ctx) l hf] := by
  obtain ⟨hn, hd, _⟩ := hp
  cases e with
  | readListing id =>
    left
    have : (some (s.listing? id, []) : Option (Option Listing × List Message)) = some (r, ws) := hd
    cases this; rfl
  | send i =>
    right
    have hc : Covered g s (i.request ctx) := hn
    change Call.denote g ctx s (.send i) = some (r, ws) at hd
    simp only [Call.denote] at hd
    split at hd
    · cases hd
    · rename_i l hl
      cases hm : messageFor? g (i.request ctx) l with
      | none => rw [hm] at hd; cases hd
      | some m =>
        rw [hm] at hd
        cases hd
        obtain ⟨hf, rfl⟩ := messageFor?_eq_some hm
        exact ⟨i, l, hf, rfl, hl, hc, rfl⟩

/-! ### Consent and budget, from the generic trace -/

variable {ε : Footprint Effect}

/-- **Every write is consented** — for every body; needs no budget hypothesis. -/
theorem interp_consented (g : Grant ContactLandlord) (ctx : Ctx) {α : Type} (body : Prog roomie ε g α) :
    ∀ (s : Tables) (a : α) (ms : List Message), interp (A := roomie) g ctx s body = .ok (a, ms) →
      ∀ m ∈ ms, Consented g s ctx.resourceServer m := by
  intro s a ms h m hm
  obtain ⟨pre, ws₁, e, r, _, hp, hw⟩ := (interp_trace g ctx body s a ms h).mem m hm
  rw [roomie_applyAll] at hp
  rcases permitted_cases hp with hnil | ⟨i, l, hf, _, hl, hc, hws⟩
  · rw [hnil] at hw; cases hw
  · rw [hws, List.mem_singleton] at hw; subst hw
    obtain ⟨d, sec, hd, hsec, _, hallow, _⟩ := covered_elim hl hc
    exact (consented_insertAll g s _ pre _).mp
      ⟨d, l, sec, hd, Tables.listing?_self hl, hsec, rfl, rfl, rfl, hallow⟩

/-- **No entry is overspent.** -/
theorem interp_budget (g : Grant ContactLandlord) (ctx : Ctx) {α : Type} (body : Prog roomie ε g α) :
    ∀ (s : Tables) (a : α) (ms : List Message), WithinBudget g s →
      interp (A := roomie) g ctx s body = .ok (a, ms) → WithinBudget g (s.insertAll ms) := by
  intro s a ms hb h
  rw [← roomie_applyAll]
  refine (interp_trace g ctx body s a ms h).preserves (WithinBudget g) ?_ hb
  intro s' e r ws _ hp hb'
  rw [roomie_applyAll]
  rcases permitted_cases hp with hnil | ⟨i, l, hf, _, hl, hc, hws⟩
  · rw [hnil]; simpa using hb'
  · rw [hws]
    obtain ⟨d, _, hd, _, _, _, hlt⟩ := covered_elim hl hc
    exact budget_insert hb' hd rfl hlt

/-- The body-level statement. -/
theorem interp_sound (g : Grant ContactLandlord) (ctx : Ctx) {α : Type} (body : Prog roomie ε g α)
    (s : Tables) (a : α) (ms : List Message) (hb : WithinBudget g s)
    (h : interp (A := roomie) g ctx s body = .ok (a, ms)) :
    WithinBudget g (s.insertAll ms) ∧ ∀ m ∈ ms, Consented g s ctx.resourceServer m :=
  ⟨interp_budget g ctx body s a ms hb h, interp_consented g ctx body s a ms h⟩

/-- The writes of a semantic outcome are consented, with no budget hypothesis. -/
theorem outcome_consented (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) {α : Type}
    (body : Prog roomie ε g α) :
    ∀ m ∈ (outcomeOf (interp g ctx s body)).written, Consented g s ctx.resourceServer m := by
  unfold outcomeOf
  split
  · rename_i a ms h; exact interp_consented g ctx body s a ms h
  · simp

/-- The writes the runner commits under a grant are consented. -/
theorem runUnder_consented (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) {α : Type}
    (body : Prog roomie ε g α) :
    ∀ m ∈ (runUnder (A := roomie) g ctx s body).written, Consented g s ctx.resourceServer m := by
  unfold runUnder
  split
  · unfold outcomeOf
    split
    · rename_i a ms h
      exact interp_consented g ctx body s a ms h
    · simp
  · simp

/-- Budget and consent, for what the runner under a grant commits (the
footprint pre-check only ever removes writes). -/
theorem runUnder_sound (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) {α : Type}
    (body : Prog roomie ε g α) (hb : WithinBudget g s) :
    WithinBudget g (s.insertAll (runUnder (A := roomie) g ctx s body).written) ∧
      ∀ m ∈ (runUnder (A := roomie) g ctx s body).written, Consented g s ctx.resourceServer m := by
  refine ⟨?_, runUnder_consented g ctx s body⟩
  unfold runUnder
  split
  · unfold outcomeOf
    split
    · rename_i a ms h
      exact interp_budget g ctx body s a ms hb h
    · simpa using hb
  · simpa using hb

open Oauth.AccessToken

/-- **"Nothing else" — for every handler body and every verified token.** The
messages the PEP writes are each consented by THE GRANT ROW THE TOKEN NAMES,
at the resource server the token is for, and keep every entry of that grant
within budget. Relative to the model store (`SqliteRefinesModel`). -/
theorem run_sound {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x) (s : Store roomie)
    {α : Type} (body : Body roomie ε α) :
    ∀ g, loadGrant s.grants x v.claims = .ok g → WithinBudget g s.data →
      WithinBudget g (s.data.insertAll (run v s body).written) ∧
        ∀ m ∈ (run v s body).written, Consented g s.data x.resource.toString m := by
  intro g hg hb
  rw [run_loaded v s body hg]
  exact runUnder_sound g _ s.data (body g) hb

/-- Every message `run` writes is charged to the grant of the row the token
names — the GRANT's id, the ledger key, which a superseding row shares with the
rows it continued (D3); not the token's row id. -/
theorem run_charged {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x) (s : Store roomie)
    {α : Type} (body : Body roomie ε α) :
    ∀ m ∈ (run v s body).written, ∃ g, loadGrant s.grants x v.claims = .ok g ∧ m.grant = g.id := by
  intro m hm
  unfold run at hm
  split at hm
  · simp at hm
  · rename_i g hg
    obtain ⟨_, _, _, _, _, _, hgid, _⟩ := runUnder_consented g _ s.data (body g) m hm
    exact ⟨g, hg, hgid⟩

@[simp] theorem Tables.owner?_insertAll (s : Tables) (ms : List Message) :
    (s.insertAll ms).owner? = s.owner? := rfl

@[simp] theorem Tables.applyAll_owner? (s : Tables) (ms : List Message) :
    (roomie.applyAll s ms).owner? = s.owner? := by
  rw [roomie_applyAll]; rfl

/-- **The application's policy, unfolded**: messages are admitted exactly when
each one's sender account is linked to the grantor. Writes never change an
account, so "before" and "after" agree. -/
theorem admitted_iff (g : Grant ContactLandlord) (s : Tables) (ms : List Message) :
    Admitted (A := roomie) g s ms ↔ ∀ m ∈ ms, s.owner? m.sender.val = some g.grantor := by
  show (∀ w ∈ ms, ∀ ar ∈ policy.touches w, _) ↔ _
  constructor
  · intro h m hm
    have := h m hm ((), m.sender.val) (List.mem_singleton.mpr rfl)
    obtain ⟨h1, h2, _⟩ := this
    simp only [Tables.applyAll_owner?] at h1
    rcases h1 with h1 | h1 <;> exact h1
  · intro h m hm ar har
    have har' : ar = ((), m.sender.val) := List.mem_singleton.mp har
    subst har'
    show OwnerOk _ _ _
    simp only [Tables.applyAll_owner?, h m hm]
    exact ⟨.inl rfl, .inr rfl, .inr rfl⟩

/-- A send is admitted exactly when the grant's account is the grantor's
(`Linked`): its message is sent from the tenant's outbox. -/
theorem send_admitted_iff (g : Grant ContactLandlord) (s : Tables) (q : AccessRequest) (l : Listing)
    (hf : Fits g q) : Admitted (A := roomie) g s [messageOf g q l hf] ↔ Linked g s := by
  rw [admitted_iff]; simp [messageOf, Linked]

/-- What the semantics does with a body that sends once: the request's message
if the grant covers it, nothing otherwise — `outcome_op_done`, specialised. -/
theorem outcome_send_done {g : Grant ContactLandlord} (ctx : Ctx) (s : Tables) (i : Intent g)
    (h : Effect.send ∈ ε) :
    (outcomeOf (interp g ctx s (sendMessage (ε := ε) i h))).written =
      match s.listing? (i.request ctx).resource.listing with
      | some l =>
        if h : Covered g s (i.request ctx) ∧ Linked g s ∧ Fits g (i.request ctx) then
          [messageOf g (i.request ctx) l h.2.2] else []
      | none => [] := by
  refine (outcome_op_done (A := roomie) g ctx s (Call.send i) h).trans ?_
  have hn : NeedHeld (A := roomie) g ctx s (Call.send i) ↔ Covered g s (i.request ctx) := Iff.rfl
  dsimp only [roomie, Call.denote]
  cases hl : s.listing? (i.request ctx).resource.listing with
  | none => rfl
  | some l =>
    dsimp only
    by_cases hf : Fits g (i.request ctx)
    · have hm : messageFor? g (i.request ctx) l = some (messageOf g (i.request ctx) l hf) := by
        simp [messageFor?, hf]
      simp only [hm, Option.map_some]
      by_cases hc : Covered g s (i.request ctx)
      · by_cases hk : Linked g s
        · have ho := (send_admitted_iff g s (i.request ctx) l hf).mpr hk
          simp [hc, hn, hk, hf]
          exact ho
        · have ho := mt (send_admitted_iff g s (i.request ctx) l hf).mp hk
          simp [hc, hn, hk]
          exact ho
      · simp [hc, hn]
    · have hm : messageFor? g (i.request ctx) l = none := by simp [messageFor?, hf]
      simp only [hm, Option.map_none]
      simp [hf]

/-! ## `Formality.Spec`: a PEP that checks the scope only

The plausible wrong PEP is the one every OAuth tutorial writes: **the token
has the right scope, so let the call through.** The property is `run_sound`'s,
stated over runners; the counter is the generic `interpScopeOnly`. -/

/-- The PEP's decision procedure at a footprint: a grant, a context, tables and
a body to its outcome. -/
abbrev Runner (ε : Footprint Effect) :=
  (g : Grant ContactLandlord) → Ctx → Tables → Prog roomie ε g Unit → Outcome roomie Unit

/-- The runner's soundness, as a property of runners. -/
def RunnerSound (r : Runner ε) : Prop :=
  ∀ g ctx s body, WithinBudget g s →
    WithinBudget g (s.insertAll (r g ctx s body).written) ∧
      ∀ m ∈ (r g ctx s body).written, Consented g s ctx.resourceServer m

def runScopeOnly : Runner ε := fun g ctx s body => outcomeOf (interpScopeOnly g ctx s body)

/-- A grant with one entry and a zero budget — the entry is present, the
permission is not. -/
private def zeroGrant : Grant ContactLandlord :=
  { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "agent", scopes := ∅, details :=
    [⟨["rs"], [.sendMessage], [.norrebro], 8000, 0, ⟨0, 100, by decide, by decide⟩, [], by decide, by decide, by decide⟩] }

private def oneListing : Tables :=
  { listings := [⟨id% 7, id% 20, .norrebro, 7000, by decide⟩], accounts := [⟨id% 10, ⟨"", ""⟩, some ⟨"https://op.example", "tenant"⟩⟩], messages := [] }

private def sendOnce : Prog roomie [.send] zeroGrant Unit := sendMessage ⟨⟨0, by decide⟩, 7, "hi"⟩

def pepSpec : Formality.Spec (Runner [.send]) where
  prop := RunnerSound
  impl := fun g ctx s body => runUnder g ctx s body
  satisfies := fun g ctx s body hb => runUnder_sound g ctx s body hb
  counter := runScopeOnly
  rejects := by
    intro h
    have hb : WithinBudget zeroGrant oneListing := by
      intro i d _; simp [used, oneListing]
    have := (h zeroGrant ⟨"rs", 1⟩ oneListing sendOnce hb).1 0 _ rfl
    revert this
    decide

/-! ## Scope-gated reads, for this application (the generic gate, specialised) -/

/-- **A read the grant has no scope for is refused before the store is
consulted** — for every listing id and every continuation. -/
theorem interp_read_needs_scope (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) (id : Nat)
    {α : Type} (h : Effect.readListing ∈ ε) (k : Option Listing → Prog roomie ε g α)
    (hn : listingsRead ∉ g.scopes) :
    interp g ctx s (Prog.op (A := roomie) (g := g) (Call.readListing id) h k) =
      .error (.scope (Oauth.ScopeSet.ofList [listingsRead])) :=
  interp_needs_scope (A := roomie) g ctx s (Call.readListing id) h k rfl
    fun h => hn (ScopeOrder.flat_held_iff.mp h)

/-- The read is served exactly when the scope is held. -/
theorem interp_read_scoped (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) (id : Nat)
    {α : Type} (h : Effect.readListing ∈ ε) (k : Option Listing → Prog roomie ε g α)
    (hs : listingsRead ∈ g.scopes) :
    interp g ctx s (Prog.op (A := roomie) (g := g) (Call.readListing id) h k) = interp g ctx s (k (s.listing? id)) := by
  have hstep : step (A := roomie) g ctx s (Call.readListing id) = .ok (s.listing? id, []) :=
    step_of_permitted ⟨ScopeOrder.Held.of_mem hs, rfl, fun _ hw => by cases hw⟩
  refine (interp_op_of_step (hk := h) (k := k) hstep).trans ?_
  show Except.map _ (interp g ctx s (k (s.listing? id))) = _
  cases interp g ctx s (k (s.listing? id)) <;> rfl

/-- **Through the verified token, against the ROW**: if the grant row the token
names does not hold `listings:read`, an operation whose footprint includes
reads is refused and writes nothing — whatever the token's `scope` claim says,
and whether or not it would have reached a read. -/
theorem run_read_needs_row_scope {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (s : Store roomie) {α : Type} (body : Body roomie ε α) (h : Effect.readListing ∈ ε)
    (row : GrantRow ContactLandlord) (hrow : s.grants.grant? v.claims.grantId = some row)
    (hn : listingsRead ∉ row.grant.scopes) :
    (run v s body).written = [] ∧ ∃ r, (run v s body).result = .error r := by
  unfold run
  split
  · exact ⟨rfl, _, rfl⟩
  · rename_i g hg
    obtain ⟨row', hrow', hgr⟩ := loadGrant_scopes_from_row s.grants x v.claims g hg
    have : row' = row := Option.some.inj (hrow'.symm.trans hrow)
    subst this
    have hm : listingsRead ∈ missing g ε :=
      (mem_missing g _).mpr ⟨⟨_, h, rfl⟩, by rw [hgr]; exact fun h => hn (ScopeOrder.flat_held_iff.mp h)⟩
    have hne : (missing g ε).toList ≠ [] := by
      intro he; rw [Oauth.ScopeSet.mem_def, he] at hm; cases hm
    unfold runUnder
    rw [ite_eq_right hne]
    exact ⟨rfl, _, rfl⟩

/-- An interpreter, as an implementation (for the read gate's Spec). -/
abbrev Interp (ε : Footprint Effect) :=
  (g : Grant ContactLandlord) → Ctx → Tables → Prog roomie ε g Unit → Except (Refusal Req) (Unit × List Message)

/-- **The property**: a read the grant holds no scope for is refused, whatever
follows it. -/
def GatesReads (i : Interp ε) : Prop :=
  ∀ g ctx s id (h : Effect.readListing ∈ ε) (k : Option Listing → Prog roomie ε g Unit),
    listingsRead ∉ g.scopes →
    i g ctx s (Prog.op (A := roomie) (g := g) (Call.readListing id) h k) = .error (.scope (Oauth.ScopeSet.ofList [listingsRead]))

/-- **Scope-gated reads, with teeth.** The counter is the generic PEP that
serves scope-gated calls unchecked. -/
def readGateSpec : Formality.Spec (Interp [.readListing]) where
  prop := GatesReads
  impl := fun g ctx s p => interp g ctx s p
  satisfies := fun g ctx s id h k hn => interp_read_needs_scope g ctx s id h k hn
  counter := fun g ctx s p => interpServingScoped g ctx s p
  rejects := by
    intro h
    have := congrArg Except.isOk
      (h zeroGrant ⟨"rs", 1⟩ oneListing 7 (by decide) (fun _ => .done ()) (Oauth.ScopeSet.not_mem_empty _))
    revert this
    decide

/-! ## The footprint pre-check, with teeth

The plausible wrong runner checks lazily: a missing scope is discovered only
when a call needing it is reached. Then an operation declaring reads and sends,
under a grant without `listings:read`, still sends whenever its path happens
not to read — the declared footprint is not what was authorized, and the
client learns its missing scopes one 403 at a time. -/

/-- **The property**: if the footprint needs a scope the grant lacks, nothing
is written and the refusal names every missing scope. -/
def FootprintFirst (r : Runner ε) : Prop :=
  ∀ g ctx s body, (missing g ε).toList ≠ [] →
    (r g ctx s body).written = [] ∧ (r g ctx s body).result = .error (.scope (missing g ε))

theorem runUnder_footprintFirst : FootprintFirst (ε := ε) (fun g ctx s body => runUnder g ctx s body) := by
  intro g ctx s body hm
  simp [runUnder, hm]

/-- A grant with a covering entry and no scope at all. -/
private def sendOnlyGrant : Grant ContactLandlord :=
  { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "agent", scopes := ∅, details :=
    [⟨["rs"], [.sendMessage], [.norrebro], 8000, 5, ⟨0, 100, by decide, by decide⟩, [], by decide, by decide, by decide⟩] }

/-- Declares reads and sends; on this path only sends. -/
private def sendsWithoutReading : Prog roomie [.readListing, .send] sendOnlyGrant Unit :=
  sendMessage ⟨⟨0, by decide⟩, 7, "hi"⟩

def footprintSpec : Formality.Spec (Runner [.readListing, .send]) where
  prop := FootprintFirst
  impl := fun g ctx s body => runUnder g ctx s body
  satisfies := runUnder_footprintFirst
  counter := fun g ctx s body => runUnderLazy g ctx s body
  rejects := by
    intro h
    have hm : (missing sendOnlyGrant [Effect.readListing, .send]).toList ≠ [] := by decide
    have := (h sendOnlyGrant ⟨"rs", 1⟩ oneListing sendsWithoutReading hm).1
    revert this
    decide

end Authz
