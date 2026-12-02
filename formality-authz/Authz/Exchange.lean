-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Pep
public import Authz.Delegation
public import Authz.Detail.Registry

public section
@[expose] section

/-!
# `Authz.Exchange` — delegation only narrows, and shares the budget

## What RFC 8693 says, and what it leaves to us

Token exchange (RFC 8693) lets the agent trade its token for one to hand a
sub-agent (delegation, with an `act` claim naming the actor, §4.1). It does
**not** require the issued token to be narrower than the subject token: §1
calls such matters "policy decisions made with respect to the specific needs of
individual deployments". RFC 9396 does not mention exchange at all. So
"exchange never widens" is a Formality strengthening of the standards, stated
here as policy, with the counters that make it non-vacuous.

## Two halves, and the one people forget

`Attenuates`, `derive` and the chain and refresh corollaries are generic
(`Authz.Attenuation`, over any registered `Rar.Order`, scopes and entries both),
and so is the exchange itself — the row it mints, its act chain,
the depth cap, its expiry and family revocation (`Authz.Delegation`);
this module is the first application's half — what attenuation BUYS for its type
(consent, budget), at its order `ContactLandlord.order` (`⊑`).

* **Each entry narrows**: `AllLe child.details parent.details`, pointwise `⊑`
  (`Authz.Detail`). The child keeps the parent's entry COUNT so that entry `i`
  of the child is charged to entry `i` of the parent's ledger; dropping an entry
  is narrowing it to `maxMessages := 0`, not removing it.
* **The ledger is shared**: the child keeps the parent's grant `id`. This is the
  half an implementation gets wrong, because every token naturally gets its own
  identifier (`jti`), and keying the budget by the token's identifier is the
  obvious thing to do. Then a parent with "5 messages" and an exchanged child
  with "5 messages" send ten — every one of them individually permitted.

`exchanged_consented_by_parent` is the end-to-end statement: **every message
written under an exchanged token is a message the PARENT grant consented to —
charged to the parent's ledger.** `exchangeSpec` rejects the fresh-ledger
exchanger, which narrows every entry correctly and is still wrong.

`run_child_keeps_parent_budget` is the count half: running ANY body under the
child never takes the parent's ledger past the parent's budget.

## Stated over the exchange the endpoint calls

Since 2026-11-11 the hypotheses are `Authz.exchange`'s — the row-level
function the authorization server's token endpoint calls, with the act chain, the audience,
the depth cap and the expiry — not a grant-level helper beside it.
-/

namespace Authz

/-- **What the child consents to, the parent consented to** — including the
ledger the message is charged to. -/
theorem consented_attenuates {c p : Grant ContactLandlord} {s : Tables} {rs : String} {m : Message}
    (ha : Attenuates ContactLandlord.order c p) (hm : Consented c s rs m) : Consented p s rs m := by
  obtain ⟨d, l, sec, hd, hl, hsec, hg, hs, hr, hallow⟩ := hm
  obtain ⟨e, he, hde⟩ := Rar.Order.AllLe.get? _ ha.details hd
  exact ⟨e, l, sec, he, hl, ha.tenant ▸ hsec, ha.ledger ▸ hg, ha.tenant ▸ hs, hr, allows_mono hde hallow⟩

variable {ε : Effects.Footprint Effect} {α : Type}

/-- **The end-to-end delegation theorem**: every message written under an
exchanged token, by any body, is one the parent grant consented to. -/
theorem exchanged_consented_by_parent {pol : DelegationPolicy} {t : GrantTable ContactLandlord}
    {s : SubjectToken} {req : ExchangeRequest ContactLandlord} {rid : Nat} {e : Exchanged ContactLandlord}
    (hx : exchange ContactLandlord.order pol t s req rid = .ok e) {p : GrantRow ContactLandlord}
    (hp : t.grant? s.grantId = some p) (ctx : Ctx) (d : Tables) (body : Prog roomie ε e.row.grant α) :
    ∀ m ∈ (outcomeOf (interp e.row.grant ctx d body)).written, Consented p.grant d ctx.resourceServer m := by
  obtain ⟨p', hp', ha⟩ := exchange_attenuates hx
  rw [hp] at hp'; cases hp'
  exact fun m hm => consented_attenuates ha (outcome_consented _ ctx d body m hm)

open Oauth.AccessToken in
/-- **Through the token**: if a verified token loads a grant row that
attenuates `p`, everything `run` writes under it is consented by `p`. -/
theorem run_consented_by_parent {p c : Grant ContactLandlord} {jwks : Jose.JwkSet} {x : Expected}
    (v : VerifiedAccess jwks x) (s : Store roomie) (body : Body roomie ε α)
    (hc : loadGrant s.grants x v.claims = .ok c) (ha : Attenuates ContactLandlord.order c p) :
    ∀ m ∈ (run v s body).written, Consented p s.data x.resource.toString m := by
  intro m hm
  rw [run_loaded v s body hc] at hm
  exact consented_attenuates ha (runUnder_consented c _ s.data (body c) m hm)

/-- **The count half**: running ANY body under an attenuated child keeps the
PARENT's ledger within the parent's budget — `Trace.preserves`, with the
parent's budget as the invariant. -/
theorem interp_child_keeps_parent_budget {c p : Grant ContactLandlord} (ha : Attenuates ContactLandlord.order c p) (ctx : Ctx)
    (body : Prog roomie ε c α) : ∀ (s : Tables) (a : α) (ms : List Message), WithinBudget p s →
      interp c ctx s body = .ok (a, ms) → WithinBudget p (s.insertAll ms) := by
  intro s a ms hb h
  rw [← roomie_applyAll]
  refine (interp_trace c ctx body s a ms h).preserves (WithinBudget p) ?_ hb
  intro s' e r ws _ hp hb'
  rw [roomie_applyAll]
  rcases permitted_cases hp with hnil | ⟨i, l, hf, _, hl, hc, hws⟩
  · rw [hnil]; simpa using hb'
  · rw [hws]
    obtain ⟨d, _, hd, _, _, _, hlt⟩ := covered_elim hl hc
    obtain ⟨e', he, hde⟩ := Rar.Order.AllLe.get? _ ha.details hd
    have hlt' : used s' p.id (i.request ctx).context.detail < e'.maxMessages := by
      rw [← ha.ledger]; exact Nat.lt_of_lt_of_le hlt hde.2.2.2.2.1
    exact budget_insert (m := messageOf c (i.request ctx) l hf) hb' he ha.ledger hlt'

theorem run_child_keeps_parent_budget {c p : Grant ContactLandlord} (ha : Attenuates ContactLandlord.order c p) (ctx : Ctx)
    (s : Tables) (body : Prog roomie ε c α) (hb : WithinBudget p s) :
    WithinBudget p (s.insertAll (outcomeOf (interp c ctx s body)).written) := by
  unfold outcomeOf
  split
  · rename_i a ms h; exact interp_child_keeps_parent_budget ha ctx body s a ms hb h
  · simpa using hb

/-! ## `Formality.Spec`: the fresh-ledger exchanger -/

/-- **Every message any body writes under an issued token is consented by the
parent grant** — the grant of the subject token's row. Over every store,
context and body. -/
def NeverWidens (x : Exchanger ContactLandlord) : Prop :=
  ∀ t s req rid e, x t s req rid = .ok e → ∀ p, GrantTable.grant? t s.grantId = some p →
    ∀ (ctx : Ctx) (d : Tables) (body : Prog roomie [.send] e.row.grant Unit),
      ∀ m ∈ (outcomeOf (interp e.row.grant ctx d body)).written, Consented p.grant d ctx.resourceServer m

/-- Narrows every entry correctly, keeps the chain, the audience and the cap —
and gives the token its own ledger, as keying the budget by token id would. -/
def exchangeFreshLedger : Exchanger ContactLandlord := fun t s req rid =>
  (exchange ContactLandlord.order .default t s req rid).map fun e =>
    { e with row := { e.row with grant := { e.row.grant with id := e.row.grant.id.succ?.getD e.row.grant.id } } }

private def entry : ContactLandlord := ⟨["rs"], [.sendMessage], [.norrebro], 8000, 5, ⟨0, 100, by decide, by decide⟩, [], by decide, by decide, by decide⟩
private def parent : Grant ContactLandlord := { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "agent", details := [entry], scopes := ∅ }
private def parentRow : GrantRow ContactLandlord := ⟨1, parent, "rs", .active, none⟩
private def world : Tables :=
  { listings := [⟨id% 7, id% 20, .norrebro, 7000, by decide⟩], accounts := [⟨id% 10, ⟨"", ""⟩, some ⟨"https://op.example", "tenant"⟩⟩], messages := [] }

/-- The grant of the row the fresh-ledger exchanger issues for `parent`. -/
private def child : Grant ContactLandlord := { id := id% 2, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "sub-agent", details := [entry], scopes := ∅ }
private def ask : ExchangeRequest ContactLandlord := ⟨.ofOpaque "sub-agent", ∅, [entry], none, 100⟩

private def childIntent : Intent child := ⟨⟨0, by decide⟩, 7, "hi"⟩
private def childSend : Prog roomie [.send] child Unit := sendMessage childIntent

private theorem freshLedger_issues :
    exchangeFreshLedger [parentRow] ⟨1, 100⟩ ask 2 = .ok ⟨⟨2, child, "rs", .active, some 1⟩, 100⟩ := by
  have : exchange ContactLandlord.order .default [parentRow] ⟨1, 100⟩ ask 2 =
      .ok ⟨⟨2, { child with id := id% 1 }, "rs", .active, some 1⟩, 100⟩ := by
    unfold exchange
    have hd : derive ContactLandlord.order parent (.ofOpaque "sub-agent") ∅ [entry] = some { child with id := id% 1 } := by
      unfold derive
      rw [ite_eq_left (by decide)]
      rfl
    simp only [GrantTable.grant?, List.find?, parentRow, ask]
    simp [hd, targetOk, GrantTable.lineage, DelegationPolicy.default]
  simp only [exchangeFreshLedger, this]; rfl

def exchangeSpec : Formality.Spec (Exchanger ContactLandlord) where
  prop := NeverWidens
  impl := exchange ContactLandlord.order .default
  satisfies := fun _ _ _ _ _ hx _ hp ctx d body => exchanged_consented_by_parent hx hp ctx d body
  counter := exchangeFreshLedger
  rejects := by
    intro h
    have := h [parentRow] ⟨1, 100⟩ ask 2 _ freshLedger_issues parentRow rfl ⟨"rs", 1⟩ world childSend
    have hc : Covered child world (Intent.request ⟨"rs", 1⟩ childIntent) := by
      unfold Covered
      simp [Intent.request, childIntent, Tables.listing?, Tables.secrets?, world, entry, Allows, actOf,
        Window.contains, used, child]
    have hl : world.listing? 7 = some ⟨id% 7, id% 20, .norrebro, 7000, by decide⟩ := rfl
    unfold childSend at this
    rw [outcome_send_done (ctx := ⟨"rs", 1⟩) (s := world) (i := childIntent)] at this
    have hl' : world.listing? (Intent.request ⟨"rs", 1⟩ childIntent).resource.listing =
        some ⟨id% 7, id% 20, .norrebro, 7000, by decide⟩ := hl
    rw [hl'] at this
    dsimp only at this
    have hk : Linked child world := by decide
    have hf : Fits child (Intent.request ⟨"rs", 1⟩ childIntent) := by decide
    simp only [hc, hk, hf, and_self, dite_true] at this
    have hm := this _ (List.mem_singleton_self _)
    obtain ⟨_, _, _, _, _, _, hg, _⟩ := hm
    -- The message is charged to the child's fresh ledger, 2, not the parent's, 1.
    have h2 : (messageOf child (Intent.request ⟨"rs", 1⟩ childIntent)
        ⟨id% 7, id% 20, .norrebro, 7000, by decide⟩ hf).grant = id% 2 := rfl
    rw [h2] at hg
    simp [parentRow, parent] at hg

end Authz
