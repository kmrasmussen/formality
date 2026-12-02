-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Pep

public section
@[expose] section

/-!
# `Authz.Endpoint` — the endpoint writes exactly what the grant permits

## The target, second half: "that is happening"

`run_sound` (`Authz.Pep`) is containment: every write is permitted. It is
satisfied by an endpoint that writes NOTHING — the PEP that refuses everything
is perfectly sound. So containment alone cannot say "the endpoint is using what
got authorized"; it only says it is not using anything else.

Because a body is data, the stronger statement is available, and it is an
EQUATION:

    (run g ctx s (sendEndpoint g req)).written = permitted g ctx s req

**The set of database writes this endpoint performs equals the set the
tenant's RAR grant permits for this request.** Not ⊆: =. `permitted` is defined
from `Covered` — the decision as a proposition, `Authz.Pdp` — and from the
AuthZEN request `requestOf` derives from the tool's typed input, so the right
side mentions no part of the runner and no part of the endpoint.

`mem_permitted` says what the right side IS, without unfolding it: a message is
in it iff the grant covers this request and the message is the one this
request describes, addressed to the listing's landlord.

## The two wrong endpoints the equation rejects and containment does not

Both are `Formality.Spec`s below, and both pass `run_sound` — that is why they
are the right counters.

* **`silent`** — always declines. Fails closed, sound, useless. The vacuity
  witness for soundness, and the reason the target has a second half.
* **`firstEntry`** — charges every send to entry 0 of the grant. The plausible
  bug: the handler's author tested with a one-entry grant. Every message it
  writes is permitted (the PEP checked entry 0), so it is sound — and it
  drains entry 0's budget with requests the agent made under entry 1. With
  RAR's "MAY contain multiple entries of the same type" (§2) this is a real
  shape, and only the equation sees it.
-/

namespace Authz

/-- **The MCP tool's input** (`send_message`). In the app this derives
`ApiType`, so its JSON Schema, its decoder and the tool's `inputSchema` are
one fact. `detail` is the index of the `authorization_details`
entry the agent says it is acting under. -/
structure SendReq where
  detail : Nat
  listing : Nat
  body : String
  deriving DecidableEq, Repr

/-- **PEP/PDP agreement**: the AuthZEN request this tool call asks about,
computed from the typed input — the same request the PEP sends
(`sendEndpoint_request`). -/
def requestOf (g : Grant ContactLandlord) (ctx : Ctx) (req : SendReq) : AccessRequest :=
  { subject := ⟨g.client, g.tenant, g.id⟩, action := .sendMessage, resource := ⟨req.listing⟩,
    context := ⟨req.detail, req.body, ctx.now, ctx.resourceServer⟩ }

/-- **What the grant permits for this request**: the request's message, if
the grant covers it; nothing otherwise. -/
def permitted (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) (req : SendReq) : List Message :=
  match s.listing? req.listing with
  | some l =>
    if h : Covered g s (requestOf g ctx req) ∧ Linked g s ∧ Fits g (requestOf g ctx req) then
      [messageOf g (requestOf g ctx req) l h.2.2] else []
  | none => []

/-- What `permitted` contains, without unfolding it. -/
theorem mem_permitted (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) (req : SendReq) (m : Message) :
    m ∈ permitted g ctx s req ↔
      Covered g s (requestOf g ctx req) ∧ Linked g s ∧
        ∃ l hf, s.listing? req.listing = some l ∧ m = messageOf g (requestOf g ctx req) l hf := by
  unfold permitted
  split
  · rename_i l hl
    split
    · rename_i hc
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hc.1, hc.2.1, l, hc.2.2, hl, rfl⟩
      · rintro ⟨_, _, l', hf, hl', rfl⟩
        rw [hl] at hl'; cases hl'; rfl
    · rename_i hc; simp only [List.not_mem_nil, false_iff]
      rintro ⟨h1, h2, l', hf, _, _⟩; exact hc ⟨h1, h2, hf⟩
  · rename_i hl; simp [hl]

/-- And it is at most one message: one request, one write. -/
theorem permitted_length_le (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) (req : SendReq) :
    (permitted g ctx s req).length ≤ 1 := by
  unfold permitted; split
  · split <;> simp
  · simp

/-- **The endpoint.** Its whole body: name the entry (refusing an index the
grant does not have), and send. -/
def sendEndpoint (g : Grant ContactLandlord) (req : SendReq) : Prog roomie [.send] g Unit :=
  if h : req.detail < g.details.length then
    sendMessage ⟨⟨req.detail, h⟩, req.listing, req.body⟩
  else
    .abort "no such authorization_details entry"

/-- The request the PEP decides on is the one the tool input describes. -/
theorem sendEndpoint_request (g : Grant ContactLandlord) (ctx : Ctx) (req : SendReq)
    (h : req.detail < g.details.length) :
    (Intent.request ctx (⟨⟨req.detail, h⟩, req.listing, req.body⟩ : Intent g)) = requestOf g ctx req :=
  rfl

/-- **Exactness of the semantics**: under grant `g`, the endpoint's writes
equal `permitted`. -/
theorem sendEndpoint_exact_under (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables) (req : SendReq) :
    (outcomeOf (interp g ctx s (sendEndpoint g req))).written = permitted g ctx s req := by
  unfold sendEndpoint
  split
  · rename_i h
    rw [outcome_send_done, sendEndpoint_request g ctx req h]
    rfl
  · rename_i h
    have hnone : g.details[(requestOf g ctx req).context.detail]? = none :=
      List.getElem?_eq_none (by simp [requestOf]; omega)
    have hc : ¬ Covered g s (requestOf g ctx req) := by
      unfold Covered; rw [hnone]; exact id
    unfold permitted
    split <;> simp [outcomeOf, interp, hc]

open Oauth.AccessToken

/-- **What a verified token permits for this request**: the request's message
if the grant row the token names loads and covers it; nothing otherwise. The
right-hand side of the headline. It mentions `loadGrant`, `Covered` (through
`permitted`) and the certificate — not the runner, not the endpoint. -/
def permittedFor {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x) (s : Store roomie)
    (req : SendReq) : List Message :=
  match loadGrant s.grants x v.claims with
  | .ok g => permitted g (ctxOf x v.verifiedAt) s.data req
  | .error _ => []

/-- **THE HEADLINE — "that is happening, and nothing else", through the token.**

The set of database writes the endpoint performs, for a verified access token,
EQUALS the set the grant row that token names permits for this request — at
the resource server the token is for, at the instant it was checked. -/
theorem sendEndpoint_exact {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (s : Store roomie) (req : SendReq) :
    (run v s (sendEndpoint · req)).written = permittedFor v s req := by
  unfold permittedFor
  split
  · rename_i g hg
    rw [run_loaded v s _ hg, runUnder_held _ _ _ _ (missing_send g)]
    exact sendEndpoint_exact_under g _ s.data req
  · rename_i e he
    exact run_refused v s _ he

/-- **Both halves together, for this endpoint**: the writes are exactly the
permitted ones, every one is consented by the token's grant, and no entry is
overspent. -/
theorem sendEndpoint_headline {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (s : Store roomie) (req : SendReq) (g : Grant ContactLandlord) (hg : loadGrant s.grants x v.claims = .ok g)
    (hb : WithinBudget g s.data) :
    (run v s (sendEndpoint · req)).written = permittedFor v s req ∧
      WithinBudget g (s.data.insertAll (permittedFor v s req)) ∧
      ∀ m ∈ permittedFor v s req, Consented g s.data x.resource.toString m := by
  have := run_sound v s (sendEndpoint · req) g hg hb
  rw [sendEndpoint_exact] at this
  exact ⟨sendEndpoint_exact v s req, this⟩

/-! ## `Formality.Spec`s: exactness rejects what soundness accepts -/

/-- An endpoint: a body for every grant and tool input. -/
abbrev Endpoint := (g : Grant ContactLandlord) → SendReq → Prog roomie [.send] g Unit

/-- **Exactness**, as a property of endpoints. -/
def Exact (e : Endpoint) : Prop :=
  ∀ g ctx s req, (outcomeOf (interp g ctx s (e g req))).written = permitted g ctx s req

/-- Declines everything. Sound (`run_sound` holds for every body), useless. -/
def silent : Endpoint := fun _ _ => .abort "declined"

/-- Charges every send to the grant's FIRST entry. Sound — the PEP checks
entry 0 — and wrong. -/
def firstEntry : Endpoint := fun g req =>
  if h : 0 < g.details.length then sendMessage ⟨⟨0, h⟩, req.listing, req.body⟩
  else .abort "no authorization_details"

/-- A Nørrebro, ≤ 8000 DKK, 5-message entry, as in the scenario. -/
private def entry : ContactLandlord :=
  ⟨["rs"], [.sendMessage], [.norrebro], 8000, 5, ⟨0, 100, by decide, by decide⟩, [], by decide, by decide, by decide⟩

/-- Two entries of the same type, as RFC 9396 §2 allows. -/
private def twoEntries : Grant ContactLandlord := { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "agent", scopes := ∅, details := [entry, entry] }

private def world : Tables :=
  { listings := [⟨id% 7, id% 20, .norrebro, 7000, by decide⟩], accounts := [⟨id% 10, ⟨"", ""⟩, some ⟨"https://op.example", "tenant"⟩⟩], messages := [] }

private def ctx0 : Ctx := ⟨"rs", 1⟩

private theorem fits_world (d : Nat) (hd : d < 2) : Fits twoEntries (requestOf twoEntries ctx0 ⟨d, 7, "hi"⟩) :=
  ⟨Nat.lt_trans hd (by decide), show 1 < Formality.idBound by decide, show 10 < Formality.idBound by decide⟩

private theorem permitted_world (d : Nat) (hd : d < 2) :
    permitted twoEntries ctx0 world ⟨d, 7, "hi"⟩ =
      [messageOf twoEntries (requestOf twoEntries ctx0 ⟨d, 7, "hi"⟩) ⟨id% 7, id% 20, .norrebro, 7000, by decide⟩
        (fits_world d hd)] := by
  have hc : Covered twoEntries world (requestOf twoEntries ctx0 ⟨d, 7, "hi"⟩) := by
    unfold Covered
    have : twoEntries.details[d]? = some entry := by
      match d, hd with
      | 0, _ => rfl
      | 1, _ => rfl
    simp only [requestOf, this, Tables.listing?, Tables.secrets?, world]
    simp [entry, Allows, actOf, Window.contains, used, twoEntries, ctx0]
  have hl : world.listing? 7 = some ⟨id% 7, id% 20, .norrebro, 7000, by decide⟩ := rfl
  have hk : Linked twoEntries world := by decide
  simp only [permitted, hl, hc, hk, fits_world d hd, and_self, dite_true]

/-- **Exactness rejects the endpoint that declines everything.** -/
def exactVsSilent : Formality.Spec Endpoint where
  prop := Exact
  impl := sendEndpoint
  satisfies := fun g ctx s req => sendEndpoint_exact_under g ctx s req
  counter := silent
  rejects := by
    intro h
    have := h twoEntries ctx0 world ⟨0, 7, "hi"⟩
    rw [permitted_world 0 (by decide)] at this
    simp [outcomeOf, interp, silent] at this

/-- **Exactness rejects the endpoint that charges the wrong entry** — which
`run_sound` cannot, because every message it writes is permitted. -/
def exactVsFirstEntry : Formality.Spec Endpoint where
  prop := Exact
  impl := sendEndpoint
  satisfies := fun g ctx s req => sendEndpoint_exact_under g ctx s req
  counter := firstEntry
  rejects := by
    intro h
    have := h twoEntries ctx0 world ⟨1, 7, "hi"⟩
    rw [permitted_world 1 (by decide)] at this
    -- On this grant, the wrong endpoint's body for a request under entry 1 IS
    -- the right endpoint's body for the same request under entry 0.
    have same : firstEntry twoEntries ⟨1, 7, "hi"⟩ = sendEndpoint twoEntries ⟨0, 7, "hi"⟩ := rfl
    rw [same, sendEndpoint_exact_under, permitted_world 0 (by decide)] at this
    simp [messageOf, requestOf] at this

end Authz
