-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Pep
public import Authz.Introspected
public import Authz.Detail.Registry

public section
@[expose] section

/-!
# `Authz.Pep.Introspected` — the first application's theorems under introspection

Moved out of `Authz.Introspected` (2026-10-20), which is generic
over the application and may not know it (`Authz.Core`). The
answer's `authorization_details` are decoded by that application's registry
(`detailsDecoder`, the registry's STORED decoder).
-/

namespace Authz

open Oauth.AccessToken Oauth.Introspection Effects

/-- **The first application's resource server's decoder of introspection
answers**, at the registry the deployment supplies: its registry's STORED
decoder (`Rar.Registry.introspectionDecoder`), so an answer naming a type this
deployment never knew is refused
(`Rar.Registry.decodeStoredJson_refuses_unknown`), a retired spelling of one of
its types is read as the present type
(`Rar.Registry.decodeStoredEntry_renamed`), and a scope-only grant's `[]` is no
entries (`Rar.Registry.storedSpec` — it was the REQUEST decoder, which refused
`[]`, until 2026-10-20). -/
def detailsDecoder (R : Authz.Rar.Registry ContactLandlord) :
    DetailsDecoder (List ContactLandlord) :=
  R.introspectionDecoder

section Roomie
variable {ε : Footprint Effect} {α : Type} {jwks : Jose.JwkSet} {r : RsIdentity}

/-- **"Nothing else", under introspection** (as `run_sound`): every message
written is consented by the grant the ANSWER describes, at the resource the
answer was checked for, and every entry stays within budget. -/
theorem runIntrospected_sound (R : Authz.Rar.Registry ContactLandlord) (w : AnswerWindow)
    (i : IntrospectedAccess jwks r (detailsDecoder R))
    (now : Nat) (hf : Fresh w i now) (s : Tables) (body : Body roomie ε α) :
    ∀ g, grantOf i.claims = .ok g → WithinBudget g s →
      WithinBudget g (s.insertAll (runIntrospected w i now hf s body).written) ∧
        ∀ m ∈ (runIntrospected w i now hf s body).written, Consented g s r.expected.resource.toString m := by
  intro g hg hb
  rw [runIntrospected_eq w i now hf s body hg]
  exact runUnder_sound g _ s (body g) hb

/-- Every message written is charged to the grant the answer names. -/
theorem runIntrospected_charged (R : Authz.Rar.Registry ContactLandlord) (w : AnswerWindow)
    (i : IntrospectedAccess jwks r (detailsDecoder R))
    (now : Nat) (hf : Fresh w i now) (s : Tables) (body : Body roomie ε α) :
    ∀ m ∈ (runIntrospected w i now hf s body).written, m.grant.val = i.claims.grantId := by
  intro m hm
  unfold runIntrospected at hm
  split at hm
  · simp at hm
  · rename_i g hg
    obtain ⟨_, _, _, _, _, _, hgid, _⟩ := runUnder_consented g _ s (body g) m hm
    rw [hgid]; exact (grantOf_ok hg).1

end Roomie

end Authz
