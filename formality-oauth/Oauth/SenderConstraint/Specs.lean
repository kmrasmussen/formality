-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.SenderConstraint
public import Spec

public section
@[expose] section

/-!
# `Oauth.SenderConstraint.Specs` — SC-1 and SC-3 with teeth, at EVERY sender constraint

`Oauth.DPoP.ResourceSpecs` refutes the slips at DPoP. These are the same two
slips refuted for any constraint `C` — given only witnesses of `C`'s own
types (a claims value, a binding, a view, a state, evidence), which every
instance has. So the properties are not true of DPoP by accident of its
types: an mTLS instance, or any other, gets them by applying these.

| Spec | the property | the counter (the slip) |
|---|---|---|
| `downgradeSpec` | admitted without a constraint's check ⇒ bound to nothing (SC-1) | the token check alone, `cnf` never read |
| `keyBindingSpec` | admitted under `C` ⇒ bound to the evidence's binding (SC-3) | the evidence checked, `cnf` never compared |

TheoDD-comment-required: regression theorem added — `downgradeSpec`,
`keyBindingSpec`, with `refuseBound_ok` and `matchBinding_ok`; the mutations
R1 and R2 of `tool/mutations.sh` (now on `Oauth.SenderConstraint`) remove
each protection and are refused by these (checked, 2026-11-21).
-/

namespace Oauth.SenderConstraint.Specs

open Oauth.AccessToken Oauth.SenderConstraint

/-! ## SC-1 -/

/-- A decider of the unconstrained path, over claims bound under `B`. -/
abbrev UnconstrainedDecider (B : Type) := TokenCheck B → String → Nat → Except AccessTokenError (AccessClaimsOf B)

/-- **The slip**: the token check alone — the bearer path as it was until
2026-11-12, `cnf` never read. A stolen bound token is a bearer token again. -/
def ignoringCnf {B : Type} : UnconstrainedDecider B := fun check tok now => check tok now

/-- **SC-1 with teeth, for every binding type**: given any claims `c` and
any binding `b`, the token check that accepts `c` bound to `b` separates
`unconstrained` from the slip. -/
def downgradeSpec {B : Type} (c : AccessClaimsOf B) (b : B) : Formality.Spec (UnconstrainedDecider B) where
  prop := AdmitsOnlyUnbound
  impl := unconstrained
  satisfies := unconstrained_admitsOnlyUnbound
  counter := ignoringCnf
  rejects := by
    intro h
    have := (h (fun _ _ => .ok { c with cnf := some b }) "t" 0 { c with cnf := some b } rfl).1
    cases this

/-! ## SC-3 -/

/-- **The slip "the resource server ignores `cnf`"**: the token checked, the
evidence checked — and the comparison of the two bindings left out. Any
valid evidence under any binding then accompanies any token: an attacker
holding a stolen bound token presents evidence of a secret of their own. -/
def ignoringBinding (C : SenderConstraint) : C.Decider := fun check pc v now st tok ev =>
  match check tok now with
  | .error e => .error (.token e)
  | .ok c => match pc v tok now st ev with
    | .error e => .error (.proof e)
    | .ok (j, st') => .ok (c, j, st')

/-- **SC-3 with teeth, for every constraint**: given an unbound claims value
and one inhabitant of each of `C`'s types, the token check accepting those
claims and the evidence check accepting anything under `b` separate
`constrained` from the slip. -/
def keyBindingSpec (C : SenderConstraint) (c : AccessClaimsOf C.Binding) (hc : c.cnf = none)
    (b : C.Binding) (v : C.View) (st : C.State) (ev : C.Evidence) : Formality.Spec C.Decider where
  prop := C.AdmitsOnlyBound
  impl := C.constrained
  satisfies := constrained_admitsOnlyBound
  counter := ignoringBinding C
  rejects := by
    intro h
    have := (h (fun _ _ => .ok c) (fun _ _ _ st _ => .ok (b, st)) v 0 st "t" ev c b st rfl).2.2
    rw [hc] at this
    cases this

end Oauth.SenderConstraint.Specs
