-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import EffectsExample.Crossed

/-!
# Axiom audit: serial execution over the step machine

Every headline result of `Effects.Locus`, `Effects.Serializable`,
`EffectsExample.Redeem` and `EffectsExample.Crossed`, pinned under
`#guard_msgs`, so a `sorry` or a new axiom changes the build rather than a log
line. `propext` and `Quot.sound` enter through `funext` (a world holds a step
per request) and `simp`; `Classical.choice` through the `List` lemmas the
proofs use (`Nodup`, `Perm`, `erase`). No result states an axiom of its own:
the host's obligation — a store operation is one indivisible step — is what a
`store` operation MEANS in `Host.step`, not an `axiom`.
-/

/-- info: 'Effects.Serial.serializable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.serializable

/-- info: 'Effects.Serial.serializable_responses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.serializable_responses

/-- info: 'Effects.Serial.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.lift

/-- info: 'Effects.Serial.lift_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.lift_store

/-- info: 'Effects.Serial.serializable_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.serializable_projected

/-- info: 'Effects.Serial.lift_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.lift_projected

/-- info: 'Effects.Serial.model_serializable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Effects.Serial.model_serializable

/-- info: 'Effects.World.solo_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Effects.World.solo_comm

/-- info: 'Effects.Located.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Effects.Located.extend

/-- info: 'Effects.Program.atMostOne_threePhase' does not depend on any axioms -/
#guard_msgs in #print axioms Effects.Program.atMostOne_threePhase

/-- info: 'EffectsExample.Redeem.redeem_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EffectsExample.Redeem.redeem_at_most_once

/-- info: 'EffectsExample.Redeem.token_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EffectsExample.Redeem.token_at_most_once

/-- info: 'EffectsExample.Redeem.broken_double_spend' depends on axioms: [propext] -/
#guard_msgs in #print axioms EffectsExample.Redeem.broken_double_spend

/-- info: 'EffectsExample.Redeem.broken_not_serializable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EffectsExample.Redeem.broken_not_serializable

/-- info: 'EffectsExample.Redeem.broken_not_atMostOne' depends on axioms: [propext] -/
#guard_msgs in #print axioms EffectsExample.Redeem.broken_not_atMostOne

/-- info: 'EffectsExample.Redeem.redeemSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EffectsExample.Redeem.redeemSpec

/-- info: 'EffectsExample.Redeem.serializableSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EffectsExample.Redeem.serializableSpec

/-- info: 'EffectsExample.Redeem.locusSpec' depends on axioms: [propext] -/
#guard_msgs in #print axioms EffectsExample.Redeem.locusSpec

/-- info: 'EffectsExample.Crossed.crossed_not_serializable' depends on axioms: [propext] -/
#guard_msgs in #print axioms EffectsExample.Crossed.crossed_not_serializable

/-- info: 'EffectsExample.Crossed.crossed_serializable_on_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EffectsExample.Crossed.crossed_serializable_on_codes

