-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Adapter -- shake: keep (`#print axioms` below names the Adapter theorems)
public import ApiCompat.Translate
public import JsonSchema2020.Conforms

public section
@[expose] section

/-
  ApiCompat.Theory — the theorems the API-compatibility gate rests on, in one
  place, with their axiom footprints. The ones about a framework's route table
  (the surface is what its dispatcher serves) belong to that framework, not
  here.

  | theorem | says |
  |---|---|
  | `problems_sound` / `compatible_sound` | an empty problem list means every value the source emits is accepted by the reader as the target |
  | `Teeth.compatibleSpec` | ...and the property has teeth: the names-only checker is provably unsound |
  | `Teeth.typesOnly_unsound_enum`, `Teeth.typesOnly_unsound_format` | so is a checker that compares JSON types only, on an enum case and on `Int → Nat` |
  | `request_compose` | request compatibility composes along a chain of releases |
  | `Teeth.response_not_compose` | response compatibility does NOT: v3→v2 and v2→v1 compatible, v3→v1 refused, with the value |
  | `nat_is_bounded`, `int_to_nat_request_breaks` | the integer format reaches the schema, so the checker sees `Int → Nat` on the REAL schemas |

  ### Adapters (`ApiCompat.Adapter`)

  | theorem | says |
  |---|---|
  | `shapeOf_emits` | every adapter maps a value of shape `s` to a value of shape `a.shapeOf s` |
  | `adapted_sound` | so the slice-1 checker, run on the ADAPTED shape, certifies the rewrite: an old request rewritten by `up` is accepted by the new server, a new response rewritten by `down` by the old client |
  | `Adapter.request_accepted`, `Adapter.response_accepted` | the end-to-end statements, for a certified endpoint adapter |
  | `shapeOf_comp` | adapters compose by composing shapes — what a version path is checked by |
  | `accounted_carries` | an adapter with no silent loss carries every old field or declares it dropped, with a reason |
  | `Teeth.adapterSpec` | the spec separates the renaming adapter from the DEFAULTING one... |
  | `Teeth.defaulting_accepted` | ...which acceptance alone cannot: every request it produces is accepted |
  | `Teeth.dropping_refused` | while the dropping adapter is refused by acceptance |

  ### Publication (`Direction.publish`)

  | theorem | says |
  |---|---|
  | `Shape.accept_opened` | opening a shape only admits more: no client that cached a closed schema is broken when it is published open |
  | `Shape.opened_open` | an opened shape refuses an undeclared key nowhere |
  | `publicationSpec` | inputs are published exactly as the server validates them and outputs open; refutes "open both" (`openBoth_not_honest`) |
  | `closedBoth_not_open` | the policy "publish both as validated", fails the response half |
-/

open Rfc8259 (JsonValue)
open Json.Schema (schemaOf)

namespace ApiCompat.Theory

/-- `Nat`'s published schema carries its lower bound (formality-json-schema's
`HasSchema Nat`, which was the framework's `natSchema` until 2026-11-12; its
own pin is `Json.Schema.nat_minimum`). -/
theorem nat_is_bounded : (schemaOf Nat).minimum = some ⟨0, 0⟩ := rfl

/-- `Int`'s does not, so the two are distinguishable. -/
theorem int_is_unbounded : (schemaOf Int).minimum = none := rfl

/-- **On the real derived schemas**, a request field changed from `Int` to
`Nat` is refused: old clients may send `-1`. Before `natSchema` the two
schemas were identical and this was `true`. -/
theorem int_to_nat_request_breaks :
    (match ofSchema false (schemaOf Int),
           ofSchema false (schemaOf Nat) with
     | .ok o, .ok n => compatible .server o n
     | _, _ => true) = false := by
  rw [ofSchema, ofSchema]; rfl

/-- The response direction is the reverse: a server that narrows `Int → Nat`
still sends what old clients accept. -/
theorem int_to_nat_response_ok :
    (match ofSchema false (schemaOf Int),
           ofSchema false (schemaOf Nat) with
     | .ok o, .ok n => compatible .client n o
     | _, _ => false) = true := by
  rw [ofSchema, ofSchema]; rfl

/-! ## Publication: requests closed, responses open

`Direction.publish` (`ApiCompat.Translate`) says why; this is the
property, over publication POLICIES (how each direction's shape is published,
in the model). Two halves:

* **requests honest** — a published request schema admits exactly what the
  server's validator admits. A closed type is published closed, so a client
  is never told an undeclared argument is fine (the guardrail);
* **responses open** — no object of a published response schema refuses an
  undeclared key, so adding a result field breaks no client validating
  against what it cached.

The counter is the plausible wrong policy "open everything, it is simpler":
it tells clients the server takes arguments it refuses. The other wrong
policy, "publish both as validated" (the earlier policy here), fails the
second half (`closedBoth_not_open`). -/

/-- How each direction's shape is published. -/
abbrev Publication := Direction → Shape → Shape

def RequestHonest (p : Publication) : Prop :=
  ∀ s v, Accept .server (p .request s) v ↔ Accept .server s v

def ResponseOpen (p : Publication) : Prop :=
  ∀ s, (p .response s).closedSomewhere = false

/-- The counter: both directions published open. -/
def openBoth : Publication := fun _ s => s.opened

/-- The earlier policy: both directions published as validated. -/
def closedBoth : Publication := fun _ s => s

theorem published_request_honest : RequestHonest Direction.published := fun _ _ => Iff.rfl

theorem published_response_open : ResponseOpen Direction.published := Shape.opened_open

/-- `{"x": null}` against an object declaring nothing. -/
def extraKey : JsonValue := Teeth.single "x" .null

theorem openBoth_not_honest : ¬ RequestHonest openBoth := by
  intro h
  have hopen : Accept .server (openBoth .request (.obj .nil .closed)) extraKey := by
    simp only [openBoth, Shape.opened, Fields.opened, Accept, FieldsAccept]
    exact ⟨⟨_, rfl, by decide⟩, trivial, fun hr => by simp [Extra.refuses] at hr⟩
  obtain ⟨_, _, hcl⟩ := (h _ _).mp hopen
  have := hcl rfl "x" .null (by rw [extraKey, Teeth.single_field]; simp)
  simp [Fields.declares, Fields.find?] at this

theorem closedBoth_not_open : ¬ ResponseOpen closedBoth := fun h =>
  absurd (h (.obj .nil .closed)) (by decide)

/-- **The specification of publication**: requests as validated, responses
open, refuting "open both". -/
def publicationSpec : Formality.Spec Publication where
  prop p := RequestHonest p ∧ ResponseOpen p
  impl := Direction.published
  satisfies := ⟨published_request_honest, published_response_open⟩
  counter := openBoth
  rejects := fun h => openBoth_not_honest h.1

end ApiCompat.Theory

#print axioms ApiCompat.problems_sound
#print axioms ApiCompat.compatible_sound
#print axioms ApiCompat.Teeth.compatibleSpec
#print axioms ApiCompat.Teeth.typesOnly_unsound_enum
#print axioms ApiCompat.Teeth.typesOnly_unsound_format
#print axioms ApiCompat.request_compose
#print axioms ApiCompat.Teeth.response_not_compose
#print axioms ApiCompat.Theory.int_to_nat_request_breaks
#print axioms ApiCompat.shapeOf_emits
#print axioms ApiCompat.adapted_sound
#print axioms ApiCompat.Adapter.request_accepted
#print axioms ApiCompat.Adapter.response_accepted
#print axioms ApiCompat.shapeOf_comp
#print axioms ApiCompat.accounted_carries
#print axioms ApiCompat.Teeth.adapterSpec
#print axioms ApiCompat.Teeth.defaulting_accepted
#print axioms ApiCompat.Teeth.dropping_refused
#print axioms ApiCompat.Shape.accept_opened
#print axioms ApiCompat.Shape.opened_open
#print axioms ApiCompat.Theory.publicationSpec
#print axioms ApiCompat.Theory.closedBoth_not_open
