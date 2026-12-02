-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import JsonSchema2020.Soundness
public import Ndugueo.JsonText
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
import JsonSchema2020.Bridge
public import JsonSchema2020.Keywords
public import JsonSchema2020.Validate
-- `Json.Schema.validate` (the entry point, with refusal: S1) lives here.
public import JsonSchema2020.Refusal

--: a schema is formality-json-schema's `Json.Schema`, over the
-- stack's own JSON value; nothing here reaches a `Lean*` module at run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# Ndugueo.Schema — the schemas of what Ndugueo itself writes

Until this module carried four corrections to a JSON-Schema deriving fork,
each a place where Ndugueo's *types*
claimed something its *runtime* did not honour. They moved to the layer that
owns them, formality-json-schema and formality-json (which list them as P5–P8,
and hold the codec rules):

| was here | now |
|---|---|
| `HasJSONSchema Lean.Json` (an unstructured field) | `HasSchema JsonValue`, `HasSchema Json.Raw`: `{}` |
| `natSchema` (`Nat` publishes `minimum: 0`) | `HasSchema Nat`, pinned by `Json.Schema.nat_minimum` |
| `openWorld` / `forValidation` / `toPublishedJson` (a marker in `description`, `properties` stripped for validation, the emitted JSON rewritten) | the schema's own `additionalProperties`, validated and published (`@[open_world]`, `Schema.openObject`) |
| `omitNones`, `reqFieldFromJson?`, `optFieldFromJson?` | formality-json's member codec: `none` is absent (`memberOf_none`), absent or `null` reads `none` (`decodeField_option_null`) |

The publication rule — every object of an outbound schema open,
`opened` with the theorem `opened_open` — followed on 2026-11-19: it is a
function on `Json.Schema`, so it is formality-json-schema's
(`Json.Schema.opened`, `JsonSchema2020.Opened`), and the policy that applies it
is the API model's (`ApiCompat.Direction.publish`, formality-api-compat).

What stays is what Ndugueo writes: the closed object of string members every
refusal body is (`strObjSchema`, `strObj_valid`), and the open document a
protocol's route returns (`documentSchema`, `documentObject_valid`).
-/

namespace Ndugueo

open Json (Schema)

/-! ## Objects of string members

The shape of every refusal body the framework writes (`{"error": …,
"message": …}`), of a page's JSON form, and of many hand-written outputs.
`strObj_valid` is their `Conforms`, proved once. -/

open Rfc8259 (JsonValue) in
/-- The closed object of string members `ks`, every one required. -/
def strObjSchema (ks : List String) : Schema :=
  Schema.object (ks.map (·, Schema.string)) ks

/-- **An object of distinct string members validates against
`strObjSchema` of its names.** -/
theorem strObj_valid (ms : List (String × String)) (h : (ms.map (·.1)).Nodup) :
    Json.Schema.validateJson (strObjSchema (ms.map (·.1))) (strObj ms) = .ok () := by
  have hn : Json.names (ms.map fun (k, v) => (k, Rfc8259.JsonValue.str v)) = ms.map (·.1) := by
    simp [Json.names, Function.comp_def]
  unfold strObjSchema strObj
  apply Json.Schema.Fits.validate
  refine ⟨by rw [hn]; exact h, fun r hr => by rw [hn]; exact hr, fun k hk => ?_, ?_⟩
  · rw [hn] at hk; simpa [Function.comp_def] using hk
  · intro name sch hm v hv
    simp only [List.mem_map] at hm
    obtain ⟨k, _, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    -- every member of `strObj ms` is a string
    have : ∀ (key : String) (l : List (String × String)) w,
        Json.member? (l.map fun (k, v) => (k, .str v)) key = some w → ∃ t, w = .str t := by
      intro key l w hw
      induction l with
      | nil => simp [Json.member?] at hw
      | cons p rest ih =>
        rw [List.map_cons, Json.member?_cons] at hw
        split at hw
        · cases hw; exact ⟨p.2, rfl⟩
        · exact ih hw
    obtain ⟨t, rfl⟩ := this _ ms v hv
    exact Json.Schema.validateJson_string t

/-! ## A protocol's document, as a route's output

An RFC 8414 metadata document, a JWK Set, a token response: an object whose
members a standard describes, not a derived type. Published as an open object
with no modelled members (`{"type": "object", "properties": {},
"additionalProperties": true}`) — which is what it is. Applications held such a
document in a type whose schema was `NoBody`'s, a CLOSED object with no members:
the published document refused every response the route sent (found by
`Route.outConforms`). -/

/-- The schema of a protocol's document: an object, any members. -/
def documentSchema : Schema := Schema.openObject [] []

open Rfc8259 (JsonValue) in
/-- The members of a document, each name once (the first); a value that is not
an object has none. The codecs that produce documents produce objects with
distinct names, so for them this is the value itself; the type does not say so,
and this function makes the published schema true regardless. -/
def documentObject : JsonValue → JsonValue
  | .obj ms => .obj (firstByName ms)
  | _ => .obj []

open Rfc8259 (JsonValue) in
/-- **A document validates against `documentSchema`.** -/
theorem documentObject_valid (v : JsonValue) :
    Json.Schema.validateJson documentSchema (documentObject v) = .ok () := by
  have h : ∀ ms : List (String × JsonValue), (Json.names ms).Nodup →
      Json.Schema.validateJson documentSchema (.obj ms) = .ok () := fun ms hn =>
    Json.Schema.validateJson_openObject_correct [] [] ms hn
      (Json.Schema.checkRequired_of_mem [] ms (by simp))
      (Json.Schema.validateProps_of_valid [] ms (by simp))
  cases v with
  | obj ms => exact h _ (firstByName_nodup ms)
  | _ => exact h [] List.nodup_nil

open Rfc8259 (JsonValue) in
/-- **A document that names each member once is sent as it was built** — no
member dropped, none reordered. With it, a theorem about the value a codec
built (a token response's members) is a theorem about the body the route
writes. -/
theorem documentObject_of_nodup {ms : List (String × JsonValue)} (h : (ms.map (·.1)).Nodup) :
    documentObject (.obj ms) = .obj ms := by
  simp only [documentObject, firstByName_of_nodup h]

end Ndugueo
