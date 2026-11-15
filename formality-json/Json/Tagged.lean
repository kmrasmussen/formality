-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Object
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Json.Object

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Tagged values: one constructor of an inductive type

Lean's `ToJson` convention for an inductive type, kept so that a recorded
artefact reads back unchanged when a type moves from `deriving ToJson` to
`deriving Encode` (FP-vbepsh2c):

* a constructor without fields is its name, a string: `"red"`;
* a constructor with named fields is a one-member object whose value is an
  object of the fields: `{"rgb": {"r": 1, "g": 2, "b": 3}}`.

(Lean also writes a constructor with *unnamed* fields as `{"c": x}` or
`{"c": [x, y]}`; the deriving handler refuses such constructors and asks for
named fields, NOTES.md.)

`decodeTagged` reads either form, finds the constructor by its tag and runs
its reader. A one-member object is the only object form: `{"red": null, "rgb":
…}` is not a constructor, and is refused (`Reason.badTag`), not read as
whichever member comes first.

The round trip is proved once per form (`decodeTagged_nullary`,
`decodeTagged_fields`); a derived instance supplies, per constructor, that its
alternative is the one found (by `rfl`: the tags are literals) and, for
fields, an `Agree` (`Json.Object`).
-/

namespace Json

universe u

open Rfc8259 (JsonValue)

/-- How one constructor is read: its tag and a reader of its payload (`none`:
no payload, the string form). -/
structure Alt (α : Type u) where
  /-- The constructor's name on the wire. -/
  tag : String
  /-- Read the payload. -/
  read : Option JsonValue → Except DecodeError α

namespace Alt

/-! `nullary` and `fields` are `@[expose]`d (FP-cgdv0as7): the derived
round-trip proofs, written into the DERIVING module, close "this constructor's
alternative is the one `find?` returns" by `rfl`, which reads `tag` through
them. They are the derive handler's interface: measured (FP-3xbcfa5m), hiding
them breaks every module that derives `LawfulCodec` for an enum —
`formality-lake/RollbackOracle.lean`, `Oauth.TokenSurface`, `Auth.Passkey`
(`formality-auth-passkey/AuthPasskey/Factor.lean`) — and this package's own
client, `test/JsonDeriveClient.lean`. -/

/-- A constructor without fields: the string form only. -/
@[expose] def nullary {α : Type u} (tag : String) (a : α) : Alt α :=
  ⟨tag, fun | none => .ok a | some _ => .error (.here .badTag)⟩

/-- A constructor with named fields: an object payload, read by `r`. -/
@[expose] def fields {α : Type u} (tag : String) (r : Reader α) : Alt α :=
  ⟨tag, fun | some p => decodeObject r p | none => .error (.here .badTag)⟩

end Alt

/-- A constructor's tagged form: the tag as a string, or a one-member object
holding the payload.

`@[expose]`d (FP-cgdv0as7): a WIRE FORM; `formality-json-schema` proves
conformance of derived enums against it. -/
@[expose] def encodeTag (tag : String) : Option JsonValue → JsonValue
  | none => .str tag
  | some p => .obj [(tag, p)]

/-- A tagged value is not `null`: what makes a derived inductive `NeverNull`. -/
theorem encodeTag_ne_null (tag : String) (p : Option JsonValue) : encodeTag tag p ≠ .null := by
  cases p <;> nofun

/-- The tag and payload of a tagged value. -/
def untag : JsonValue → Except DecodeError (String × Option JsonValue)
  | .str t => .ok (t, none)
  | .obj [(t, p)] => .ok (t, some p)
  | _ => .error (.here .badTag)

/-- **Read a tagged value** with the first alternative whose tag it carries. -/
def decodeTagged {α : Type u} (alts : List (Alt α)) (v : JsonValue) : Except DecodeError α :=
  match untag v with
  | .error e => .error e
  | .ok (t, p) =>
    match alts.find? (·.tag == t) with
    | none => .error (.here (.unknownTag t))
    | some alt =>
      match p with
      | none => alt.read none
      | some _ => (alt.read p).mapError (DecodeError.within (.member t))

theorem decodeTagged_nullary {α : Type u} {alts : List (Alt α)} {t : String} {a : α}
    (h : alts.find? (·.tag == t) = some (Alt.nullary t a)) :
    decodeTagged alts (encodeTag t none) = .ok a := by
  simp only [decodeTagged, encodeTag, untag, h]
  rfl

theorem decodeTagged_fields {α : Type u} {alts : List (Alt α)} {t : String} {keys : List String}
    {ms : Members} {r : Reader α} {a : α}
    (h : alts.find? (·.tag == t) = some (Alt.fields t r)) (ha : Agree keys ms r a) :
    decodeTagged alts (encodeTag t (some (.obj ms))) = .ok a := by
  simp only [decodeTagged, encodeTag, untag, h, Alt.fields, ha.decodeObject]
  rfl

/-- What `decodeTagged` accepts is a string or a one-member object: a tagged
value never has two candidate constructors. -/
theorem decodeTagged_ok_shape {α : Type u} {alts : List (Alt α)} {v : JsonValue} {a : α}
    (h : decodeTagged alts v = .ok a) : (∃ t, v = .str t) ∨ (∃ t p, v = .obj [(t, p)]) := by
  unfold decodeTagged at h
  match v, h with
  | .str t, _ => exact .inl ⟨t, rfl⟩
  | .obj [(t, p)], _ => exact .inr ⟨t, p, rfl⟩
  | .null, h | .bool _, h | .num _, h | .arr _, h | .obj [], h => simp [untag] at h
  | .obj (_ :: _ :: _), h => simp [untag] at h

end Json
