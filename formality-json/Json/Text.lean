-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Codec
-- The `@[csimp]` that makes `JsonValue.parse` compile to the fast parser
-- (`JsonValue.Fast.parse`, proved equal, error included) must be in scope
-- where `decodeText` is compiled — here (formality-rfc8259's
-- `Rfc8259.ValueFastEq`). `print` likewise compiles to `Fast.print`.
public import Rfc8259.ValueFastEq
public import Rfc8259.ValueRoundTrip
-- `parse_depth_le_default`: what `decodeText` decodes is at most 512 deep.
public import Rfc8259.Depth
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Text: a typed value to a JSON text and back

`encodeText a` prints `encode a` with formality-rfc8259's printer; `decodeText s`
parses `s` with formality-rfc8259's parser (the fast one, proved equal to the
specification) and decodes. The law joins the codec's round trip to the
printer's (`JsonValue.parse_print`):

```
theorem decodeText_encodeText [LawfulCodec α] (h : encodeText a = some s) :
    decodeText s = .ok a
```

`encodeText` is `none` only for a value nesting deeper than the parser's
depth bound (`defaultMaxDepth`, 512): such a text would be refused on the way
back in, so it is not written.
-/

namespace Json

universe u

open Rfc8259 (JsonValue)

/-- Why a text did not read as a value: it is not a JSON text (RFC 8259), or
its value does not decode. -/
inductive ReadError where
  /-- Not a JSON text: where, and what the parser expected there. -/
  | parse (e : Parse.Error)
  /-- A JSON text whose value the type refuses. -/
  | decode (e : DecodeError)

instance : ToString ReadError :=
  ⟨fun | .parse e => s!"not a JSON text: {e}" | .decode e => toString e⟩

/-- **Write `a` as a compact JSON text** — `none` only when it nests deeper
than `defaultMaxDepth`.

`@[expose]`d: the composition of formality-rfc8259's printer with `encode`,
and a client relies on it being that term — a credential store states what
it writes into a text column through it (measured). A composition of public functions is interface.
`decodeText` is hidden: no client unfolds it (measured). -/
@[expose] def encodeText {α : Type u} [Encode α] (a : α) : Option String :=
  JsonValue.print (encode a)

/-- **Read a JSON text as an `α`.** -/
def decodeText {α : Type u} [Decode α] (s : String) : Except ReadError α :=
  match JsonValue.parse s with
  | .error e => .error (.parse e)
  | .ok v =>
    match decode v with
    | .error e => .error (.decode e)
    | .ok a => .ok a

/-- **The text round trip**: what `encodeText` writes, `decodeText` reads back. -/
theorem decodeText_encodeText {α : Type u} [Encode α] [Decode α] [LawfulCodec α] {a : α}
    {s : String} (h : encodeText a = some s) : decodeText s = .ok a := by
  unfold decodeText
  rw [JsonValue.parse_print h]
  simp only [LawfulCodec.decode_encode]

/-- What `decodeText` accepts parsed: the text is a JSON text, and its value
is one `decode` accepts. -/
theorem decodeText_ok {α : Type u} [Decode α] {s : String} {a : α}
    (h : decodeText s = .ok a) : ∃ v, JsonValue.parse s = .ok v ∧ decode v = .ok a := by
  unfold decodeText at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · rename_i a' ha
      cases h
      exact ⟨v, hv, ha⟩

/-- **What `decodeText` decodes is at most `defaultMaxDepth` deep** — the
value the decoder recursed over came from the parser, which returns nothing
deeper (formality-rfc8259's `JsonValue.parse_depth_le_default`). This is the
theorem the decoders' stack safety on untrusted text rests on: they set no
depth limit of their own; how deep the derived decoders can recurse before the
stack runs out is measured, not proved (README.md, "The honest wall"). -/
theorem decodeText_depth {α : Type u} [Decode α] {s : String} {a : α}
    (h : decodeText s = .ok a) :
    ∃ v, JsonValue.parse s = .ok v ∧ JsonValue.depth v ≤ Rfc8259.defaultMaxDepth ∧
      decode v = .ok a := by
  obtain ⟨v, hv, ha⟩ := decodeText_ok h
  exact ⟨v, hv, JsonValue.parse_depth_le_default hv, ha⟩

/-! ## Canonical text: one spelling per value

`decodeText` reads what a *producer* may legitimately write — members out of
order, unknown members (ignored), `null` for an absent `Option`, `1.0` for `1`,
and a defaulted member written explicitly. A configuration file or a store that
must have **one** text per value (a gate's `gate.json`, an issue store, a
migration record) cannot accept that freedom: a typo in an optional member's
name is an unknown member, and ignoring it turns the typo into "absent", in the
permissive direction.

`readCanonical` accepts exactly the texts whose value is the encoding of what
they decoded to (`readCanonical_canonical`), which includes every text the
writer writes (`readCanonical_written`). It is the rule an application's
canonical reader applies to its own files, stated once for every type, and it
is where the omitted-default rule becomes visible: the canonical form **omits** a member that equals its
declared default (`memberOfDefault_eq_nil_iff`), so an older file that never
named the field is canonical, and a file that spells the default is refused.
-/

/-- Why a text did not read as a canonical value: it is not a JSON text, its
value does not decode (`read`), or it decodes but is not the encoding of what
it decoded to (`notCanonical`). -/
inductive CanonicalError where
  /-- Not a JSON text, or a value the type refuses. -/
  | read (e : ReadError)
  /-- A value that decodes, but is not the encoding of what it decoded to: a
  member the type would drop, a member out of order, or a value spelt another
  way (a defaulted member written explicitly). -/
  | notCanonical

instance : ToString CanonicalError :=
  ⟨fun
    | .read e => toString e
    | .notCanonical =>
      "not the value's one spelling: an unknown member, a member out of field order, or a \
defaulted member written out instead of omitted"⟩

/-- **Read a text that must be its value's canonical spelling** — the encoding,
not merely something that decodes to the value. -/
def readCanonical {α : Type u} [Encode α] [Decode α] (s : String) : Except CanonicalError α :=
  match JsonValue.parse s with
  | .error e => .error (.read (.parse e))
  | .ok v =>
    match decode v with
    | .error e => .error (.read (.decode e))
    | .ok a => if encode a = v then .ok a else .error .notCanonical

/-- **What the writer writes, the canonical reader reads**: the compact text of
`encodeText` is accepted (formality-rfc8259's printer round trip, then the
codec's law). -/
theorem readCanonical_written {α : Type u} [Encode α] [Decode α] [LawfulCodec α] {a : α}
    {s : String} (h : encodeText a = some s) : readCanonical s = .ok a := by
  unfold readCanonical
  rw [JsonValue.parse_print h]
  simp only [LawfulCodec.decode_encode]
  simp

/-- **Nothing is ignored**: a text `readCanonical` accepts is, as a JSON value,
exactly the encoding of the value it returns. This is the theorem that makes
"one spelling" a statement about every accepted text, not about the writer. -/
theorem readCanonical_canonical {α : Type u} [Encode α] [Decode α] {s : String} {a : α}
    (h : readCanonical s = .ok a) : ∃ v, JsonValue.parse s = .ok v ∧ v = encode a := by
  unfold readCanonical at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · rename_i a' ha
      split at h
      · rename_i heq
        cases h
        exact ⟨v, hv, heq.symm⟩
      · cases h

end Json
