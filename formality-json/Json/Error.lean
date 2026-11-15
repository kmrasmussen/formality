-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
-- RFC 6901: the one printer of a JSON Pointer in the tree (FP-c86c59zs).
public import Rfc6901
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.DecodeError` — why a value did not decode, and where

A decoder's refusal names **where** in the document it happened, as a list of
steps from the root, and **why**, as a closed set of reasons. Both are data, not
prose, so a caller can act on them (a 400 that points at `/items/3/price`)
and a test can match them exactly.

The location renders as an RFC 6901 JSON Pointer (`/items/3/price`, with `~`
and `/` in a member name escaped as `~0` and `~1`), the one standard notation
for "a place in a JSON document" — and the one JSON Schema validators and
RFC 9457 problem details already use. The printer is formality-rfc6901's
`Rfc6901.Pointer.print`, whose text reads back as the same tokens
(`Pointer.parse_print`); until FP-c86c59zs this module carried its own
`escapeToken`, with no law relating it to any reader.
-/

namespace Json

universe u

/-- One step into a JSON value: a member of an object, or an element of an
array. -/
inductive Step where
  /-- The member named `name`. -/
  | member (name : String)
  /-- The element at position `index` (from 0). -/
  | index (index : Nat)
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation unfolds it (a derived body hides nothing).

namespace Step

/-- The RFC 6901 reference token a step is: a member's name, or an element's
index in decimal (RFC 6901 §4's `array-index`: no leading zeros). -/
def token : Step → String
  | .member n => n
  | .index i => toString i

/-- **A path as an RFC 6901 JSON Pointer.** -/
def pointer (path : List Step) : Rfc6901.Pointer := ⟨path.map token⟩

end Step

/-- The kind of a JSON value, for "expected X, found Y". -/
inductive Kind where
  | null | bool | number | string | array | object
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation unfolds it (a derived body hides nothing).

namespace Kind

/-- The RFC 8259 name of the kind. -/
def name : Kind → String
  | .null => "null" | .bool => "a boolean" | .number => "a number"
  | .string => "a string" | .array => "an array" | .object => "an object"

instance : ToString Kind := ⟨name⟩

end Kind

/-- Why a value did not decode. A closed set: every refusal the codecs of this
package make is one of these, so a caller can branch on it. -/
inductive Reason where
  /-- The value is of the wrong kind (`expected` what the type needs). -/
  | expected (want : Kind) (found : Kind)
  /-- A member the type requires is absent. -/
  | missing
  /-- **An object names a member twice.** Refused by default (NOTES.md, the
  declared strengthening `json-unique-names`). -/
  | duplicate (name : String)
  /-- A number that is not an integer where an integer is required (`1.5`
  for a `Nat`). `1.0` is an integer and is accepted. -/
  | notInteger
  /-- An integer outside the type's range (`-1` for a `Nat`, `256` for a
  `UInt8`). The bounds are inclusive. -/
  | outOfRange (lo : Option Int) (hi : Option Int)
  /-- An array of the wrong length for a fixed-size type (a pair). -/
  | arity (want : Nat) (found : Nat)
  /-- A tagged value whose tag is not one of the type's constructors. -/
  | unknownTag (tag : String)
  /-- A tagged value that is not a string or an object with exactly one
  member. -/
  | badTag
  /-- A value nested deeper than the bound its type carries
  (`JsonValue.Bounded limit`, `Json.Depth`). -/
  | tooDeep (limit : Nat)
  /-- A hand-written decoder's own refusal. -/
  | other (msg : String)
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation unfolds it (a derived body hides nothing).

namespace Reason

/-- An English rendering. -/
def describe : Reason → String
  | .expected want found => s!"expected {want}, found {found}"
  | .missing => "required member is missing"
  | .duplicate n => s!"the member name {repr n} appears more than once"
  | .notInteger => "expected an integer"
  | .outOfRange lo hi =>
      let lo := match lo with | some l => s!"{l} ≤ " | none => ""
      let hi := match hi with | some h => s!" ≤ {h}" | none => ""
      s!"out of range (expected {lo}n{hi})"
  | .arity want found => s!"expected an array of {want} elements, found {found}"
  | .unknownTag t => s!"unknown constructor tag {repr t}"
  | .badTag => "expected a constructor tag: a string, or an object with exactly one member"
  | .tooDeep limit => s!"nested deeper than {limit} levels"
  | .other msg => msg

instance : ToString Reason := ⟨describe⟩

end Reason

/-- **Why and where a value did not decode.** `path` runs from the root of the
document to the value that was refused. -/
structure DecodeError where
  /-- The steps from the document's root to the refused value. -/
  path : List Step := []
  /-- Why it was refused. -/
  reason : Reason
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation unfolds it (a derived body hides nothing).

namespace DecodeError

/-! `here` and `within` below, and `kindOf` and `mismatch` after this
namespace, are exposed: PENDING formality-mcp (value computation, not
interface; FP-3xbcfa5m): they are in a derived decoder's evaluation closure,
which formality-mcp's `Mcp.Theory` and `Mcp.Unsealed` run by `rfl`. The note
at `Json.Reader` (`Json/Object.lean`) has the clients, the measurement and the
way out. -/

/-- Refuse, here (an empty path: the caller's position is prepended by
`within`). -/
@[inline, expose] def here (r : Reason) : DecodeError := { reason := r }

/-- The same refusal, one step further from the root. -/
@[inline, expose] def within (s : Step) (e : DecodeError) : DecodeError :=
  { e with path := s :: e.path }

/-- The path as an RFC 6901 JSON Pointer's text: `""` for the root, `/a/0/b`
below it. -/
def pointer (e : DecodeError) : String := (Step.pointer e.path).print

/-- **The text reads back as the path's tokens** (RFC 6901 §3), whatever the
member names hold. -/
theorem pointer_parse (e : DecodeError) :
    Rfc6901.Pointer.parse e.pointer = some (Step.pointer e.path) := by
  rw [pointer]
  exact Rfc6901.Pointer.parse_print _

instance : ToString DecodeError :=
  ⟨fun e => (if e.path.isEmpty then "at the root" else s!"at {e.pointer}") ++ ": " ++
    e.reason.describe⟩

end DecodeError

/-- The kind of a value. -/
@[expose] def kindOf : Rfc8259.JsonValue → Kind
  | .null => .null | .bool _ => .bool | .num _ => .number
  | .str _ => .string | .arr _ => .array | .obj _ => .object

/-- Refuse `v` for being of the wrong kind. -/
@[inline, expose] def mismatch {α : Type u} (want : Kind) (v : Rfc8259.JsonValue) :
    Except DecodeError α :=
  .error (.here (.expected want (kindOf v)))

end Json
