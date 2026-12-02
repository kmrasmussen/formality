-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import BoundedId
meta import BoundedId
meta import Lean.Elab.Command
meta import Lean.DocString

/-!
# `BoundedId.SelfTest` — what `declare_id` and `id%` do, pinned

A `module`, as the packages that declare ids are: each claim below is about
what a downstream module sees. Every negative is under `#guard_msgs`, so a
change in Lean that made `(5 : TenantId)` elaborate — or made two id kinds
unify — fails this build rather than going unnoticed.
-/

namespace Formality.BoundedId.SelfTest

/-- An account number, in this file's namespace. -/
declare_id TenantId
/-- Another kind of id. -/
declare_id GrantId

/-! ## The tag is the fully qualified declared name -/

example : TenantId = BoundedId `Formality.BoundedId.SelfTest.TenantId := rfl
example : GrantId = BoundedId `Formality.BoundedId.SelfTest.GrantId := rfl

/-! ## The docstring passes through -/

/-- info: some "An account number, in this file's namespace. " -/
#guard_msgs in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  logInfo m!"{repr (← findDocString? (← getEnv) ``TenantId)}"

/-! ## Literals -/

def t5 : TenantId := id% 5
def tMax : TenantId := { val := 9007199254740991 }

/--
error: Tactic `decide` proved that the proposition
  9007199254740992 < idBound
is false
-/
#guard_msgs in
example /- tOver -/ : TenantId := id% 9007199254740992

/- The measured Lean 4.35 limit: a bare numeral does not elaborate. If this
pin breaks because it now does, check that the instance that made it is not a
wrapping or clamping `OfNat` — those are the defect. -/
/--
error: failed to synthesize instance of type class
  OfNat TenantId 5
numerals are polymorphic in Lean, but the numeral `5` cannot be used in a context where the expected type is
  TenantId
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example /- tBare -/ : TenantId := (5 : TenantId)

/-! ## Two id kinds do not unify -/

/--
error: Type mismatch
  t
has type
  TenantId
but is expected to have type
  GrantId
-/
#guard_msgs in
example (t : TenantId) : GrantId := t

/-! ## Dot notation reaches through the abbrev, and an app's own namespace -/

/-- An application-defined operation on one kind of id. -/
def TenantId.isFirst (t : TenantId) : Bool := t.val == 0

def t0 : TenantId := id% 0

example : t5.render = Nat.repr 5 := rfl
example : t5.isFirst = (5 == 0) := rfl
example : t0.isFirst = (0 == 0) := rfl
example : toString t5 = Nat.repr 5 := rfl

/- The limit of the app-defined half: dot notation finds `TenantId.isFirst`
only when the receiver's type is syntactically `TenantId`. A type ascription
does not keep the abbrev — the term `id% 0` elaborates to
`BoundedId.mk 0 _`, whose type is the unfolded `BoundedId tag` — so
`(id% 0 : TenantId).isFirst` looks in `Formality.BoundedId` and fails. A
generic operation (`render`, `toInt64`) is found either way. -/
/--
error: Invalid field `isFirst`: The environment does not contain `Formality.BoundedId.isFirst`, so it is not possible to project the field `isFirst` from an expression
  { val := 0, isLt := ?m.4 }
of type
  BoundedId `Formality.BoundedId.SelfTest.TenantId
-/
#guard_msgs in
example : (id% 0 : TenantId).isFirst = true := rfl

/-! ## The decoders on the inputs the design names, run

Run rather than proved: in a `module` the bodies of `Nat.repr` and
`String.toList` are not exposed, so `decide` cannot evaluate them here. The
generic theorems in `BoundedId` cover every input; these pin the compiled code
on the named ones. -/

def shown : Except BoundError TenantId → String
  | .ok x => s!"ok {x}"
  | .error e => s!"error {repr e}"

/--
info: ["ok 5", "ok 0", "error Formality.BoundError.notCanonical \"\"", "error Formality.BoundError.notCanonical \"007\"",
  "error Formality.BoundError.notCanonical \"1_000\"", "error Formality.BoundError.notCanonical \"+5\"",
  "error Formality.BoundError.notCanonical \" 5\"", "ok 9007199254740991",
  "error Formality.BoundError.tooLarge 9007199254740992"]
-/
#guard_msgs in
#eval ["5", "0", "", "007", "1_000", "+5", " 5", "9007199254740991", "9007199254740992"].map
  (shown ∘ ofDecimal?)

-- `String.toNat?` accepts what `ofDecimal?` refuses: the reason it exists.
/-- info: (some 7, some 1000) -/
#guard_msgs in #eval ("007".toNat?, "1_000".toNat?)

/--
info: ["error Formality.BoundError.negative (-1)", "ok 0", "ok 9007199254740991",
  "error Formality.BoundError.tooLarge 9007199254740992", "error Formality.BoundError.tooLarge 9223372036854775807"]
-/
#guard_msgs in
#eval ([-1, 0, 9007199254740991, 9007199254740992, 9223372036854775807] : List Int64).map
  (shown ∘ ofInt64?)

/-- info: ["error Formality.BoundError.tooLarge 18446744073709551621", "ok 5"] -/
#guard_msgs in #eval [shown (ofNat? (2 ^ 64 + 5)), shown (ofNat? 5)]

/-- info: (none, some 6, true, "ok 5") -/
#guard_msgs in
#eval (tMax.succ?.map (·.val), t5.succ?.map (·.val), decide (t5 < tMax), shown (ofInt64? t5.toInt64))

/-! ## Axioms of every theorem in `BoundedId` -/

/-- info: 'Formality.BoundedId.ext' does not depend on any axioms -/
#guard_msgs in #print axioms ext
/-- info: 'Formality.BoundedId.val_inj' does not depend on any axioms -/
#guard_msgs in #print axioms val_inj
/-- info: 'Formality.BoundedId.ofNat?_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ofNat?_exact
/-- info: 'Formality.BoundedId.ofNat?_complete' depends on axioms: [propext] -/
#guard_msgs in #print axioms ofNat?_complete
/-- info: 'Formality.BoundedId.ofNat?_tooLarge' depends on axioms: [propext] -/
#guard_msgs in #print axioms ofNat?_tooLarge
/-- info: 'Formality.BoundedId.ofInt64?_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ofInt64?_exact
/-- info: 'Formality.BoundedId.ofInt64?_toInt64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofInt64?_toInt64
/-- info: 'Formality.BoundedId.toInt64_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toInt64_injective
/-- info: 'Formality.BoundedId.ofDecimal?_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofDecimal?_render
/-- info: 'Formality.BoundedId.render_of_ofDecimal?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms render_of_ofDecimal?
/-- info: 'Formality.BoundedId.succ?_val' does not depend on any axioms -/
#guard_msgs in #print axioms succ?_val
/-- info: 'Formality.BoundedId.decodeSpec' depends on axioms: [propext] -/
#guard_msgs in #print axioms decodeSpec
/-- info: 'Formality.BoundedId.sqlReadSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sqlReadSpec

end Formality.BoundedId.SelfTest
