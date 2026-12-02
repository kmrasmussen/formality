-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Settings
import KernelDecide
meta import KernelDecide

public section
@[expose] section

/-!
# The undeclared-setting gate

**Building this file IS running the check**, like `test/UndeclaredRead.lean`
for headers. Each `#guard_msgs` pins the exact error a developer meets when
writing the 2026-11-10 defect, or its siblings, on `Ndugueo.Settings` — so if
the mechanism ever stops refusing, this file stops building. A default target
(`lakefile.toml`), so the gate builds it.

TheoDD-comment-required: made unrepresentable — a setting is a constructor of
  the app's enumeration, so a misspelt or undeclared name is not a term; an
  `Option` reading of a `required` setting fails its `by decide` side
  condition; and no app-side snapshot takes a list. This file is where those
  refusals have been seen to fire.
-/

namespace Ndugueo.Test.UndeclaredSetting

open Ndugueo

/-- An app's declaration, shaped like the authorization server's in the 2026-11-10 outage. -/
inductive Var where
  | issuer | resourcesFile | sessionKey
  deriving DecidableEq

instance : Settings Var where
  setting
    | .issuer => .required "AS_ISSUER" "the issuer" "https://…"
    | .resourcesFile => .optional "AS_RESOURCES_FILE" "the resource registry"
        "no resource is registered"
    | .sessionKey => .derived "AS_SESSION_KEY" "the session key" "a generated key is a real key"
  all := [.issuer, .resourcesFile, .sessionKey]
  complete := by intro s; cases s <;> decide
  namesNodup := by kernel_decide

/-! ## Declared reads compile -/

def declared (env : Env Var) : Validated String × Option String :=
  (env.required .issuer, env.optional .resourcesFile)

/-! ## 1. A misspelt or undeclared setting does not

The defect itself: the setting a reader names and the set the snapshot reads
are one fact, so there is no name to drop or misspell. -/

/--
error: Unknown constant `Ndugueo.Test.UndeclaredSetting.Var.resourceFile`

Note: Inferred this name from the expected resulting type of `.resourceFile`:
  Var
-/
#guard_msgs in
example (env : Env Var) := env.required .resourceFile

/-! ## 2. There is no string reader left to reach for -/

/--
error: Application type mismatch: The argument
  "AS_RESOURCES_FILE"
has type
  String
but is expected to have type
  Var
in the application
  env.required "AS_RESOURCES_FILE"
-/
#guard_msgs in
example (env : Env Var) := env.required "AS_RESOURCES_FILE"

/-! ## 3. A required setting has no `Option` reading

Reading `issuer` as an `Option` would let a call site `getD` a default for it —
the defect `Ndugueo.Config` removed, back through a side door. -/

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: this setting is not declared `optional` — a required setting has no `Option` reading (read it with `Env.required`), and a default must be declared: make it `.optional` with an `unset` that says what absence means
env : Env Var
⊢ (Settings.setting Var.issuer).isOptional = true
-/
#guard_msgs in
example (env : Env Var) := env.optional .issuer

/-! ## 3b. Nor a raw one

`Env` is a structure with a private constructor and field, so the snapshot's
function cannot be applied around the readers. -/

/--
error: Unknown constant `_private.Ndugueo.Settings.0.Ndugueo.Env.value`
-/
#guard_msgs in
example (env : Env Var) := env.value .issuer

/-! ## 4. Only a non-required setting crosses into a `Source` -/

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: only `optional` and `derived` settings cross into a `Source`; read a required one with `Env.required`
env : Env Var
⊢ ([Var.issuer].all fun s => (Settings.setting s).isOptional || (Settings.setting s).isDerived) = true
-/
#guard_msgs in
example (env : Env Var) := env.sourceFor [.issuer]

/-! ## 5. An instance whose list misses a setting does not compile

The outage's own shape, at the declaration: `all` without the registry file. -/

/--
error: Tactic `decide` proved that the proposition
  Var.resourcesFile ∈ [Var.issuer, Var.sessionKey]
is false
-/
#guard_msgs in
example : Settings Var :=
  { setting := fun
      | .issuer => .required "AS_ISSUER" "the issuer" "https://…"
      | .resourcesFile => .optional "AS_RESOURCES_FILE" "the resource registry" "none"
      | .sessionKey => .derived "AS_SESSION_KEY" "the session key" "generated"
  , all := [.issuer, .sessionKey]
  , complete := by intro s; cases s <;> decide
  , namesNodup := by kernel_decide }

end Ndugueo.Test.UndeclaredSetting
