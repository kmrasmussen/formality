-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

/-!
# The negative control for `Substitutions` — laundering through a cast

**This file is a deliberately planted negative control, not library code.** It
contains laundering on purpose, so that an audit run over it is seen to find
something: a generic cast behind `@[implemented_by]`, and a declaration that
launders through it while carrying no attribute and mentioning no `unsafe`
constant itself. `Formality.Substitutions.selfCheck` must find `launder` and
`launderTwice` and must leave `honest` and `honestPartial` alone; every caller
(the audit executable, `#audit_no_laundering`) runs it before it reports, so an
audit that finds nothing is known to be able to find something.

A plain file, not a `module`: an auditor reads it at the private level, as it
reads the code it judges. Nothing imports it but the auditors, at run time; do
not import it from code that is meant to be trusted.
-/

namespace Formality.Substitutions.Control

/-- The unsafe half: any `α` to any `β`. -/
unsafe def castU {α β : Type} [Inhabited β] (x : α) : β := unsafeCast x

/-- The substitution: kernel-opaque, compiled as `castU`. -/
@[implemented_by castU] opaque castS {α β : Type} [Inhabited β] (x : α) : β

/-- Launders: carries no attribute and names no `unsafe` constant. Only a
transitive walk through `castS` finds it. -/
def launder (s : String) : Nat := castS s

/-- Two steps away from the substitution. -/
def launderTwice (s : String) : Nat := launder s + 1

/-- An `unsafe` term block: elaborated to an `unsafe` auxiliary and a safe twin
`@[implemented_by]` it. -/
def unsafeBlock : Nat := unsafe (unsafeCast "x")

/-- Must not be reported. -/
def honest (s : String) : Nat := s.length

/-- A `partial def`: on 4.35 no `implemented_by`, and must not be reported. -/
partial def honestPartial (n : Nat) : Nat := if n = 0 then 0 else honestPartial (n - 1)

end Formality.Substitutions.Control
