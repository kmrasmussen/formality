-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Footprint
public import Effects.Cap
public import Effects.Core
public import Effects.Prim
public import Effects.Audit
public import Effects.Theory
public import Effects.Program
public import Effects.Safety
public import Effects.Registry
public import Effects.Codec
public import Effects.Bounded
public import Effects.Step
public import Effects.Boundary
public import Effects.Slots
public import Effects.Declared
public import Effects.Local
public import Effects.Locus
public import Effects.Serializable
public import Effects.Mandate
public import Effects.Fragment
public import Effects.ToolSpec
public import Effects.Tool

public section

/-!
# formality-effects — the whole library, auditor included

This root imports everything, `Effects.Audit` among it, so it is what the
audit census and a reader's `import Effects` see.

**Runtime code imports `Effects.Prim` (and `Effects.Theory`), not this root.**
`Effects.Audit` is a set of command elaborators and imports `Lean`; Lean 4.33
links the whole compiler (~115 MB) into any executable whose import closure
holds a `Lean*` module at the runtime phase. The suite and the examples it
links import the runtime modules for that reason; the auditor's
controls are in `EffectsExample/AuditorControls.lean`, checked by `lake build`.
-/
