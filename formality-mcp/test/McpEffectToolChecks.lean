-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Mcp

/-!
# Effect tools: what does not compile, and what the listing says

Building this file IS running these checks.
-/

open Mcp Mcp.Probe

namespace McpEffectToolChecks

/-! A body that performs `put` under the footprint `[get]` does not elaborate:
the membership proof `Kind.put ∈ [Kind.get]` is the error at the operation. -/
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  sig.kind (Op.put 1) ∈ getFp
is false
-/
#guard_msgs in
example /- sneaky -/ : EffectTool classified :=
  { returns := .content, title := none, objectInput := rfl, nameValid := by decide
    toTool :=
      { In := Args, name := "probe_get", description := none, footprint := getFp
        body := fun _ _ => do
          Effects.Program.perform (σ := sig) (ε := getFp) (.put 1)
          pure (.complete (.ok [])) } }

/-! A tool that writes lists `readOnlyHint := some false`, and it has no
`destructiveHint`/`idempotentHint` (the conservative defaults). -/
/--
info: some { title := none,
  readOnlyHint := some false,
  destructiveHint := none,
  idempotentHint := none,
  openWorldHint := some false }
-/
#guard_msgs in
#eval (putTool.compile (EffectTool.modelHandler model)).descriptor.annotations

/--
info: some { title := none,
  readOnlyHint := some true,
  destructiveHint := some false,
  idempotentHint := some true,
  openWorldHint := some false }
-/
#guard_msgs in
#eval (getTool.compile (EffectTool.modelHandler model)).descriptor.annotations

/-! There is no `annotations` field to write a claim in. -/
/-- error: `annotations` is not a field of structure `EffectTool` -/
#guard_msgs in
def claimed : EffectTool classified :=
  { putTool with annotations := some { title := none, readOnlyHint := some true, destructiveHint := none
                                       idempotentHint := none, openWorldHint := none } }

/-! Nor in the tool beneath it: `Effects.Tool` has no hints field either. -/
/-- error: `annotations` is not a field of structure `Effects.Tool` -/
#guard_msgs in
def claimedBelow : Effects.Tool sig CallView ToolInput (Outcome (ToolReply .content)) :=
  { putTool.toTool with annotations := some { title := none, readOnlyHint := some true
                                              destructiveHint := none, idempotentHint := none
                                              openWorldHint := none } }

/-! ## The published effects document, as bytes

What a client reads under `_meta` of `tools/list`: the tool's own footprint,
classified. A plain `Tool` has no `_meta` member at all. -/
/--
info: {"formality/effects":{"footprint":["put"],"classes":{"put":"mutate"},"reachesOut":false,"post":{"and":[{"only":["put"]}]}}}
-/
#guard_msgs in
#eval IO.println (((Json.encode (putTool.compile (EffectTool.modelHandler model)).descriptor).lookup
  MetaKey.field).map Rfc8259.jsonText |>.getD "absent")

/--
info: {"formality/effects":{"footprint":["get"],"classes":{"get":"observe"},"reachesOut":false,"post":{"and":[{"only":["get"]}]}}}
-/
#guard_msgs in
#eval IO.println (((Json.encode (getTool.compile (EffectTool.modelHandler model)).descriptor).lookup
  MetaKey.field).map Rfc8259.jsonText |>.getD "absent")

/-! ## The axiom footprint of the load-bearing theorems -/

/-- info: 'Mcp.EffectTool.compile_readOnly_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EffectTool.compile_readOnly_iff

/-- info: 'Mcp.EffectTool.compile_openWorld_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EffectTool.compile_openWorld_iff

/-- info: 'Mcp.EffectTool.listed_readOnly_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EffectTool.listed_readOnly_invisible

/-- info: 'Mcp.EffectTool.toProgram_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EffectTool.toProgram_trace

/-- info: 'Mcp.Probe.readOnlySpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms readOnlySpec

/-- info: 'Mcp.EffectTool.descriptor_meta_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EffectTool.descriptor_meta_effects

/-- info: 'Mcp.Probe.publishSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publishSpec

/-! ## The specification a tool carries (T-3)

A specification its body does not meet does not elaborate: `probe_get`
claiming to perform nothing (`denyAll`) while its body reads. -/
/--
error: could not synthesize default value for field 'spec_holds' of 'Mcp.EffectTool' using tactics
---
error: Type mismatch
  Effects.ToolSpec.ofFootprint_holds ?m.18
has type
  (Effects.ToolSpec.ofFootprint ?m.16).Holds ?m.18
but is expected to have type
  { pre := fun x => True, decPre := fun a => instDecidableTrue, post := Effects.Mandate.Fragment.denyAll }.Holds
    fun i => getTool.toTool.body i x✝
-/
#guard_msgs in
example /- overclaims -/ : EffectTool classified :=
  { returns := .content, title := none, objectInput := rfl, nameValid := by decide
    toTool := getTool.toTool
    spec := { pre := fun _ => True, post := .denyAll } }

/-! ## The mandated server (T-4): the axioms its theorems rest on -/

/-- info: 'Mcp.EffectTool.toProgram_respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EffectTool.toProgram_respects

/-- info: 'Mcp.MandatedTools.handle_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MandatedTools.handle_preserves

/-- info: 'Mcp.serve_respects_mandate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms serve_respects_mandate

/-- info: 'Mcp.serve_refuses_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms serve_refuses_outside

/-- info: 'Mcp.Probe.uncheckedSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uncheckedSpec

/-- info: 'Mcp.Probe.afterSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms afterSpec

/-- info: 'Mcp.Probe.forgetfulSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forgetfulSpec

/-- info: 'Mcp.MandatedTools.handle_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MandatedTools.handle_within

end McpEffectToolChecks
