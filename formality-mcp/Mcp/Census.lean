-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.EffectTool
public import Mcp.Server
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Census` — hand-written annotations, counted

Kasper's K2 (2026-11-28): hand-written hints on `IO` tools are allowed, but
counted per package and driven to zero. This module is the count.

## What is counted

A tool is **hand-hinted** (`Tool.handHinted`) when either

* it carries no effects certificate (`effects = none`) and its annotations say
  `readOnlyHint` or `openWorldHint` — a hint nothing in the tool proves; or
* it carries one (`Tool.Published`) and its listed annotations are not the ones
  that certificate's footprint proves (`footprintAnnotations`) — the record
  update `{ compiled with annotations := … }`, which keeps the certificate (the
  handler is unchanged) and lists a claim beside it.

A hand-set effects document is NOT a case: since 2026-11-29 `Tool.effects` is a
`Tool.Published handler` whose constructor is private to `Mcp.Tool`, so a
document cannot be written by hand at all (made unrepresentable rather than
counted). What a certificate certifies is **relative to a well-classified host
and a ledger from a pinned mint**: the document describes the operations of the
tool's signature its body performs, so it says the truth about the world only
if the host performs each operation as its classification says
(`Effects.WellClassified`, proved for models, not for an `IO` host); and a
mandated tool's certificate (`Published.ofSpecAround`) is issued around the
server's ledger, whose actions are not in the body's type — so the ledger's
constructor is private and its mints are pinned (`#mints Mcp.Ledger` in
`McpGuards`). Before that pin a caller-written ledger whose `record` wrote a
file got a read-only certificate and counted 0 here (proof audit 2026-11-29,
A4).

## What is proved

* `compile_handHinted` / `census_compiled` — a tool list made only of compiled
  `EffectTool`s has census 0, for every host.
* `Probe.census_mixed` — a mixed fixture (two compiled tools, one hand-hinted
  `Tool`, one compiled tool whose annotations were overwritten) counts 2.

## The honest wall

* `title` is a display name, not a hint, but `footprintAnnotations` sets it
  `none`: a compiled tool given a title by record update is counted. Overcounting
  is the safe direction for a count driven to zero.
* `destructiveHint`/`idempotentHint` alone on an uncertified tool are not
  counted (the census is of the two hints a client auto-approves by).
* **A census of 0 is a statement about listings, not about hosts.** It says no
  tool lists a hint its certificate does not prove; the certificate itself is
  relative to a well-classified host and a ledger from a pinned mint (above).
* **The census runs only where a package states it** (an app's own
  `census_zero` or census gate); a package that never states it is not
  counted.
-/

universe u v

namespace Mcp

namespace Tool

variable {m : Type → Type u}

/-- **Does this tool list a hint nothing in it proves?** -/
def handHinted (t : Tool m) : Bool :=
  match t.effects with
  | none => t.annotations.any fun a => a.readOnlyHint.isSome || a.openWorldHint.isSome
  | some p =>
    match t.annotations with
    | none => true
    | some a =>
      !(a.title == p.annotations.title && a.readOnlyHint == p.annotations.readOnlyHint &&
        a.destructiveHint == p.annotations.destructiveHint &&
        a.idempotentHint == p.annotations.idempotentHint &&
        a.openWorldHint == p.annotations.openWorldHint)

end Tool

/-- **The census of a tool list**: how many tools list a hint nothing in them
proves. -/
def census {m : Type → Type u} (ts : List (Tool m)) : Nat := (ts.filter Tool.handHinted).length

/-- …of a server's tool set: exactly what its `tools/list` lists. -/
def ToolSet.census {m : Type → Type u} (ts : ToolSet m) : Nat := Mcp.census ts.tools

/-- **A certified tool listing exactly its certificate's annotations is not
hand-hinted.** -/
theorem Tool.handHinted_certified {m : Type → Type u} (t : Tool m) (p : Tool.Published t.handler)
    (he : t.effects = some p) (ha : t.annotations = some p.annotations) :
    t.handHinted = false := by
  simp [Tool.handHinted, he, ha]

/-- **A compiled `EffectTool` is never hand-hinted**: its annotations are the
ones its certificate's footprint proves. -/
theorem EffectTool.compile_handHinted {C : Classified.{u}} {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (t : EffectTool C) :
    (t.compile h).handHinted = false :=
  Tool.handHinted_certified (t.compile h)
    (Tool.Published.ofSpec h t.spec t.body t.spec_holds t.preRefusal) rfl (by
      show some t.hints = some (Tool.Published.ofSpec h t.spec t.body t.spec_holds t.preRefusal).annotations
      rw [Tool.Published.ofSpec_annotations]; rfl)

/-- **A tool list made only of compiled `EffectTool`s has census 0.** -/
theorem census_compiled {C : Classified.{u}} {m : Type → Type v} [Monad m]
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (ts : List (EffectTool C)) :
    census (ts.map (·.compile h)) = 0 := by
  simp [census, List.filter_map, Function.comp_def, EffectTool.compile_handHinted]

namespace Probe

/-- A plain tool that claims read-only by hand. -/
def handTool : Tool (StateM model.State) :=
  { In := Args, returns := .content, name := ⟨"hand_get", by decide⟩, title := none
    description := none, objectInput := rfl
    annotations := some { title := none, readOnlyHint := some true, destructiveHint := none
                          idempotentHint := none, openWorldHint := none }
    handler := fun _ _ => pure (.complete (.ok [])) }

/-- A compiled writer whose annotations were overwritten to say read-only. -/
def relabelled : Tool (StateM model.State) :=
  { putTool.compile handler with
    annotations := some { title := none, readOnlyHint := some true, destructiveHint := some false
                          idempotentHint := some true, openWorldHint := some false } }

/-- **The mixed fixture counts the two hand claims**, and not the two compiled
tools. -/
theorem census_mixed :
    census [getTool.compile handler, putTool.compile handler, handTool, relabelled] = 2 := by
  have h1 := EffectTool.compile_handHinted handler getTool
  have h2 := EffectTool.compile_handHinted handler putTool
  have h3 : handTool.handHinted = true := rfl
  have h4 : relabelled.handHinted = true := by
    have ha : relabelled.effects = some (Tool.Published.ofSpec handler putTool.spec putTool.body
        putTool.spec_holds putTool.preRefusal) := rfl
    simp only [Tool.handHinted, ha, Tool.Published.ofSpec_annotations]
    decide
  simp [census, h1, h2, h3, h4]

end Probe

end Mcp
