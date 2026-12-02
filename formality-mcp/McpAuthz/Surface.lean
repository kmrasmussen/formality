-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Core
public import McpToolSurface

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpAuthz.Surface` — the tool surface of authorized tools

The API-surface model (formality-api-compat's `ApiCompat.*`, through
`McpToolSurface`) is what an authorized tool's surface is recorded in. This half
of the old `McpAuthz.Core` became a module of its own when the model was still
a web framework's (`Api.*`); it is below any framework now, and the protocol
core and the PEP still do not import it.
-/

open Mcp

namespace McpAuthz

open Authz (App Body)

variable {A : App}

/-! ## The tool surface

What `tools/list` teaches a client about an authorized tool — its name, its
arguments' and result's shapes, how the result's is published (open, decision
#65), its annotations — read off the declaration, without a PEP.
`toolSurface_compiled` says it is the surface of the list the server
dispatches from, whatever PEP it is compiled against: the scope note the
compile adds is description, which the surface does not record. -/

/-- One authorized tool's surface entry. -/
def AuthorizedTool.surfaceEntry (t : AuthorizedTool A) : ToolSurface.Entry :=
  { name := t.name.val
    input := ApiCompat.Wire.ofSchema (@Json.Schema.schemaOf t.In t.api.toHasSchema)
    output := ToolSurface.outputWire t.returns
    results := .open
    hints := some (ToolSurface.Hints.ofAnnotations t.annotations) }

/-- **The tool surface of a list of authorized tools.** -/
def toolSurface (ts : List (AuthorizedTool A)) : ToolSurface.Surface :=
  .ofEntries (ts.map AuthorizedTool.surfaceEntry)

/-- **…is the surface of what the server dispatches**, for every PEP. -/
theorem toolSurface_compiled {m : Type → Type u} [Monad m] (exec : Exec A m) (ts : List (AuthorizedTool A)) :
    toolSurface ts = ToolSurface.Surface.ofTools (ts.map (·.compile exec)) := by
  simp only [toolSurface, ToolSurface.Surface.ofTools, List.map_map]
  rfl

end McpAuthz
