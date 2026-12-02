-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.JsonRpc
public import Mcp.Message
public import Mcp.Meta
public import Mcp.Error
public import Mcp.Types
public import Mcp.Mrtr
public import Mcp.Tool
public import Mcp.EffectTool
public import Mcp.Census
public import Mcp.Page
public import Mcp.State
public import Mcp.State.Openssl
public import Mcp.Server
public import Mcp.Principal
public import Mcp.Unsealed
public import Mcp.OneHandler
public import Mcp.Dispatch
public import Mcp.Mandated
public import Mcp.Cancel
public import Mcp.Log
public import Mcp.Wire
public import Mcp.Stdio
public import Mcp.Legacy
public import Mcp.Channel
public import Mcp.StdioLegacy
public import Mcp.ClientSchema
public import Mcp.Client
public import Mcp.Http
public import Mcp.Respond
public import Mcp.Theory
public import Mcp.PrincipalAead

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section
