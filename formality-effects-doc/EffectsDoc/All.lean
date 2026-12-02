-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import EffectsDoc
import ImportGuard

/-!
# `EffectsDoc.All` — the plain audit root

Plain on purpose: `#forbid_imports` refuses inside a `module`. The package sits
ABOVE the protocols that publish a footprint: nothing here may name a web
framework or an MCP server, however a downstream build populates `LEAN_PATH`.
-/

/-- info: import closure clear of [Ndugueo, Mcp] -/
#guard_msgs in
#forbid_imports Ndugueo Mcp
