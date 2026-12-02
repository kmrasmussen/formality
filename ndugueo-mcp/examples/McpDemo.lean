-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import McpDemoServer

/-! The demo server over stdio. -/

def main : IO Unit := do
  -- A fresh key per process: sealed state does not survive a restart, which
  -- turns a retry across a restart into a request failure (the spec permits
  -- that outcome) rather than into trust in state nobody can verify. A fleet
  -- of instances behind one endpoint needs a SHARED key, from configuration.
  let key ← Crypto.Aead.Key.generate .aes256Gcm
  Mcp.Stdio.run (Demo.server key)
