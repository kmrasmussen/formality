-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import McpDemoServer
import McpNdugueo.Http
import NdugueoNative

/-! The demo server over Streamable HTTP, on Ndugueo.

`mcp-http-demo <port>` -- the port is required (no default: the operator
chooses it). Binds 127.0.0.1 only and admits only loopback `Origin`s, the
spec's two DNS-rebinding defences for a local server. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [p] =>
    match p.toNat? with
    | some port =>
      if port == 0 || port > 65535 then
        IO.eprintln "mcp-http-demo: port out of range"; return 2
      let key ← Crypto.Aead.Key.generate .aes256Gcm
      let budget ← Ndugueo.StreamBudget.new 64 Ndugueo.StreamPolicy.recommended
      Ndugueo.run (McpHttp.app (Demo.server key) .loopback "/mcp"
      (.anyHost "an MCP endpoint over Streamable HTTP: it sets no cookies, so there is no origin-scoped state to protect, and the spec's DNS-rebinding defence is the per-request Origin check (OriginPolicy .loopback, bound to 127.0.0.1)") budget) port.toUInt16 "127.0.0.1"
      return 0
    | none => IO.eprintln "usage: mcp-http-demo <port>"; return 2
  | _ => IO.eprintln "usage: mcp-http-demo <port>"; return 2
