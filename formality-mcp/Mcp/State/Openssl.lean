-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import CryptoOpenssl.Aead
public import Mcp.State

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.State.Openssl` — the production seal, over OpenSSL

`Mcp.State` states the sealing construction over ANY AEAD (`aeadSealOver`) and
imports only `Crypto.Aead.Core`, whose compiled C names no foreign symbol. This
module is the one place the construction meets OpenSSL (`Crypto.Aead.Raw.openssl`),
so a program whose run-time closure stops at `Mcp.Server` — the dispatcher a
Worker runs — links where OpenSSL does not exist. The native
transports (`Mcp.Stdio`, `McpHttp`) import it; the theorems about it
(`Mcp.Theory.aeadSeal_*`) rest on the one axiom `Crypto.Aead.Raw.opensslLawful`.
-/

namespace Mcp

/-- **The production seal**: whichever AEAD the key is for. Every server in
the tree uses AES-256-GCM since 2026-11-12 (`Crypto.Aead.Alg.default`, the one
algorithm a Worker's WebCrypto also serves); ChaCha20-Poly1305 before. Generate the key
with `Crypto.Aead.Key.generate` and keep it for as long as sealed states must
survive (a restart with a new key invalidates every in-flight `requestState`,
which is safe). Rotate it before 2³² sealings — `Crypto.Aead`'s birthday
bound. -/
def aeadSeal {alg : Crypto.Aead.Alg} (key : Crypto.Aead.Key alg) : StateSeal :=
  aeadSealOver (Crypto.Aead.Raw.openssl alg) key.bytes

end Mcp
