-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.MacKey
public import Crypto.Aead.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.MacKey
import all Crypto.Aead.Core

public section

/-!
# `SealKey p alg` — a purpose-bound AEAD key, and its derivation

Split from `Crypto.Sealed` (every name unchanged). **This
module links no OpenSSL**: a `SealKey`'s meaning is the specification's HKDF
(`Hkdf.expandSpec`, over RFC 2104 over FIPS 180-4), and deriving one runs on
the host's `HmacSha256.SecretBackend` (a host primitive: OpenSSL natively,
never the pure definition: see `Crypto.HmacSha256.Secret`). So a type that holds a `SealKey` —
the session layer's `Keys`, and through it `SessionEnv` — is no longer bound to
OpenSSL by its meaning (`fl-fanout`'s 2026-11-14 baseline: `Auth.SessionEnv` →
`Auth.Keys` → `Crypto.SealKey` → `Crypto.Hkdf.expand` → `Crypto.hmacSha256`).

Sealing and opening (`SealKey.seal`, `SealKey.openAt`) are `Crypto.Sealed`'s,
at OpenSSL's AEAD; a Worker seals and opens through its host instead
(`Crypto.Prim.Op.aeadSeal`/`aeadOpen`, which name the key by its purpose).
-/

namespace Crypto

/-- **An AEAD key for exactly one purpose**, the sealed counterpart of
`MacKey p`. `SealKey.seal` / `SealKey.openAt` take one, so a key for one
purpose handed to code reading another's tokens is a type error.

Minted only by `RootKey.deriveSeal` (pinned by `#mints` in `CryptoAll`). The
provenance is a field, so every `SealKey p alg` however built is HKDF-Expand
of some root under `p`'s info for `alg` — never the same bytes as a
`MacKey p` (different `KeyUse` octet in `info`) or as another purpose's key
(`Purpose.info_inj`), up to HMAC being a PRF. -/
structure SealKey (p : Purpose) (alg : Aead.Alg) where
  private mk ::
  /-- The AEAD key: 32 bytes of HKDF-Expand output. -/
  key : Aead.Key alg
  /-- …derived from some root, under THIS purpose's info for THIS algorithm —
  the specification's HKDF, whichever backend computed it. -/
  derived : ∃ r : RootKey, key.bytes = Hkdf.expandSpec r.prk (p.info (.aead alg)) 32

/-- **Derive the sealing key for purpose `p`**: `HKDF-Expand(PRK, tag(alg) ‖
label, 32)` on the host's HMAC backend, the same bytes `RootKey.deriveAead`
gives. `none` only if the backend's output had the wrong length (OpenSSL's
allocation failure; the pure backend cannot fail) — `Aead.Key.ofBytes?`
refuses it, so the failure is closed. Call once at startup. -/
def RootKey.deriveSeal [HmacSha256.SecretBackend] (r : RootKey) (p : Purpose)
    (alg : Aead.Alg) : Option (SealKey p alg) :=
  match h : Aead.Key.ofBytes? alg (Hkdf.expand r.prk (p.info (.aead alg)) 32) with
  | some k => some ⟨k, r, (Aead.Key.bytes_of_ofBytes? h).trans (Hkdf.expand_eq _ _ _ _)⟩
  | none => none

/-- What `deriveSeal` returned is HKDF-Expand of THIS root under `p`'s info
for `alg` — the provenance for a known root, which the `derived` field states
only for some root. Whatever the backend. -/
theorem RootKey.deriveSeal_bytes [HmacSha256.SecretBackend] {r : RootKey} {p : Purpose}
    {alg : Aead.Alg} {k : SealKey p alg} (h : r.deriveSeal p alg = some k) :
    k.key.bytes = Hkdf.expandSpec r.prk (p.info (.aead alg)) 32 := by
  unfold RootKey.deriveSeal at h
  split at h
  · rename_i k' hk
    cases h
    exact (Aead.Key.bytes_of_ofBytes? hk).trans (Hkdf.expand_eq _ _ _ _)
  · cases h

namespace SealKey

/-- The provenance, under the name a reader looks for. -/
theorem derived_bytes {p : Purpose} {alg : Aead.Alg} (k : SealKey p alg) :
    ∃ r : RootKey, k.key.bytes = Hkdf.expandSpec r.prk (p.info (.aead alg)) 32 := k.derived

end SealKey

/-- The purpose a function's sealing-key argument is indexed by — read off its
TYPE, as `purposeOf` reads a `MacKey`'s. -/
def sealPurposeOf {p : Purpose} {alg : Aead.Alg} {β : Type} (_ : SealKey p alg → β) : Purpose := p

end Crypto
