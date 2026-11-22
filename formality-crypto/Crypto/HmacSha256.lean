-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Sha256
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Sha256

public section

/-!
# `Crypto.HmacSha256` — "an HMAC-SHA256", one interface over several backends

`Crypto.Sha256`'s design, for HMAC. What key derivation
(`Crypto.Hkdf`, `RootKey`, `MacKey`, `SealKey`) depends on is not OpenSSL's
`HMAC()` but an `HmacSha256.Backend`: a function **together with the proof that
it is RFC 2104's HMAC over FIPS 180-4's SHA-256** (`Prim.hmacSha256Spec`, a
definition). The host chooses the backend; every theorem is proved once,
against the specification.

| backend | where | runs on | rests on |
|---|---|---|---|
| `Backend.pure` | here | anywhere — natively, and in a Worker's wasm module | nothing: it IS the definition (`rfl`) |
| `Backend.openssl` | `Crypto.HmacSha256.Openssl` | natively (OpenSSL's `HMAC()`) | `Crypto.Prim.Openssl.hmacSha256_standard` |
| WebCrypto (`crypto.subtle.sign("HMAC")`) | not yet (a Worker answers `Op.hmacSha256` through its host) | a Worker, asynchronously | — |

The **secret** side is a separate class, `HmacSha256.SecretBackend`
(`Crypto.HmacSha256.Secret`): only `Backend.openssl`'s twin
`SecretBackend.openssl` inhabits it.

## This one is keyed: when may the pure backend touch a secret?

SHA-256 had no key. HMAC's first argument usually IS a secret — a root's PRK,
a derived MAC key. The position, in short:

* **The function is data-independent by construction**: `hmacOver` branches
  only on the key's *length* (public: 32 bytes for every derived key in this
  tree), and SHA-256's definition has no secret-dependent branch or index
  (`Crypto.Fips180_4`). SHA-2 is an add-rotate-xor design with its round
  constants indexed by the round counter; it has none of the table lookups
  that make a portable AES leak.
* **What it does not give**: the intermediate values (`K' ⊕ ipad`, the inner
  digest, the hash states) are left in Lean's heap, unzeroised, where
  OpenSSL's `HMAC()` cleanses its context. And neither Lean's compiler nor
  clang is verified to preserve data-independence. Both are stated, not
  measured — the status of `CRYPTO_memcmp`'s claim in `Crypto.Hmac`.

So the pure backend is the **meaning** everywhere, and an implementation for
**public** data only. Kasper decided the secret half (2026-11-14, decision
#154): a secret is never computed with in our own memory when a
host can hold it, so whatever parses, generates or derives a secret takes
`[HmacSha256.SecretBackend]` (`Crypto.HmacSha256.Secret`) — a class extending
this one whose instances are minted only in host modules (`SecretBackend.openssl`
natively), with no mint for `Backend.pure`. A proposition could not draw that
line (every backend is the pure one, `Backend.subsingleton`); a private mint
does.

## Why a backend has no wrong inhabitant

`Backend.mac_eq` is a field, so every backend is the specification
(`Backend.subsingleton`). The evidence that the specification is HMAC-SHA256
is in `Crypto.HmacSha256.Vectors` (names unchanged): `examplesSpec`, a
`Formality.Spec` over RFC 4231's published vectors, decided by the kernel for
the definition, whose counter is the plausible wrong "keyed hash"
`SHA-256(key ‖ msg)` — the secret-prefix MAC that HMAC exists to replace (it
admits length extension); `truncatesLongKey`, the HMAC that cuts a long key to
the block instead of hashing it (RFC 2104 §2), refused by RFC 4231 case 6; and
`blockKey_example`, the one-block key. Deciding them runs HMAC in the kernel,
and this module is on the import path of everything that MACs or derives a
key, so since 2026-11-16 they are imported only by the package's audit root
`CryptoAll`, which pins that no library root reaches them.

There is deliberately **no global instance**: a function that MACs public data
says so in its signature (`[HmacSha256.Backend]`), one that handles a secret
says `[HmacSha256.SecretBackend]`, and the host's composition root chooses —
`instance : HmacSha256.SecretBackend := .openssl` natively, which gives the
public `Backend` as well.
-/

namespace Crypto
namespace Prim

/-! ## HMAC, as RFC 2104 defines it over a hash

Moved here from `Crypto.Prim.Core`, names unchanged, so that
the HMAC interface needs nothing of the effect interface. -/

/-- SHA-256's block size, RFC 2104's `B`. `@[expose]`: the standard's constant. -/
@[expose] def blockBytes : Nat := 64

/-- **RFC 2104 §2's HMAC over the hash `h`**:
`H((K' ⊕ opad) ‖ H((K' ⊕ ipad) ‖ m))`, with `K'` the key hashed if longer
than `B` and zero-padded to `B`. Its only branch is on the key's length. -/
def hmacOver (h : ByteArray → ByteArray) (key msg : ByteArray) : ByteArray :=
  let k := if key.size > blockBytes then h key else key
  let k0 := k ++ ⟨Array.replicate (blockBytes - k.size) 0⟩
  let ipad : ByteArray := ⟨k0.data.map (· ^^^ 0x36)⟩
  let opad : ByteArray := ⟨k0.data.map (· ^^^ 0x5c)⟩
  h (opad ++ h (ipad ++ msg))

/-- **RFC 2104's HMAC over FIPS 180-4's SHA-256** — the construction, over the
definition. Until 2026-11-14 an uninterpreted constant; since then the
specification every HMAC backend is proved or assumed equal to. -/
def hmacSha256Spec (key msg : ByteArray) : ByteArray := hmacOver sha256Spec key msg

/-- An HMAC-SHA256 tag is 32 bytes: it is a SHA-256 digest. No axiom. -/
theorem hmacSha256Spec_size (key msg : ByteArray) : (hmacSha256Spec key msg).size = 32 :=
  sha256Spec_size _

end Prim

namespace HmacSha256

/-! ## The interface -/

/-- **An HMAC-SHA256 backend**: a function, and the proof that it is RFC
2104's HMAC over FIPS 180-4's SHA-256. A host picks one (`Backend.pure`,
`Backend.openssl`); code that MACs or derives keys takes it as an instance
argument and never names it. -/
class Backend where
  /-- The tag of `msg` under `key`, as this backend computes it. -/
  mac : (key msg : ByteArray) → ByteArray
  /-- It is RFC 2104's HMAC-SHA256 (`Prim.hmacSha256Spec`). -/
  mac_eq : ∀ key msg, mac key msg = Prim.hmacSha256Spec key msg

/-- **The pure backend: the specification itself**, compiled. Runs wherever
Lean does and rests on no axiom. For public data: it is not a
`SecretBackend` (`Crypto.HmacSha256.Secret`, `secretSpec`). -/
/- `@[expose]`d: the pure backend IS the specification
(the Worker host' `HeldKey.parsesInModule_key` is `rfl` through it). -/
@[instance_reducible, expose] def Backend.pure : Backend := ⟨Prim.hmacSha256Spec, fun _ _ => rfl⟩

/-- **Any two backends are the same backend**: which one a host chose is
visible to the run time and invisible to the logic. -/
instance Backend.subsingleton : Subsingleton Backend where
  allEq a b := by
    cases a with | mk fa ea => cases b with | mk fb eb =>
    have : fa = fb := funext fun k => funext fun m => (ea k m).trans (eb k m).symm
    subst this; rfl

/-- Every backend is the pure one. -/
theorem Backend.eq_pure (b : Backend) : b = .pure := Subsingleton.elim _ _

/-- **HMAC-SHA256 of `msg` under `key`, by the host's backend.** -/
def mac [b : Backend] (key msg : ByteArray) : ByteArray := b.mac key msg

/-- **What every theorem rewrites with**: whatever the backend, `mac` is the
specification. -/
@[simp] theorem mac_eq [b : Backend] (key msg : ByteArray) :
    mac key msg = Prim.hmacSha256Spec key msg :=
  b.mac_eq key msg

/-- `mac` as a function, whatever the backend, is the specification's. -/
theorem mac_funext [Backend] : (mac : ByteArray → ByteArray → ByteArray) = Prim.hmacSha256Spec :=
  funext fun k => funext fun m => mac_eq k m

@[simp] theorem mac_size [Backend] (key msg : ByteArray) : (mac key msg).size = 32 := by
  rw [mac_eq]; exact Prim.hmacSha256Spec_size key msg

/-! ## What a backend must be

The refutations of the wrong ones are in `Crypto.HmacSha256.Vectors`. -/

/-- **`f` is HMAC-SHA256**: what a function must satisfy to be a backend's. -/
@[expose] def IsHmacSha256 (f : ByteArray → ByteArray → ByteArray) : Prop :=
  ∀ k m, f k m = Prim.hmacSha256Spec k m

/-- A function is a backend's exactly when it is HMAC-SHA256. -/
theorem isHmacSha256_iff_backend (f : ByteArray → ByteArray → ByteArray) :
    IsHmacSha256 f ↔ ∃ b : Backend, b.mac = f :=
  ⟨fun h => ⟨⟨f, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.mac_eq⟩

end HmacSha256
end Crypto
