-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import CryptoOpenssl.Es256
public import Crypto.Sign
-- `Es256.Signer`'s constructor is private to `Crypto.Sign`; this module's
-- `Es256.Signer.openssl` is one of its two mints (`#mints`, `CryptoAll`).
-- A cross-package `import all`: how a host mints the interface's capability
-- across a package boundary — a `#mints`-pinned public mint, or Lake's
-- `allowImportAll`. Every other line the host owed is gone: its proofs cite
-- formality-crypto's laws.
import all Crypto.Sign
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Es256

public section

/-!
# ES256 signing — the authenticator's half (ECDSA P-256 / SHA-256)

`Crypto.Es256` is verify-only, and its docstring says why: a relying party
never holds a private key. This module is the other half, for the callers
that do:

* a **software authenticator** — the passkey tests of a WebAuthn relying party
  drive the real server with a credential whose signatures are made here, over
  exactly the message WebAuthn L3 §7.2 step 21 verifies
  (`authenticatorData ‖ SHA-256(clientDataJSON)`), because no CI can press a
  real authenticator's button;
* later, an issuer of ES256 JWS (RFC 7518 §3.4).

## Why a separate module

The separation is an import fact, as for `Crypto.RsaSign`. `Crypto.lean` does
not import this file, so a relying party never has a signing function in
scope, and a grep for `Crypto.Es256Sign` lists exactly the packages that can
sign. The C (`lean_es256_generate`, `lean_es256_sign`) lives in the same
static library as the verifier — `extern_lib` is per package — so the symbols
are *linked* into every binary that links formality-crypto.

## The key

`SigningKey` holds the private scalar's 32 octets and the public point, as a
`PublicKey` (the proof that it is on the curve decided in Lean,
`PublicKey.ofPoint?`). No `Repr`, no
`ToString`; its bytes are an ordinary `ByteArray`, which Lean does not
zeroise. Keys come only from `generate` (OpenSSL's `EVP_EC_gen`): there is no
loader, because nothing in the tree needs a persistent ES256 private key, and
a loader is where key material leaks.

## What is NOT proved, and cannot be

`verifyDer key.public m (← sign key m) = true` is the property every caller
wants, and it is a fact about OpenSSL, not about Lean terms — both sides are
`@[extern]` opaques, and ECDSA is randomised, so there is no fixed output to
compare. It is covered instead by `generate`'s **self-probe** (a key whose
own signature does not verify under its own public half is refused, so a
caller holds a key that works) and by the suite: sign-then-verify on many
messages, a changed message refused, another key refused, and the signature
read by the proved DER reader (`Sig.Der.parse`).
-/

namespace Crypto.Es256

/-- Raw FFI: 96 octets `d ‖ x ‖ y`, or empty on any failure. -/
@[extern "lean_es256_generate"]
private opaque generateRaw : IO ByteArray

/-- Raw FFI: a PEM P-256 private key as 96 octets `d ‖ x ‖ y`, or empty on any
failure (unreadable, encrypted, not EC, another curve). -/
@[extern "lean_es256_load_pem"]
private opaque loadPemRaw (pem : @& ByteArray) : ByteArray

/-- Raw FFI: the DER signature, or empty on any failure. -/
@[extern "lean_es256_sign"]
private opaque signRaw (d x y message : @& ByteArray) : IO ByteArray

/-- An ES256 private key and its public point. Made only by `generate`; no
`Repr`, no `ToString`, so it cannot reach a log by accident. -/
structure SigningKey where
  private mk ::
  /-- The private scalar, 32 big-endian octets. Private: only `sign` reads it. -/
  private scalar : ByteArray
  /-- The public point, checked by OpenSSL (`PublicKey.ofCoords?`). -/
  publicKey : PublicKey

/-- **Sign `message`** under `k`: ECDSA over SHA-256(`message`), DER-encoded
(RFC 3279 §2.2.3; WebAuthn §6.5.5). `message` is what is signed *before*
hashing — for WebAuthn, `authenticatorData ‖ SHA-256(clientDataJSON)`. -/
def sign (k : SigningKey) (message : ByteArray) : IO ByteArray := do
  let sig ← signRaw k.scalar k.publicKey.x.bytes k.publicKey.y.bytes message
  if sig.isEmpty then throw <| IO.userError "Crypto.Es256.sign: OpenSSL refused to sign"
  return sig

/-- The self-probe's message. -/
private def probeMessage : ByteArray := "formality-crypto/es256-sign/self-probe".toUTF8

/-- **Admit 96 octets `d ‖ x ‖ y` as a key**: the point decided against
`P256.OnCurve` in Lean (`PublicKey.ofPoint?` — no axiom, so that a host
loading a key rests on nothing about OpenSSL's point check; the earlier
`ofCoords?` rested on `pointCheck_iff`), and a self-probe — the key's own
signature, read by the proved DER reader, verifies under its own public half —
or this throws. The one path both `generate` and `SigningKey.load` take. -/
private def admit (raw : ByteArray) : IO SigningKey := do
  if raw.size != 96 then throw <| IO.userError "Crypto.Es256: OpenSSL gave no P-256 key"
  let some x := P256.Coord.ofBytes? (raw.extract 32 64) | throw <| IO.userError "Crypto.Es256: x"
  let some y := P256.Coord.ofBytes? (raw.extract 64 96) | throw <| IO.userError "Crypto.Es256: y"
  let some pub := PublicKey.ofPoint? x y
    | throw <| IO.userError "Crypto.Es256: OpenSSL's point is not a point"
  let k : SigningKey := ⟨raw.extract 0 32, pub⟩
  let sig ← sign k probeMessage
  match Sig.Der.parse sig with
  | .ok d =>
    unless verifyDer pub probeMessage d do
      throw <| IO.userError "Crypto.Es256: the self-probe signature does not verify"
    return k
  | .error _ => throw <| IO.userError "Crypto.Es256: the self-probe signature is not DER"

/-- **A fresh ES256 key pair** from OpenSSL (`EVP_EC_gen("P-256")`, its
CSPRNG). Its public point passes OpenSSL's full public-key check, and the key
passes a self-probe — its own signature, read by the proved DER reader,
verifies under its own public half — or this throws. -/
def generate : IO SigningKey := do
  admit (← generateRaw)

/-- **Load an ES256 key** from PEM text (PKCS#8 or SEC 1, P-256 only, no
passphrase) — through the same checks as `generate`, so a loaded key is one
that has signed its own probe. For a host that holds a key across restarts
(a Worker's native twin reads the deployment's `SIGNING_KEYS`).
Throws, naming the reason (never the key), on any refusal. -/
def SigningKey.load (pem : ByteArray) : IO SigningKey := do
  let raw := loadPemRaw pem
  if raw.isEmpty then
    throw <| IO.userError "Crypto.Es256.SigningKey.load: not a passphrase-free PEM P-256 private key"
  admit raw

/-! ## The native backend of the signing interface

As `Crypto.rs256SignFor`: OpenSSL signs, OpenSSL's verifier checks the value
under the stated point, and `Prim.Openssl.es256Verify_standard` carries the
verdict to FIPS 186-5's. A DER signature the proved reader refuses, an OpenSSL
failure, or a signature that does not verify is a refusal (`none`). -/

/-- **Sign `m` with `k`, released only if it verifies at `pub`.** -/
def signFor (k : SigningKey) (pub : PublicKey) (m : ByteArray) : IO (Option (Signed pub m)) := do
  let der ← try sign k m catch _ => pure ByteArray.empty
  match Sig.Der.parse der with
  | .error _ => pure none
  | .ok d =>
    if h : verify pub m d.signature = true then
      pure (some ⟨d.signature, (Prim.Openssl.es256Verify_standard pub m d.signature).symm.trans h⟩)
    else pure none

/-- **The native ES256 signer**: `k` in the process, OpenSSL signing (its
CSPRNG drawing the nonce), each signature checked at `k`'s public point before
it is released. -/
def Signer.openssl (k : SigningKey) : Signer IO :=
  Signer.ofHost k.publicKey fun m => signFor k k.publicKey m

end Crypto.Es256
