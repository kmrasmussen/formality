-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import CryptoOpenssl.Rsa
public import Crypto.Sign
-- `Rs256.Signer`'s constructor is private to `Crypto.Sign`; this module's
-- `Rs256.Signer.openssl` is one of its two mints (`#mints`, `CryptoAll`).
-- A cross-package `import all` is how a host mints the interface's capability
-- across a package boundary: a `#mints`-pinned public mint, or Lake's
-- `allowImportAll`. Nothing else is restated here: the proofs cite
-- formality-crypto's laws.
import all Crypto.Sign
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Rsa

public section

/-!
# RS256 signing — the issuer's half

`Crypto.Rsa` is verify-only, and its docstring says why: a relying party never
holds a private key. This module is the other half, for the one kind of caller
that does — an **authorization server** issuing access tokens. RFC 9068 §2.1
makes RS256 the algorithm every JWT access-token resource server MUST support,
so an AS whose tokens a third-party RS can check needs an asymmetric signature.

## Why a separate module

So the separation is an import fact. `Crypto.lean` does not import this file;
`Oauth` (the relying-party layer) does not import it either. A site that only
logs users in never brings a signing function into scope, and a grep for
`Crypto.RsaSign` lists exactly the packages that can mint tokens.

The C (`lean_rs256_sign`, `lean_rsa_public_of`) does live in the same static
library as the verifier — `extern_lib` is per package — so the symbol is
*linked* into every binary that links formality-crypto. That is the same
"decoupling stops at the link step" limit a web framework's SQLite module has.

## The key

`SigningKey` wraps the PEM text of an RSA private key. It has no `Repr` and no
`ToString`, so it cannot reach a log through `s!"{key}"` or a derived `repr`.
Its bytes live in an ordinary `ByteArray`, which Lean does not zeroise when it
is freed: a core dump of an AS process contains its signing key. That is the
honest wall for in-process signing; an HSM or KMS is the answer and is not
attempted here.

## What is NOT proved, and cannot be

`rs256Verify pub m (rs256Sign k m) = true` for the public half `pub` of `k` is the
property every caller wants, and it is a fact about OpenSSL, not about Lean
terms — both sides are `@[extern]` opaques. It is covered instead by:

* `SigningKey.load`, which refuses a key whose own probe signature does not
  verify under its own public half (so a server that started has a key that
  works);
* the test suite's **differential check against the `openssl` CLI**: PKCS#1
  v1.5 is deterministic, so `rs256Sign` must equal `openssl dgst -sha256 -sign`
  byte for byte on the same key and message.
-/

namespace Crypto

/-- Raw FFI. Empty on any failure. See `rs256Sign`. -/
@[extern "lean_rs256_sign"]
private opaque rs256SignRaw (pem : @& ByteArray) (message : @& ByteArray) : ByteArray

/-- Raw FFI. Both empty on any failure. See `SigningKey.publicOf`. -/
@[extern "lean_rsa_public_of"]
private opaque rsaPublicOfRaw (pem : @& ByteArray) : ByteArray × ByteArray

/-- Raw FFI. Empty on any failure. See `generateRsaKeyPem`. -/
@[extern "lean_rsa_generate_pem"]
private opaque rsaGeneratePemRaw (bits : UInt32) : IO ByteArray

/-- The public half of a signing key: what its JWK publishes. The same type
the verifier takes (`rs256Verify`), so the issuer's half carries the same
RFC 7518 §3.3 / RFC 8017 §3.1 proof the relying party's does — a key this
stack can load is a key this stack's verifiers will use. -/
abbrev RsaPublic := Rs256.PublicKey

/-- An RSA private key, as PEM text, that has been checked to sign (see
`SigningKey.load`), **together with its own public half**. No `Repr`, no
`ToString`: it cannot be printed by accident.

`publicKey` is a field (since 2026-11-10, agent-alg-indexed-signer) so that
the key and the key its signatures verify under travel as one value, as they
already did for ES256 (`Crypto.Es256.SigningKey.publicKey`). Before, `load`
returned the public half beside the key and a caller carried the pair by
hand; formality-jose's `Jose.SigningKey` needs the key to *name* its verifier
(`Jose.SigningKey.verificationKey`) without a second argument nothing ties to
it. The constructor is private, so the field is only ever what `load` derived
from this PEM and probed: `SigningKey.load_publicKey`. -/
structure SigningKey where
  private mk ::
  pem : ByteArray
  /-- The public half `load` derived from `pem` (OpenSSL) and saw verify the
  key's own probe signature. -/
  publicKey : RsaPublic

/-- Why a key was refused. Never carries key bytes. -/
inductive SigningKeyError where
  /-- Not a PEM RSA private key OpenSSL can read without a passphrase. -/
  | unreadable
  /-- Its public half is not an RS256 key (`Rs256.Defect`): under 2048 bits
  (RFC 7518 §3.3), or an exponent RFC 8017 §3.1 does not allow. Before
  2026-11-07 this was `tooShort bits`, the floor alone. -/
  | unfitPublic (defect : Rs256.Defect)
  /-- The key's own signature did not verify under its own public half. -/
  | probeFailed
  deriving Repr, @[expose] DecidableEq

def SigningKeyError.toString : SigningKeyError → String
  | .unreadable => "not a passphrase-free PEM RSA private key"
  | .unfitPublic d => d.toString
  | .probeFailed => "the key's probe signature did not verify under its own public key"

instance : ToString SigningKeyError := ⟨SigningKeyError.toString⟩

/-- The public half `(n, e)` of a PEM RSA private key, derived by OpenSSL from
the same key that signs; `none` if the PEM is not a readable RSA key. Raw
bytes: `SigningKey.load` is what makes them an `RsaPublic`. -/
def publicBytesOfPem (pem : ByteArray) : Option (ByteArray × ByteArray) :=
  let (n, e) := rsaPublicOfRaw pem
  if n.isEmpty || e.isEmpty then none else some (n, e)

/-- Bits in a big-endian modulus, counting from its first non-zero byte.
(Kept under its old name; the definition is `Rs256.bitLength`.) -/
abbrev modulusBits (n : ByteArray) : Nat := Rs256.bitLength n

/-- **Load a signing key, refusing one that cannot do its job.**

Three checks, each the failure that would otherwise surface mid-request:
readable as RSA; its public half an `Rs256.PublicKey` (RFC 7518 §3.3's floor,
RFC 8017 §3.1's exponent — the *same* `Rs256.PublicKey.ofBytes` a relying
party's JWK passes through, so issuer and verifier cannot disagree on what a
usable key is); and its own signature over a fixed probe verifies under that
public half (`rs256Verify`). The last is the in-process version of a mock
authorization server's `Signer.probe`: a server holding a `SigningKey` holds
one that has been seen to sign. -/
def SigningKey.load (pem : ByteArray) : Except SigningKeyError (SigningKey × RsaPublic) := do
  let some (n, e) := publicBytesOfPem pem | throw .unreadable
  let pub ← (Rs256.PublicKey.ofBytes n e).mapError .unfitPublic
  let probe := "formality-crypto RS256 probe".toUTF8
  let sig := rs256SignRaw pem probe
  if sig.isEmpty || !rs256Verify pub probe sig then throw .probeFailed
  return (⟨pem, pub⟩, pub)

/-- **The public half `load` returns beside a key is the key's own field** —
one fact, not two values a caller must keep together. -/
theorem SigningKey.load_publicKey {pem : ByteArray} {k : SigningKey} {p : RsaPublic}
    (h : SigningKey.load pem = .ok (k, p)) : k.publicKey = p := by
  unfold SigningKey.load at h
  split at h
  · rename_i n e _
    cases hp : Rs256.PublicKey.ofBytes n e with
    | error d =>
      simp only [hp, Except.mapError, bind, Except.bind] at h
      cases h
    | ok pub =>
      simp only [hp, Except.mapError, bind, Except.bind] at h
      split at h
      · cases h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  · cases h

/-- **Generate a fresh RSA signing key** (PKCS#8 PEM), by OpenSSL's generator,
and load it — so the result has passed every check `SigningKey.load` makes.
`bits` below 2048 is refused before OpenSSL is asked. For an authorization
server's first boot: no `openssl` binary on PATH is involved. -/
def generateSigningKey (bits : Nat := 2048) :
    IO (Except SigningKeyError (ByteArray × SigningKey × RsaPublic)) := do
  if bits < Rs256.minModulusBits then return .error (.unfitPublic (.modulusTooShort bits))
  if bits > 16384 then return .error .unreadable
  let pem ← rsaGeneratePemRaw bits.toUInt32
  return (SigningKey.load pem).map fun (k, p) => (pem, k, p)

/-- **RSASSA-PKCS1-v1_5 / SHA-256 (JWA `RS256`) over `message`.**

For a JWS, `message` is the signing input `BASE64URL(header) ++ "." ++
BASE64URL(payload)` (RFC 7515 §5.1 step 5). Deterministic: the same key and
message always give the same signature.

Empty only if OpenSSL failed on a key `SigningKey.load` already exercised —
an allocation failure, in practice. Empty is never a valid signature, so a
caller that publishes it produces a token every verifier refuses: the failure
is closed, not open. -/
def rs256Sign (key : SigningKey) (message : ByteArray) : ByteArray :=
  rs256SignRaw key.pem message

universe u

/-! ## The native backend of the signing interface

`Crypto.Sign`'s `Rs256.Signer`: a signature *with the proof* that RFC 8017
§8.2.2 accepts it. The proof is earned, not assumed: OpenSSL signs, then
OpenSSL's verifier checks the result under the stated public half, and
`Prim.Openssl.rs256Verify_standard` — the axiom every native RS256
verification already rests on — carries its verdict to the specification. No
axiom about the signer: a signer that misbehaves (a fault, the wrong key)
produces a refusal, never a released signature. -/

/-- **Sign `m` with `key`, released only if it verifies under `pub`.** `pub` is
the public half the caller publishes; a key that does not sign for it is
refused (`none`), as is an empty signature from a failed OpenSSL call. -/
def rs256SignFor (key : SigningKey) (pub : Rs256.PublicKey) (m : ByteArray) :
    Option (Rs256.Signed pub m) :=
  let s := rs256Sign key m
  if h : rs256Verify pub m s = true then
    some ⟨s, (Prim.Openssl.rs256Verify_standard pub m s).symm.trans h⟩
  else none

/-- **The native RS256 signer**: `key` in the process, OpenSSL signing, each
signature checked by OpenSSL's verifier under the key's canonical public half
(the one its JWK publishes) before it is released. Pure: RSASSA-PKCS1-v1_5 is
deterministic, so it runs in any monad. -/
def Rs256.Signer.openssl {M : Type → Type u} [Pure M] (key : SigningKey) : Rs256.Signer M :=
  Rs256.Signer.ofHost key.publicKey.canonical key.publicKey.canonical_canonical
    fun m => pure (rs256SignFor key key.publicKey.canonical m)

end Crypto
