-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import CryptoOpenssl.Hmac
public import CryptoOpenssl.TimingSafeEq
public import Crypto.Fips180_4
public import Crypto.Sha256
public import CryptoOpenssl.Sha256.Openssl
public import Crypto.HmacSha256
public import Crypto.HmacSha256.Secret
public import CryptoOpenssl.HmacSha256.Openssl
public import Crypto.Random
public import CryptoOpenssl.Token
public import CryptoOpenssl.Rsa
public import CryptoOpenssl.Aead
public import Crypto.Hkdf
public import Crypto.MacKey
public import Crypto.RootKey.InProcess
public import Crypto.SealKey
public import CryptoOpenssl.Sealed
public import CryptoOpenssl.Es256
public import Crypto.Prim.Core
public import CryptoOpenssl.Prim.Openssl
public import CryptoOpenssl.Prim.Ticket

public section

/-!
# formality-crypto

Crypto primitives for signed session cookies.

* `Crypto.hmacSha256`, `Crypto.sha256`, `Crypto.constantTimeEq` — OpenSSL FFI.
* `Crypto.Fips180_4.sha256` — SHA-256 as FIPS 180-4 defines it: the specification, a pure
  definition (`Crypto.Prim.sha256Spec`). `Crypto.Sha256.Backend` — "a SHA-256": a function with
  the proof it is that definition; `Backend.pure` runs anywhere (Workers included),
  `Backend.openssl` natively. Protocol code takes `[Sha256.Backend]` and calls `Sha256.hash`.
* Base64, base64url and hex are not here: they are RFC 4648, in `formality-rfc4648`
  (`Rfc4648.encodeString`, `Rfc4648.decode`, one proved codec for all five encodings;
  moved there 2026-10-23 with `Crypto.Base64`, `Crypto.Base64.Std` and `Crypto.Hex`).
* `Crypto.randomBytes` — libuv CSPRNG; `Crypto.randomOctets`, the same with the length in the type.
* `Crypto.HmacSha256.Backend` — "an HMAC-SHA256": a function with the proof it is RFC 2104 over
  FIPS 180-4 (`Crypto.Prim.hmacSha256Spec`, a definition); `Backend.pure` runs anywhere,
  `Backend.openssl` natively. For PUBLIC data only.
* `Crypto.HmacSha256.SecretBackend` — the SECRET side: an HMAC backend that is a
  host primitive, minted only in host modules (`SecretBackend.openssl` natively; none for the
  pure definition, none on a Worker). Everything that parses, generates or derives a secret
  takes `[HmacSha256.SecretBackend]`; the host chooses. See `Crypto/HmacSha256/Secret.lean`.
* `Crypto.Hkdf` — HKDF-SHA256 (RFC 5869): the specification (`expandSpec`, what a key's
  provenance states) and its computation on the host's HMAC backend (`expand`, `expand_eq`).
* `Crypto.RootKey` / `Crypto.MacKey p` / `Crypto.SealKey p alg` — a deployment's root secret
  (≥ 32 bytes, from the CSPRNG or canonical base64url) and the purpose-bound MAC and AEAD keys
  HKDF derives from it. None of the three links OpenSSL.
* `Crypto.signToken` / `.verifyToken` — MAC'd tokens with expiry inside the MAC, under a
  `MacKey p`: one purpose per key, by type.
* `Crypto.rs256Verify` — RSASSA-PKCS1-v1_5/SHA-256 signature VERIFICATION (JWA `RS256`),
  for OpenID Connect ID tokens, under an `Rs256.PublicKey` — at least 2048 bits (RFC 7518
  §3.3) with an odd `e ≥ 3` (RFC 8017 §3.1), by type. Verify-only; see `Crypto/Rsa.lean`.
* `Crypto.Aead` — ChaCha20-Poly1305 (default) and AES-256-GCM, OpenSSL EVP. Nonces come only
  from the CSPRNG (`Nonce.fresh`); see `Crypto/Aead.lean` for the nonce discipline and its bound.
* `Crypto.Es256` — ECDSA P-256 / SHA-256 signature VERIFICATION (JWA/COSE `ES256`), for
  WebAuthn assertions and ES256 JWSs: `Es256.verify` over OpenSSL, a `PublicKey` carrying
  its on-curve proof (`OpenSsl.pointCheck_iff`, an axiom), and the signature's two
  encodings as two types — `Sig.Der` (WebAuthn, ASN.1 DER) and `Sig.Raw` (JOSE, `R ‖ S`) —
  with exact parsers (`Sig.Der.parse_iff`, `Sig.Raw.parse_iff`). See `Crypto/Es256.lean`.
* `Crypto.rs256Sign` — the issuer's half, for an authorization server. **Not imported
  here**: import `Crypto.RsaSign` explicitly, so a relying party never has a signing
  function in scope. `CryptoAll` imports both, for the audit.

The security caveats are stated where each claim is made; the docstring of
`Crypto.constantTimeEq`, in particular, covers constant-time comparison.
-/

/-! The key types' mint sets are pinned in `CryptoAll.lean`: `#mints` refuses inside
a `module`, and that file is plain (it imports every module at the private level). -/

/-! ## The confusions the types refuse

A key derived for one purpose, handed to code reading another purpose's tokens:
now a type error rather than a convention. -/

/--
error: Application type mismatch: The argument
  k
has type
  Crypto.MacKey { label := "example/a/v1" }
but is expected to have type
  Crypto.MacKey { label := "example/b/v1" }
in the application
  Crypto.verifyTokenAt k
-/
#guard_msgs in
example (k : Crypto.MacKey ⟨"example/a/v1"⟩) (t : String) :
    Except Crypto.TokenError Crypto.TokenPayload :=
  Crypto.verifyTokenAt (p := ⟨"example/b/v1"⟩) k t 0

/-- And a root key cannot sign: there is no token function to give it to. -/
example [Crypto.HmacSha256.SecretBackend] (r : Crypto.RootKey) : String :=
  Crypto.signToken (r.derive ⟨"example/a/v1"⟩) "x" 1

/-! ## The pure definition is not a secret backend

Here, in a `module` that imports `Crypto.HmacSha256.Secret` as any library
would — not in `CryptoAll`, a plain file that sees private names. Each refusal
below is what a library or Worker module meets when it tries to compute with a
secret in its own memory. -/

/-- error: invalid {...} notation, constructor for `Crypto.HmacSha256.SecretBackend` is marked as private -/
#guard_msgs in
example : Crypto.HmacSha256.SecretBackend := { toBackend := .pure }

/--
error: Tactic `constructor` failed: no applicable constructor found

⊢ Crypto.HmacSha256.SecretBackend
-/
#guard_msgs in
example : Crypto.HmacSha256.SecretBackend := by constructor; exact .pure

/-! A public backend in scope gives no secret one: with only `Backend.pure`
chosen, the secret operations do not elaborate. A relaxation of any of them
back to `[HmacSha256.Backend]` makes its example elaborate, and the pin fails. -/

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Except Crypto.RootKeyError Crypto.RootKey :=
  let _ : Crypto.HmacSha256.Backend := .pure
  Crypto.RootKey.parse "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : IO Crypto.RootKey :=
  let _ : Crypto.HmacSha256.Backend := .pure
  Crypto.RootKey.generate

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (r : Crypto.RootKey) : Crypto.MacKey ⟨"example/a/v1"⟩ :=
  let _ : Crypto.HmacSha256.Backend := .pure
  r.derive _

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (r : Crypto.RootKey) : Option (Crypto.Aead.Key .aes256Gcm) :=
  let _ : Crypto.HmacSha256.Backend := .pure
  r.deriveAead ⟨"example/a/v1"⟩ .aes256Gcm

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (r : Crypto.RootKey) : Option (Crypto.SealKey ⟨"example/a/v1"⟩ .aes256Gcm) :=
  let _ : Crypto.HmacSha256.Backend := .pure
  r.deriveSeal _ _

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (salt ikm : ByteArray) : ByteArray :=
  let _ : Crypto.HmacSha256.Backend := .pure
  Crypto.Hkdf.extract salt ikm

/--
error: failed to synthesize instance of type class
  Crypto.HmacSha256.SecretBackend

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (prk info : ByteArray) : ByteArray :=
  let _ : Crypto.HmacSha256.Backend := .pure
  Crypto.Hkdf.expand prk info 32
