-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Prim.Core
public import CryptoOpenssl.Aead.Openssl
public import CryptoOpenssl.Hmac
public import CryptoOpenssl.Rsa
public import CryptoOpenssl.Es256
public import Crypto.MacKey
-- The native crypto host holds its root in this process (`interp r`): the
-- ways to build one come with it.
public import Crypto.RootKey.InProcess
public import CryptoOpenssl.Sealed
public import Crypto.Sealed.Prim
public import CryptoOpenssl.Sha256.Openssl
public import CryptoOpenssl.HmacSha256.Openssl
public import CryptoOpenssl.RsaSign
public import CryptoOpenssl.Es256Sign
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Aead.Openssl
import all CryptoOpenssl.Hmac
import all CryptoOpenssl.Rsa
import all CryptoOpenssl.Es256
import all CryptoOpenssl.Sealed
import all CryptoOpenssl.Sha256.Openssl
import all CryptoOpenssl.HmacSha256.Openssl
import all CryptoOpenssl.RsaSign
import all CryptoOpenssl.Es256Sign

public section

/-!
# `Crypto.Prim.Openssl` — the native host of the crypto primitives

The interpreter of `Crypto.Prim.Op` over OpenSSL (this package's bindings)
and libuv's CSPRNG, and **one named axiom per primitive**: "OpenSSL's
implementation of this primitive, as bound in `c/crypto.c`, is the
standard's function" (`Prim.standard`).

| primitive | native implementation | axiom |
|---|---|---|
| SHA-256 | `Crypto.sha256` (`EVP_Digest`) = `Sha256.Backend.openssl` | `sha256_standard` (stated in `Crypto.Sha256.Openssl`) |
| HMAC-SHA256 | `Crypto.hmacSha256` (`HMAC`) = `HmacSha256.Backend.openssl` | `hmacSha256_standard` (stated in `Crypto.HmacSha256.Openssl`) |
| AES-256-GCM | `Aead.Raw.openssl .aes256Gcm` (`EVP_Encrypt*`/`EVP_Decrypt*`) | `aesGcm_standard` |
| RS256 verify | `Crypto.rs256Verify` (`EVP_DigestVerify`) | `rs256Verify_standard` (stated in `Crypto.Rsa`) |
| ES256 verify | `Crypto.Es256.verify` (`EVP_DigestVerify`) | `es256Verify_standard` (stated in `Crypto.Es256.Openssl`) |
| timing-safe equality | `Crypto.constantTimeEq` (`CRYPTO_memcmp`) | `constantTimeEq_standard` |
| random bytes | `Crypto.randomOctets` (`getrandom(2)` via libuv) | none: the length is in its type; freshness has no functional statement |

From them: `impl_eq` — **the native implementation IS the specification**
(`impl = standard`), so `impl_lawful` (every law holds natively), and
`answer_answers` — every answer `interp` gives is a correct one
(`Prim.Answers standard (keyOf root)`).

**What the axioms add to the old ones.** `Aead.Raw.opensslLawful` stays (it
covers ChaCha20-Poly1305 too, and every existing theorem cites it); at
AES-256-GCM it now also follows from `aesGcm_standard` and
`standard_lawful`. `Es256.OpenSsl.verify_negS` likewise follows at a valid
key from `es256Verify_standard`. The new axioms say more than the old ones:
not only "lawful" but "equal to the standard's function" — which is what lets
a cookie sealed by one host open on the other, and what the differential
against WebCrypto tests (slice 2).

**How each is checked** (`test/CryptoTest.lean`, "Crypto primitives as an
interface"): SHA-256 against FIPS 180-4's examples; HMAC against RFC 4231,
and against `hmacOver` (RFC 2104) over OpenSSL's own SHA-256, which is the
`hmac_rfc2104` law natively; AES-256-GCM against NIST CAVP's
`gcmEncryptExtIV256.rsp` / `gcmDecrypt256.rsp` and Wycheproof's
`aes_gcm_test.json`; RS256 against its known answer, and the `rs256_length`
law on a signature one octet long or short; ES256 against Wycheproof; the
equality against `==`. And every operation through `interp`, against the same.
-/

namespace Crypto
namespace Prim
namespace Openssl

open Aead

/-! ## The native implementation, and the axioms -/

/-- **The native implementation.** ES256 at coordinates goes through
`Es256.PublicKey.ofPoint?`, which decides `P256.OnCurve` in Lean (no axiom):
off the curve there is no key, and the answer is `false`. -/
def impl : Impl where
  sha256 := Crypto.sha256
  hmacSha256 := Crypto.hmacSha256
  aesGcm := Raw.openssl .aes256Gcm
  rs256Verify := Crypto.rs256Verify
  es256Verify x y m s := match Es256.PublicKey.ofPoint? x y with
    | some k => Es256.verify k m s
    | none => false
  timingSafeEqual := Crypto.constantTimeEq

/-! `sha256_standard` — OpenSSL's SHA-256 is FIPS 180-4's, now a definition —
is stated with its backend (`Crypto.Sha256.Openssl`), under this name, so a
host that chooses `Sha256.Backend.openssl` imports SHA-256's binding and no
other. -/

/-! `hmacSha256_standard` — OpenSSL's HMAC-SHA256 is RFC 2104's — is stated
with its backend (`Crypto.HmacSha256.Openssl`), under this name. -/

/-- **OpenSSL's AES-256-GCM, as bound by `lean_aead_seal`/`lean_aead_open`, is
SP 800-38D's**, at a 96-bit IV and a 128-bit tag — including `open` returning
`none` for every failure and the C cleansing an unverified plaintext. Checked
by NIST CAVP's 375 + 375 applicable vectors, Wycheproof, McGrew–Viega 13–16,
libsodium's differential vectors and the tamper suite. -/
axiom aesGcm_standard : Raw.openssl .aes256Gcm = standard.aesGcm

/-! `rs256Verify_standard` and `es256Verify_standard` — OpenSSL's two
verifiers are RFC 8017 §8.2.2's and FIPS 186-5 §6.4.2's — are stated beside
their `@[extern]`s since slice 1b (`Crypto.Rsa`, `Crypto.Es256.Openssl`),
under these names, so a native evaluator of a verdict (formality-jose's
`opensslCheck`) states its law without importing this module. -/

/-- **`CRYPTO_memcmp`, as bound, decides byte equality.** (Its timing is
OpenSSL's claim, stated in prose in `Crypto.Hmac`; not functional.) Checked by
the constant-time comparison tests. -/
axiom constantTimeEq_standard (a b : ByteArray) :
    Crypto.constantTimeEq a b = standard.timingSafeEqual a b

/-- **The native ES256 verifier at coordinates is the specification** — at a
point of P-256 by `es256Verify_standard`, off the curve by the law
`es256_offCurve` (`ofPoint?` finds no key, and the answer is `false`). -/
theorem impl_es256Verify : impl.es256Verify = standard.es256Verify := by
  funext x y m s
  simp only [impl]
  cases h : Es256.PublicKey.ofPoint? x y with
  | some k =>
    obtain ⟨hx, hy⟩ := Es256.PublicKey.ofPoint?_coords h
    simp only
    rw [es256Verify_standard, hx, hy]; rfl
  | none =>
    simp only
    have hoff : ¬ P256.OnCurve x.val y.val := fun hc => by
      have := (Es256.PublicKey.ofPoint?_isSome x y).mpr hc
      rw [h] at this
      cases this
    exact (standard_lawful.es256_offCurve x y m s hoff).symm

/-- **The native implementation is the specification.** -/
theorem impl_eq : impl = standard := by
  have hes : impl.es256Verify = standard.es256Verify := impl_es256Verify
  have h1 : impl.sha256 = standard.sha256 := funext sha256_standard
  have h2 : impl.hmacSha256 = standard.hmacSha256 := funext fun k => funext (hmacSha256_standard k)
  have h3 : impl.aesGcm = standard.aesGcm := aesGcm_standard
  have h4 : impl.rs256Verify = standard.rs256Verify :=
    funext fun k => funext fun m => funext (rs256Verify_standard k m)
  have h6 : impl.timingSafeEqual = standard.timingSafeEqual :=
    funext fun a => funext (constantTimeEq_standard a)
  exact Impl.ext h1 h2 h3 h4 hes h6

/-- **Every law holds natively.** -/
theorem impl_lawful : impl.Lawful := impl_eq ▸ standard_lawful

/-! ## Keys -/

/-- **The native host's AES-256-GCM key for a purpose**: HKDF-Expand of the
root's PRK under `0x03 ‖ label`, 32 bytes, over OpenSSL's HMAC — the native
host's SECRET backend, `HmacSha256.SecretBackend.openssl`, as everywhere a
secret is derived —
`RootKey.deriveSeal`'s key for `(p, .aes256Gcm)` (`keyOf_deriveSeal`).
Computed per call (one HMAC); a host that holds a key table instead must hold
these bytes. -/
def keyOf (r : RootKey) (p : Purpose) : ByteArray :=
  @Hkdf.expand HmacSha256.SecretBackend.openssl r.prk (p.info (.aead .aes256Gcm)) 32 (by decide)

/-- **The native key IS the specification's HKDF** of the root, by
`hmacSha256_standard` (the backend's law). -/
theorem keyOf_spec (r : RootKey) (p : Purpose) :
    keyOf r p = Hkdf.expandSpec r.prk (p.info (.aead .aes256Gcm)) 32 :=
  @Hkdf.expand_eq HmacSha256.SecretBackend.openssl _ _ _ _

/-- `keyOf` is the `SealKey` a deployment derives for the purpose. -/
theorem keyOf_deriveSeal [HmacSha256.SecretBackend] {r : RootKey} {p : Purpose}
    {k : SealKey p .aes256Gcm} (h : r.deriveSeal p .aes256Gcm = some k) :
    k.key.bytes = keyOf r p := by
  rw [RootKey.deriveSeal_bytes h, keyOf_spec]

/-- **The native key IS HKDF over the standard's HMAC** — the statement a
Worker's key-derivation axiom makes about WebCrypto's `deriveKey` (slice 2's
driver: "the AES-GCM key `deriveKey` derived for `p` has these bytes"), here
proved of the native host from `hmacSha256_standard`. Statable without OpenSSL
since slice 1b (`Hkdf.expandOver`, `Crypto.Hkdf.Core`); so a cookie sealed by
either host opens on the other, the two hosts' keys being one value. -/
theorem keyOf_standard (r : RootKey) (p : Purpose) :
    keyOf r p = Hkdf.expandOver standard.hmacSha256 r.prk (p.info (.aead .aes256Gcm)) 32 :=
  keyOf_spec r p

/-! ## The interpreter -/

/-- What an operation draws from the CSPRNG: a fresh `Nonce` for `aeadSeal`,
`n` bytes for `random n`, nothing otherwise. -/
@[reducible, expose] def Entropy : Op → Type
  | .aeadSeal _ _ _ => Nonce
  | .random n => {b : ByteArray // b.size = n}
  | _ => Unit

/-- **The native answer**, given what the operation drew. Pure: the draws are
arguments, as the clock is to a handler. -/
def answer (r : RootKey) : (o : Op) → Entropy o → o.Ret
  | .sha256 m, _ => Sha256.Backend.openssl.digest m
  | .hmacSha256 k m, _ => Crypto.hmacSha256 k m
  | .aeadSeal p a pt, n => (Raw.openssl .aes256Gcm).sealBox (keyOf r p) n a pt
  | .aeadOpen p a b, _ => (Raw.openssl .aes256Gcm).openBox (keyOf r p) a b
  | .rs256Verify k m s, _ => ⟨Crypto.rs256Verify k m s, rs256Verify_standard k m s⟩
  | .es256Verify x y m s, _ =>
    ⟨impl.es256Verify x y m s, congrFun (congrFun (congrFun (congrFun impl_es256Verify x) y) m) s⟩
  | .timingSafeEqual a b, _ => Crypto.constantTimeEq a b
  | .random _, b => b.1
  | .rs256Sign _ _ _, _ => none
  | .es256Sign _ _ _, _ => none

/-- **Every native answer is correct** — relative to the per-primitive axioms
(and, for ES256 off the curve, `standard_lawful`). -/
theorem answer_answers (r : RootKey) (o : Op) (d : Entropy o) :
    Answers standard (keyOf r) o (answer r o d) := by
  cases o with
  | sha256 m => exact Answers.digest (m := m) _
  | hmacSha256 k m => exact hmacSha256_standard k m
  | aeadSeal p a pt =>
    refine ⟨d.size_eq, ?_⟩
    show (Raw.openssl .aes256Gcm).encrypt (keyOf r p) d.bytes a pt = _
    rw [aesGcm_standard]
    rfl
  | aeadOpen p a b =>
    show (Raw.openssl .aes256Gcm).openBox (keyOf r p) a b = _
    rw [aesGcm_standard]
  | rs256Verify k m s => exact Answers.verdict (o := .rs256Verify k m s) trivial _
  | es256Verify x y m s => exact Answers.verdict (o := .es256Verify x y m s) trivial _
  | timingSafeEqual a b => exact constantTimeEq_standard a b
  | random n => exact d.2
  | rs256Sign _ _ _ => trivial
  | es256Sign _ _ _ => trivial

/-- Draw what the operation needs from the CSPRNG (`getrandom(2)` via libuv):
a fresh nonce per sealing, `n` bytes per `random n`, nothing otherwise. -/
def draw : (o : Op) → IO (Entropy o)
  | .aeadSeal _ _ _ => Nonce.fresh
  | .random n => randomOctets n
  | .sha256 _ => pure ()
  | .hmacSha256 _ _ => pure ()
  | .aeadOpen _ _ _ => pure ()
  | .rs256Verify _ _ _ => pure ()
  | .es256Verify _ _ _ _ => pure ()
  | .timingSafeEqual _ _ => pure ()
  | .rs256Sign _ _ _ => pure ()
  | .es256Sign _ _ _ => pure ()

/-- **The native host**: draw, then `answer`. That each sealing draws its own
nonce is read here — one `draw` per operation — and is not a theorem (a
property of `IO`, as a per-cookie nonce's freshness is). -/
def interp (r : RootKey) (o : Op) : IO o.Ret := do
  return answer r o (← draw o)

/-! ## Signing keys

`answer` holds no signing key — it is a function of the root, and a signing key
is not derived from the root but held — so it refuses (`none`) every signing
operation, which is a correct answer (`Answers.sign`). A native host that signs
holds its keys in a `Signers` table, by purpose, and answers through
`interpSigning`: OpenSSL signs, then OpenSSL's verifier checks the signature
under the public half the PROGRAM stated, and only a signature that passes is
released (`Crypto.rs256SignFor`, `Crypto.Es256.signFor`). So the proof each
answer carries rests on `rs256Verify_standard`/`es256Verify_standard`, the
verifiers' axioms: signing adds none. -/

/-- **The signing keys a native host holds**, by purpose. Empty by default: a
host that declares none refuses every signing operation. -/
structure Signers where
  rs256 : Purpose → Option SigningKey := fun _ => none
  es256 : Purpose → Option Es256.SigningKey := fun _ => none

/-- A table holding one key of each kind under one purpose each. -/
def Signers.single (rs : Option (Purpose × SigningKey) := none)
    (es : Option (Purpose × Es256.SigningKey) := none) : Signers where
  rs256 p := rs.bind fun (q, k) => if q = p then some k else none
  es256 p := es.bind fun (q, k) => if q = p then some k else none

/-- **The native host, with signing keys**: `interp`, and the signing
operations answered from the table. -/
def interpSigning (r : RootKey) (s : Signers) : (o : Op) → IO o.Ret
  | .rs256Sign p pub m => pure ((s.rs256 p).bind fun k => Crypto.rs256SignFor k pub m)
  | .es256Sign p pub m => match s.es256 p with
    | some k => Es256.signFor k pub m
    | none => pure none
  | o => interp r o

/-! ## Non-drawing operations, answered purely

A guard asks only operations that draw nothing (`Op.draws = false`: opening,
verifying, hashing). Natively their answer is a pure function of the root key
(`answerPure`), so a guard program interpreted at the native host is a pure
function of the request — the property that lets the native dispatcher keep
its guard pure. -/

/-- What a non-drawing operation draws: nothing. -/
def noDraw : (o : Op) → o.draws = false → Entropy o
  | .sha256 _, _ => ()
  | .hmacSha256 _ _, _ => ()
  | .aeadOpen _ _ _, _ => ()
  | .rs256Verify _ _ _, _ => ()
  | .es256Verify _ _ _ _, _ => ()
  | .timingSafeEqual _ _, _ => ()
  | .rs256Sign _ _ _, _ => ()
  | .aeadSeal _ _ _, h => nomatch h
  | .random _, h => nomatch h
  | .es256Sign _ _ _, h => nomatch h

/-- **The native answer to a non-drawing operation**: pure. -/
def answerPure (r : RootKey) (o : Op) (h : o.draws = false) : o.Ret := answer r o (noDraw o h)

theorem answerPure_answers (r : RootKey) (o : Op) (h : o.draws = false) :
    Answers standard (keyOf r) o (answerPure r o h) :=
  answer_answers r o _

/-- **A token read through the crypto effect at the native host is the token
`SealKey.openAt` reads** — for every token and instant, relative to the native
axioms. The regression pin for moving a cookie guard onto the effect:
natively, nothing it accepts or refuses changes. -/
theorem openBy_native [HmacSha256.SecretBackend] {r : RootKey} {p : Purpose} {k : SealKey p .aes256Gcm}
    (h : r.deriveSeal p .aes256Gcm = some k) (token : String) (now : Nat) :
    Id.run (Sealed.openBy (M := Id) (answerPure r) p token now) = k.openAt token now := by
  rw [Sealed.openBy_correct (answerPure r) (answerPure_answers r) p token now]
  show _ = Sealed.openOver (Raw.openssl .aes256Gcm) .aes256Gcm k.key.bytes p token now
  rw [keyOf_deriveSeal h, aesGcm_standard]

/-! ## The sealed-token format, through the interface

A cookie sealed through `aeadSeal` — the host drawing the nonce — is the
token `Crypto.Sealed` makes: `encodeBox` of the answered box. So a Worker
that seals a session cookie with `crypto.subtle.encrypt` and frames it with
`Sealed.encodeBox` issues exactly the tokens a native server reads. -/

/-- **The native host's sealed token is `SealKey.seal`'s**: answering
`aeadSeal` with the nonce `n` and framing the box gives the token the
`SealKey` for the same purpose seals under `n`. -/
theorem encodeBox_answer_eq_seal [HmacSha256.SecretBackend] {r : RootKey} {p : Purpose} {k : SealKey p .aes256Gcm}
    (h : r.deriveSeal p .aes256Gcm = some k) (n : Nonce) (payload : String) (e : Nat) :
    Sealed.encodeBox .aes256Gcm
        (answer r (.aeadSeal p (Sealed.aad .aes256Gcm) (Sealed.plaintext p payload e)) n) =
      k.seal n payload e := by
  show _ = Sealed.sealOver _ _ k.key.bytes p n payload e
  rw [keyOf_deriveSeal h, Sealed.sealOver_eq_encodeBox]
  rfl

end Openssl
end Prim
end Crypto
