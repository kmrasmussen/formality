-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Aead.Core
public import Crypto.Purpose
public import Crypto.RsaKey
public import Crypto.Es256Key
public import Crypto.Sha256
public import Crypto.HmacSha256
public import Crypto.Sign
-- The signers' constructors are private to `Crypto.Sign`; `Signer.prim` here
-- is one of each one's two mints (`#mints`, `CryptoAll`).
import all Crypto.Sign
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Aead.Core
import all Crypto.Purpose
import all Crypto.RsaKey
import all Crypto.Es256Key
import all Crypto.Sha256
import all Crypto.HmacSha256

public section

/-!
# `Crypto.Prim.Core` — the crypto primitives, as an interface two hosts answer

Kasper's decision of 2026-11-12 (coordination #132): **crypto becomes
an effect.** A program does not call OpenSSL; it asks its host for a
primitive, and the host answers — natively with OpenSSL
(`Crypto.Prim.Openssl`), on a Cloudflare Worker with WebCrypto
(`crypto.subtle`, slice 2). This module is the interface, and nothing else:
it links no OpenSSL (its run-time closure is `Crypto.Aead.Core`'s, `Purpose`,
the RS256 and ES256 key and signature types and their specification
constants — data), so a Worker's module can name every operation. Since
slice 1b its closure holds no module under `Crypto.Es256` at all
(`Crypto.Es256Key`, `Crypto.Es256Sig`), so a pin can forbid OpenSSL's ECDSA
by that prefix.

## The operations (`Op`, `Op.Ret`)

| operation | answer | what |
|---|---|---|
| `sha256 m` | `Digest m`: the digest with the proof it is `sha256Spec m` | FIPS 180-4 |
| `hmacSha256 k m` | 32 bytes | RFC 2104 over SHA-256, the key as **raw bytes**: SigV4 (an AWS client) chains HMAC outputs as keys, so a key is not always a derived one |
| `aeadSeal p aad pt` | a `Box` | AES-256-GCM under the key derived for purpose `p`, **the host drawing the 96-bit nonce** |
| `aeadOpen p aad b` | `Option` plaintext | its inverse; `none` for every failure alike |
| `rs256Verify k m s` | `Verdict (Rs256.verifySpec k m s)` | RSASSA-PKCS1-v1_5 / SHA-256 (RFC 8017 §8.2.2) under a fit key (`Rs256.PublicKey`); the verdict carries its proof |
| `es256Verify x y m s` | `Verdict (Es256.verifySpec x y m s)` | ECDSA P-256 / SHA-256 (FIPS 186-5 §6.4.2) at the point `(x, y)` — `false` off the curve; the verdict carries its proof |
| `timingSafeEqual a b` | `Bool` | byte equality, in time independent of the contents |
| `random n` | `n` bytes | the host's CSPRNG |
| `rs256Sign key pub m` | `Option (Rs256.Signed pub m)` | RSASSA-PKCS1-v1_5 / SHA-256 signing with the key the host holds for `key`; the signature carries the proof that `Rs256.verifySpec pub m` accepts it, `none` a refusal |
| `es256Sign key pub m` | `Option (Es256.Signed pub m)` | ECDSA P-256 / SHA-256 signing, likewise; the host draws the nonce |

**Signing keys are named, not held**, as the AEAD's are: the program names the
key by its `Purpose` and states the public half it expects; the host signs with
the private half it holds for that purpose — natively in the process
(`Prim.Openssl.interpSigning`), on a Worker as a non-extractable WebCrypto key
— and the answer is a signature *the specification accepts under the stated
public half*, or `none`. So a host that holds the wrong key, or a program that
expects the wrong public half, gets a refusal, never a signature a relying
party would refuse. No law is needed for signing (`Crypto.Sign`): the meaning
is the verifier's, which the laws already cover.

**The AEAD is `Aead.Portable`'s only member, AES-256-GCM**, fixed by the
operation: there is no algorithm argument, so a program cannot ask one host
for what the other lacks.

**Keys for the AEAD are named, not held.** `aeadSeal p` names the key by its
`Purpose`; the host resolves it to the AES-256-GCM key it derived from the
deployment's root for `p` (HKDF, `info = 0x03 ‖ label` —
`RootKey.deriveSeal`'s key). On the Worker that key is a **non-extractable
`CryptoKey`**, derived once at boot from the root imported as an HKDF key
(`crypto.subtle.deriveKey`), so session keys never sit in wasm memory; natively
it is the `SealKey`'s bytes. A program cannot read a key, so it cannot leak
one, log one, or seal under the wrong one by passing bytes.

**The host draws the nonce.** A program never holds an AEAD nonce, so the
residual `Crypto.Aead` states for `sealWith` — one `Nonce` passed twice — has
no counterpart here: a program has nothing to pass twice. The nonce's
freshness is the host's obligation (its CSPRNG), stated with its axiom.

## The laws, and the specification they are laws of

`Impl` is the six deterministic primitives as functions. `Impl.Lawful`
states, per primitive, what is a FACT about the function the standard
defines — statable without implementing it:

* `sha256_size` — a digest is 32 bytes (FIPS 180-4 §1);
* `hmac_rfc2104` — HMAC IS RFC 2104's construction over the same SHA-256
  (`hmacOver`): the law that ties two primitives, so a host whose HMAC and
  hash disagree is not lawful;
* `aesGcm` — `Aead.Raw.Scheme.Lawful`, the two functional AEAD laws (round
  trip; whatever opens is the sealing of what it opened to). **Authenticity**
  is INT-CTXT, stated as a game in `Crypto.Aead.Core`
  (`Raw.Scheme.Forgery`) and used as a reduction
  (`Crypto.Sealed.openOver_unissued_forgery`) — computational, so not a law;
* `rs256_length` — RFC 8017 §8.2.2 step 1: a signature that is not `k`
  octets long is invalid (`k` the modulus' length);
* `es256_offCurve` — a point not on P-256 verifies nothing (FIPS 186-5
  §6.4.2 needs a valid public key; SP 800-186 §D.1.1.2);
* `es256_negS` — `(r, s)` and `(r, n − s)` get one verdict (FIPS 186-5
  §6.4.2 has no low-S rule);
* `timingSafeEqual_iff` — it decides byte equality. Its *timing* is not a
  functional property, and is stated in prose only (`Crypto.constantTimeEq`).

**`standard : Impl` is the specification**: the functions FIPS 180-4,
RFC 2104, SP 800-38D, RFC 8017 and FIPS 186-5 define. **SHA-256 and HMAC are
definitions** (since 2026-11-14): `sha256Spec` is `Crypto.Fips180_4.sha256`,
FIPS 180-4 transcribed (keyless, so writing it is a declared exception to the
rule against hand-rolled crypto, stated in `Crypto.Fips180_4`), and
`hmacSha256Spec` is RFC 2104's construction over it (`hmacOver`). The other
four are *uninterpreted* — one `noncomputable opaque` each (the two
verifiers' beside their key types, `Rs256.verifySpec` and
`Es256.verifySpec`), because implementing them here would be the hand-rolled,
keyed crypto the project forbids. One axiom, `standard_lawful`, says the
standards' functions obey the laws above; it is consistent, because the
opaque four can be interpreted so that they do (`specModel_lawful`: the two
definitions with a model of the rest that protects nothing, exactly as
`Aead.Raw.transparent` is for the AEAD laws). Of its laws, the two about
SHA-256 and HMAC are now theorems of the definitions
(`standard_sha256_size`, `standard_hmac_rfc2104`), which need no axiom.

**Each host then gets one named axiom per primitive: "my implementation of
this primitive IS the standard's"** — natively `Crypto.Prim.Openssl`'s six;
on the Worker, slice 2's six about WebCrypto. So the two hosts agree on every
input (`Answers.deterministic`), by two axioms that a **host differential**
tests against each other on one corpus — the a git SDK oracle method:
neither axiom is proved, and their conjunction is checked.

## What a host must answer (`Answers`)

`Answers std keyOf o r`: the answer `r` to `o` is what `std` computes, with
`keyOf p` the host's key for purpose `p`. For `aeadSeal` that is "a 12-byte
nonce, and the sealing under it"; for `random n`, "`n` bytes". What
`Answers` cannot say is that the nonce and the bytes are FRESH: that is the
host's CSPRNG, an obligation with no functional statement.

## For the web framework (slice 2), without redesign

An effect operation in the web framework (`Effect.Op`, the web framework) is a
constructor with a `Ret` and a `Kind`. Slice 2 adds one:
`| crypto (o : Crypto.Prim.Op)` with `Ret := o.Ret`, kind `entropy` when
`o.draws` and a pure `compute` kind otherwise, and the model answers it by
`Answers standard keyOf` (deterministic operations) and the entropy stream
(`aeadSeal`'s nonce, `random`). Nothing here changes for that: `Op` is plain
data with a `Ret`, and every theorem below is stated over `Answers`. The
design is this docstring's.
-/

namespace Crypto
namespace Prim

/-! `blockBytes`, `hmacOver` (RFC 2104 over any hash) and `hmacSha256Spec`
(RFC 2104 over FIPS 180-4's SHA-256, a definition) live in `Crypto.HmacSha256`
since 2026-11-14, with the HMAC backends; every name is unchanged. -/

/-! ## The deterministic primitives, and their laws -/

/-- The six deterministic primitives, as functions. -/
@[ext] structure Impl where
  sha256 : ByteArray → ByteArray
  hmacSha256 : (key msg : ByteArray) → ByteArray
  /-- AES-256-GCM, as the raw two-function scheme `Crypto.Aead` states laws over. -/
  aesGcm : Aead.Raw.Scheme
  rs256Verify : Rs256.PublicKey → (msg sig : ByteArray) → Bool
  es256Verify : (x y : P256.Coord) → (msg : ByteArray) → Es256.Signature → Bool
  timingSafeEqual : ByteArray → ByteArray → Bool

/-- RFC 8017's `k`: the modulus' length in octets (leading zero octets not
counted), the only length an RS256 signature under the key may have. -/
def rs256SigBytes (k : Rs256.PublicKey) : Nat := (Rs256.bitLength k.n + 7) / 8

/-- **The laws**, one or more per primitive — each a fact about the function
its standard defines. See the module docstring for the sources. -/
structure Impl.Lawful (i : Impl) : Prop where
  sha256_size : ∀ m, (i.sha256 m).size = 32
  hmac_rfc2104 : ∀ k m, i.hmacSha256 k m = hmacOver i.sha256 k m
  aesGcm : i.aesGcm.Lawful
  rs256_length : ∀ k m s, s.size ≠ rs256SigBytes k → i.rs256Verify k m s = false
  es256_offCurve : ∀ x y m s, ¬ P256.OnCurve x.val y.val → i.es256Verify x y m s = false
  es256_negS : ∀ x y m s, i.es256Verify x y m s.negS = i.es256Verify x y m s
  timingSafeEqual_iff : ∀ a b, i.timingSafeEqual a b = true ↔ a = b

/-- 32 zero bytes. -/
def zeros32 : ByteArray := ⟨Array.replicate 32 0⟩

/-- **A model of the laws that protects nothing**: a constant hash, RFC 2104
over it, the identity AEAD, verifiers that refuse everything, and plain
equality. It exists to show `Impl.Lawful` is satisfiable, which is what makes
`standard_lawful` consistent; like `Aead.Raw.transparent`, it also shows the
laws say nothing about security. Never use it. -/
def model : Impl where
  sha256 _ := zeros32
  hmacSha256 := hmacOver (fun _ => zeros32)
  aesGcm := Aead.Raw.transparent
  rs256Verify _ _ _ := false
  es256Verify _ _ _ _ := false
  timingSafeEqual a b := decide (a = b)

theorem model_lawful : model.Lawful where
  sha256_size _ := rfl
  hmac_rfc2104 _ _ := rfl
  aesGcm := Aead.Raw.transparent_lawful
  rs256_length _ _ _ _ := rfl
  es256_offCurve _ _ _ _ _ := rfl
  es256_negS _ _ _ _ := rfl
  timingSafeEqual_iff a b := by simp [model]

instance : Inhabited Impl := ⟨model⟩

/-! ## The specification: two definitions, four uninterpreted constants

SHA-256 (`sha256Spec`, in `Crypto.Sha256`) and HMAC-SHA256 (`hmacSha256Spec`,
in `Crypto.HmacSha256`) are **definitions**: anyone can read them, the kernel evaluates them,
and a program that runs them computes the standard's function — never a model.

The other four are `noncomputable opaque`: **uninterpreted** (no proof can
compute with them — every fact about them is `standard_lawful` or a host's
axiom, and says so in `#print axioms`) and **not executable** (a program that
evaluates them does not compile).

The second half was a latent defect until slice 1b: `standard` was a plain
`opaque`, and Lean compiles a plain `opaque` to its type's default — here
`model`, whose SHA-256 is 32 zero bytes and whose verifiers refuse
everything. A program that evaluated `standard.sha256 m` compiled, ran, and
hashed every input to zeros.

TheoDD-comment-required: made unrepresentable — each uninterpreted
specification constant is `noncomputable`, so evaluating it is a compile error
(`lean.dependsOnNoncomputable`) rather than a silent run of `model`; and since
2026-11-14 SHA-256 and HMAC are not constants at all but the standards'
definitions, so evaluating them runs the standard (pinned in `CryptoAll`:
`sha256Spec` of "abc" by the kernel, and the uninterpreted constants'
compile errors).

The two signature verifiers' constants live beside their key types
(`Rs256.verifySpec` in `Crypto.RsaKey`, `Es256.verifySpec` in
`Crypto.Es256Key`), so that formality-jose can state what a valid signature is
without importing this interface (whose AEAD types its closure pins forbid).
SHA-256's definition, and the `Digest` that carries it, live in
`Crypto.Sha256` with the backends. -/

/-- NIST SP 800-38D's AES-256-GCM (96-bit IV, 128-bit tag), as a raw
two-function scheme, uninterpreted. -/
noncomputable opaque aesGcmSpec : Aead.Raw.Scheme := Aead.Raw.transparent

/-- Byte equality, the function a timing-safe comparison computes,
uninterpreted (its timing is no function's property). -/
noncomputable opaque timingSafeEqualSpec : ByteArray → ByteArray → Bool

/-- **The specification: the functions the standards define**, one
uninterpreted constant per primitive. FIPS 180-4 (SHA-256), RFC 2104 (HMAC),
NIST SP 800-38D (AES-256-GCM, 96-bit IV, 128-bit tag), RFC 8017 §8.2.2
(RSASSA-PKCS1-v1_5 / SHA-256 verification), FIPS 186-5 §6.4.2 (ECDSA P-256 /
SHA-256 verification), and byte equality. A definition over the constants,
so `standard.rs256Verify` IS `Rs256.verifySpec` (`rfl`): the verdict an
operation answers (`Op.Ret`) and the one formality-jose's certificate states
are one function. `@[expose]`d for exactly that `rfl`, which
the web framework's `Effect` and a WebAuthn library's `L3.Openssl` use. -/
@[expose] noncomputable def standard : Impl where
  sha256 := sha256Spec
  hmacSha256 := hmacSha256Spec
  aesGcm := aesGcmSpec
  rs256Verify := Rs256.verifySpec
  es256Verify := Es256.verifySpec
  timingSafeEqual := timingSafeEqualSpec

theorem standard_rs256Verify : standard.rs256Verify = Rs256.verifySpec := (rfl)
theorem standard_es256Verify : standard.es256Verify = Es256.verifySpec := (rfl)

/-- SHA-256's size law, of the definition: no axiom. -/
theorem standard_sha256_size (m : ByteArray) : (standard.sha256 m).size = 32 :=
  sha256Spec_size m

/-- HMAC's RFC 2104 law, of the definition: no axiom. -/
theorem standard_hmac_rfc2104 (k m : ByteArray) :
    standard.hmacSha256 k m = hmacOver standard.sha256 k m := (rfl)

/-- **The specification's definitions, with a model of the rest**: SHA-256
and HMAC as `standard` has them, the four uninterpreted primitives as `model`
has them. The witness that `standard_lawful` is consistent now that two of
`standard`'s fields are definitions rather than constants. -/
def specModel : Impl := { model with sha256 := sha256Spec, hmacSha256 := hmacSha256Spec }

/-- **`standard_lawful` is consistent**: interpreting the four opaque constants
by `model`'s values makes the laws hold of the two definitions too. -/
theorem specModel_lawful : specModel.Lawful where
  sha256_size := sha256Spec_size
  hmac_rfc2104 _ _ := rfl
  aesGcm := Aead.Raw.transparent_lawful
  rs256_length _ _ _ _ := rfl
  es256_offCurve _ _ _ _ _ := rfl
  es256_negS _ _ _ _ := rfl
  timingSafeEqual_iff a b := by simp [specModel, model]

theorem specModel_sha256 : specModel.sha256 = standard.sha256 := (rfl)
theorem specModel_hmacSha256 : specModel.hmacSha256 = standard.hmacSha256 := (rfl)

/-- **The one axiom about the standards themselves**: their functions obey
the laws. Consistent: `specModel_lawful` (the definitions, and a model of the
uninterpreted rest). Each law is a statement of the standard's own text (the
module docstring cites them); none is about an implementation. Its SHA-256 and
HMAC laws are theorems of the definitions too (`standard_sha256_size`,
`standard_hmac_rfc2104`); a statement that needs only those cites the theorem,
not this axiom. -/
axiom standard_lawful : standard.Lawful

/-! ## The operations, as data -/

/-- **One crypto operation a program asks its host for.** Plain data — no
function, no `IO`, no key bytes for the AEAD — so a host can receive it over
a boundary (an effects library' program-as-data `Step`). -/
inductive Op where
  /-- FIPS 180-4 SHA-256. -/
  | sha256 (msg : ByteArray)
  /-- HMAC-SHA256 under a raw key (SigV4 chains HMAC outputs as keys). -/
  | hmacSha256 (key msg : ByteArray)
  /-- AES-256-GCM under the key derived for `key`'s purpose; the HOST draws
  the 96-bit nonce. -/
  | aeadSeal (key : Purpose) (aad pt : ByteArray)
  /-- Open a box under the key derived for `key`'s purpose. -/
  | aeadOpen (key : Purpose) (aad : ByteArray) (box : Aead.Box)
  /-- RS256 verification under a fit key. -/
  | rs256Verify (key : Rs256.PublicKey) (msg sig : ByteArray)
  /-- ES256 verification at the point `(x, y)`. -/
  | es256Verify (x y : P256.Coord) (msg : ByteArray) (sig : Es256.Signature)
  /-- Byte equality in content-independent time. -/
  | timingSafeEqual (a b : ByteArray)
  /-- `n` bytes from the host's CSPRNG. -/
  | random (n : Nat)
  /-- **Sign `msg` with the RS256 key the host holds for `key`**, whose public
  half the program believes is `pub`. The key is named, never
  held: natively the host's in-process key, on a Worker a non-extractable
  WebCrypto key. -/
  | rs256Sign (key : Purpose) (pub : Rs256.PublicKey) (msg : ByteArray)
  /-- **Sign `msg` with the ES256 key the host holds for `key`**, at the point
  `pub`. The host draws the ECDSA nonce. -/
  | es256Sign (key : Purpose) (pub : Es256.PublicKey) (msg : ByteArray)

/-- **A verification verdict that carries its law**: the answer to "does
`sig` verify", together with the proof that it is the specification's
answer. What `rs256Verify` and `es256Verify` answer.
(`Digest`, what `sha256` answers since 2026-11-13, is in `Crypto.Sha256`.) -/
abbrev Verdict (spec : Bool) : Type := { b : Bool // b = spec }

/-- What each operation answers.

**The two verifications answer a `Verdict`** — a `Bool` together with the
proof that it is the specification's (`Rs256.verifySpec`, `Es256.verifySpec`) —
**and `sha256` answers a `Digest`**, the bytes with the proof that they are
`sha256Spec`'s.
So an answer to a verification cannot be wrong *by type*: a host that answers
must supply the proof, which natively is the extern's answer with
`rs256Verify_standard`/`es256Verify_standard` (`Crypto.Prim.Openssl.answer`),
and on a Worker the decoded WebCrypto answer with the driver's axiom. That is
what lets a certificate be MINTED through a program: formality-jose's
`verifyBy` takes a `SigCheck m`, whose answers are `{ok // ok = k.verify m s}`,
and `Jose.primCheck` builds one from these operations — no constructor of
`VerifiedJwt` is reachable any other way.

Why these three: their answers flow into a *certificate* (a value whose
field is a proposition about the answer), so the proof must travel with the
value. Until 2026-11-13 this said "only the verifiers", and SHA-256 answered
bare bytes; **WebAuthn falsified it**. A passkey assertion's certificate
(a WebAuthn library's `VerifiedAssertion`) states that the signature verified
over `authenticatorData ‖ SHA-256(clientDataJSON)` and that the
authenticator's `rpIdHash` is SHA-256 of the RP ID: two digests inside the
certificate's proposition. With bare bytes a Worker could mint such a
certificate only relative to a hypothesis about its host, a weaker statement
than the native one; with a `Digest` it mints the same certificate on every
host. The other deterministic operations' correctness is stated beside them
(`Answers`) and used in proofs, where a relation suffices — until a
certificate needs one of them too. -/
@[reducible, expose] def Op.Ret : Op → Type
  | .sha256 m => Digest m
  | .hmacSha256 _ _ => ByteArray
  | .aeadSeal _ _ _ => Aead.Box
  | .aeadOpen _ _ _ => Option ByteArray
  | .rs256Verify k m s => Verdict (Rs256.verifySpec k m s)
  | .es256Verify x y m s => Verdict (Es256.verifySpec x y m s)
  | .timingSafeEqual _ _ => Bool
  | .random _ => ByteArray
  | .rs256Sign _ pub m => Option (Rs256.Signed pub m)
  | .es256Sign _ pub m => Option (Es256.Signed pub m)

/-- **Does the operation draw from the host's CSPRNG?** `aeadSeal` (its
nonce) and `random`. Every other operation is a function of its arguments
and the deployment's keys — the classification an effect kind reads
(`entropy` versus a pure computation).

`@[expose]`d: the classification IS the interface — the web framework's
`Effect` and the suite read an operation's verdict by reduction. -/
@[expose] def Op.draws : Op → Bool
  | .aeadSeal _ _ _ => true
  | .random _ => true
  | .es256Sign _ _ _ => true
  | _ => false

/-- **Is the operation a signature verification?** Its answer is then a
`Verdict`, correct by type (`Answers.verdict`). -/
@[expose] def Op.IsVerify : Op → Prop
  | .rs256Verify _ _ _ => True
  | .es256Verify _ _ _ _ => True
  | _ => False

/-- **Is the operation a signature?** Its answer is then an `Option` of a
`Signed` value — correct by type, and not unique: `none` (a host that holds no
key under the name) and a signature are both correct answers. -/
@[expose] def Op.IsSign : Op → Prop
  | .rs256Sign _ _ _ => True
  | .es256Sign _ _ _ => True
  | _ => False

instance (o : Op) : Decidable o.IsSign := by
  cases o <;> simp only [Op.IsSign] <;> infer_instance

/-- A verification draws nothing. -/
theorem Op.draws_of_isVerify {o : Op} (h : o.IsVerify) : o.draws = false := by
  cases o <;> first | rfl | cases h

/-- The operation's name, as a host's dispatch table spells it. The only place
the strings are written; a Worker driver checks its table against `Op.names`
at boot, as the Worker host' `opNames` does. -/
def Op.name : Op → String
  | .sha256 _ => "sha256"
  | .hmacSha256 _ _ => "hmacSha256"
  | .aeadSeal _ _ _ => "aeadSeal"
  | .aeadOpen _ _ _ => "aeadOpen"
  | .rs256Verify _ _ _ => "rs256Verify"
  | .es256Verify _ _ _ _ => "es256Verify"
  | .timingSafeEqual _ _ => "timingSafeEqual"
  | .random _ => "random"
  | .rs256Sign _ _ _ => "rs256Sign"
  | .es256Sign _ _ _ => "es256Sign"

/-- Every operation's name, in constructor order. -/
def Op.names : List String :=
  ["sha256", "hmacSha256", "aeadSeal", "aeadOpen", "rs256Verify", "es256Verify",
   "timingSafeEqual", "random", "rs256Sign", "es256Sign"]

theorem Op.name_mem (o : Op) : o.name ∈ Op.names := by
  cases o <;> simp [Op.name, Op.names]

theorem Op.names_nodup : Op.names.Nodup := by decide

/-! ## What a host must answer -/

/-- **`r` is a correct answer to `o`**, for a host whose functions are `std`
and whose AEAD key for purpose `p` is `keyOf p`. Deterministic operations
have exactly one correct answer; `aeadSeal`'s answer is "some 12-byte nonce,
and the sealing under it"; `random n`'s, "`n` bytes". Freshness of the nonce
and of the bytes is the host's CSPRNG, not statable here. -/
@[expose] def Answers (std : Impl) (keyOf : Purpose → ByteArray) : (o : Op) → o.Ret → Prop
  | .sha256 m, r => r.val = std.sha256 m
  | .hmacSha256 k m, r => r = std.hmacSha256 k m
  | .aeadSeal p a pt, r =>
      r.nonce.size = Aead.nonceBytes ∧ r.sealed = std.aesGcm.encrypt (keyOf p) r.nonce a pt
  | .aeadOpen p a b, r => r = std.aesGcm.openBox (keyOf p) a b
  | .rs256Verify k m s, r => r.val = std.rs256Verify k m s
  | .es256Verify x y m s, r => r.val = std.es256Verify x y m s
  | .timingSafeEqual a b, r => r = std.timingSafeEqual a b
  | .random n, r => r.size = n
  | .rs256Sign _ _ _, _ => True
  | .es256Sign _ _ _, _ => True

/-- **A deterministic operation has one correct answer.** Two hosts that both
answer it — whatever their code — answer alike. A signature (`Op.IsSign`) is
excluded even where it draws nothing (RS256): its answer is correct by type, and
a host that holds no key under the name answers `none`, which is correct too. This is the statement the
host differential tests: natively and on a Worker, each host's per-primitive
axiom makes its answer `Answers standard`, so the two agree on every input of
every deterministic operation, and the differential runs exactly that. -/
theorem Answers.deterministic {std : Impl} {keyOf : Purpose → ByteArray} {o : Op}
    (hd : o.draws = false) (hs : ¬ o.IsSign) {r r' : o.Ret}
    (h : Answers std keyOf o r) (h' : Answers std keyOf o r') : r = r' := by
  cases o with
  | sha256 m => exact Subtype.ext (h.trans h'.symm)
  | rs256Verify k m s => exact Subtype.ext (h.trans h'.symm)
  | es256Verify x y m s => exact Subtype.ext (h.trans h'.symm)
  | rs256Sign _ _ _ => exact absurd trivial hs
  | es256Sign _ _ _ => exact absurd trivial hs
  | _ => simp_all [Answers, Op.draws]

/-- **Every answer to a verification is correct at the specification** — by
its type: the verdict carries its law. No host can answer one wrongly. -/
theorem Answers.verdict {keyOf : Purpose → ByteArray} {o : Op} (hv : o.IsVerify)
    (r : o.Ret) : Answers standard keyOf o r := by
  cases o with
  | rs256Verify k m s => exact r.property
  | es256Verify x y m s => exact r.property
  | _ => cases hv

/-- **Every answer to `sha256` is correct at the specification** — by its
type, as a verdict is: the digest carries its law. -/
theorem Answers.digest {keyOf : Purpose → ByteArray} {m : ByteArray} (r : Digest m) :
    Answers standard keyOf (.sha256 m) r :=
  r.property

/-- **Every SHA-256 backend answers `sha256` correctly** (`Sha256.Backend`):
a synchronous backend — the pure one, or OpenSSL — is an interpreter of the
operation, alongside the asynchronous WebCrypto crossing. So a Worker may
answer `Op.sha256` with `Sha256.Backend.pure` and no crossing, resting on no
axiom. -/
theorem Answers.backend {keyOf : Purpose → ByteArray} (b : Sha256.Backend) (m : ByteArray) :
    Answers standard keyOf (.sha256 m) (b.digest m) :=
  Answers.digest _

/-- **What `aeadSeal` answered, `aeadOpen` opens** — on every host whose
answers are correct for lawful `std`, with a 32-byte key. The AEAD round trip,
stated at the interface: a program that seals and later opens gets its
plaintext back, whichever host answered either operation. -/
theorem Answers.open_seal {std : Impl} (hl : std.Lawful) {keyOf : Purpose → ByteArray}
    {p : Purpose} (hk : (keyOf p).size = Aead.keyBytes) {a pt : ByteArray}
    (ha : a.size ≤ Aead.maxInputBytes) (hp : pt.size ≤ Aead.maxInputBytes)
    {b : Aead.Box} (hs : Answers std keyOf (.aeadSeal p a pt) b)
    {r : Option ByteArray} (ho : Answers std keyOf (.aeadOpen p a b) r) : r = some pt := by
  obtain ⟨hn, hb⟩ := hs
  simp only [Answers, Aead.Raw.Scheme.openBox] at ho
  rw [ho, hb]
  exact hl.aesGcm.decrypt_encrypt _ _ _ _ hk hn ha hp

/-- **Whatever `aeadOpen` accepts is a sealing** under the key for `p`, of
what it opened to, at the nonce it carries. With INT-CTXT (a game,
`Aead.Raw.Scheme.Forgery`) this is "only a holder of the key made it". -/
theorem Answers.sealed_of_open {std : Impl} (hl : std.Lawful) {keyOf : Purpose → ByteArray}
    {p : Purpose} {a pt : ByteArray} {b : Aead.Box}
    (ho : Answers std keyOf (.aeadOpen p a b) (some pt)) :
    b.sealed = std.aesGcm.encrypt (keyOf p) b.nonce a pt := by
  simp only [Answers, Aead.Raw.Scheme.openBox] at ho
  exact (hl.aesGcm.encrypt_of_decrypt _ _ _ _ _ ho.symm).symm

/-- A correct `random n` answer has `n` bytes — what a nonce or a token
drawn from it needs, and what the Worker host' `exactly n` codec enforces on
the wire. -/
theorem Answers.random_size {std : Impl} {keyOf : Purpose → ByteArray} {n : Nat}
    {r : ByteArray} (h : Answers std keyOf (.random n) r) : r.size = n := h

/-- **Correct HMAC answers are RFC 2104 over correct SHA-256 answers**: on a
lawful specification, the two operations cannot disagree. -/
theorem Answers.hmac_rfc2104 {std : Impl} (hl : std.Lawful) {keyOf : Purpose → ByteArray}
    {k m r : ByteArray} (h : Answers std keyOf (.hmacSha256 k m) r) :
    r = hmacOver std.sha256 k m := by
  simp only [Answers] at h
  rw [h, hl.hmac_rfc2104]

/-- **Every answer to a signing operation is correct** — by its type: a
signature carries the proof the specification accepts it, and `none` is a
refusal. No host can answer one wrongly. -/
theorem Answers.sign {std : Impl} {keyOf : Purpose → ByteArray} {o : Op} (hs : o.IsSign)
    (r : o.Ret) : Answers std keyOf o r := by
  cases o <;> first | exact trivial | exact absurd hs id

/-- A signature draws only for ES256 (its nonce). -/
theorem Op.draws_rs256Sign (k : Purpose) (pub : Rs256.PublicKey) (m : ByteArray) :
    (Op.rs256Sign k pub m).draws = false := (rfl)

end Prim

/-! ## Signers through the crypto effect -/

universe u

/-- **A released RS256 signature has exactly `k` octets** (`k` the modulus'
length, RFC 8017 §8.2.2 step 1, `Impl.Lawful.rs256_length`). So the contract
`Crypto.rs256Sign` documented by hand — "empty on any failure; empty is never a
valid signature" — is a theorem about every `Signed`, from every backend: the
empty array, or a truncated one, has no `Signed` inhabitant. -/
theorem Rs256.Signed.size {pub : Rs256.PublicKey} {m : ByteArray} (s : Rs256.Signed pub m) :
    s.bytes.size = Prim.rs256SigBytes pub := by
  apply Classical.byContradiction
  intro h
  have hf := Prim.standard_lawful.rs256_length pub m s.bytes h
  rw [Prim.standard_rs256Verify, s.valid] at hf
  exact Bool.noConfusion hf

/-- **An RS256 signer answered by the crypto effect**: the host signs with the
key it holds for `key`, and the program states the public half it publishes
(canonicalised, `Rs256.Signer.canonical`). `ask` performs a signing operation
(`Prim.Op.IsSign`) — natively `Prim.Openssl.interpSigning`, on a Worker
the Worker host' crossing. -/
def Rs256.Signer.prim {M : Type → Type u} (ask : (o : Prim.Op) → o.IsSign → M o.Ret)
    (key : Purpose) (pub : Rs256.PublicKey) : Rs256.Signer M :=
  Rs256.Signer.ofHost pub.canonical pub.canonical_canonical fun m => ask (.rs256Sign key pub.canonical m) trivial

/-- **An ES256 signer answered by the crypto effect**, as `Rs256.Signer.prim`. -/
def Es256.Signer.prim {M : Type → Type u} (ask : (o : Prim.Op) → o.IsSign → M o.Ret)
    (key : Purpose) (pub : Es256.PublicKey) : Es256.Signer M :=
  Es256.Signer.ofHost pub fun m => ask (.es256Sign key pub m) trivial

/-- The effect's RS256 signer publishes the stated public half, canonicalised. -/
theorem Rs256.Signer.prim_publicKey {M : Type → Type u} (ask : (o : Prim.Op) → o.IsSign → M o.Ret)
    (key : Purpose) (pub : Rs256.PublicKey) : (Rs256.Signer.prim ask key pub).publicKey = pub.canonical := by
  unfold Rs256.Signer.prim; rfl

/-- The effect's ES256 signer publishes the stated point. -/
theorem Es256.Signer.prim_publicKey {M : Type → Type u} (ask : (o : Prim.Op) → o.IsSign → M o.Ret)
    (key : Purpose) (pub : Es256.PublicKey) : (Es256.Signer.prim ask key pub).publicKey = pub := by
  unfold Es256.Signer.prim; rfl

end Crypto
