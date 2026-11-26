-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import CryptoOpenssl
import CryptoOpenssl.RsaSign
import CryptoOpenssl.Es256Sign
import Crypto.Sha256.Vectors
import Crypto.HmacSha256.Vectors
import Mints
import ImportGuard
import Lean.Elab.Command

/-!
# `CryptoAll` — every module of formality-crypto, for the audit

`Crypto` deliberately does not import `Crypto.RsaSign`, so that a relying party
never has a signing function in scope (see that module). The consequence for
the gate is that an audit rooted at `Crypto` would never see the signing
binding: two `@[extern]` opaques outside the trust ratchet, which is the
"audit whose library excluded the theorems it was supposed to cover" failure.

So the manifest's audit and trust rows are rooted HERE, and this module is a
root of the `Crypto` library, so `lake build` elaborates it. Nothing should
import it.
-/

/-! ## The kernel-decided vectors: here, and on no importer's path

`Crypto.Sha256.Vectors` (FIPS 180-4's digests) and `Crypto.HmacSha256.Vectors`
(RFC 4231's tags) run SHA-256 in the kernel, which is most of this package's
cold build time. They are evidence about the definitions that no other
theorem consumes, so only this audit root imports them: the gate still
elaborates every one, and no package that hashes or MACs waits for them. The
pins say no library root reaches them — `Crypto`, and the two signing roots
it deliberately does not import; every other module of the library is under
one of the three or is imported only here.

What they do not say: a `meta import` is outside a run-time closure, so a
library module that `meta import`ed a vector module would put it back on the
build path unseen here. Nothing in this package imports anything `meta`. -/

/-- info: run-time import closure of CryptoOpenssl clear of [Crypto.Sha256.Vectors, Crypto.HmacSha256.Vectors] -/
#guard_msgs in
#forbid_runtime_imports from CryptoOpenssl : Crypto.Sha256.Vectors Crypto.HmacSha256.Vectors

/-- info: run-time import closure of CryptoOpenssl.RsaSign clear of [Crypto.Sha256.Vectors, Crypto.HmacSha256.Vectors] -/
#guard_msgs in
#forbid_runtime_imports from CryptoOpenssl.RsaSign : Crypto.Sha256.Vectors Crypto.HmacSha256.Vectors

/-- info: run-time import closure of CryptoOpenssl.Es256Sign clear of [Crypto.Sha256.Vectors, Crypto.HmacSha256.Vectors] -/
#guard_msgs in
#forbid_runtime_imports from CryptoOpenssl.Es256Sign : Crypto.Sha256.Vectors Crypto.HmacSha256.Vectors

/-! ## The key types' mint sets, pinned

Here, in this plain file, because `#mints` and `#uses` refuse inside a `module`
(they would walk only the exported level); a file without a `module`
header imports every module of the package at the private level, so each sees
exactly what its file imports — the whole package.
`private mk ::` alone is not airtight (`formality-core/Mints.lean`),
so the claims "a `RootKey` comes only from the CSPRNG or a parsed operator key"
and "a `MacKey p` comes only from `derive`" are these listings, checked by the
build: a `by constructor` forgery anywhere in the package adds a line. -/

/--
info: mints of Crypto.RootKey (constructor private to Crypto.MacKey):
  Crypto.RootKey.ofIkm (private)
-/
#guard_msgs in
#mints Crypto.RootKey

/-! `ofIkm`'s callers, so `RootKey`'s one mint reduces to these two — both in
`Crypto.RootKey.InProcess`, the module no Worker links. A caller
in `Crypto.MacKey`, or in any other module, adds a line here: a second way to
bring a root into memory, which this pin refuses until it is reviewed.

`ofIkm` is private to the `module` `Crypto.MacKey`, and a module's private name
cannot be named from another file (`#uses Crypto.RootKey.ofIkm` here is "Unknown
constant"). So the pin runs `#uses`'s own analysis (`Mints.describeUses`, the
function the command calls) on the private constant's actual name, built with
Lean's `mkPrivateNameCore` — the same constant, not a copy; if `ofIkm` is renamed
or moved, the lookup fails and so does the build. -/

/--
info: uses of Crypto.RootKey.ofIkm (private) (declarations whose value applies it; theorems excluded):
  Crypto.RootKey.generate  [Crypto.RootKey.InProcess]
  Crypto.RootKey.parse  [Crypto.RootKey.InProcess]
-/
#guard_msgs in
run_cmd do
  Formality.ModuleView.refuseInModule "#uses" Formality.Mints.hiddenInModule
  let env ← Lean.getEnv
  let c := Lean.mkPrivateNameCore `Crypto.MacKey `Crypto.RootKey.ofIkm
  unless env.contains c do throwError "no private constant {c}"
  Lean.logInfo (String.intercalate "\n" (Formality.Mints.describeUses env c).toList)

/--
info: mints of Crypto.MacKey (constructor private to Crypto.MacKey):
  Crypto.RootKey.derive
-/
#guard_msgs in
#mints Crypto.MacKey

/--
info: mints of Crypto.SealKey (constructor private to Crypto.SealKey):
  Crypto.RootKey.deriveSeal
-/
#guard_msgs in
#mints Crypto.SealKey

/-! An ES256 private key comes only through `admit` — OpenSSL's point check
and the key's own probe signature — from OpenSSL's key generation or its PEM
loader (`SigningKey.load`, for a host that holds a key across restarts).
`admit` is private to the `module`, so its callers are pinned with `#uses`' own
analysis on its private name, as `ofIkm`'s are. -/

/--
info: mints of Crypto.Es256.SigningKey (constructor private to CryptoOpenssl.Es256Sign):
  Crypto.Es256.admit (private)
-/
#guard_msgs in
#mints Crypto.Es256.SigningKey

/--
info: uses of Crypto.Es256.admit (private) (declarations whose value applies it; theorems excluded):
  Crypto.Es256.SigningKey.load  [CryptoOpenssl.Es256Sign]
  Crypto.Es256.generate  [CryptoOpenssl.Es256Sign]
-/
#guard_msgs in
run_cmd do
  Formality.ModuleView.refuseInModule "#uses" Formality.Mints.hiddenInModule
  let env ← Lean.getEnv
  let c := Lean.mkPrivateNameCore `CryptoOpenssl.Es256Sign `Crypto.Es256.admit
  unless env.contains c do throwError "no private constant {c}"
  Lean.logInfo (String.intercalate "\n" (Formality.Mints.describeUses env c).toList)

/-! A signer has a private constructor: it is built only where a
host's key is — OpenSSL's, in the process (`Signer.openssl`), or the crypto
effect's handle (`Signer.prim`, which holds no key). No module can wrap key
bytes in a signer that computes in our own memory. The constructor is applied
only by the private mint `ofHost` in `Crypto.Sign` (the audit refuses a private
constructor applied from another module); `ofHost`'s callers are the hosts,
pinned by `#uses`. -/

/--
info: mints of Crypto.Rs256.Signer (constructor private to Crypto.Sign):
  Crypto.Rs256.Signer.ofHost (private)
-/
#guard_msgs in
#mints Crypto.Rs256.Signer

/--
info: mints of Crypto.Es256.Signer (constructor private to Crypto.Sign):
  Crypto.Es256.Signer.ofHost (private)
-/
#guard_msgs in
#mints Crypto.Es256.Signer

/--
info: uses of Crypto.Rs256.Signer.ofHost (private) (declarations whose value applies it; theorems excluded):
  Crypto.Rs256.Signer.openssl  [CryptoOpenssl.RsaSign]
  Crypto.Rs256.Signer.prim  [Crypto.Prim.Core]
-/
#guard_msgs in
run_cmd do
  Formality.ModuleView.refuseInModule "#uses" Formality.Mints.hiddenInModule
  let env ← Lean.getEnv
  let c := Lean.mkPrivateNameCore `Crypto.Sign `Crypto.Rs256.Signer.ofHost
  unless env.contains c do throwError "no private constant {c}"
  Lean.logInfo (String.intercalate "\n" (Formality.Mints.describeUses env c).toList)

/--
info: uses of Crypto.Es256.Signer.ofHost (private) (declarations whose value applies it; theorems excluded):
  Crypto.Es256.Signer.openssl  [CryptoOpenssl.Es256Sign]
  Crypto.Es256.Signer.prim  [Crypto.Prim.Core]
-/
#guard_msgs in
run_cmd do
  Formality.ModuleView.refuseInModule "#uses" Formality.Mints.hiddenInModule
  let env ← Lean.getEnv
  let c := Lean.mkPrivateNameCore `Crypto.Sign `Crypto.Es256.Signer.ofHost
  unless env.contains c do throwError "no private constant {c}"
  Lean.logInfo (String.intercalate "\n" (Formality.Mints.describeUses env c).toList)

/-! ## Which results rest on a stated assumption about OpenSSL, pinned

A coverage matrix row graded "relative to" an axiom must cite a theorem whose
`#print axioms` lists it, and the check reads that from a pin like these. The
pins are here because `Crypto.Es256` and `Crypto.Sealed` are `module`s, where
`#print axioms` reads only the exported summary.

`PublicKey.ofCoords?` asks OpenSSL whether a point is on P-256, so that its
answer is exactly the curve rests on `pointCheck_iff` (RFC 7518 §3.4).
`openOver_accepts_only_seals` takes the AEAD's lawfulness as a hypothesis, so
it rests on no axiom: a caller supplies
`Raw.opensslLawful` (and its `#print axioms` then lists it). -/

/-- info: 'Crypto.Es256.PublicKey.ofCoords?_isSome' depends on axioms: [propext, Crypto.Es256.OpenSsl.pointCheck_iff] -/
#guard_msgs in
#print axioms Crypto.Es256.PublicKey.ofCoords?_isSome

/-- info: 'Crypto.Sealed.openOver_accepts_only_seals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sealed.openOver_accepts_only_seals

/-! ## The crypto primitive interface

**It links no OpenSSL.** `Crypto.Prim.Core` — the operations, their laws,
the specification — is what a Worker's module names, and a Worker links no
OpenSSL (`-sERROR_ON_UNDEFINED_SYMBOLS=1`). Its run-time closure reaches
none of this package's modules whose C names a foreign symbol, nor `Lean`.

**`Crypto.Es256` is forbidden by name.** Before the split the ES256
verifier's FFI lived in `Crypto.Es256`, the name prefix of the pure
`Crypto.Es256.Sig` this module imported, so the pin could not forbid it. The
pure halves are `Crypto.Es256Key` and `Crypto.Es256Sig` now, outside the
prefix, and the pin says what it always meant. -/

/-- info: run-time import closure of Crypto.Prim.Core clear of [CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 Crypto.Hkdf,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 CryptoOpenssl.Sealed,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.Prim.Core : CryptoOpenssl.Aead.Openssl CryptoOpenssl.Rsa CryptoOpenssl.RsaSign
  CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac Crypto.Hkdf CryptoOpenssl.Token Crypto.MacKey CryptoOpenssl.Sealed Lean

/-! **What a Worker reads a cookie with, and derives its keys with**. The
sealed-token format and its opener over any AEAD
(`Crypto.Sealed.Core`), and HKDF over any HMAC (`Crypto.Hkdf.Core`), reach
none of OpenSSL's modules — so a Worker opens a session cookie with
`openOver` around its host's `aeadOpen`, and states what its WebCrypto
`deriveKey` derived as `Hkdf.expandOver standard.hmacSha256 …`. Before the
split `Crypto.Sealed` imported `Crypto.Token` and `Crypto.MacKey` (OpenSSL's
HMAC). -/

/-- info: run-time import closure of Crypto.Sealed.Core clear of [CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 CryptoOpenssl.Prim.Openssl,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.Sealed.Core : CryptoOpenssl.Aead.Openssl CryptoOpenssl.Rsa CryptoOpenssl.RsaSign
  CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Crypto.MacKey CryptoOpenssl.Prim.Openssl Lean

/-- info: run-time import closure of Crypto.Hkdf.Core clear of [CryptoOpenssl.Aead,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.Hkdf.Core : CryptoOpenssl.Aead CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac
  CryptoOpenssl.Token Crypto.MacKey Lean

/-! **What rests on what.** The interface's own theorems rest on no project
axiom when stated over `Answers` with a lawful specification as hypothesis;
the native host's correctness rests on exactly the six per-primitive axioms
and `standard_lawful`, and the format refusal on none. -/

/-- info: 'Crypto.Prim.Answers.open_seal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.Answers.open_seal
/-- info: 'Crypto.Prim.Answers.deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.Answers.deterministic
/-- info: 'Crypto.Prim.Answers.digest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.Answers.digest
/-- info: 'Crypto.Prim.Openssl.impl_eq' depends on axioms: [propext,
 Quot.sound,
 Crypto.Prim.standard_lawful,
 Crypto.Prim.Openssl.aesGcm_standard,
 Crypto.Prim.Openssl.constantTimeEq_standard,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.hmacSha256_standard,
 Crypto.Prim.Openssl.rs256Verify_standard,
 Crypto.Prim.Openssl.sha256_standard] -/
#guard_msgs in
#print axioms Crypto.Prim.Openssl.impl_eq
/-- info: 'Crypto.Prim.Openssl.answer_answers' depends on axioms: [propext,
 Quot.sound,
 Crypto.Prim.standard_lawful,
 Crypto.Prim.Openssl.aesGcm_standard,
 Crypto.Prim.Openssl.constantTimeEq_standard,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.hmacSha256_standard,
 Crypto.Prim.Openssl.rs256Verify_standard,
 Crypto.Prim.Openssl.sha256_standard] -/
#guard_msgs in
#print axioms Crypto.Prim.Openssl.answer_answers
/-! `encodeBox_answer_eq_seal` is about sealing, yet lists the two verifier
axioms and the digest's: `answer`'s verification branches carry their
verdict's proof (`Op.Ret` is a `Verdict`), which IS `rs256Verify_standard`
/ `es256Verify_standard` (and, off the curve, `standard_lawful`), and its
SHA-256 branch carries its `Digest`'s, which IS `sha256_standard`;
`#print axioms` walks every definition a statement names.
The proof of the theorem uses none of them. It does use `hmacSha256_standard`:
the `SealKey` may now be derived on any HMAC backend (the theorem takes
`[HmacSha256.Backend]`), so that the native host's key — HKDF on OpenSSL's HMAC
— is that key is OpenSSL's HMAC being the specification. Before that, both were
OpenSSL's, and equal by `rfl`. -/

/-- info: 'Crypto.Prim.Openssl.encodeBox_answer_eq_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.standard_lawful,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.hmacSha256_standard,
 Crypto.Prim.Openssl.rs256Verify_standard,
 Crypto.Prim.Openssl.sha256_standard] -/
#guard_msgs in
#print axioms Crypto.Prim.Openssl.encodeBox_answer_eq_seal
/-- info: 'Crypto.Sealed.openOver_refuses_other_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sealed.openOver_refuses_other_alg
/-- info: 'Crypto.Sealed.openOver_unissued_forgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sealed.openOver_unissued_forgery
/-- info: 'Crypto.SealKey.openAt_other_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.SealKey.openAt_other_alg

/-! ## Evaluating the specification never runs a model

`Crypto.Prim.standard` was a plain `opaque` once, and Lean compiles a
plain `opaque` to its type's default — `Prim.model`, whose SHA-256 is 32 zero
bytes and whose verifiers refuse everything. So a program evaluating the
specification compiled and ran wrong, silently.

Two pins keep that from returning. **An uninterpreted constant does not
compile** (seen failing: with `noncomputable` removed from the constant, the
definition compiles and the message is gone). **A defined one computes the
standard**: SHA-256 is FIPS 180-4's definition, so evaluating it is meant to
work, and what it computes is pinned — the kernel's digest of "abc" (below)
and `cryptotest`'s NIST CAVP files, through the compiled definition. -/

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Crypto.Prim.timingSafeEqualSpec', which is 'noncomputable'
-/
#guard_msgs in
def runTheSpecification (a b : ByteArray) : Bool := Crypto.Prim.timingSafeEqualSpec a b

/-- The specification's SHA-256, run: FIPS 180-4's "abc" example, by the
kernel. Not the zero model's digest. -/
theorem runTheSha256Specification :
    Crypto.Prim.sha256Spec Crypto.Sha256.exampleAbc =
      ⟨#[0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
        0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
        0xf2, 0x00, 0x15, 0xad]⟩ :=
  Crypto.Sha256.examplesSpec.satisfies.1

/-! ## SHA-256: one interface, several backends

**The specification and the interface link no OpenSSL.** `Crypto.Fips180_4`
(the definition) and `Crypto.Sha256` (the `Backend` interface, the pure
backend, `Prim.sha256Spec`, `Prim.Digest`) reach none of this package's
modules whose C names a foreign symbol, nor `Lean` — so a Worker's module
hashes with them, and protocol code written against them links on either
host. -/

/-- info: run-time import closure of Crypto.Sha256 clear of [CryptoOpenssl.Hmac,
 CryptoOpenssl.Aead,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 Crypto.Hkdf,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 CryptoOpenssl.Sealed,
 Crypto.Prim,
 CryptoOpenssl.Sha256.Openssl,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.Sha256 : CryptoOpenssl.Hmac CryptoOpenssl.Aead CryptoOpenssl.Rsa CryptoOpenssl.RsaSign
  CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign Crypto.Hkdf CryptoOpenssl.Token Crypto.MacKey CryptoOpenssl.Sealed Crypto.Prim
  CryptoOpenssl.Sha256.Openssl Lean

/-! **What rests on what.** The definition and the pure backend rest on
Lean's own axioms only (`UInt32` arithmetic's proofs in core). The native
backend rests on exactly `sha256_standard`. The kernel-decided `Spec`s rest on
nothing of this project's. -/

/-- info: 'Crypto.Sha256.examplesSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sha256.examplesSpec
/-- info: 'Crypto.Sha256.backendSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sha256.backendSpec
/-- info: 'Crypto.Sha256.notSha256_skipsPadding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sha256.notSha256_skipsPadding
/-- info: 'Crypto.Sha256.Backend.eq_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sha256.Backend.eq_pure
/-- info: 'Crypto.Sha256.hash_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sha256.hash_eq
/-- info: 'Crypto.Sha256.Backend.openssl' depends on axioms: [propext, Quot.sound, Crypto.Prim.Openssl.sha256_standard] -/
#guard_msgs in
#print axioms Crypto.Sha256.Backend.openssl
/-- info: 'Crypto.Prim.specModel_lawful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.specModel_lawful
/-- info: 'Crypto.Prim.standard_hmac_rfc2104' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.standard_hmac_rfc2104
/-- info: 'Crypto.Prim.Answers.backend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.Answers.backend

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Crypto.Rs256.verifySpec', which is 'noncomputable'
-/
#guard_msgs in
def runTheRs256Specification (k : Crypto.Rs256.PublicKey) (m s : ByteArray) : Bool :=
  Crypto.Rs256.verifySpec k m s

/-! ## A Worker reads a cookie: `Crypto.Sealed.Prim`

`Sealed.openBy` is the sealed-token reader over any crypto host. It links no
OpenSSL; at every correct host it IS the specification's reader
(`openBy_correct`, no project axiom: correctness is its hypothesis); and at the
native host it is `SealKey.openAt` (`openBy_native`, relative to the native
axioms — the regression pin for a cookie guard moved onto the effect). -/

/-- info: run-time import closure of Crypto.Sealed.Prim clear of [CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 Crypto.Hkdf,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 CryptoOpenssl.Prim.Openssl,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.Sealed.Prim : CryptoOpenssl.Aead.Openssl CryptoOpenssl.Rsa CryptoOpenssl.Es256
  CryptoOpenssl.Hmac Crypto.Hkdf CryptoOpenssl.Token Crypto.MacKey CryptoOpenssl.Prim.Openssl Lean

/-- info: 'Crypto.Sealed.openBy_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Sealed.openBy_correct

/-- info: 'Crypto.Prim.Openssl.openBy_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.standard_lawful,
 Crypto.Prim.Openssl.aesGcm_standard,
 Crypto.Prim.Openssl.constantTimeEq_standard,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.hmacSha256_standard,
 Crypto.Prim.Openssl.rs256Verify_standard,
 Crypto.Prim.Openssl.sha256_standard] -/
#guard_msgs in
#print axioms Crypto.Prim.Openssl.openBy_native

/-! ## HMAC-SHA256 and key derivation over the specification

**The HMAC interface, HKDF and the three key types link no OpenSSL.**
`Crypto.Hkdf` was once HKDF at OpenSSL's `HMAC()`, so `MacKey`,
`SealKey` and `RootKey` — whose provenance fields name it — were bound to
OpenSSL by their meaning, and every session type with them (a session key
reaching `Crypto.hmacSha256` through `Crypto.SealKey` and
`Crypto.Hkdf.expand`). Now a key's field states the specification's HKDF, and
deriving one runs on the host's backend. -/

/-- info: run-time import closure of Crypto.HmacSha256 clear of [CryptoOpenssl.Hmac,
 CryptoOpenssl.Aead,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 Crypto.Hkdf,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 CryptoOpenssl.Sealed,
 Crypto.Prim,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.HmacSha256.Openssl,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.HmacSha256 : CryptoOpenssl.Hmac CryptoOpenssl.Aead CryptoOpenssl.Rsa CryptoOpenssl.Es256
  Crypto.Hkdf CryptoOpenssl.Token Crypto.MacKey CryptoOpenssl.Sealed Crypto.Prim CryptoOpenssl.Sha256.Openssl
  CryptoOpenssl.HmacSha256.Openssl Lean

/-- info: run-time import closure of Crypto.SealKey clear of [CryptoOpenssl.Hmac,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Token,
 CryptoOpenssl.Sealed,
 CryptoOpenssl.Prim.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.HmacSha256.Openssl,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.SealKey : CryptoOpenssl.Hmac CryptoOpenssl.Aead.Openssl
  CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Token CryptoOpenssl.Sealed CryptoOpenssl.Prim.Openssl CryptoOpenssl.Sha256.Openssl
  CryptoOpenssl.HmacSha256.Openssl Lean

/-! **What rests on what.** The interface, the pure backend, the `Spec`s and
HKDF's agreement with its specification rest on Lean's own axioms only; the
native backend on exactly `hmacSha256_standard`. -/

/-- info: 'Crypto.HmacSha256.examplesSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.examplesSpec
/-- info: 'Crypto.HmacSha256.notHmac_truncatesLongKey' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.notHmac_truncatesLongKey
/-- info: 'Crypto.HmacSha256.Backend.eq_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.Backend.eq_pure
/-- info: 'Crypto.HmacSha256.Backend.openssl' depends on axioms: [propext, Quot.sound, Crypto.Prim.Openssl.hmacSha256_standard] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.Backend.openssl
/-- info: 'Crypto.Hkdf.expand_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Hkdf.expand_eq
/-- info: 'Crypto.RootKey.deriveSeal_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.RootKey.deriveSeal_bytes
/-- info: 'Crypto.HmacSha256.blockKey_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.blockKey_example

/-! ## The SECRET side: `HmacSha256.SecretBackend`

**The pure definition has no mint.** `SecretBackend`'s constructor is private
to `Crypto.HmacSha256.Secret`; its one application is the private `ofHost`;
`ofHost`'s callers are the host modules, and this pin lists them. A new caller
— a second host, or a library module that writes `import all
Crypto.HmacSha256.Secret` to declare the pure definition a secret backend —
adds a line, and the build stops until it is reviewed. (`ofHost` is private to
a `module`, so the pin runs `#uses`' analysis on its actual name, as for
`ofIkm` above.) -/

/--
info: mints of Crypto.HmacSha256.SecretBackend (constructor private to Crypto.HmacSha256.Secret):
  Crypto.HmacSha256.SecretBackend.ofHost (private)
-/
#guard_msgs in
#mints Crypto.HmacSha256.SecretBackend

/--
info: uses of Crypto.HmacSha256.SecretBackend.ofHost (private) (declarations whose value applies it; theorems excluded):
  Crypto.HmacSha256.SecretBackend.openssl  [CryptoOpenssl.HmacSha256.Openssl]
-/
#guard_msgs in
run_cmd do
  Formality.ModuleView.refuseInModule "#uses" Formality.Mints.hiddenInModule
  let env ← Lean.getEnv
  let c := Lean.mkPrivateNameCore `Crypto.HmacSha256.Secret `Crypto.HmacSha256.SecretBackend.ofHost
  unless env.contains c do throwError "no private constant {c}"
  Lean.logInfo (String.intercalate "\n" (Formality.Mints.describeUses env c).toList)

/-! **The class links nothing**: a Worker's module may name `[SecretBackend]`
(it links the key types) and still has no instance to give it. -/

/-- info: run-time import closure of Crypto.HmacSha256.Secret clear of [CryptoOpenssl.Hmac,
 CryptoOpenssl.Aead,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 Crypto.Hkdf,
 Crypto.MacKey,
 Crypto.Prim,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.HmacSha256.Openssl,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.HmacSha256.Secret : CryptoOpenssl.Hmac CryptoOpenssl.Aead CryptoOpenssl.Rsa
  CryptoOpenssl.Es256 Crypto.Hkdf Crypto.MacKey Crypto.Prim CryptoOpenssl.Sha256.Openssl
  CryptoOpenssl.HmacSha256.Openssl Lean

/-! **What rests on what.** The rule and its counterexample rest on Lean's own
axioms; the native secret backend on exactly OpenSSL's HMAC being RFC 2104's. -/

/-- info: 'Crypto.HmacSha256.secretSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.secretSpec
/-- info: 'Crypto.HmacSha256.hmacSha256Spec_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.hmacSha256Spec_blocks
/-- info: 'Crypto.HmacSha256.SecretBackend.openssl' depends on axioms: [propext,
 Quot.sound,
 Crypto.Prim.Openssl.hmacSha256_standard] -/
#guard_msgs in
#print axioms Crypto.HmacSha256.SecretBackend.openssl

/-! ## Signing as an interface

**The interface links nothing.** `Crypto.Sign` — `Rs256.Signed`,
`Es256.Signed`, the two `Signer` structures — reaches none of this package's
modules whose C names a foreign symbol: a Worker's module names signers and
signatures, never a backend. -/

/-- info: run-time import closure of Crypto.Sign clear of [CryptoOpenssl.Hmac,
 CryptoOpenssl.Aead,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 Crypto.Hkdf,
 CryptoOpenssl.Token,
 Crypto.MacKey,
 CryptoOpenssl.Sealed,
 Crypto.Prim,
 Lean] -/
#guard_msgs in
#forbid_runtime_imports from Crypto.Sign : CryptoOpenssl.Hmac CryptoOpenssl.Aead CryptoOpenssl.Rsa CryptoOpenssl.RsaSign
  CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign Crypto.Hkdf CryptoOpenssl.Token Crypto.MacKey CryptoOpenssl.Sealed Crypto.Prim Lean

/-! **What rests on what.** The native signers' proofs rest on the
VERIFIERS' axioms — `rs256Verify_standard`, `es256Verify_standard` — and on
nothing about OpenSSL's signer: signing added no axiom. The size law rests on
`standard_lawful` (RFC 8017 §8.2.2 step 1). The effect's signers rest on
nothing of this project's: their proofs are whatever the host's answer
carries (the canonical form's proof uses Lean's own axioms). -/

/-- info: 'Crypto.rs256SignFor' depends on axioms: [Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Crypto.rs256SignFor
/-- info: 'Crypto.Rs256.Signer.openssl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Crypto.Rs256.Signer.openssl
/-- info: 'Crypto.Es256.Signer.openssl' depends on axioms: [propext, Crypto.Prim.Openssl.es256Verify_standard] -/
#guard_msgs in
#print axioms Crypto.Es256.Signer.openssl
/-- info: 'Crypto.Rs256.Signed.size' depends on axioms: [propext, Classical.choice, Quot.sound, Crypto.Prim.standard_lawful] -/
#guard_msgs in
#print axioms Crypto.Rs256.Signed.size
/-- info: 'Crypto.Rs256.Signer.prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Rs256.Signer.prim
/-- info: 'Crypto.Prim.Answers.sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Prim.Answers.sign
