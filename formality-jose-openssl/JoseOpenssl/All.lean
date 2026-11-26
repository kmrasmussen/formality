-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import JoseOpenssl
import Jose.Rfc.Rfc7515.Sign
import JoseOpenssl.Rfc.Rfc7515.SignOpenssl
import Jose.Rfc.Rfc7515.Prim
import Mints
import ImportGuard
import Rfc8259.ValueGrammar
import Jose.Rfc.Rfc7515.SignLeanJson
-- The JWK Set against the `Lean.Json` document it replaced, at build time.
import Jose.LeanJson

/-!
# `Jose.All` — the package's audits, and the gate's census root

Plain on purpose: `#mints`, `#forbid_imports` and the `#guard_msgs` forgery
refuse or read only the exported summary inside a `module`, and
`Jose` is a module. This file imports the whole package — `Jose` and the
producer's module `Jose.Rfc.Rfc7515.Sign`, which `Jose` deliberately does not
import — so `#mints` sees every declaration that could build a `VerifiedJwt`
and the census counts the signer's theorems.
-/

/-! ## The layering, as a build-time fact

JOSE is below every protocol that carries a JWT: nothing here may import
OAuth, OIDC or the sign-in glue. -/

/-- info: import closure clear of [Oauth, Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oauth Oidc Auth

/-! ## `VerifiedJwt`'s mint set, pinned

Here, in the package root, because `#mints` sees exactly what its file
imports. The only declaration that builds a `VerifiedJwt` is `Jose.verifyBy`:
RFC 7515 §5.2's check with the signature primitive's evaluator an argument
whose answers carry their proof (`SigVerdict`). A `by constructor` forgery or an
`extends VerifiedJwt` anywhere in the package adds a line and fails the build. -/

/--
info: mints of Jose.VerifiedJwt (constructor private to Jose.Rfc.Rfc7515.Core):
  Jose.verifyBy
-/
#guard_msgs in
#mints Jose.VerifiedJwt

/-! **Who mints through it.** `verifyBy` is public on purpose — a `SigCheck`
cannot answer a wrong verdict, so calling it is running the check — but each
*host* that evaluates the primitive is a reviewed fact: OpenSSL's
(`Jose.verify`, `Jose.Rfc.Rfc7515.Openssl`) and the theorems about the `Id`
path are the first; the crypto effect's is the second:
`verifyByPrim`, `verifyBy` at `primCheck`, whose verdicts are a crypto host's
verdict-typed operations (`Crypto.Prim.Op.rs256Verify`/`es256Verify`). -/

/--
info: uses of Jose.verifyBy (declarations whose value applies it; theorems excluded):
  Jose.verify  [JoseOpenssl.Rfc.Rfc7515.Openssl]
  Jose.verifyByPrim  [Jose.Rfc.Rfc7515.Prim]
-/
#guard_msgs in
#uses Jose.verifyBy

/-! **What the mint returns, in every monad.** The mint's body
stays `@[no_expose]` and the list above unchanged; what is exported is its
equation up to the outcome: `verifyBy check` performs `verifyCompactBy
check`'s effects and returns the one `CompactVerdict` — for every monad
(`verifyBy_eq_bind`, no monad law needed) and every check. They rest on no
axiom about any host: the host's trust is in the verdicts, not here.
`verify_verdict` is about the native path, so it lists OpenSSL's two. Seen
failing: J48 (`tool/mutations.sh`), a mint that ignores the verdict and
refuses every token. -/

/-- info: 'Jose.verifyBy_eq_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.verifyBy_eq_bind

/-- info: 'Jose.verifyBy_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.verifyBy_eq_map

/-- info: 'Jose.verifyBy_map_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.verifyBy_map_claims

/-- info: 'Jose.verifyByPrim_eq_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.verifyByPrim_eq_bind

/-- info: 'Jose.verify_verdict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Jose.verify_verdict

/-! ## What a Worker can link: the certificate without the native mint

The certificate (`Jose.Rfc.Rfc7515.Core`) and a thumbprint's type
(`Jose.Rfc.Rfc7638.Core`) reach neither the half of this package that evaluates
an OpenSSL primitive (`Jose.Rfc.Rfc7515.Openssl`) nor OpenSSL's SHA-256
backend (`Crypto.Sha256.Openssl`), nor OpenSSL's SHA-256/HMAC (`Crypto.Hmac`), signing, randomness, tokens,
AEAD, TLS or SQLite. Seen failing before passing (`tool/mutations.sh` J44:
`Jose.Rfc.Rfc7638.Core` importing `Crypto.Hmac` again). -/

/--
info: run-time import closure of Jose.Rfc.Rfc7515.Core clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_runtime_imports from Jose.Rfc.Rfc7515.Core : JoseOpenssl.Rfc.Rfc7515.Openssl
  CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign Crypto.Random
  CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite

/--
info: run-time import closure of Jose.Rfc.Rfc7638.Core clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_runtime_imports from Jose.Rfc.Rfc7638.Core : JoseOpenssl.Rfc.Rfc7515.Openssl
  CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign Crypto.Random
  CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite

/-! **The producer links no OpenSSL.** `Jose.Rfc.Rfc7515.Sign` imports neither
`Crypto.RsaSign` nor `Crypto.Es256Sign` — its `SigningKey` holds no OpenSSL key
type — and not the native verifier: building a JWS names no OpenSSL in its
type. The producer signs through formality-crypto's interface (`Crypto.Sign`),
the backend chosen by whoever builds the key, so a Worker's module can mint an
access token. -/

/--
info: run-time import closure of Jose.Rfc.Rfc7515.Sign clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 Crypto.Prim,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_runtime_imports from Jose.Rfc.Rfc7515.Sign : JoseOpenssl.Rfc.Rfc7515.Openssl
  CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Hmac CryptoOpenssl.Rsa CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign
  Crypto.Prim Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite

/-! **The thumbprint links no OpenSSL.** `VerificationKey.thumbprint` is SHA-256
by the host's `Crypto.Sha256.Backend` — not `Crypto.sha256`, which is OpenSSL —
so the module that computes it reaches no OpenSSL binding: not the SHA-256
backend (`Crypto.Sha256.Openssl`), not the module of the externs
(`Crypto.Hmac`), not the `Crypto.Prim` adapter, and a binding transaction above
cannot reach OpenSSL through it. Seen failing:
J47 (`tool/mutations.sh`), the thumbprint module importing
`Crypto.Sha256.Openssl` to call OpenSSL directly. -/

/--
info: run-time import closure of Jose.Rfc.Rfc7638 clear of [CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Prim.Openssl]
-/
#guard_msgs in
#forbid_runtime_imports from Jose.Rfc.Rfc7638 : CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Hmac CryptoOpenssl.Prim.Openssl

/-! **The certificate reaches no OpenSSL.** `VerificationKey.verify` is stated
over formality-crypto's **specification constants**, which sit beside their key
types in modules that link nothing (`Crypto.Rs256.verifySpec` in
`Crypto.RsaKey`, `Crypto.Es256.verifySpec` in `Crypto.Es256Key`; the signature
encodings in `Crypto.Es256Sig`, out of the `Crypto.Es256` prefix) — not over
`Crypto.rs256Verify` / `Crypto.Es256.verifyRaw`, which are declared beside their
`@[extern]`s. OpenSSL evaluates the specification in
`Jose.Rfc.Rfc7518.Openssl` (`verifyOpenssl`, `verifyOpenssl_eq`), relative to
the two named axioms below. The pin is positive. Seen failing: J46
(`tool/mutations.sh`), the specification module importing `Crypto.Rsa` again,
restores the refusal. -/

/-- info: run-time import closure of Jose.Rfc.Rfc7515.Core clear of [CryptoOpenssl.Rsa, CryptoOpenssl.Es256] -/
#guard_msgs in
#forbid_runtime_imports from Jose.Rfc.Rfc7515.Core : CryptoOpenssl.Rsa CryptoOpenssl.Es256

/-! **The effect path links no OpenSSL either.** `Jose.Rfc.Rfc7515.Prim`
(`primCheck`, `verifyByPrim`) adds only formality-crypto's interface
(`Crypto.Prim.Core`, which holds the AEAD's types) to the certificate's
closure. -/

/--
info: run-time import closure of Jose.Rfc.Rfc7515.Prim clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 JoseOpenssl.Rfc.Rfc7518.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 CryptoOpenssl.Token,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_runtime_imports from Jose.Rfc.Rfc7515.Prim : JoseOpenssl.Rfc.Rfc7515.Openssl
  JoseOpenssl.Rfc.Rfc7518.Openssl CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac
  CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl CryptoOpenssl.Token Tls SQLite

/-! ## The forgery the type refuses

Every route to a `VerifiedJwt` that does not run the check — here the
`constructor` route that `private mk ::` alone does not stop — arrives at the
`certified` obligation, for a token nobody checked. -/

/--
error: unsolved goals
case certified
jwks : Jose.JwkSet
token : String
h : Jose.JoseHeader
c : Jose.JsonValue
⊢ Jose.verifyCompact jwks token = Except.ok (h, c)
-/
#guard_msgs in
example (jwks : Jose.JwkSet) (token : String) (h : Jose.JoseHeader) (c : Jose.JsonValue) :
    Jose.VerifiedJwt jwks := by
  constructor
  case token => exact token
  case header => exact h
  case claims => exact c

/-!
## The JSON grammar of every JOSE object this package reads (JOSE rung T7)

`Jose.Json.parse` is `Rfc8259.JsonValue.parse` (`Jose.Json.parse_eq`) —
formality-rfc8259's parser of the stack's one JSON value, whose grammar theorems
are stated of it directly (the hub, since 2026-11-11) — so they are this
reader's. (The member-list view, `ListJson.parse`, is the same parser —
`JsonValue.parse_eq_listJson`.) Stated here at the JOSE
boundary, and carried through to the two readers that take untrusted JSON:
`parseJwt` (a JWS's header and claims set, RFC 7515 / 7519) and `parseJwks`
(a JWK Set and the JWKs in it, RFC 7517).

| clause | theorem |
|---|---|
| RFC 7515 §3, RFC 7517 §4 / §5, RFC 7519 §3 — whitespace "before or after any JSON values or structural characters" is accepted | `Json.parse_ok_iff` (`→`: complete for `Grammar.JsonText`, whose `Structural` puts `ws` on both sides of every structural character), `Json.parse_ws_around` |
| RFC 7515 §10.12 — "any JSON inputs not conforming to the JSON-text syntax … MUST be rejected in their entirety" | `Json.parse_sound`, `parseJwt_grammatical`, `parseJwks_grammatical` |
| RFC 7515 §10.12 — a JWS whose JSON has trailing characters is invalid | the same: a `JSON-text` is `ws value ws`, nothing after |
| RFC 7515 §10.13 — characters outside the BMP "preserved and compared correctly" | `Json.parse_string` with `Grammar.utf16Pair_range` / `utf16Pair_injective` |

Here, in the plain census root, because formality-parse's grammar files
(`Rfc8259/Sound.lean`, `Complete.lean`, `Grammar.lean`) are plain and a module
cannot import them; every other file of this package is a module (the
manifest declares it `full`). When formality-parse converts those files,
this section moves to a module of its own.
-/

namespace Jose.Json

open Rfc8259 (ListJson defaultMaxDepth)
open Rfc8259.Grammar

/-- **The JOSE reader's language, exactly**: `Json.parse s` returns a value if
and only if the characters of `s` form an RFC 8259 `JSON-text` under the §9
limits (nesting at most 512, exponents below 1000, `\uXXXX` escapes that name
Unicode scalar values). Whitespace exactly where §2 allows it, nothing that is
not JSON, nothing after the text. -/
theorem parse_ok_iff (s : String) :
    (∃ v, parse s = some v) ↔ JsonText within defaultMaxDepth s.toList := by
  rw [← Rfc8259.JsonValue.parse_ok_iff, parse_eq]
  constructor
  · rintro ⟨v, hv⟩
    cases h : Rfc8259.JsonValue.parse s with
    | ok w => exact ⟨w, rfl⟩
    | error e => rw [h] at hv; cases hv
  · rintro ⟨w, hw⟩
    exact ⟨_, by rw [hw]; rfl⟩

/-- **RFC 7515 §10.12 — non-conforming JSON is rejected in its entirety**:
whatever `Json.parse` accepts is a `JSON-text`, the whole of it. -/
theorem parse_sound {s : String} {v : JsonValue} (h : parse s = some v) :
    JsonText within defaultMaxDepth s.toList :=
  (parse_ok_iff s).mp ⟨v, h⟩

/-- … and of RFC 8259's own grammar (the limits only remove texts). -/
theorem parse_grammatical {s : String} {v : JsonValue} (h : parse s = some v) :
    Grammatical s.toList :=
  within_sub_rfc (parse_sound h)

/-- **RFC 7515 §3 / RFC 7517 §4, §5 / RFC 7519 §3 — whitespace is accepted**:
every `JSON-text`, whitespace wherever the grammar has `ws`, parses. -/
theorem parse_complete (s : String) (h : JsonText within defaultMaxDepth s.toList) :
    ∃ v, parse s = some v :=
  (parse_ok_iff s).mpr h

/-- Whitespace added around a JSON text changes nothing about whether it
parses. -/
theorem parse_ws_around {w₁ w₂ t : Text} (h₁ : Ws w₁) (h₂ : Ws w₂)
    (ht : JsonText within defaultMaxDepth t) :
    ∃ v, parse (String.ofList (w₁ ++ t ++ w₂)) = some v := by
  obtain ⟨_, hv⟩ := Rfc8259.JsonValue.parse_ws_around h₁ h₂ ht
  exact ⟨_, by rw [parse_eq, hv]; rfl⟩

/-- **RFC 7515 §10.13 — a string reads as the characters it denotes**: a raw
non-BMP character as itself, a `\uD8xx\uDCxx` pair as the one supplementary
character RFC 2781 §2.2 decodes it to. -/
theorem parse_string {t : Text} {cs : List Char} (h : StringDenotes t cs) :
    parse (String.ofList t) = some (.str (String.ofList cs)) := by
  rw [parse_eq, show defaultMaxDepth = 511 + 1 from rfl, Rfc8259.JsonValue.parse_string h 511]
  rfl

/-- The member names `Json.parse` hands a JOSE reader are the ones in the
document, repeats and order included: formality-parse's member list. -/
theorem parse_names {s : String} {v : JsonValue} (h : parse s = some v) :
    ∃ w, ListJson.parse s = .ok w ∧ v.names = w.names := by
  rw [parse_eq, Rfc8259.JsonValue.parse_eq_listJson] at h
  cases hw : ListJson.parse s with
  | ok w =>
    rw [hw] at h
    simp only [Except.map, Except.toOption, Option.some.injEq] at h
    exact ⟨w, rfl, by rw [← h, ListJson.names_toValue]⟩
  | error e => rw [hw] at h; cases h

/-- Trailing characters after an object, refused (RFC 7515 §10.12's own
example), on the reader that runs. -/
theorem trailing_refused : parse "{\"tag\":\"value\"}ABCD" = none := by
  rw [parse_eq]; kernel_decide

end Jose.Json

namespace Jose.Theory

open Rfc8259 (defaultMaxDepth)
open Rfc8259.Grammar

/-- `parseSegments` read the header and the claims set with `Json.parse`. -/
theorem parseSegments_json {t : String} {hv pv : JsonValue} {si sg : ByteArray}
    (h : parseSegments t = .ok (hv, pv, si, sg)) :
    ∃ hStr pStr, Json.parse hStr = some hv ∧ Json.parse pStr = some pv := by
  unfold parseSegments at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, -, -⟩ := h
       exact ⟨_, _, by assumption, by assumption⟩)

/-- **RFC 7515 §10.12 / RFC 7519 §3, for the JWS reader**: a token
`parseJwt` accepts has a header and a claims set that are each, decoded, a
whole RFC 8259 `JSON-text` — nothing outside the grammar, nothing trailing —
and they are the objects the JOSE readers then read. -/
theorem parseJwt_grammatical {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt) :
    ∃ hStr pStr, Json.parse hStr = some jwt.header.raw ∧ Json.parse pStr = some jwt.payloadJson ∧
      JsonText within defaultMaxDepth hStr.toList ∧ JsonText within defaultMaxDepth pStr.toList := by
  obtain ⟨hv, pv, hs, hh, hc⟩ := parseJwt_ok h
  obtain ⟨hStr, pStr, h1, h2⟩ := parseSegments_json hs
  obtain ⟨-, -, hr, -⟩ := readHeader_ok hh
  obtain ⟨he, -⟩ := readClaims_ok hc
  rw [hr, he]
  exact ⟨hStr, pStr, h1, h2, Json.parse_sound h1, Json.parse_sound h2⟩

/-- **RFC 7517 §4 / §5, for the JWK Set reader**: a document `parseJwks`
accepts is a whole RFC 8259 `JSON-text` — so is every JWK in it, which is a
value inside that text. -/
theorem parseJwks_grammatical {doc : String} {s : JwkSet} (h : parseJwks doc = .ok s) :
    JsonText within defaultMaxDepth doc.toList := by
  obtain ⟨json, ⟨hj, -⟩, -⟩ := parseJwks_ok h
  exact Json.parse_sound hj

end Jose.Theory

/-! ## T5: the time window — the axiom audit, and the parser on real spellings

`#print axioms` here, in the plain root, rather than in `Jose.Theory.Time`:
inside a `module` it reads only the exported summary. Each must be
`propext`/`Classical.choice`/`Quot.sound` at most. -/

#print axioms Jose.Theory.Time.asNumericDate?_nat
#print axioms Jose.Theory.Time.check_ok_iff
#print axioms Jose.Theory.Time.check_window
#print axioms Jose.Theory.Time.check_window_exact
#print axioms Jose.Theory.Time.check_exp_absent
#print axioms Jose.Theory.Time.check_exp_required
#print axioms Jose.Theory.Time.check_mono
#print axioms Jose.Theory.Time.check_eq_of_rounded
#print axioms Jose.Theory.Time.checkTime_window
#print axioms Jose.Theory.Time.checkTime_exp_required
#print axioms Jose.Theory.Time.checkTime_congr
#print axioms Jose.Theory.Time.nbfSpec
#print axioms Jose.Theory.Time.expRoundingSpec

-- A fractional NumericDate (RFC 7519 §2) reads exactly, through the proved
-- parser; an exponent form reads as the integer it denotes; a string does not
-- read at all.
#guard (Jose.Json.parse "1300819380.5" >>= Jose.JsonValue.asNumericDate?) == some ⟨13008193805, 1⟩
#guard (Jose.Json.parse "1E3" >>= Jose.JsonValue.asNumericDate?) == some ⟨1000, 0⟩
#guard (Jose.Json.parse "1e-1" >>= Jose.JsonValue.asNumericDate?) == some ⟨1, 1⟩
#guard Jose.JsonValue.asNumericDate? (.str "1300819380") == none
#guard (Jose.NumericDate.mk 105 1).floor == 10 && (Jose.NumericDate.mk 105 1).ceil == 11
#guard (Jose.NumericDate.mk (-5) 1).floor == -1 && (Jose.NumericDate.mk (-5) 1).ceil == 0

/-! ## Signing (`Jose.Rfc.Rfc7515.Sign`): the axiom audit

The producer's certificate is a field (`Jose.Signature.verifies`), earned by
running the verifier on the signature before releasing it (inside
formality-crypto's signing interface, on every backend) — so the theorems
about every `Jws` rest on no assumption about OpenSSL's *signer*. Pinned, so
that an axiom added for convenience (an `opensslSigns : verify (sign k m)`)
shows up here as a changed message rather than silently. Lean's three
standard axioms only: they come with the types involved (`ByteArray`,
`String`, the key structures' proof fields), not with the argument.

**Except the two about `Jose.verify`** (`verify_accepts`, `verify_published`),
which name OpenSSL's two *verifier* axioms: they
are statements about the native minting path, whose verdict is OpenSSL's,
and the specification they relate it to is no longer OpenSSL itself. Never
the signer: `Jose.Jws.verifies` and the `checkSignature`/`verifyCompact`
theorems, stated over the specification, still rest on nothing. The DPoP
header-key theorems below list the same two, for the same reason
(`verifyWithHeaderJwk` evaluates with OpenSSL). -/

/-- info: 'Jose.Jws.verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.verifies

/-- info: 'Jose.Jws.alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.alg

/-- info: 'Jose.Jws.readHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.readHeader

/-- info: 'Jose.Jws.checkSignature_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.checkSignature_accepts

/-- info: 'Jose.Jws.checkSignature_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.checkSignature_published

/-- info: 'Jose.parseJwt_compactOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.parseJwt_compactOf

/-- info: 'Jose.Jws.readsBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.readsBack

/-- info: 'Jose.Jws.verifyCompact_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.verifyCompact_accepts

/-- info: 'Jose.Jws.verify_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Jose.Jws.verify_accepts

/-- info: 'Jose.Jws.verify_published' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Jose.Jws.verify_published

/-- info: 'Jose.SigningKey.publicJwk_toVerifierKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.SigningKey.publicJwk_toVerifierKey

/-! The host-generic builder rests on nothing of this project's: whatever
backend signs, the proof is the signer's answer. -/

/-- info: 'Jose.signCompactBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.signCompactBy

/-- info: 'Jose.es256_raw_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.es256_raw_verifies

/-- info: 'Jose.headerAlgSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.headerAlgSpec

/-! ## Publishing ES256 keys (RFC 7518 §6.2.1): the axiom audit

An EC key in a published JWK Set is read back through
`Crypto.Es256.PublicKey.ofPoint?`, which *decides* `P256.OnCurve` rather than
asking OpenSSL — so neither the round trip nor the coordinate rule names
`Crypto.Es256.OpenSsl.pointCheck_iff`. Pinned, because the alternative
constructor (`ofCoords?`, the one `Crypto.Es256.generate` uses) would bring
that axiom into every theorem here if a proof ever reached for it. -/

/-- info: 'Jose.Theory.PublicJwk.parseJwk_reads_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.PublicJwk.parseJwk_reads_back

/-- info: 'Jose.Theory.PublicJwk.reads_back_ec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.PublicJwk.reads_back_ec

/-- info: 'Jose.Theory.coordinateSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.coordinateSpec

/-! ## RFC 7519 §2 (StringOrURI) and the reader's segments: the axiom audit -/

/-- info: 'Jose.StringOrUri.ofString?_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.StringOrUri.ofString?_isSome_iff

/-- info: 'Jose.Theory.stringOrUriSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.stringOrUriSpec

/-- info: 'Jose.Theory.compactSegments_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.compactSegments_three

/-! ## The header's own key and the JWK thumbprint (RFC 7515 §4.1.3, RFC 7638)

What a DPoP proof rests on at the JOSE layer. The thumbprint's hash is
OpenSSL's SHA-256, a value the theorems never assume anything of: they are
about its *input*. -/

/-- info: 'Jose.Theory.HeaderJwk.verifyWithHeaderJwk_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Jose.Theory.HeaderJwk.verifyWithHeaderJwk_ok_iff

/-- info: 'Jose.Theory.HeaderJwk.symmetricAlgSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.rs256Verify_standard] -/
#guard_msgs in
#print axioms Jose.Theory.HeaderJwk.symmetricAlgSpec

/-- info: 'Jose.Theory.Thumbprint.canonicalJson_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.Thumbprint.canonicalJson_perm

/-- info: 'Jose.Theory.Thumbprint.canonicalJson_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.Thumbprint.canonicalJson_ok_iff

/-- info: 'Jose.Theory.Thumbprint.canonicalJson_thumbprintMembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.Thumbprint.canonicalJson_thumbprintMembers

/-- info: 'Jose.Theory.Thumbprint.thumbprint_value_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.Thumbprint.thumbprint_value_congr

/-- info: 'Jose.Theory.Thumbprint.canonicalSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Theory.Thumbprint.canonicalSpec
