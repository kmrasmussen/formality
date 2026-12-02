-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core
-- `JwtClaims`: the payload, as the value the relying party reads back
-- (2026-11-23) — and the bytes-spec `ClaimsSet` the byte entry point checks.
public import Jose.Rfc.Rfc7519.Claims
public import Jose.Theory.Read
public import Crypto.Sign
import Rfc8259.ValueRoundTrip
public import Spec
import Parse.Bytes.Utf8
-- `toUTF8_of_fromUTF8?` reduces `String.fromUTF8`, a Lean core body: visible to
-- this file only.
import all Init.Data.String.Defs
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
import Rfc8259.ValueFastEq
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Jose.Json
import all Jose.Rfc.Rfc7519
import all Jose.Rfc.Rfc7518
import all Jose.Rfc.Rfc7517
import all Jose.Rfc.Rfc7515.Core

#lean_free_at_runtime

public section

/-!
# JWS signing (RFC 7515 §5.1, §7.1) — the producer's half, algorithm-indexed

`Jose.Rfc7515` is the verifier: it checks a signature under the algorithm
**the key** is bound to (`VerificationKey`, one constructor per algorithm),
and the header may only name that algorithm, never choose it (RFC 8725 §3.1).
This module is the symmetric fact for the producer: **a JWS's header names the
algorithm of the key that signed it, by construction.**

## The defect it removes

Until 2026-11-10 every producer in the tree assembled its own compact JWS:
it wrote `"alg"` into a header from one constant (`OidcOp.idTokenAlg`, or a
literal `"RS256"` in an authorization server's access tokens) and signed with a
primitive it called directly (`Crypto.rs256Sign`). Nothing tied the two. An
OP that switched its header constant to `ES256` while still calling the RSA
primitive would publish tokens every relying party refuses, and nothing in
the build noticed: an OpenID Provider's mutation P2 was caught only
incidentally, by Discovery's "RS256 MUST be included".

## The design

* **`SigningKey M a`** — a signer **indexed by the algorithm it
  implements**: `.rs256 (s : Crypto.Rs256.Signer M) : SigningKey M .rs256`,
  `.es256 (s : Crypto.Es256.Signer M) : SigningKey M .es256`. The constructor
  is the algorithm, as for `VerificationKey`; there is no `alg` field. Since
  2026-11-14 the key is formality-crypto's **signing interface**
  (`Crypto.Sign`), not OpenSSL's key material: `M` is the host's monad, and
  the host chooses the backend where the key is built —
  `.rs256 (.openssl k)` natively, `.rs256 (.prim ask p pub)` through the
  crypto effect (a Worker's WebCrypto). This module names no backend.
* **`SigningKey.verificationKey`** — the key a verifier holds for it, the
  constructor's counterpart (`verificationKey_alg`: its algorithm is the
  index). For RS256 it is the *canonical* public key, the one a relying party
  reads back from our published JWK (`publicJwk_toVerifierKey`).
* **`Signature k m`** — bytes **together with the proof that they verify**
  over `m` under `k.verificationKey`. `SigningKey.sign` returns one: the
  signer's answer is a `Crypto.Rs256.Signed`/`Crypto.Es256.Signed`, which
  carries the proof that the specification's verifier accepts it, and the
  proof becomes `VerificationKey.verify`'s (for ES256, through the `R ‖ S`
  encoding, `Sig.Raw.parse_bytes`). Every backend earns that proof by running
  its verifier before release (`Crypto.Sign`): **no new axiom.**
* **`Jws k`** — a signed JWS. Its protected header is computed from the
  index (`JwsHeader.value a`), and its signature field has type
  `Signature k (signingInput a header payload)`. So for every value of the
  type, the header's `alg` is `a.wire` (`Jws.alg`, read by the relying
  party's own `readHeader`: `Jws.readHeader`), and the signature verifies
  under the signer's verification key over exactly the bytes the compact
  serialization carries (`Jws.verifies`). `signCompact` is its builder.

## Why the self-check, and not an axiom

(Since 2026-11-14 the self-check is the signing interface's, in
formality-crypto, on every backend; the reasoning is unchanged.)

"`verify pub m (sign k m) = true`" is the property every caller wants, and
for OpenSSL it is a fact outside Lean's logic. The obvious encoding is an
axiom, as `Crypto.Aead.Raw.opensslLawful` is for AEAD. It is not needed here,
because verification is cheap and is the very function a relying party runs:
checking the signature before releasing it makes the property a **field**,
with nothing assumed. What is given up is only *liveness* — `sign` can throw
where the axiom would have promised a signature — and that failure is closed
(no token leaves), covered by the suites (`josetest`'s sign-then-verify,
`cryptotest`'s differential against the `openssl` CLI).

It is also the standard fault-attack countermeasure: a faulty RSA-CRT
signature leaks a factor of the modulus (Boneh, DeMillo, Lipton 1997, "On
the importance of checking cryptographic protocols for faults"), and the
defence is to verify before releasing. OpenSSL's RSA already re-checks its
CRT result internally (`rsa_ossl_mod_exp`), so for RS256 ours is defence in
depth; for ES256 it is the only check. The cost is one verification per
signature: microseconds against an RSA signing operation's millisecond.

## What the relying party reads back: a theorem

RFC 7519 §7.1: "The JWT MUST conform to either the [JWS] or [JWE]
specification", and "all steps specified in [JWS] for creating a JWS MUST be
followed". The statement that says so of *our* output is a round trip
through the relying party's own reader: **every `Jws k`'s compact
serialization is read by `parseJwt` to the signer's algorithm, our `kid` and
`typ`, our signing input, our signature and the claims our payload's bytes
read as** (`Jws.readsBack`), so **`Jose.verify` accepts it** under any key set
holding the signer's key (`Jws.verify_accepts`). Two halves, both proved:

* **What is read** (`parseJwt_compactOf`): the token is three dot-free
  base64url segments (`Rfc4648.base64urlUnpadded_no_dot`), the reader splits
  it back into exactly those three (`Jose.Theory.compactSegments_three`, from
  core's `String.toList_split_intercalate`), and the signing input, the
  signature and the payload bytes it then reads are ours
  (`Rfc4648.decode_encodeString`).
* **That it is read** (`parseJwt_compactOf_ok`, hence `Jws.headerReadsBack`):
  the header text — `JwsHeader.value a` printed by formality-rfc8259's
  Lean-free printer — is read by the relying party's JSON reader as exactly
  that value (`JwsHeader.json_parse_text`, from formality-rfc8259's
  `JsonValue.parse_print`: every printed value reads back as itself), so
  `readHeader` reads `alg`, `kid`, `typ`
  and the whole header back. What remains is one hypothesis on the caller's
  bytes — the payload is a JWT Claims Set — and one fact about the host's
  answer: the signature is not empty (an `@[extern]` signer cannot be
  reasoned about; RS256 and ES256 signatures never are).

Since 2026-11-23 the payload's hypothesis is **a type**:
`Jws` holds a `JwtClaims` (`Jose.Rfc.Rfc7519.Claims`) — the claims set, its
text, and the proof the relying party's reader read it as that object — not
bytes beside a predicate about them. A caller with a typed claims set builds
through `signClaimsBy`, whose refusal type has no "not a claims set" branch;
a caller with bytes goes through `signCompactBy`, which reads them into a
`JwtClaims` (`ofPayload?`) once and signs that. So the relying party reads
back the *value* the signer held (`Jws.readsBackClaims`), and "is this a
claims set" is decided where the bytes enter, never in the builder.

Until 2026-11-11 the header half was a field `headerReadsBack` that
`signCompact` earned by running `parseJwt` on the token it had built — the one
unproved link in "every JWS we sign verifies" — because the header went
through `Lean.Json`'s printer (`printD ∘ toLean`) and the member-list
reader's completeness was not stated. The printed bytes are
unchanged: `JwsHeader.members` is in sorted order (`alg`, `kid`, `typ`), the
order `Lean.Json.mkObj` wrote — proved for every header in
`Jose.Rfc.Rfc7515.SignLeanJson` (`JwsHeader.text_eq_printD`, the one module of
this package that names `Lean.Json`, kept out of every run-time path), and
compared by `josetest` on every header shape.

## The import fact

This module imports `Crypto.Sign` — the interface, no backend — and
`Jose.Rfc.Rfc7515.Core`, not the native verifier: it links no OpenSSL, so a
Worker's module can build a JWS (pinned in `Jose.All`). The two theorems about
the native mint `Jose.verify` (`Jws.verify_accepts`, `Jws.verify_published`)
are in `Jose.Rfc.Rfc7515.SignOpenssl`. `Jose` (the relying party's root) does
**not** import this module, so a relying party that verifies JWTs never has a
signer in scope. `Jose.All` imports it for the census and the audits.
-/

/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

* **Spelling** — `JwsHeader.opt`, `members`, `value`, `text`,
  `base64urlSegment`, `segments`, `signingInput`, `compactOf`, and `Jws`'s
  `protectedHeader`, `input`, `compact`: the token we write, byte for byte;
  the relying party's read-back (`parseJwt_compactOf_ok`) is stated over it.
* **The key's public half** — `SigningKey.alg`, `verificationKey`,
  `rsaPublic`, `publicJwk`: projections, no algorithm; a publisher proves its
  document is its key's.
* **Specifications** — `ClaimsSet`, `HeaderReadsBack`, `NamesSigner` (Props);
  `ClaimsSignError` (the typed builder's refusal, which has no payload case).
* **Derived decidable equality.**
* **Hidden** — the signing procedures (`signer`, `signature`, `sign`,
  `signClaimsBy`, `signClaims`, `signCompactBy`, `signCompact`), the
  `JwtClaims` constructors (through their laws: `ofPayload?_isSome_iff`,
  `claimsSet`), `claimsSet?` (through its `Decidable` instance's law), the
  Spec's counter. -/

namespace Jose

universe u

variable {a : Alg} {M : Type → Type u}

/-! ## Signing keys, indexed by their algorithm -/

/-- **A signing key: a signer bound to the one algorithm it signs with**
(RFC 8725 §3.1, the producer's side). The index is the algorithm; there is no
field that could disagree with the signer. The signer is formality-crypto's
interface (`Crypto.Sign`), answering in the host's monad `M`; its private half
lives with the host that built it. -/
inductive SigningKey (M : Type → Type u) : Alg → Type u where
  /-- RSASSA-PKCS1-v1_5 / SHA-256 (RFC 7518 §3.3) under an RSA key. -/
  | rs256 (s : Crypto.Rs256.Signer M) : SigningKey M .rs256
  /-- ECDSA P-256 / SHA-256 (RFC 7518 §3.4) under a P-256 key. -/
  | es256 (s : Crypto.Es256.Signer M) : SigningKey M .es256

/-- The algorithm a signing key implements: its index, as a value. -/
@[expose] def SigningKey.alg (_ : SigningKey M a) : Alg := a

/-- **The key a verifier holds for this signing key**: the signer's public
half. RS256: canonical by the signer's contract (`Crypto.Rs256.Signer.canonical`)
— the octets `PublicJwk.members` publishes and our reader reads back, so this
is the key a relying party of ours will verify with
(`publicJwk_toVerifierKey`). ES256: the public point. -/
@[expose] def SigningKey.verificationKey : SigningKey M a → VerificationKey
  | .rs256 s => .rs256 s.publicKey
  | .es256 s => .es256 s.publicKey

/-- **A signing key's verifier is bound to the signer's algorithm.** -/
theorem SigningKey.verificationKey_alg (k : SigningKey M a) : k.verificationKey.alg = a := by
  cases k <;> rfl

/-- The RSA public half of an RS256 signing key. Indexed, so it cannot be
asked of an ES256 key. -/
@[expose] def SigningKey.rsaPublic : SigningKey M .rs256 → Crypto.Rs256.PublicKey
  | .rs256 s => s.publicKey

/-- **The JWK a signing key publishes** (RFC 7517), under `kid` — for either
algorithm: RS256's RSA public half (RFC 7518 §6.3.1), ES256's P-256 point
(§6.2.1, the point OpenSSL generated and checked). The published key is the
public half as the signer holds it; `PublicJwk.toVerifierKey` canonicalises,
and that is the signer's `verificationKey` (`publicJwk_toVerifierKey`). -/
@[expose] def SigningKey.publicJwk : SigningKey M a → String → PublicJwk
  | .rs256 s, kid => { kid, key := .rs256 s.publicKey }
  | .es256 s, kid => { kid, key := .es256 s.publicKey }

/-- The published key is bound to the signer's algorithm: its `alg` member is
the index. -/
theorem SigningKey.publicJwk_alg (k : SigningKey M a) (kid : String) :
    (k.publicJwk kid).key.alg = a := by
  cases k <;> rfl

/-- **What we publish is what our relying party will verify with**: the
verifier key read from the published JWK is the signing key's own
`verificationKey` — for RS256 and ES256 alike. -/
theorem SigningKey.publicJwk_toVerifierKey (k : SigningKey M a) (kid : String) :
    (k.publicJwk kid).toVerifierKey = { kid := some kid, key := k.verificationKey } := by
  cases k with
  | rs256 s =>
    show ({ kid := some kid, key := .rs256 s.publicKey.canonical } : Jwk) = _
    rw [s.canonical]; rfl
  | es256 s => rfl

/-- What the key's signer answers over `m`: a `Crypto.Rs256.Signed` or
`Crypto.Es256.Signed` under the key's public half. -/
abbrev SigningKey.signedBy : SigningKey M a → ByteArray → Type
  | .rs256 s, m => Crypto.Rs256.Signed s.publicKey m
  | .es256 s, m => Crypto.Es256.Signed s.publicKey m

/-- The host's answer to "sign `m`", from the key's signer. -/
def SigningKey.signer : (k : SigningKey M a) → (m : ByteArray) → M (Option (k.signedBy m))
  | .rs256 s, m => s.sign m
  | .es256 s, m => s.sign m

/-! ## Signatures that carry their verification -/

/-- **A signature by `k` over `signingInput`, with the proof that it
verifies** under `k.verificationKey` — the very `VerificationKey.verify` a
relying party runs. For ES256 the bytes are RFC 7518 §3.4's 64-octet
`R ‖ S`, not DER.

The constructor is public on purpose: the guarantee is the field, and any
bytes that verify under the key are a signature by it. A proof of
`verifies` exists only for bytes the opaque verifier was run on (it is an
`@[extern]` the kernel cannot evaluate). -/
structure Signature (k : SigningKey M a) (signingInput : ByteArray) where
  bytes : ByteArray
  verifies : k.verificationKey.verify signingInput bytes = true

/-- **An ES256 signature's `R ‖ S` octets verify under its point** — the
specification's verdict on the value, carried through RFC 7518 §3.4's exact
encoding (`Sig.Raw.parse_bytes`). No axiom. -/
theorem es256_raw_verifies {pub : Crypto.Es256.PublicKey} {m : ByteArray}
    (x : Crypto.Es256.Signed pub m) : (VerificationKey.es256 pub).verify m x.raw.bytes = true := by
  simp only [VerificationKey.verify, Crypto.Es256.Sig.Raw.parse_bytes, Crypto.Es256.Signed.raw]
  exact x.valid

/-- **The signer's answer as a JWS signature.** RS256: the octets RFC 7518 §3.3
signs; ES256: RFC 7518 §3.4's 64-octet `R ‖ S`. The proof is the signer's,
restated over `VerificationKey.verify`. -/
def SigningKey.signature : (k : SigningKey M a) → (m : ByteArray) →
    k.signedBy m → Signature k m
  | .rs256 _, _, x => ⟨x.bytes, x.valid⟩
  | .es256 _, _, x => ⟨x.raw.bytes, es256_raw_verifies x⟩

/-- **Sign `m` under `k`, returning a signature proved to verify** under
`k.verificationKey` — or `none`, the host's refusal (closed: no token is
built). The signer is the host's (`Crypto.Sign`); whichever backend it is, its
answer carries the specification's verdict, so nothing here depends on it. -/
def SigningKey.sign [Functor M] (k : SigningKey M a) (m : ByteArray) : M (Option (Signature k m)) :=
  (fun r => r.map (k.signature m)) <$> k.signer m

/-! ## The protected header: `alg` is the index -/

/-- **The JOSE header parameters a producer chooses** (RFC 7515 §4.1). `alg`
is not among them: it is the signing key's index, written by `members`.
`typ` (§4.1.9; `JWT`, `at+jwt`, `dpop+jwt`), `kid` (§4.1.4) and `jwk`
(§4.1.3) are the parameters the producers of this tree use; one more is a
new field, so that no header name is ever a string a caller supplies (and
none can be written twice).

**`jwk` is a `PublicJwk`**, the type with no field that can hold private
material: RFC 9449 §4.2's "It MUST NOT contain a private key" is
unrepresentable in what we write, not a check on it
(`Jose.Theory.PublicJwk.passes_own_parser` is the receiving rule agreeing).
§4.1.3's other requirement — the key "corresponds to the key used to
digitally sign the JWS" — is NOT carried by this type: a header may name
any public key. The producer that embeds a key (formality-oauth's DPoP
proof, `Oauth.DPoP.proofHeader`) builds it from the signer and proves the
correspondence there. Added 2026-11-29 for DPoP proofs (RFC 9449 §4.2,
W5); `none` for every token minted before, whose bytes are unchanged
(`Jose.JwsHeader.text_eq_printD`). -/
structure JwsHeader where
  typ : Option String := none
  kid : Option String := none
  jwk : Option PublicJwk := none
  deriving @[expose] DecidableEq

instance : Inhabited JwsHeader := ⟨{}⟩

/-- An optional member: present iff the value is. -/
@[expose] def JwsHeader.opt (name : String) : Option String → List (String × JsonValue)
  | none => []
  | some v => [(name, .str v)]

/-- The optional `jwk` member: the public key as `PublicJwk.toJsonValue`
writes it into a JWK Set — one rendering for both. -/
@[expose] def JwsHeader.optJwk : Option PublicJwk → List (String × JsonValue)
  | none => []
  | some j => [("jwk", j.toJsonValue)]

/-- **The protected header's members, for a key of algorithm `a`**: `alg` is
`a.wire` — the algorithm of the key, never a separate value. In the order
`alg`, `jwk`, `kid`, `typ`: the names' sorted order, which is the order the
`Lean.Json` printer wrote them in until 2026-11-11 (`Lean.Json.mkObj` sorts),
so the bytes of every token without a `jwk` are what they were
(`Jose.JwsHeader.text_eq_printD`; `josetest` compares). -/
@[expose] def JwsHeader.members (a : Alg) (h : JwsHeader) : List (String × JsonValue) :=
  ("alg", .str a.wire) :: (JwsHeader.optJwk h.jwk ++ JwsHeader.opt "kid" h.kid ++ JwsHeader.opt "typ" h.typ)

/-- The protected header as this package's JSON value. -/
@[expose] def JwsHeader.value (a : Alg) (h : JwsHeader) : JsonValue := .obj (h.members a)

/-- The header's names: `alg`, then `jwk`, `kid` and `typ` if present. -/
theorem JwsHeader.names_value (a : Alg) (h : JwsHeader) :
    (h.value a).names = "alg" :: ((h.jwk.map fun _ => "jwk").toList ++
      (h.kid.map fun _ => "kid").toList ++ (h.typ.map fun _ => "typ").toList) := by
  cases ht : h.typ <;> cases hk : h.kid <;> cases hj : h.jwk <;>
    simp [JwsHeader.value, JwsHeader.members, JwsHeader.opt, JwsHeader.optJwk,
      Rfc8259.JsonValue.names_obj, ht, hk, hj]

/-- **No header member is written twice** (RFC 7515 §4: names MUST be
unique — the relying party refuses a header that repeats one,
`parseJwt_header_distinct`). -/
theorem JwsHeader.names_nodup (a : Alg) (h : JwsHeader) : (h.value a).names.Nodup := by
  rw [JwsHeader.names_value]
  cases h.typ <;> cases h.kid <;> cases h.jwk <;> simp

/-- A published key's JSON value names each member once and nests nothing:
its members are strings, under `publicMemberNames` (distinct; the same fact
as `Jose.Theory.publicMemberNames_nodup`, decided here per key type so this
module does not import the theory). -/
theorem PublicJwk.deepDistinct_toJsonValue (j : PublicJwk) : j.toJsonValue.DeepDistinct := by
  obtain ⟨kid, key⟩ := j
  cases key <;>
    simp [PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
      VerificationKey.kty, VerificationKey.alg]

/-- **Every object in a header we write names each member once** — the rule
`readHeader` applies since 2026-11-19 (`DeepDistinct`, I-JSON; see
`Jose.Json`). Its members are `alg`, `jwk`, `kid` and `typ`, written once
each; `alg`, `kid` and `typ` are strings, and `jwk` is a published key,
whose own members are distinct (`PublicJwk.deepDistinct_toJsonValue`). -/
theorem JwsHeader.deepDistinct_value (a : Alg) (h : JwsHeader) : (h.value a).DeepDistinct := by
  obtain ⟨typ, kid, jwk⟩ := h
  cases typ <;> cases kid <;> cases jwk <;>
    simp [JwsHeader.value, JwsHeader.members, JwsHeader.opt, JwsHeader.optJwk,
      PublicJwk.deepDistinct_toJsonValue]

/-- **The relying party's header reader reads what we write**: `alg` is the
key's algorithm, `kid` and `typ` are the header's, no duplicate (at any
depth), no `crit`, every value but `jwk` a string. `readHeader` is the
function `parseJwt` runs on a decoded header. -/
theorem JwsHeader.readHeader_value (a : Alg) (h : JwsHeader) :
    readHeader (h.value a) = .ok { alg := a.wire, kid := h.kid, typ := h.typ, raw := h.value a } := by
  have hd : (h.value a).DeepDistinct := JwsHeader.deepDistinct_value a h
  obtain ⟨typ, kid, jwk⟩ := h
  cases typ <;> cases kid <;> cases jwk <;>
    simp_all [readHeader, JwsHeader.value, JwsHeader.members, JwsHeader.opt, JwsHeader.optJwk,
      Rfc8259.JsonValue.names_obj, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, readKid, bind, Except.bind, pure, Except.pure]

/-- The header's `alg` member, as a lookup: the key's algorithm. -/
theorem JwsHeader.lookup_alg (a : Alg) (h : JwsHeader) :
    (h.value a).lookup "alg" = some (.str a.wire) := by
  simp [JwsHeader.value, JwsHeader.members, JsonValue.lookup, JsonValue.lookup.go]

/-! ## The header as printed, and as read back

The header is printed by formality-rfc8259's Lean-free printer
(`Rfc8259.JsonValue.print`) from `JwsHeader.value` itself — since
2026-11-11 `Jose.JsonValue` is formality-rfc8259's value, so the
header the relying party reads and the header the printer writes are one
value, not two built side by side (`JwsHeader.wire`, deleted). That the text
reads back as that value is formality-rfc8259's round trip,
`Rfc8259.JsonValue.parse_print`, for every value: no hypothesis on the
header's contents (until 2026-11-11 it was `parse_print_numFree`, through the
member-list reader, with a conversion back). -/

/-- The header nests one deep, so the printer (whose budget is 512) prints it. -/
theorem JwsHeader.print_isSome (a : Alg) (h : JwsHeader) :
    (Rfc8259.JsonValue.print (h.value a)).isSome := by
  apply Rfc8259.JsonValue.print_isSome_of_depth_le
  obtain ⟨typ, kid, jwk⟩ := h
  cases typ <;> cases kid <;> (cases jwk; rotate_left; rename_i j; obtain ⟨jkid, key⟩ := j; cases key) <;>
    simp [JwsHeader.value, JwsHeader.members, JwsHeader.opt, JwsHeader.optJwk,
      PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
      Rfc8259.JsonValue.depth, Rfc8259.JsonValue.depthMembers, Rfc8259.defaultMaxDepth]

/-- **The protected header's text** (RFC 7515 §5.1 step 1): `value`, printed. -/
@[expose] def JwsHeader.text (a : Alg) (h : JwsHeader) : String :=
  (Rfc8259.JsonValue.print (h.value a)).get (h.print_isSome a)

theorem JwsHeader.print_value (a : Alg) (h : JwsHeader) :
    Rfc8259.JsonValue.print (h.value a) = some (h.text a) :=
  (Option.some_get _).symm

/-- **The relying party's JSON reader reads the header text back as exactly
the header** — every member, in order, for every algorithm, `kid` and `typ`
-/
theorem JwsHeader.json_parse_text (a : Alg) (h : JwsHeader) :
    Json.parse (h.text a) = some (h.value a) := by
  rw [Json.parse_eq, Rfc8259.JsonValue.parse_print (h.print_value a)]
  rfl

/-! ## The compact serialization (RFC 7515 §7.1) -/

/-- BASE64URL (RFC 7515 §2): unpadded base64url. -/
@[expose] def base64urlSegment (b : ByteArray) : String := Rfc4648.encodeString .base64urlUnpadded b

/-- The first two segments, `BASE64URL(UTF8(JWS Protected Header)) || '.' ||
BASE64URL(JWS Payload)` (RFC 7515 §5.1 steps 2–5, §7.1), for the header a key
of algorithm `a` writes. The header is printed by formality-rfc8259's
printer (`JwsHeader.text`). -/
@[expose] def segments (a : Alg) (h : JwsHeader) (payload : ByteArray) : String :=
  base64urlSegment (h.text a).toUTF8 ++ "." ++ base64urlSegment payload

/-- **The JWS Signing Input** (RFC 7515 §5.1 step 5): the ASCII bytes of
`segments`. -/
@[expose] def signingInput (a : Alg) (h : JwsHeader) (payload : ByteArray) : ByteArray :=
  (segments a h payload).toUTF8

/-- No `.` in a segment: unpadded base64url's alphabet is `A–Z a–z 0–9 - _`
(RFC 4648 §5), so the three segments of a compact serialization are where
its two dots say. -/
theorem base64urlSegment_no_dot (b : ByteArray) : '.' ∉ (base64urlSegment b).toList :=
  Rfc4648.base64urlUnpadded_no_dot (Rfc4648.decode_encodeString _ b)

/-- **The JWS Compact Serialization** (RFC 7515 §7.1) of a header written for
a key of algorithm `a`, a payload and signature octets:
`BASE64URL(UTF8(JWS Protected Header)) || '.' || BASE64URL(JWS Payload) ||
'.' || BASE64URL(JWS Signature)`. -/
@[expose] def compactOf (a : Alg) (h : JwsHeader) (payload sig : ByteArray) : String :=
  segments a h payload ++ "." ++ base64urlSegment sig

/-- **What the relying party's reader takes from a compact serialization —
for every header, payload and signature**: the signing input it verifies
over is the one `signingInput` makes, the signature is ours, and the claims
set is what our payload's bytes read as (UTF-8, then `Json.parse`). Stated of
`parseJwt` itself, the function `Jose.verify` runs. -/
theorem parseJwt_compactOf {a : Alg} {h : JwsHeader} {payload sig : ByteArray}
    {jwt : UnverifiedJwt} (hp : parseJwt (compactOf a h payload sig) = .ok jwt) :
    jwt.signingInput = signingInput a h payload ∧ jwt.signature = sig ∧
      ∃ str, String.fromUTF8? payload = some str ∧ Json.parse str = some jwt.payloadJson := by
  obtain ⟨hv, pv, hs, -, hc⟩ := Theory.parseJwt_ok hp
  have hsplit : compactSegments (compactOf a h payload sig)
      = [base64urlSegment (h.text a).toUTF8,
         base64urlSegment payload, base64urlSegment sig] :=
    Theory.compactSegments_three (base64urlSegment_no_dot _) (base64urlSegment_no_dot _)
      (base64urlSegment_no_dot _)
  obtain ⟨hsi, hsig, pb, pStr, hpb, hu, hj⟩ := Theory.parseSegments_three hsplit hs
  simp only [base64urlSegment, Rfc4648.decode_encodeString, Option.some.injEq] at hsig hpb
  subst hsig hpb
  obtain ⟨rfl, -⟩ := Theory.readClaims_ok hc
  exact ⟨hsi, rfl, pStr, hu, hj⟩

/-- What the relying party reads from a token: `parseJwt` accepts it, and the
header it reads names `a`, our `kid` and our `typ`. -/
@[expose] def HeaderReadsBack (a : Alg) (h : JwsHeader) (token : String) : Prop :=
  ∃ jwt, parseJwt token = .ok jwt ∧
    jwt.header.alg = a.wire ∧ jwt.header.kid = h.kid ∧ jwt.header.typ = h.typ

/-- No base64url segment of nonempty octets is empty
(`Rfc4648.encodeString_eq_empty_iff`). -/
theorem base64urlSegment_isEmpty {b : ByteArray} (hb : 0 < b.size) :
    (base64urlSegment b).isEmpty = false := by
  cases he : (base64urlSegment b).isEmpty with
  | false => rfl
  | true =>
    have h0 := (Rfc4648.encodeString_eq_empty_iff _ b).mp (String.isEmpty_iff.mp he)
    subst h0; exact absurd hb (by decide)

/-- A text the JSON reader accepts is not empty, so neither are its bytes. -/
theorem toUTF8_size_pos_of_parse {s : String} {v : JsonValue} (h : Json.parse s = some v) :
    0 < s.toUTF8.size := by
  rw [Json.parse_eq] at h
  cases hp : Rfc8259.JsonValue.parse s with
  | ok _ => exact Rfc8259.JsonValue.Fast.toUTF8_size_pos_of_parse_ok hp
  | error _ => rw [hp] at h; cases h

/-- **What `parseJwt` reads from a compact serialization we write — for every
algorithm, header, typed claims set and signature**: exactly our header
(`raw` is `h.value a`, every member, in order), **the claims value we signed**
(`payloadJson` is `c.val`, not merely "some object the bytes read as"), our
signing input and our signature. With `parseJwt_compactOf` (what is read, *if*
it is read) this is the existence half: it is read. The signature's
nonemptiness is the one hypothesis; nothing about the header or the payload is
assumed (until 2026-11-11 the header was a run-time check in `signCompact`,
and until 2026-11-23 so was the payload, `ClaimsSet`). -/
theorem parseJwt_compactOf_claims {a : Alg} (h : JwsHeader) {c : JwtClaims} {sig : ByteArray}
    (hs : 0 < sig.size) :
    parseJwt (compactOf a h c.toPayload sig) = .ok
      { header := { alg := a.wire, kid := h.kid, typ := h.typ, raw := h.value a },
        payloadJson := c.val, signingInput := signingInput a h c.toPayload, signature := sig } := by
  have hu : String.fromUTF8? c.toPayload = some c.text := c.toPayload_reads
  have hj : Json.parse c.text = some (.obj c.members) := c.parses
  have hsplit : compactSegments (compactOf a h c.toPayload sig)
      = [base64urlSegment (h.text a).toUTF8, base64urlSegment c.toPayload, base64urlSegment sig] :=
    Theory.compactSegments_three (base64urlSegment_no_dot _) (base64urlSegment_no_dot _)
      (base64urlSegment_no_dot _)
  have hpay : 0 < c.toPayload.size := by
    have := toUTF8_size_pos_of_parse hj
    rwa [toUTF8_of_fromUTF8? hu] at this
  have hseg := Theory.parseSegments_of hsplit
    (base64urlSegment_isEmpty (toUTF8_size_pos_of_parse (h.json_parse_text a)))
    (base64urlSegment_isEmpty hpay) (base64urlSegment_isEmpty hs)
    (Rfc4648.decode_encodeString _ _) (Rfc4648.decode_encodeString _ _)
    (Rfc4648.decode_encodeString _ _) (Parse.fromUTF8?_toUTF8 _) hu
    (h.json_parse_text a) hj
  have hrc : readClaims (.obj c.members) = .ok (.obj c.members) := by
    simp [readClaims, dite_eq_left c.deepDistinct, pure, Except.pure]
  unfold parseJwt
  rw [hseg]
  simp only [bind, Except.bind]
  rw [show JsonValue.obj (JwsHeader.members a h) = h.value a from rfl,
    JwsHeader.readHeader_value, hrc]
  rfl

/-- **What `parseJwt` reads from a compact serialization we write — for every
payload that is a claims set, in bytes**: the corollary of
`parseJwt_compactOf_claims` through the typed reader's exactness. Until
2026-11-23 this was the theorem, with the payload's half proved from the
hypothesis; now the hypothesis becomes the value (`ofPayload?`) and the value
is what is signed. -/
theorem parseJwt_compactOf_ok {a : Alg} (h : JwsHeader) {payload sig : ByteArray}
    (hc : ClaimsSet payload) (hs : 0 < sig.size) :
    ∃ f, parseJwt (compactOf a h payload sig) = .ok
      { header := { alg := a.wire, kid := h.kid, typ := h.typ, raw := h.value a },
        payloadJson := .obj f, signingInput := signingInput a h payload, signature := sig } := by
  obtain ⟨str, f, hu, hj, hd⟩ := hc
  have hsome : (JwtClaims.ofPayload? payload).isSome :=
    (JwtClaims.ofPayload?_isSome_iff payload).mpr ⟨str, f, hu, hj, hd⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hsome
  have hp : c.toPayload = payload := JwtClaims.ofPayload?_toPayload hc'
  have hread := parseJwt_compactOf_claims (a := a) h (c := c) hs
  rw [hp] at hread
  exact ⟨c.members, by rw [JwtClaims.val_eq c] at hread; exact hread⟩

/-- **The header reads back, as a theorem**: for every header, every claims-set
payload and every nonempty signature. -/
theorem headerReadsBack_of {a : Alg} (h : JwsHeader) {payload sig : ByteArray}
    (hc : ClaimsSet payload) (hs : 0 < sig.size) :
    HeaderReadsBack a h (compactOf a h payload sig) := by
  obtain ⟨f, hp⟩ := parseJwt_compactOf_ok (a := a) h hc hs
  exact ⟨_, hp, rfl, rfl, rfl⟩

/-- **A JWS signed by `k`.** The protected header is *computed* from the
key's index (`JwsHeader.value a`) — there is no field holding a header value
or an `alg` — the signature is a `Signature k` over exactly the signing
input that header and the payload make, and the payload is a **`JwtClaims`**:
the claims set as a value, with its text and the proof the relying party's
reader read it as that object. So every fact below holds of every value of
the type, however it was obtained: in particular the relying party's
`parseJwt` reads the compact serialization back with our header
(`Jws.headerReadsBack`) and our claims value (`Jws.readsBackClaims`).

Since 2026-11-23 the payload is this one field rather than
bytes beside a `ClaimsSet` proof. The JWS Payload bytes are `claims.toPayload`
(`Jws.payload`), the text the claims set was read from, so a caller that
hands the byte entry point non-canonical JSON signs those bytes still
(`JwtClaims.ofPayload?_toPayload`) — nothing is re-printed. -/
structure Jws (k : SigningKey M a) where
  /-- The parameters the producer chose (`typ`, `kid`). -/
  header : JwsHeader
  /-- The claims set: the JWT Claims Set the payload is (RFC 7519 §4), as the
  relying party's reader read it from its text. -/
  claims : JwtClaims
  /-- …signed by `k` over the signing input, with its verification. -/
  signature : Signature k (signingInput a header claims.toPayload)
  /-- …and not empty — an empty third segment is refused by every reader
  (RFC 7515 §7.2 step 1's three nonempty parts). Checked by `signClaimsBy`
  (RS256 and ES256 signatures are never empty: `Crypto.Rs256.Signed.size`
  says an RS256 one has the modulus' length, and ES256's `R ‖ S` is 64
  octets — so the check never fires; making it a theorem would bring the
  crypto effect's laws into this module's closure for no behaviour). -/
  signature_nonempty : 0 < signature.bytes.size

namespace Jws

variable {k : SigningKey M a}

/-- The JWS Payload (RFC 7515 §5.1 step 3): the claims set's text, as bytes
— the bytes the signature covers, never a re-print. -/
@[expose] def payload (j : Jws k) : ByteArray := j.claims.toPayload

/-- **Every `Jws`'s payload is a claims set** — by type since 2026-11-23 (it
was the run-time check `signCompact` made until then): the payload's
read-back is `JwtClaims.claimsSet`, a theorem about the value. -/
theorem claimsSet (j : Jws k) : ClaimsSet j.payload := j.claims.claimsSet

/-- The JWS Protected Header, as written. -/
@[expose] def protectedHeader (j : Jws k) : JsonValue := j.header.value a

/-- This JWS's signing input. -/
@[expose] def input (j : Jws k) : ByteArray := signingInput a j.header j.payload

/-- **The JWS Compact Serialization** (RFC 7515 §7.1): the two segments the
signature covers, `.`, the signature in base64url. -/
@[expose] def compact (j : Jws k) : String := compactOf a j.header j.payload j.signature.bytes

/-- **The header's `alg` is the signer's index** — for every JWS signed by a
key of algorithm `a`. -/
theorem alg (j : Jws k) : j.protectedHeader.lookup "alg" = some (.str a.wire) :=
  JwsHeader.lookup_alg a j.header

/-- …and so is the `alg` of the key that verifies it. -/
theorem alg_eq_key (j : Jws k) :
    j.protectedHeader.lookup "alg" = some (.str k.verificationKey.alg.wire) := by
  rw [SigningKey.verificationKey_alg]; exact j.alg

/-- **The relying party's header reader reads the signer's algorithm** from
every JWS's protected header. -/
theorem readHeader (j : Jws k) :
    Jose.readHeader j.protectedHeader
      = .ok { alg := a.wire, kid := j.header.kid, typ := j.header.typ, raw := j.protectedHeader } :=
  JwsHeader.readHeader_value a j.header

/-- **The signature verifies under the signer's verification key**, over the
signing input the compact serialization carries, with the verifier a relying
party runs (`VerificationKey.verify`, dispatching on the key). No axiom: the
field. -/
theorem verifies (j : Jws k) : k.verificationKey.verify j.input j.signature.bytes = true :=
  j.signature.verifies

/-- The compact serialization is the signing input's text, `.`, the signature. -/
theorem compact_eq (j : Jws k) :
    j.compact = segments a j.header j.payload ++ "." ++ base64urlSegment j.signature.bytes := rfl

/-- The signing input is the bytes of the compact serialization's first two
segments — the text before its last `.`. -/
theorem input_eq (j : Jws k) : j.input = (segments a j.header j.payload).toUTF8 := rfl

/-- The third segment decodes to the signature (RFC 4648 §5, unpadded). -/
theorem decode_signature (j : Jws k) :
    Rfc4648.decode .base64urlUnpadded (base64urlSegment j.signature.bytes) = some j.signature.bytes :=
  Rfc4648.decode_encodeString _ _

/-- **What a relying party reads back from a JWS we signed** — no longer a
hypothesis (until 2026-11-11 it was, and `checkSignature_accepts` took it as
one): `parseJwt` accepts the compact serialization; the header it reads names
the signer's algorithm, our `kid` and our `typ`; the signing input and the
signature are ours; the claims set is what our payload's bytes read as.
Since 2026-11-11 the header is also read back *whole*: `raw`, every member
in order (the printer is formality-parse's, which keeps the member list).
`Jws.readsBackClaims` states the payload half in the strong form the typed
claims value allows (`jwt.payloadJson = j.claims.val`); this record keeps the
byte-shaped statement, which is what a client of the bytes sees. -/
structure ReadsBack (j : Jws k) (jwt : UnverifiedJwt) : Prop where
  parsed : parseJwt j.compact = .ok jwt
  raw : jwt.header.raw = j.protectedHeader
  alg : jwt.header.alg = a.wire
  kid : jwt.header.kid = j.header.kid
  typ : jwt.header.typ = j.header.typ
  signingInput : jwt.signingInput = j.input
  signature : jwt.signature = j.signature.bytes
  payload : ∃ str, String.fromUTF8? j.payload = some str ∧ Json.parse str = some jwt.payloadJson

/-- **Every JWS we sign reads back — as the claims value it holds** (RFC 7519
§7.1, "the JWT MUST conform to … [JWS]", stated through the relying party's
own reader): `parseJwt` accepts the compact serialization, and the claims set
it reads from the payload **is** `j.claims.val`, not merely "some object the
payload's bytes happen to read as". Proved from the field `claims` (the
typed claims set: `parseJwt_compactOf_claims`, which it is read;
`parseJwt_compactOf`, what is read) and `signature_nonempty`. Until
2026-11-11 the header half was a field `signCompact` earned by running
`parseJwt`; until 2026-11-23 the payload's half was an existential over the
bytes. -/
theorem readsBackClaims (j : Jws k) :
    ∃ jwt, j.ReadsBack jwt ∧ jwt.payloadJson = j.claims.val := by
  have hp := parseJwt_compactOf_claims (a := a) j.header j.signature_nonempty (c := j.claims)
  obtain ⟨hsi, hsig, hpl⟩ := parseJwt_compactOf hp
  exact ⟨_, ⟨hp, rfl, rfl, rfl, rfl, hsi, hsig, hpl⟩, rfl⟩

/-- **Every JWS we sign reads back.** -/
theorem readsBack (j : Jws k) : ∃ jwt, j.ReadsBack jwt :=
  j.readsBackClaims.imp fun _ h => h.1

/-- **The relying party reads our header back** — for every JWS, a theorem
(the run-time check it replaces was `signCompact`'s only
unproved link in "every JWS we sign verifies"). -/
theorem headerReadsBack (j : Jws k) : HeaderReadsBack a j.header j.compact :=
  headerReadsBack_of (a := a) j.header (payload := j.payload) j.claims.claimsSet
    j.signature_nonempty

/-- The `kid` the relying party's reader takes from our header is the one we
wrote. -/
theorem protectedHeader_kid (j : Jws k) :
    (j.protectedHeader.lookup "kid" >>= JsonValue.asString?) = j.header.kid :=
  ((Theory.readHeader_ok j.readHeader).2.2.2.2.1).symm

/-- **The relying party's signature decision accepts every JWS we sign**, in
any JWK Set holding the signer's verification key under the header's `kid`.
The decision is `Jose.checkSignature`, the one `Jose.verify` runs; nothing
here is a model of it. -/
theorem checkSignature_accepts (j : Jws k) (jwks : JwkSet)
    (hk : ⟨j.header.kid, k.verificationKey⟩ ∈ jwks.keys) :
    ∃ jwt, j.ReadsBack jwt ∧ checkSignature jwt jwks = .ok () := by
  obtain ⟨jwt, hr⟩ := j.readsBack
  refine ⟨jwt, hr, ?_⟩
  have ha : Alg.ofWire? jwt.header.alg = some a := by rw [hr.alg]; exact Alg.ofWire?_wire a
  let jwk : Jwk := ⟨j.header.kid, k.verificationKey⟩
  have hsel : jwk ∈ selectKeys jwks jwt.header.kid := by
    rw [hr.kid]
    cases hkid : j.header.kid with
    | none => simpa [selectKeys, jwk, hkid] using hk
    | some x =>
      simp only [selectKeys]
      exact List.mem_filter.mpr ⟨by simpa [jwk, hkid] using hk, by simp [jwk, hkid]⟩
  have hbound : jwk ∈ keysFor a (selectKeys jwks jwt.header.kid) :=
    List.mem_filter.mpr ⟨hsel, by simp [jwk, Jwk.alg, SigningKey.verificationKey_alg]⟩
  have hv : jwk.key.verify jwt.signingInput jwt.signature = true := by
    rw [hr.signingInput, hr.signature]; exact j.verifies
  unfold checkSignature verifyWithKeys
  have hne : (selectKeys jwks jwt.header.kid).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, hsel⟩
  have hbne : (keysFor a (selectKeys jwks jwt.header.kid)).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, hbound⟩
  have hany : (keysFor a (selectKeys jwks jwt.header.kid)).any
      (fun k => k.key.verify jwt.signingInput jwt.signature) = true :=
    List.any_eq_true.mpr ⟨jwk, hbound, hv⟩
  simp [ha, hne, hbne, hany, pure, Except.pure]

/-- **The relying party's `verifyCompact` accepts every JWS we sign** — parse
and signature check, over the token string — returning the header it read and
the claims our payload's bytes read as. -/
theorem verifyCompact_accepts (j : Jws k) (jwks : JwkSet)
    (hk : ⟨j.header.kid, k.verificationKey⟩ ∈ jwks.keys) :
    ∃ jwt, j.ReadsBack jwt ∧ verifyCompact jwks j.compact = .ok (jwt.header, jwt.payloadJson) := by
  obtain ⟨jwt, hr, hc⟩ := j.checkSignature_accepts jwks hk
  refine ⟨jwt, hr, ?_⟩
  simp [verifyCompact, hr.parsed, hc, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- **The relying party accepts it under our published JWK Set** — for every
algorithm: the set `PublishedJwks` serves for `k.publicJwk kid`, and a JWS
whose header names that `kid`. (RS256 only until 2026-11-10, when
`PublicJwk` gained P-256 keys; given a read-back hypothesis until
2026-11-11.) -/
theorem checkSignature_published (k : SigningKey M a) (kid : String) (j : Jws k)
    (hkid : j.header.kid = some kid) :
    ∃ jwt, j.ReadsBack jwt ∧
      checkSignature jwt (PublishedJwks.mk [k.publicJwk kid]).toJwkSet = .ok () := by
  apply checkSignature_accepts j _
  simp [PublishedJwks.toJwkSet, SigningKey.publicJwk_toVerifierKey, hkid]

end Jws

/-- **Why `signCompactBy` refused.** Never carries key material or a
signature. The typed builder's refusals are `ClaimsSignError`'s — this type
adds exactly the one that is this entry point's: the bytes it was handed are
not a claims set (`JwtClaims.ofPayload?`). -/
inductive SignError where
  /-- The payload is not a JWT Claims Set (UTF-8, one JSON object, no member
  named twice at any depth): nothing was signed. Decided by
  `JwtClaims.ofPayload?` at this boundary, once (`ofPayload?_isSome_iff`). -/
  | notClaimsSet
  /-- The host refused to sign (it holds no such key, or its signature did not
  verify under the key's public half). -/
  | refused (alg : Alg)
  /-- The signature was empty. -/
  | empty
  deriving @[expose] DecidableEq, Repr

def SignError.toString : SignError → String
  | .notClaimsSet => "Jose.signCompact: the payload is not a JWT Claims Set (UTF-8, one JSON \
object, no member named twice at any depth); refused"
  | .refused a => s!"Jose.SigningKey.sign: the {a.wire} signature does not verify under the key's \
own public half; refused"
  | .empty => "Jose.signCompact: the signature is empty; refused"

instance : ToString SignError := ⟨SignError.toString⟩

/-- **Why a typed-claims build refused.** It has **no "not a claims set"
constructor**: `signClaimsBy` takes a `JwtClaims`, whose type *is* the
read-back the byte entry point used to check, so that defect has no
inhabitant here (`JwtClaims.claimsSet`). What is left is the host's answer
and the signature's emptiness. Never carries key material or a signature. -/
inductive ClaimsSignError where
  /-- The host refused to sign (it holds no such key, or its signature did not
  verify under the key's public half). -/
  | refused (alg : Alg)
  /-- The signature was empty. -/
  | empty
  deriving @[expose] DecidableEq, Repr

def ClaimsSignError.toString : ClaimsSignError → String
  | .refused a => s!"Jose.SigningKey.sign: the {a.wire} signature does not verify under the key's \
own public half; refused"
  | .empty => "Jose.signCompact: the signature is empty; refused"

instance : ToString ClaimsSignError := ⟨ClaimsSignError.toString⟩

/-- The typed refusal as the byte entry point's: only the host's answer and
emptiness (the payload case is the byte reader's, `JwtClaims.ofPayload?`). -/
@[expose] def ClaimsSignError.toSignError : ClaimsSignError → SignError
  | .refused a => .refused a
  | .empty => .empty

/-- **A JWS that is exactly `header` over `c`, signed by `k`** — a `Jws k`
with where it came from. A producer whose theorems are about the header and
claims it chose (a DPoP proof's: `Oauth.DPoP.Proof`) holds this, so "the
token I sent is the one I built" is the type, not a re-check. -/
abbrev JwsOf (k : SigningKey M a) (header : JwsHeader) (c : JwtClaims) :=
  { j : Jws k // j.header = header ∧ j.claims = c }

/-- **The builder, keeping provenance**: `signClaimsBy`'s one body, returning
the `JwsOf` the header and claims name. `signClaimsBy` is this, forgotten. -/
def signClaimsOfBy [Monad M] (k : SigningKey M a) (header : JwsHeader) (c : JwtClaims) :
    M (Except ClaimsSignError (JwsOf k header c)) := do
  match ← k.sign (signingInput a header c.toPayload) with
  | none => pure (.error (.refused a))
  | some signature =>
    if hs : 0 < signature.bytes.size then
      pure (.ok ⟨{ header, claims := c, signature, signature_nonempty := hs }, rfl, rfl⟩)
    else pure (.error .empty)

/-- **Sign a JWS over a typed claims set** (RFC 7515 §5.1) — the builder when
the caller holds its claims as a `JwtClaims`. The header's `alg` is `k`'s
index, the signing input is over `c.toPayload` (the claims set's own text,
byte for byte), and the result is a `Jws k` that **holds `c`**, so the relying
party's read-back of the claims is a theorem about the value the caller still
has (`Jws.readsBackClaims`).

Refuses only when the host refuses to sign (`SigningKey.sign`) or the
signature is empty (`ClaimsSignError`) — never for the payload, which is not a
claim being checked but a value: `c.claimsSet`. The monad is the host's:
natively `IO` (or `Id`, RS256 being deterministic), on a Worker the crypto
effect's. -/
def signClaimsBy [Monad M] (k : SigningKey M a) (header : JwsHeader) (c : JwtClaims) :
    M (Except ClaimsSignError (Jws k)) := do
  return (← signClaimsOfBy k header c).map Subtype.val

/-- **`signClaimsBy` in `IO`, its refusal thrown** — the native form. -/
def signClaims (k : SigningKey IO a) (header : JwsHeader) (c : JwtClaims) : IO (Jws k) := do
  match ← signClaimsBy k header c with
  | .ok j => pure j
  | .error e => throw (IO.userError e.toString)

/-- **Sign a JWS** (RFC 7515 §5.1) from **bytes** — the entry point a caller
with a serialized payload uses. The bytes are read into the claims set they
are (`JwtClaims.ofPayload?`: UTF-8, one JSON object, no member named twice at
any depth — RFC 7519 §4) and the value is signed by `signClaimsBy`, so there
is one builder and one notion of "a payload may be signed"
(`JwtClaims.ofPayload?_isSome_iff`). The bytes are signed as they are, never
re-printed (`JwtClaims.ofPayload?_toPayload`).

Refuses (closed failure, `SignError`) when the bytes are not a claims set
(`notClaimsSet` — decided at this boundary, once), when the host refuses to
sign, or when the signature is empty. The header's `alg` is `k`'s index, and
the result is a `Jws k`, so every theorem above is about what this returns —
the relying party's read-back included, proved (`Jws.readsBackClaims`). The
monad is the host's: natively `IO` (or `Id`, RS256 being deterministic), on a
Worker the crypto effect's. -/
def signCompactBy [Monad M] (k : SigningKey M a) (header : JwsHeader) (payload : ByteArray) :
    M (Except SignError (Jws k)) := do
  -- RFC 7519 §4: the payload's read-back, at the one boundary where bytes
  -- enter. What is signed is the claims value it reads as.
  match JwtClaims.ofPayload? payload with
  | none => pure (.error .notClaimsSet)
  | some c =>
    match ← signClaimsBy k header c with
    | .ok j => pure (.ok j)
    | .error e => pure (.error e.toSignError)

/-- **A host-generic signing run in `IO`, its refusal thrown** — for a native
caller that wants the `Jws` (a test, a CLI): `orThrow (mint …)`. -/
def orThrow {α : Type} (x : IO (Except SignError α)) : IO α := do
  match ← x with
  | .ok j => pure j
  | .error e => throw (IO.userError e.toString)

/-- **A typed-claims signing run in `IO`, its refusal thrown.** -/
def orThrowClaims {α : Type} (x : IO (Except ClaimsSignError α)) : IO α := do
  match ← x with
  | .ok j => pure j
  | .error e => throw (IO.userError e.toString)

/-- **`signCompactBy` in `IO`, throwing its refusal** — the form every native
caller had before the signing interface (2026-11-14), its messages unchanged. -/
def signCompact (k : SigningKey IO a) (header : JwsHeader) (payload : ByteArray) : IO (Jws k) := do
  match ← signCompactBy k header payload with
  | .ok j => pure j
  | .error e => throw (IO.userError e.toString)

/-! ## No `Formality.Spec` for the claims reader, and why

The property here is `JwtClaims.ofPayload?_isSome_iff` — the typed reader
accepts exactly the bytes `ClaimsSet` admits. It is already stronger than a
`Spec` can be: it quantifies over every byte string, so *any* other reader is
refuted by a witness where the two differ, and a `Spec` would only add one
named counterexample to a fact that has all of them. The plausible wrong
reader is the one RFC 7519 §4 permits at the top level but I-JSON does not
inside — object-ness and *the claims set's own* names distinct, the stack's
rule before 2026-11-19 — and the witness against it is
`{"cnf":{"jkt":"a","jkt":"b"}}`. Writing that witness down needs the kernel to
decide the parse of a literal, which it does not do (the same obstacle as
`Jose.Rfc.Rfc7519`'s read-back `Spec`, measured there: `parseJwt` "did not
reduce"). The teeth are mutation-checked instead: J61 in `tool/mutations.sh`
replaces the deep rule with the top-level one and the build stops at
`ofPayload?_isSome_iff`. -/

/-! ## The `Spec`: the counter writes `alg` independently of the key

A **header writer** is what decides the protected header's members, given the
algorithm of the key that will sign. The property: the relying party's own
`readHeader` reads, as `alg`, the algorithm the writer was given — for every
algorithm and every header. The counter is the shape every producer in the
tree had until 2026-11-10: the header written from a constant (`idTokenAlg`
in an OpenID Provider, `"RS256"` in an authorization server), whatever key signs.
It satisfies the property for RS256 keys, which is why it went unnoticed, and
is refuted at the first ES256 key. -/

/-- What decides a protected header, given the signer's algorithm. -/
abbrev HeaderWriter := Alg → JwsHeader → JsonValue

/-- The relying party reads the signer's algorithm from what `W` writes. -/
@[expose] def NamesSigner (W : HeaderWriter) : Prop :=
  ∀ (a : Alg) (h : JwsHeader), (Jose.readHeader (W a h)).map (·.alg) = .ok a.wire

/-- Today's shape before this module: `alg` from a package constant, the key
ignored. -/
def constantAlgWriter : HeaderWriter := fun _ h => h.value .rs256

/-- **`alg` is the signing key's, with teeth.** -/
def headerAlgSpec : Formality.Spec HeaderWriter where
  prop := NamesSigner
  impl := JwsHeader.value
  satisfies a h := by rw [JwsHeader.readHeader_value]; rfl
  counter := constantAlgWriter
  rejects := by
    intro hn
    have := hn .es256 {}
    rw [constantAlgWriter, JwsHeader.readHeader_value] at this
    simp [Except.map, Alg.wire] at this

end Jose
