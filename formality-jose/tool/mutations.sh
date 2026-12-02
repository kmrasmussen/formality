#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-jose's hand mutations, repeatable (the pure half;
# the native half's are the native host package's own tool/mutations.sh,
# split 2026-11-18).
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the `Jose` library, where the theorems that rule it out are stated.
# Run inside `nix develop`, under a memory cap (CLAUDE.md, "Cap build
# memory"). The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire`
# are formality-core/tool/mutation-driver.sh's; the gate runs `--check`
# (the workspace tooling's fl-mutations).
#
# Started 2026-11-10 with RFC 7518's publisher rows
# (the workspace's RFC 7518 requirement matrix, rows `2/base64urluint-minimal`,
# `aqab` (the `e` parameter of §6.3.1), `3.6/no-global-signal`).
# The package's earlier hand-run mutations are recorded in the package's workspace notes and not
# yet transcribed here.
MUT_LIBS=(Jose)
mutations() {
# RFC 7518 §2 — "The octet sequence MUST utilize the minimum number of octets
# needed to represent the value." (`2/base64urluint-minimal`)
mutate "J1 the publisher writes n as the key's octets, not Base64urlUInt (before 2026-11-10)" Jose/Rfc/Rfc7517.lean \
  '  | .rs256 k => [("n", base64urlUInt k.n), ("e", base64urlUInt k.e)]' \
  '  | .rs256 k => [("n", Rfc4648.encodeString .base64urlUnpadded k.n), ("e", base64urlUInt k.e)]' breaks
mutate "J2 Base64urlUInt encodes the octets it is handed, leading zeros and all" Jose/Rfc/Rfc7518.lean \
  '  Rfc4648.encodeString .base64urlUnpadded (Crypto.BigEndian.minimalBytes b)' \
  '  Rfc4648.encodeString .base64urlUnpadded b' breaks
mutate "J3 Base64urlUInt as I2OSP at a fixed width (8 octets: e = 65537 becomes AAAAAAABAAE)" Jose/Rfc/Rfc7518.lean \
  '  Rfc4648.encodeString .base64urlUnpadded (Crypto.BigEndian.minimalBytes b)' \
  '  Rfc4648.encodeString .base64urlUnpadded ⟨(Crypto.BigEndian.toBytes 8 (Crypto.BigEndian.ofBytes b.data.toList)).toArray⟩' breaks
mutate "J4 the Spec's implementation is the two's-complement writer (Java's BigInteger.toByteArray)" Jose/Theory.lean \
  '  impl := PublicJwk.members
  satisfies := PublicJwk.uint_members_minimal' \
  '  impl := twosComplementMembers
  satisfies := PublicJwk.uint_members_minimal' breaks:base64urlUIntSpec
mutate "J5 the verifier trusts the key's own octets, not the published (canonical) ones" Jose/Rfc/Rfc7517.lean \
  '  { kid := some k.kid, key := k.key.canonical }' \
  '  { kid := some k.kid, key := k.key }' breaks

# RFC 7518 §3.6 — "applications MUST NOT signal acceptance of Unsecured JWSs
# at a global level." (`3.6/no-global-signal`)
mutate "J6 an algorithm's wire name is none (a list rendered from Alg advertises it)" Jose/Rfc/Rfc7518.lean \
  '  | .es256 => "ES256"

instance : ToString Alg' \
  '  | .es256 => "none"

instance : ToString Alg' breaks
mutate "J7 a published key's alg member is a string, and says none" Jose/Rfc/Rfc7517.lean \
  '  [ ("kty", k.key.kty), ("use", "sig"), ("alg", k.key.alg.wire)' \
  '  [ ("kty", k.key.kty), ("use", "sig"), ("alg", "none")' breaks

# RFC 7515 §5.1 / RFC 8725 §3.1, the producer's side: a JWS's header names the
# Re-targeted 2026-12-02 (DPoP): the header also carries the optional `jwk` member (`JwsHeader.optJwk`); J8 and J33 follow.
# algorithm of the key that signs it (`Jose.Rfc.Rfc7515.Sign`, 2026-11-10,
# branch agent-alg-indexed-signer). J8 is today's shape before it: `alg` from
# a constant, whatever key signs.
mutate "J8 the header's alg is a constant (RS256), not the signing key's index" Jose/Rfc/Rfc7515/Sign.lean \
  '  ("alg", .str a.wire) :: (JwsHeader.optJwk h.jwk ++ JwsHeader.opt "kid" h.kid ++ JwsHeader.opt "typ" h.typ)' \
  '  ("alg", .str Alg.rs256.wire) :: (JwsHeader.optJwk h.jwk ++ JwsHeader.opt "kid" h.kid ++ JwsHeader.opt "typ" h.typ)' breaks
mutate "J9 the signing input is built from a constant-alg header while the token carries the key's" Jose/Rfc/Rfc7515/Sign.lean \
  '  (segments a h payload).toUTF8' \
  '  (segments .rs256 h payload).toUTF8' breaks
mutate "J10 the compact serialization prints a header other than the one signed" Jose/Rfc/Rfc7515/Sign.lean \
  '  segments a h payload ++ "." ++ base64urlSegment sig' \
  '  segments .rs256 h payload ++ "." ++ base64urlSegment sig' breaks
retire "J11 an RS256 signer's verification key is its own octets, not the canonical ones we publish" \
  "since 2026-11-14 (the signing interface) the canonical octets are the signer's contract: Crypto.Rs256.Signer.canonical is a field, so a signer whose published key is not minimal has no inhabitant, and Jose's verification key is the signer's public half (no second form to confuse with it)"
# J12 and J25 are TYPE refusals: a `Signature k m` and a `StringOrUri`'s
# `uri_of_colon` are proofs the mutant cannot supply, so it does not elaborate
# at its own edit. (J24 was one too until 2026-11-23; it is retired below — the
# payload's proof is no longer a field a builder fills, it is the builder's
# argument type.) Under the mutation driver (since 2026-11-12) that
# is `unrepresentable` (a claim the reader checks), not `breaks`; they said
# `breaks` until 2026-11-12 and ran VACUOUS.
# J12 re-targeted 2026-11-14: the self-check is the signing
# interface's (Crypto.Sign), and this module turns the signer's `Signed` into
# a `Signature`; releasing its bytes without its proof is the same TYPE refusal.
mutate "J12 a signature released without the signer's proof (the proof cannot be supplied)" Jose/Rfc/Rfc7515/Sign.lean \
  '  | .rs256 _, _, x => ⟨x.bytes, x.valid⟩' \
  '  | .rs256 _, _, x => ⟨x.bytes, rfl⟩' unrepresentable
mutate "J13 headerAlgSpec's implementation is the constant-alg writer (the Spec must refuse it)" Jose/Rfc/Rfc7515/Sign.lean \
  '  impl := JwsHeader.value' \
  '  impl := constantAlgWriter' breaks:headerAlgSpec
# The classic ES256 JWS bug — sending the DER signature where RFC 7518 §3.4
# requires R ‖ S. Until 2026-11-14 this was an IO wall (`builds`: the bytes
# came from OpenSSL at run time and the self-check refused them). Since
# the signing interface (2026-11-14) the signer answers the signature VALUE (`Crypto.Es256.Signed`),
# and the proof this module owes is about its R ‖ S encoding
# (`es256_raw_verifies`): the DER bytes cannot be given it, a TYPE refusal.
retire "J14 the ES256 signature is sent as DER, not R ‖ S" \
  "since 2026-11-14 a TYPE refusal, no longer an IO wall: the proof SigningKey.signature owes is about the R ‖ S octets (es256_raw_verifies), and DER bytes cannot be given it. Seen by hand on 2026-11-14 (agent-signing-interface): the mutant is rejected at its own site, but by a whnf heartbeat timeout (the elaborator evaluates RFC 7518 §3.4's exact parser on the DER bytes, as formality-crypto's MK1/MK4 were), which the classifier cannot attribute — the def is not added and its cascade reads as VACUOUS — so it is recorded here rather than run"

# RFC 7518 §6.2.1, the publisher's side: an ES256 signer's key in the JWK Set
# we serve (2026-11-10, branch agent-ec-public-jwk). J15 is the plausible bug:
# Base64urlUInt, right for n and e, reused for the coordinates, which drops the
# leading zero octet of one key in 256 (§6.2.1.2: "the full size of a
# coordinate").
mutate "J15 the publisher writes x as Base64urlUInt (minimal), not the coordinate's full 32 octets" Jose/Rfc/Rfc7517.lean \
  '  | .es256 k => [("crv", "P-256"), ("x", base64urlCoord k.x), ("y", base64urlCoord k.y)]' \
  '  | .es256 k => [("crv", "P-256"), ("x", base64urlUInt k.x.bytes), ("y", base64urlCoord k.y)]' breaks
mutate "J16 coordinateSpec's implementation is the Base64urlUInt coordinate writer (the Spec must refuse it)" Jose/Theory.lean \
  '  impl := PublicJwk.members
  satisfies := PublicJwk.coord_members_full' \
  '  impl := minimalCoordMembers
  satisfies := PublicJwk.coord_members_full' breaks:coordinateSpec
mutate "J17 an EC key is published with another curve's name (our reader would ignore it)" Jose/Rfc/Rfc7517.lean \
  '  | .es256 k => [("crv", "P-256"), ("x", base64urlCoord k.x), ("y", base64urlCoord k.y)]' \
  '  | .es256 k => [("crv", "P-384"), ("x", base64urlCoord k.x), ("y", base64urlCoord k.y)]' breaks
mutate "J18 an EC key is published as kty RSA (kty a constant, as before 2026-11-10)" Jose/Rfc/Rfc7518.lean \
  '  | .es256 _ => "EC"' \
  '  | .es256 _ => "RSA"' breaks
mutate "J19 the publisher writes x and y in the wrong order (y published as x)" Jose/Rfc/Rfc7517.lean \
  '  | .es256 k => [("crv", "P-256"), ("x", base64urlCoord k.x), ("y", base64urlCoord k.y)]' \
  '  | .es256 k => [("crv", "P-256"), ("x", base64urlCoord k.y), ("y", base64urlCoord k.x)]' breaks
mutate "J20 a published key carries a duplicate member (kid twice, RFC 7517 §4)" Jose/Rfc/Rfc7517.lean \
  '  , ("kid", k.kid) ] ++ k.key.publicMembers' \
  '  , ("kid", k.kid), ("kid", k.kid) ] ++ k.key.publicMembers' breaks
# J52: a signer built outside the hosts — key material wrapped in a closure in
# this package — is refused by `Crypto.Rs256.Signer`'s private constructor
# (formality-crypto pins its two mints, `openssl` and `prim`).
mutate "J52 a signer forged outside the hosts (a closure over key material in our memory)" Jose/Rfc/Rfc7515/Sign.lean \
  '/-- The algorithm a signing key implements: its index, as a value. -/' \
  'def forgedSigner (k : Crypto.Rs256.PublicKey) (h : k.canonical = k) : Crypto.Rs256.Signer Id :=
  ⟨k, h, fun _ => pure none⟩

/-- The algorithm a signing key implements: its index, as a value. -/' unrepresentable
# 2026-11-14: the producer links no OpenSSL, so a Worker's
# module can mint a JWS. J51 is the regression: the native signer imported
# into the producer again — killed by `Jose.All`'s closure pin.
retire "J51 the producer imports OpenSSL's signer again (a Worker module could not link it)" \
  "since 2026-11-18 the producer cannot import OpenSSL's signer: Crypto.RsaSign is the OpenSSL host package's and formality-jose does not require it — made unrepresentable by the package boundary (second lock: Jose.PureAll's #forbid_imports)"
mutate "J21 an ES256 signer publishes some other P-256 key, not its own public point" Jose/Rfc/Rfc7515/Sign.lean \
  '  | .es256 s, kid => { kid, key := .es256 s.publicKey }' \
  '  | .es256 s, kid => { kid, key := .es256 Theory.witnessEcKey }' breaks

# RFC 7519 §7.1 — "The JWT MUST conform to either the [JWS] or [JWE]
# specification" / "all steps specified in [JWS] for creating a JWS MUST be
# followed" (`7.1/jwt-is-jws`, `7.1/jws-steps`; branch agent-jwt-issuer-rows,
# 2026-11-11). The relying party's reading of what we emit is what we signed
# (`parseJwt_compactOf`), and `signCompact` refuses what does not read back.
mutate "J22 the reader splits with the legacy String.splitOn (no theory: the read-back is unprovable)" Jose/Rfc/Rfc7519.lean \
  "  (token.split '.').toList.map (·.copy)" \
  '  token.splitOn "."' breaks
mutate "J23 a segment is padded base64url (RFC 7515 §2: BASE64URL omits the = padding)" Jose/Rfc/Rfc7515/Sign.lean \
  'def base64urlSegment (b : ByteArray) : String := Rfc4648.encodeString .base64urlUnpadded b' \
  'def base64urlSegment (b : ByteArray) : String := Rfc4648.encodeString .base64url b' breaks
# Since 2026-11-11 the header read-back is a theorem. Until 2026-11-23 what
# signCompact still checked was the caller's payload (`ClaimsSet`), a field of
# `Jws` it filled with a proof, so skipping the check was a type error (J24).
# Since 2026-11-23 the payload is a `JwtClaims` the builder is handed, and the
# byte entry point reads the bytes into one: there is no check left to skip.
retire "J24 signCompact signs without checking the payload is a claims set" \
  "made unrepresentable 2026-11-23: the payload is not checked in a builder any more. signCompactBy reads the bytes into the claims set they are (\`JwtClaims.ofPayload?\`) before anything is signed, and the typed builder \`signClaimsBy\` takes that value — its refusal type \`ClaimsSignError\` has no payload constructor, and \`Jws\` holds the \`JwtClaims\` rather than bytes plus a predicate. What is proved instead is the reader's exactness (\`JwtClaims.ofPayload?_isSome_iff\`, both directions over every byte string); J61 and J62 break the readers, J63 the byte-preserving payload writer"

# 2026-11-23: the typed claims payload. J61 is the plausible
# laxer reader — "an object with no claim is no claims set" is the shape a
# validator takes when it wants to refuse `{}` — and the law that rules it out
# is `ofString?_isSome_iff`'s `mpr`: a claims set with no members is one, so
# the reader must accept it. J62 is the rule the type carries: a claims value
# with the *pre-2026-11-19* distinctness (the claims set's own names) instead
# of I-JSON's depth — every construction of a `JwtClaims` and `claimsSet` stop.
# J63 is the tempting writer: print the value in the builder instead of sending
# the text it was read from, which re-encodes a caller's payload.
mutate "J61 the claims reader refuses a claims set with no claims (an object with no member is no claims set)" Jose/Rfc/Rfc7519/Claims.lean \
  '  | some (.obj f) => if hd : (JsonValue.obj f).DeepDistinct then some ⟨s, f, h, hd⟩ else none' \
  '  | some (.obj f) => if hd : (JsonValue.obj f).DeepDistinct ∧ f ≠ [] then some ⟨s, f, h, hd.1⟩ else none' breaks:ofString?_isSome_iff
mutate "J62 a claims value carries the claims set's own names, not their depth (the pre-2026-11-19 rule)" Jose/Rfc/Rfc7519/Claims.lean \
  '  deepDistinct : (JsonValue.obj members).DeepDistinct' \
  '  namesDistinct : (JsonValue.obj members).names.Nodup' breaks
mutate "J63 the payload is a re-print of the claims value, not the text it was read from" Jose/Rfc/Rfc7519/Claims.lean \
  '@[expose] def toPayload (c : JwtClaims) : ByteArray := c.text.toUTF8' \
  '@[expose] def toPayload (c : JwtClaims) : ByteArray := ((Rfc8259.JsonValue.print c.val).getD "null").toUTF8' breaks:toPayload_reads

# RFC 7519 §2 — "any value containing a ":" character MUST be a URI"
# (`2/string-or-uri`, the type the issuers are to adopt).
mutate "J25 StringOrUri accepts a URI-reference (/a:b is one, and no URI)" Jose/Rfc/Rfc7519.lean \
  '    if hu : (Rfc3986.Uri.parse? s).isSome then' \
  '    if hu : (Rfc3986.UriReference.parse? s).isSome then' unrepresentable
mutate "J26 stringOrUriSpec's implementation is the configured-String reader (the Spec must refuse it)" Jose/Theory.lean \
  '  impl := stringOrUriReader' \
  '  impl := anyStringReader' breaks:stringOrUriSpec

# RFC 7519 §7.1 / RFC 7515 §5.1 — every JWS we sign is read back by the
# relying party with our header (a theorem
# since 2026-11-11, `Jws.headerReadsBack`, through
# `JwsHeader.json_parse_text`; until then `signCompact` checked it at run time).
retire "J27 the printed header drops kid (what is printed is not the header)" \
  "made unrepresentable 2026-11-11: JwsHeader.wire is deleted; the header printed IS JwsHeader.value (one JSON value), so there is no second value to drop a member from"
retire "J28 the header is printed in another order than it is held (a map's order)" \
  "made unrepresentable 2026-11-11: the printer writes the value it is given, member list in order (formality-parse V2 pins that), and there is no second header value to reorder"

# One JSON value (2026-11-11):
# a number is its exact value (formality-parse's `Decimal`), so the readers
# that used to inspect a spelling read the value — and must read all of it.
mutate "J29 asNat? ignores the scale (1.5 read as 15, 1.0 as 10)" Jose/Json.lean \
  '  | .num ⟨.ofNat m, 0⟩ => if m < 10 ^ 20 then some m else none' \
  '  | .num ⟨.ofNat m, _⟩ => if m < 10 ^ 20 then some m else none' breaks
mutate "J30 asNumericDate? drops the scale (1300819380.5 read as 13008193805 seconds)" Jose/Rfc/Rfc7519.lean \
  '  | .num n => some ⟨n.mantissa, n.exponent⟩' \
  '  | .num n => some ⟨n.mantissa, 0⟩' breaks
mutate "J31 the JOSE reader nests only 64 deep (a stricter limit than the grammar theorems state)" Jose/Json.lean \
  '  (Rfc8259.JsonValue.parse s).toOption' \
  '  (Rfc8259.JsonValue.parse s 64).toOption' breaks
mutate "J32 the JWK Set document names its array jwks, not keys (RFC 7517 §5)" Jose/Rfc/Rfc7517.lean \
  '  .obj [("keys", .arr (s.keys.map PublicJwk.toJsonValue))]' \
  '  .obj [("jwks", .arr (s.keys.map PublicJwk.toJsonValue))]' breaks
mutate "J33 the header's members out of sorted order (every token's bytes change)" Jose/Rfc/Rfc7515/Sign.lean \
  '  ("alg", .str a.wire) :: (JwsHeader.optJwk h.jwk ++ JwsHeader.opt "kid" h.kid ++ JwsHeader.opt "typ" h.typ)' \
  '  ("alg", .str a.wire) :: (JwsHeader.optJwk h.jwk ++ JwsHeader.opt "typ" h.typ ++ JwsHeader.opt "kid" h.kid)' breaks
mutate "J37 the canonical form prints the members in the order received (RFC 7638 §4's JSON.stringify)" Jose/Rfc/Rfc7638/Core.lean \
  '  | none => .ok (printObject (required.map fun n => (n, (members.lookup n).getD "")))' \
  '  | none => .ok (printObject members)' breaks:canonicalJson_ok_iff
mutate "J38 a member that is not required is let through" Jose/Rfc/Rfc7638/Core.lean \
  '  match names.find? (fun n => !required.contains n) with' \
  '  match names.find? (fun _ => false) with' breaks:canonicalRefusal_eq_none_iff
mutate "J39 repeated member names are not checked" Jose/Rfc/Rfc7638/Core.lean \
  '  match Parse.firstRepeated names with' \
  '  match (none : Option String) with' breaks:canonicalRefusal_eq_none_iff
mutate "J40 an RSA key's required members out of code-point order" Jose/Rfc/Rfc7638/Core.lean \
  '  | .rs256 _ => ["e", "kty", "n"]' \
  '  | .rs256 _ => ["kty", "n", "e"]' breaks:requiredNames_sorted
mutate "J41 canonicalSpec's implementation is the received-order printer" Jose/Theory/Thumbprint.lean \
  '  impl := canonicalizer' \
  '  impl := receivedOrderCanonicalizer' breaks:canonicalSpec
# Until 2026-11-14 J43 was suite-only: the digest was OpenSSL's,
# opaque to every theorem. It is now SHA-256 by any `Crypto.Sha256.Backend`,
# which the kernel reads as FIPS 180-4's definition, so the RFC's formula is a
# theorem (`thumbprint_spec`) and RFC 9449 §6.1's example is another
# (`Jose.Theory.Thumbprint.thumbprint_rfc9449`).
mutate "J43 the thumbprint is the base64url of the hash input, not of its SHA-256" Jose/Rfc/Rfc7638.lean \
  '  ⟨Rfc4648.encodeString .base64urlUnpadded (Crypto.Sha256.hash k.thumbprintInput.toUTF8)⟩' \
  '  ⟨Rfc4648.encodeString .base64urlUnpadded k.thumbprintInput.toUTF8⟩' breaks:thumbprint_spec

# 2026-11-12: the certificate split. J44 is the closure pin's
# own mutation — the thumbprint's type module linking OpenSSL's SHA-256 again,
# which puts `Crypto.Hmac` back on every access token's path. J45 is a native
# evaluator that answers "verified" without asking OpenSSL: the verdict's law
# is a field of its type, so it does not elaborate.
retire "J44 the thumbprint's type module imports OpenSSL's SHA-256 again" \
  "since 2026-11-18 the thumbprint's type module cannot import OpenSSL's SHA-256: formality-jose does not require the OpenSSL host package, so Crypto.Hmac does not resolve — made unrepresentable by the package boundary, with Jose.PureAll's #forbid_imports as the second lock (broken by hand once)"
# 2026-11-13: the certificate links no OpenSSL. J46 is
# the flipped pin's own mutation — the specification module importing the
# RS256 extern again, so `Jose.Rfc.Rfc7515.Core` reaches `Crypto.Rsa`. J47 is
# a Worker evaluator that answers "verified" without asking its host: the
# verdict an operation returns is a `Verdict`, so it does not elaborate.
retire "J46 the specification module imports OpenSSL's RS256 verifier again" \
  "since 2026-11-18 the specification module cannot import OpenSSL's RS256 verifier: Crypto.Rsa is the OpenSSL host package's and formality-jose does not require it — made unrepresentable by the package boundary (second lock: Jose.PureAll's #forbid_imports)"
mutate "J47 the effect evaluator answers true without asking its host" Jose/Rfc/Rfc7515/Prim.lean \
  '    let v ← ask (.rs256Verify k m s) trivial' \
  '    let v : Crypto.Prim.Verdict (Crypto.Rs256.verifySpec k m s) := ⟨true, rfl⟩' unrepresentable
# 2026-11-13: what the mint returns, in every monad. J48 is a
# mint that runs the check and then ignores its verdict, refusing every token
# — SOUND (it never certifies a bad token, so no soundness theorem notices)
# but not the outcome; `verifyBy_eq_bind` refuses it. The other shape the
# issue asked for, a mint whose key ORDER changes the outcome, is not
# representable: `anyVerifiesBy`/`verifyCompactBy` return
# `{b // b = keys.any …}`, so asking `bound.reverse` or `bound.take 1` owes a
# proof about `bound.any` it cannot give (J49, at its own site).
mutate "J48 the mint runs the check and ignores the verdict (refuses every token)" Jose/Rfc/Rfc7515/Core.lean \
  '  | ⟨.ok (hd, c), h⟩ => pure (.ok ⟨token, hd, c, h.symm⟩)' \
  '  | ⟨.ok _, _⟩ => pure (.error (.signature .badSignature))' breaks:verifyBy_eq_bind
mutate "J49 the signature step asks only the first bound key" Jose/Rfc/Rfc7515/Core.lean \
  '      let v ← anyVerifiesBy check jwt.signingInput jwt.signature bound' \
  '      let v ← anyVerifiesBy check jwt.signingInput jwt.signature (bound.take 1)' unrepresentable

# 2026-11-14: the thumbprint over the SHA-256 interface. J50 is
# the pin's own mutation — the thumbprint module importing OpenSSL's SHA-256
# backend again, to call it directly; `Jose.All`'s pin on `Jose.Rfc.Rfc7638`
# refuses it.
retire "J50 the thumbprint module imports OpenSSL's SHA-256 backend again" \
  "since 2026-11-18 the thumbprint module cannot import OpenSSL's SHA-256 backend: Crypto.Sha256.Openssl is the OpenSSL host package's — made unrepresentable by the package boundary (second lock: Jose.PureAll's #forbid_imports)"

# 2026-11-19 (Kasper's three decisions after the differential
# farm's JOSE campaign): the duplicate rule at every depth (J-N1, a declared
# strengthening), a non-string kid refused (J-N2, RFC 7515 §4.1.4's MUST), and
# key_ops honoured (J-N3, RFC 7517 §4.3). Each mutation is the reader as it
# was, which is exactly the Spec's counter. The killer named is the *law* the
# Spec is stated through — `readClaims_ok`, `readKid_ok`,
# `parseJwk_usable_keyOps` (their proofs invert the reader, so they fail first
# and `deepDistinctSpec`/`kidStringSpec`/`keyOpsSpec` are refused by cascade,
# in a later module or in the same one). Each was run by hand on 2026-11-19.
mutate "J53 (J-N1) the claims set's own names are checked, not the objects inside it" Jose/Rfc/Rfc7519.lean \
  '  if _h : pJson.DeepDistinct then pure () else throw (.duplicateMember "payload")' \
  '  if _h : pJson.duplicateName? = none then pure () else throw (.duplicateMember "payload")' breaks:readClaims_ok
mutate "J54 (J-N2) a non-string kid is read as no kid (the selector, not the rule)" Jose/Rfc/Rfc7519.lean \
  '  | some k =>
    match k.asString? with
    | some s => pure (some s)
    | none => throw .kidNotString' \
  '  | some k => pure k.asString?' breaks:readKid_ok
mutate "J55 (J-N3) the JWK reader ignores key_ops (RFC 7517 §4.3 unread)" Jose/Rfc/Rfc7517.lean \
  '  (((readJwkCandidate v).requireUseString v).requireKidString v).requireKeyOps v' \
  '  (((readJwkCandidate v).requireUseString v).requireKidString v)' breaks:readJwkMembers_usable

# 2026-11-22 (the two rules added before v0.3.0), 2026-11-23 (the third,
# §4.2's `use`): `use` and `key_ops` must agree when both are present (RFC 7517
# §4.3's second sentence), and a JWK's `kid` and `use` are strings (RFC 7517
# §4.5, §4.2). Each mutation is the reader with that one gate not applied —
# which is exactly the Spec's `counter` (`useKeyOpsBlindParseJwk` /
# `kidBlindParseJwk` / `useBlindParseJwk`) — and the killer is the law that
# inverts the reader, so the Spec is refused by cascade. The mutations are on
# the gate's *use* rather than its body: the gate-inversion lemmas the `use`
# rule added (`requireKidString_eq_usable` and friends) fail first when a body
# is reduced to its identity, which would hide the named law.
mutate "J56 the JWK reader never compares use with key_ops (RFC 7517 §4.3 unread)" Jose/Rfc/Rfc7517.lean \
  '  match v.useKeyOpsMismatch with
  | some (u, op) =>' \
  '  match (none : Option (String × String)) with
  | some (u, op) =>' breaks:parseJwk_usable_useKeyOps
mutate "J57 a JWK kid is read by the selector, not held to §4.5" Jose/Rfc/Rfc7517.lean \
  '  (((readJwkCandidate v).requireUseString v).requireKidString v).requireKeyOps v' \
  '  (((readJwkCandidate v).requireUseString v).requireKeyOps v)' breaks:parseJwk_usable_kid_string
mutate "J59 a JWK use is read by the selector, not held to §4.2" Jose/Rfc/Rfc7517.lean \
  '  (((readJwkCandidate v).requireUseString v).requireKidString v).requireKeyOps v' \
  '  (((readJwkCandidate v).requireKidString v).requireKeyOps v)' breaks:parseJwk_usable_use_string

# 2026-11-23: RFC 7517 §4.3's third sentence about `key_ops` —
# "Duplicate key operation values MUST NOT be present in the array". The
# mutation is the reader with the duplicate branch removed, which is exactly
# the Spec's `counter` (`keyOpsDupBlindParseJwk`), and the killer is the gate's
# own law (`requireKeyOps_usable`: a usable result proves the duplicate is
# absent), which `keyOpsDistinctSpec`'s `satisfies` is stated through. Run by
# hand through `fbz-service build` (an agent worktree has no run engine for
# this driver since 2026-11-22): unsolved goals at `requireKeyOps_usable`, then
# at `readJwkMembers_keyOpsDuplicate` and `keyOpsRepeatJwk_candidate`. J55
# re-run for the gate whose pattern moved.
mutate "J58 a JWK's key_ops may repeat a value (RFC 7517 §4.3 unread)" Jose/Rfc/Rfc7517.lean \
  'def JwkReading.requireDistinctKeyOps (v : JsonValue) : JwkReading → JwkReading
  | .usable k =>
    match v.keyOpsDuplicate? with
    | some op => .refused { kid := v.strMember "kid", reason := .keyOpsDuplicate op }
    | none => .usable k
  | other => other' \
  'def JwkReading.requireDistinctKeyOps (v : JsonValue) : JwkReading → JwkReading
  | r => r' breaks:requireKeyOps_usable

# 2026-11-23: the JSON value's equality is decided by the KERNEL.
# `Jose.PureAll` pins two decisions with `kernel_decide` and reads the axioms
# back; the tempting shortcut on a walk that is cheap for the kernel but
# expensive to explain is `native_decide`, which trusts the compiled evaluator
# and adds an axiom of its own (`<decl>._native.native_decide.ax_1_1` under Lean
# 4.35). That is a proof the tree does not admit, and the guard says so — the
# mutant is the second pin re-done by the shortcut. Run by hand 2026-11-23
# (an agent worktree has no mutation engine): RED at the
# `#guard_msgs`, the axiom named. `--check` clean.
mutate "J60 the JSON value's equality decided by the compiler, not the kernel" Jose/PureAll.lean \
  '    parse "{\"a\":[1,2],\"c\":true}" ≠ parse "{\"a\":[1,3],\"c\":true}" := by
  kernel_decide' \
  '    parse "{\"a\":[1,2],\"c\":true}" ≠ parse "{\"a\":[1,3],\"c\":true}" := by
  native_decide' breaks

mutate "N0 (negative control) a docstring-only edit" Jose/Rfc/Rfc7518.lean \
  '/-- What `base64urlUInt` writes decodes to the minimal octets of the value. -/' \
  '/-- What `base64urlUInt` writes decodes to the value'"'"'s minimal octets. -/' builds

}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
