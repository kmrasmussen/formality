-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
public import Jose.Rfc.Rfc7518

public section

/-!
# JWK Sets (RFC 7517) and key selection

Google publishes its ID-token signing keys at the `jwks_uri` from its discovery
document (`https://www.googleapis.com/oauth2/v3/certs`), as a JSON object with a
`keys` array. A key we can use looks like:

```json
{ "kty": "RSA", "use": "sig", "alg": "RS256",
  "kid": "a8f80b512469959cdc1eeba44b066c2f79944779",
  "n": "qhj5FWiUDLfueA6OVLblfXZ9AJt7...", "e": "AQAB" }
```

(That is a real entry from `spec/google-jwks.json`, fetched 2026-09-05.) An
ES256 key (RFC 7518 §6.2.1) is read too:

```json
{ "kty": "EC", "crv": "P-256", "use": "sig", "alg": "ES256", "kid": "…",
  "x": "<32 octets, base64url>", "y": "<32 octets, base64url>" }
```

Each usable key comes out bound to its one algorithm (`Jose.VerificationKey`);
`Jose.Rfc7515` admits a token only under the algorithm of the key it names.

## Fetching is NOT here

This module parses and selects. It never performs I/O. Fetching the JWKS is an
HTTPS GET, which belongs to the framework layer — see `INTEGRATION.md`. That
split is not tidiness: it means every rule below is a pure function that a test
can drive over hostile input with no network.

## The trust boundary, stated plainly

**The JWKS is trusted because of where it came from, not because of anything in
it.** A JWK carries no self-authenticating information — `alg` and `use` inside
a key are the *publisher's* claims about it. The only thing making these keys
Google's is that they were fetched over TLS from a host named in Google's
discovery document. If that fetch is not certificate-verified, everything below
is decoration. This is stated again in `INTEGRATION.md` because it is the single
easiest thing to get wrong when wiring the HTTP layer in.
-/

/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

* **Spelling** — `VerificationKey.publicMembers`, `PublicJwk.members`,
  `PublicJwk.toJsonValue`, `PublishedJwks.wire`, `PublishedJwks.toJson`: the
  JWK Set this stack serves, member for member; "no private member"
  and every read-back theorem are stated over these bytes.
* **Tables** — `readJwkMemberNames`, `privateMemberNames`,
  `publicMemberNames` (RFC 7517/7518's member registries), `Jwk.alg` (the
  key's binding, as in `Jose.Rfc.Rfc7518`), `keyOpVerify` (the `key_ops` value
  that permits verification), `keyOpUse` (the `use` each key operation
  belongs to — RFC 7517 §4.3's consistency relation is stated over it).
* **Derived decidable equality.**
* **Hidden** — every reader: `JsonValue.strMember`, `JsonValue.keyOpsAllowVerify`,
  `JsonValue.useKeyOpsMismatch`, `JsonValue.keyOpsDuplicate?`, `readRsaKey`,
  `readEcPoint`, `readJwkCandidate`, `JwkReading.requireUseString`,
  `JwkReading.requireKidString`,
  `JwkReading.requireDistinctKeyOps`, `JwkReading.requireVerifyOp`,
  `JwkReading.requireKeyOps`,
  `readJwkMembers`, `parseJwk`, `hasPrivateMember`,
  `jwksOfKeys`, `jwksOfJson`, `parseJwks`, `selectKeys`; and the conversions
  `PublicJwk.toVerifierKey`, `PublishedJwks.ofKeys?`, `PublishedJwks.toJwkSet`
  (through `toVerifierKey_kid`/`_key`, `toJwkSet_keys` below). Their laws are
  `Jose.Theory`'s (`parseJwks_ok_no_private`, `jwksOfKeys_reads_back`, …). -/

namespace Jose

/-- A verification key from a JWK set: its `kid`, and the key material bound
to its one algorithm (`Jose.VerificationKey`, RFC 8725 §3.1).

**The algorithm is the key's, by constructor.** A JWK's `alg` member is read
once, by `parseJwk`, as a filter (a key the publisher marked for another
algorithm is not ours); what survives is `.rs256` or `.es256`, and there is no
second `alg` field that could disagree with it. Until 2026-11-09 this was
`JwkRsaKey`, with an advisory `alg : Option String` beside RSA material — and
the verifier took its algorithm from a package-wide constant instead.

**Fitness is by type** (`VerificationKey.fit`): an RSA key is at least 2048
bits with an odd `e ≥ 3`, a P-256 key is a point of the curve. -/
structure Jwk where
  /-- `kid` — the key identifier. `none` if the publisher omitted it; a set with
      one unnamed key is legal, though Google always names its keys. -/
  kid : Option String
  /-- The key and its algorithm. -/
  key : VerificationKey
  deriving @[expose] DecidableEq

/-- The one algorithm this key verifies. -/
@[expose] def Jwk.alg (k : Jwk) : Alg := k.key.alg

/-- Why a candidate key was refused. A *candidate* is a key we would otherwise
use — `use` absent or `sig`, either `kty: RSA` with `alg` absent or `RS256`
or `kty: EC` with `alg` absent or `ES256` and `crv` absent or `P-256`, whose
`kid` and `use` are strings or absent, and whose `key_ops` is absent, names
each value once and includes `verify` — so a refusal is a defect in a key
meant for us, never "a key for some other purpose" (that is
`JwkReading.ignored`).

Two refusals are about a key that cannot be classified at all, and are
reported whatever it claims to be: repeated member names (RFC 7517 §4), and a
`use` and `key_ops` that disagree (§4.3) — the key's own statements no longer
say which purpose it serves. -/
inductive JwkRefusal where
  /-- A required member is absent, or not a string: RFC 7518 §6.3.1 (`n`, `e`:
      "MUST be present for RSA public keys"), §6.2.1 (`crv`, `x`, `y`: "MUST be
      present" for an EC public key on P-256). Carries the member's name. -/
  | missingMember (name : String)
  /-- RFC 7518 §6.3.1.1/§6.3.1.2/§6.2.1.2/§6.2.1.3: the member is not unpadded
      base64url. -/
  | notBase64url (name : String)
  /-- The bytes decode but are not an RS256 key (`Crypto.Rs256.Defect`): under
      2048 bits (RFC 7518 §3.3), an exponent RFC 8017 §3.1 forbids, or past the
      verifier's bounds. -/
  | unfit (defect : Crypto.Rs256.Defect)
  /-- RFC 7518 §6.2.1.2/§6.2.1.3: an EC coordinate's octet string "MUST be the
      full size of a coordinate for the curve" — 32 octets for P-256. Carries
      the member's name and the length found. -/
  | coordinateLength (name : String) (octets : Nat)
  /-- `(x, y)` is not a point of P-256 (`Crypto.P256.OnCurve`, decided by
      `Crypto.Es256.PublicKey.ofPoint?`). The **invalid-curve** key: verifying under
      one is what invalid-curve attacks exploit, and `Crypto.Es256.PublicKey`
      has no inhabitant for it. -/
  | notOnCurve
  /-- RFC 7517 §4: "The member names within a JWK MUST be unique; JWK parsers
      MUST either reject JWKs with duplicate member names or use a JSON parser
      that returns only the lexically last duplicate member name". Rejected,
      by dropping the key and reporting it — the same treatment as any other
      defective key (§5's per-key "SHOULD ignore", a decision of 2026-11-07). A
      key whose `kty` or `use` is repeated cannot even be classified as "for
      us" or not, so it is reported whatever it claims to be. Carries the
      repeated name: a JWK Set is the publisher's document, read by its
      operator, and the name is what they need to find the defect. -/
  | duplicateMember (name : String)
  /-- RFC 7517 §4.3: the key states `key_ops` and it does not include
      `"verify"` — the same rule, and the same name, as formality-cose's
      `Cose.UseError.keyOpsWithoutVerify` (RFC 9053 §2.1: "If the "key_ops"
      field is present, it MUST include "verify" when verifying an ECDSA
      signature"). A key the publisher marked for `sign`, or for
      `encrypt`/`wrapKey`, is not pressed into service verifying: it is
      dropped and **reported**, so an operator whose entire set is
      signing-only learns that rather than "no key matched". A `key_ops` that
      is not an array of strings does not state `verify` either, and lands
      here.

      TheoDD-comment-required: regression theorem added —
      `parseJwk_usable_keyOps`, `jwksOfKeys_keys_keyOps` and `keyOpsSpec`; J55
      (the rule unread) stops the build at `parseJwk_usable_keyOps` (checked
      2026-11-19). -/
  | keyOpsWithoutVerify
  /-- RFC 7517 §4.3: the key's `key_ops` names one operation value **more than
      once** — "Duplicate key operation values MUST NOT be present in the
      array." Carries the repeated value.

      Reported only for a key this package would otherwise use, like
      `keyOpsWithoutVerify`: a duplicate does not make the key's purpose
      undecidable (its `use`, `kty` and `alg` still say what it is), so a
      duplicated `key_ops` on a key for another purpose (`JwkReading.ignored`)
      is not ours to fault (RFC 7517 §5's "SHOULD ignore") — unlike a repeated
      member name (§4) or a `use`/`key_ops` contradiction (§4.3), which are
      reported whatever the key claims.

      **What the rule buys, since a repeated `verify` changes nothing
      `keyOpsAllowVerify` decides.** §4.3's MUST NOT is a statement about the
      member, and a reader that accepts a duplicated list accepts a document
      §4.3 forbids; refusing it costs no interoperability, because no
      conforming publisher writes one (jwcrypto refuses it too: `Duplicate
      values in "key_ops"`). Accepting it means a *publisher's* defect — a
      list built by concatenation — stays invisible here, and the operator
      learns of it only when it becomes `["sign","sign"]` (a key marked
      signing-only) or a mixed list the consistency rule then has to refuse
      instead. And it makes the accepted `key_ops` a *set*: the laws below
      give every key of an accepted set a `Nodup` list, which is the shape
      §4.3's further SHOULD NOT ("Multiple unrelated key operations SHOULD NOT
      be specified for a key") would be stated over.

      TheoDD-comment-required: regression theorem added —
      `parseJwk_usable_keyOpsDistinct`, `jwksOfKeys_keys_keyOpsDistinct` and
      `keyOpsDistinctSpec`, stated through `requireKeyOps_usable`; the
      duplicate branch unread stops the build there (checked 2026-11-23,
      hand-run through `fbz-service`: `mutations.sh` has no engine in an agent
      worktree). -/
  | keyOpsDuplicate (op : String)
  /-- RFC 7517 §4.3: the key states both `use` and `key_ops` and they
      **disagree** — `use: sig` beside an encryption operation (`encrypt`,
      `decrypt`, `wrapKey`, `unwrapKey`, `deriveKey`, `deriveBits`), or
      `use: enc` beside `sign` or `verify`. "The "use" and "key_ops" JWK
      members SHOULD NOT be used together; however, if both are used, the
      information they convey MUST be consistent." Carries both statements:
      the `use`, and the first operation that contradicts it.

      A pair that agrees is accepted (the SHOULD NOT is about using both at
      all, and refusing it would refuse a conforming peer); an extension
      operation value (`keyOpUse` is `none`) contradicts neither use, because
      §4.3 lets "Other values … be used" and nothing says which use they
      serve.

      TheoDD-comment-required: regression theorem added —
      `parseJwk_usable_useKeyOps`, `jwksOfKeys_keys_useKeyOps` and
      `useKeyOpsSpec`; J56 (the relation unread) stops the build at
      `parseJwk_usable_useKeyOps` (checked 2026-11-22). -/
  | useKeyOpsInconsistent (use op : String)
  /-- RFC 7517 §4.5: the key's `kid` is present and not a string. "The "kid"
      value is a case-sensitive string" — the same rule, and the same refusal
      shape, as the header's `kid` (RFC 7515 §4.1.4, `JwtParseError`'s
      `kidNotString`). A number, `null`, an array or an object is a malformed
      key: before 2026-11-22 it was read as *no* `kid`, so a key whose
      identifier the publisher stated could not be selected by it and was
      tried only for tokens that name none.

      Reported only for a key this package would otherwise use: a key for
      another purpose (`JwkReading.ignored`) is not ours to fault (§5).

      TheoDD-comment-required: regression theorem added —
      `parseJwk_usable_kid_string`, `jwksOfKeys_keys_kid_string` and
      `jwkKidSpec`; J57 (the selector instead of the rule) stops the build at
      `parseJwk_usable_kid_string` (checked 2026-11-22). -/
  | kidNotString
  /-- RFC 7517 §4.2: the key's `use` is present and not a string. "The "use"
      value is a case-sensitive string" — the same rule, and the same refusal
      shape, as `kid`'s (§4.5). A number, `null`, an array or an object is a
      malformed key: before 2026-11-23 it was read as *no* `use`, which the
      candidate rules can only read as the widest statement of purpose — so a
      key whose publisher may have meant `enc` was pressed into service
      verifying.

      Reported only for a key this package would otherwise use: a key for
      another purpose (`JwkReading.ignored`) is not ours to fault (§5). A
      *string* `use` of another value (`enc`, or an extension value) is not a
      defect at all: `enc` makes the key not ours (ignored), and an extension
      value is §4.2's "Other values MAY be used".

      TheoDD-comment-required: regression theorem added —
      `parseJwk_usable_use_string`, `jwksOfKeys_keys_use_string` and
      `useStringSpec`; J59 (the reader with the gate not applied) stops the
      build at `readJwkMembers_usable` and `parseJwk_usable_use_string`
      (checked 2026-11-23). -/
  | useNotString
  deriving Repr, @[expose] DecidableEq, Inhabited

def JwkRefusal.toString : JwkRefusal → String
  | .missingMember m => s!"no string member \"{m}\" (RFC 7518 §6.2.1, §6.3.1)"
  | .notBase64url m => s!"member \"{m}\" is not unpadded base64url"
  | .unfit d => d.toString
  | .coordinateLength m n => s!"coordinate \"{m}\" is {n} octets; P-256 needs 32 (RFC 7518 §6.2.1.2)"
  | .notOnCurve => "(x, y) is not a point of P-256"
  | .duplicateMember n => s!"member \"{n}\" occurs twice (RFC 7517 §4)"
  | .keyOpsWithoutVerify =>
    "key_ops does not include \"verify\" (RFC 7517 §4.3), so the key is not \
      used to verify a signature"
  | .keyOpsDuplicate op =>
    s!"key_ops names \"{op}\" twice (RFC 7517 §4.3: duplicate key operation \
      values MUST NOT be present)"
  | .useKeyOpsInconsistent u op =>
    s!"use is \"{u}\" and key_ops names \"{op}\" (RFC 7517 §4.3: the two must agree)"
  | .kidNotString => "kid is not a string (RFC 7517 §4.5)"
  | .useNotString => "use is not a string (RFC 7517 §4.2)"

instance : ToString JwkRefusal := ⟨JwkRefusal.toString⟩

/-- A refused key, as reported: its `kid` (if it has a string one) and why.
Never any key bytes. -/
structure RefusedJwk where
  kid : Option String
  reason : JwkRefusal
  deriving Repr, @[expose] DecidableEq, Inhabited

instance : ToString RefusedJwk := ⟨fun r => s!"key {r.kid.getD "<no kid>"}: {r.reason}"⟩

/-- A parsed JWK set: the usable keys, and the candidates that were refused.

**One defective key does not sink the set; it is kept out and reported.** See
`jwksOfKeys` for the decision and its reasons. Keys that are not RS256
candidates at all (another `kty`, `use: enc`, another `alg`) are neither kept
nor reported — RFC 7517 §5's "SHOULD ignore". -/
structure JwkSet where
  keys : List Jwk
  /-- Candidates refused, in document order. Diagnostic only: a
      `RefusedJwk` holds no key bytes and is not a `Jwk`, so nothing can
      select or verify against one. -/
  refused : List RefusedJwk := []
  deriving Inhabited, @[expose] DecidableEq

/-- Why a JWKS could not be used. -/
inductive JwksError where
  /-- The document was not JSON, or not a JSON object. -/
  | badJson
  /-- No `keys` array. -/
  | noKeysArray
  /-- The document parsed but contained no usable signing key. Distinct from
      `noKeysArray`: a well-formed set of only encryption keys, or only keys of
      other types, lands here. Carries the candidates that were refused, so
      "Google published only a 1024-bit key" reads as that and not as "no
      keys". -/
  | noUsableKeys (refused : List RefusedJwk)
  /-- A key in the set carries a member RFC 7518 §7.5 registers as
      **Private** for its `kty` (`d`, `p`, `q`, `dp`, `dq`, `qi`, `oth`, `k`).
      The whole set is refused; the reasons are at `jwksOfKeys`. Carries the
      offending key's `kid` (if it has a string one) so an operator can name
      it — never any key bytes. -/
  | privateKeyMaterial (kid : Option String)
  /-- The JWK Set object names a member twice. RFC 7517 §5: "JWK Set parsers
      MUST either reject JWK Sets with duplicate member names or use a JSON
      parser that returns only the lexically last duplicate member name" —
      rejected. Two `keys` arrays are two key sets, and which one a reader
      trusts is exactly the parser differential the rule is there to close. -/
  | duplicateMember (name : String)
  deriving Repr, @[expose] DecidableEq, Inhabited

def JwksError.toString : JwksError → String
  | .badJson => "JWKS is not a JSON object"
  | .noKeysArray => "JWKS has no \"keys\" array"
  | .noUsableKeys [] => "JWKS contains no usable signing key (RS256 or ES256)"
  | .noUsableKeys refused =>
    s!"JWKS contains no usable signing key (RS256 or ES256); refused: {refused}"
  | .privateKeyMaterial kid =>
    s!"JWKS publishes PRIVATE key material (key {kid.getD "<no kid>"}); \
      the publisher's key is compromised, refusing the whole set"
  | .duplicateMember n => s!"JWKS names member \"{n}\" twice (RFC 7517 §5)"

instance : ToString JwksError := ⟨JwksError.toString⟩

/-- What `parseJwk` made of one JWK. -/
inductive JwkReading where
  /-- A verification key, bound to its algorithm and fit by type. -/
  | usable (key : Jwk)
  /-- Not a candidate: another `kty` or curve, a `use` other than `sig`, an
      `alg` other than the one its key type is used with here. RFC 7517 §5:
      "SHOULD ignore". -/
  | ignored
  /-- A candidate with a defect. -/
  | refused (r : RefusedJwk)

/-- The usable key, if any — what the set keeps. -/
def JwkReading.usable? : JwkReading → Option Jwk
  | .usable k => some k
  | _ => none

/-- The refusal, if any — what the set reports. -/
def JwkReading.refused? : JwkReading → Option RefusedJwk
  | .refused r => some r
  | _ => none

/-- A string member of a JWK, first-wins (`JsonValue.lookup`). -/
def JsonValue.strMember (v : JsonValue) (name : String) : Option String :=
  v.lookup name >>= JsonValue.asString?

/-- The `key_ops` value that permits verification (RFC 7517 §4.3). -/
@[expose] def keyOpVerify : String := "verify"

/-- **The `use` each key operation belongs to** (RFC 7517 §4.2/§4.3): `sign`
and `verify` are the signature operations (`use: sig`); `encrypt`, `decrypt`,
`wrapKey`, `unwrapKey`, `deriveKey` and `deriveBits` are the encryption and
key-derivation operations (`use: enc`). Any other value is an extension
operation — §4.3: "Other values MAY be used" — and belongs to no use this
table knows, so it contradicts neither.

This is the relation §4.3's "the information they convey MUST be consistent"
is read through: RFC 7517 gives the two values of `use` and the operation names
separately, and a `use` of `sig` is exactly the signature operations while
`enc` is the rest. -/
@[expose] def keyOpUse : String → Option String
  | "sign" | "verify" => some "sig"
  | "encrypt" | "decrypt" | "wrapKey" | "unwrapKey" | "deriveKey" | "deriveBits" => some "enc"
  | _ => none

/-- **RFC 7517 §4.3's consistency relation, with the pair that fails it**: when
a JWK states both `use` and `key_ops`, the key's `use` and the first operation
that contradicts it, as `(use, operation)`.

`none` when one of the two members is absent (each is OPTIONAL), when they
agree, when `use` is an extension value (§4.3 states no operation class for it
and there is no sentence by which it could disagree), or when a member is not
the type §4.2/§4.3 gives it (`use` not a string, `key_ops` not an array of
strings). A `key_ops` that is not an array of strings states no `verify` either
and is refused by `keyOpsAllowVerify`'s rule for a key this package would use.
A `use` that is not a string is read as no `use` *here* — the relation has
nothing to compare — and its type (§4.2) is enforced beside it, by
`JwkReading.requireUseString` on a key the candidate rules would use
(2026-11-23).

The reader branches on this function, so "what `parseJwk` accepts is
consistent" is not a theorem about a second implementation (`Jose.Theory`). -/
def JsonValue.useKeyOpsMismatch (v : JsonValue) : Option (String × String) :=
  match v.strMember "use", v.lookup "key_ops" >>= JsonValue.asStringArray? with
  | some u, some ops =>
    let contradicts : String → Bool :=
      match u with
      | "sig" => fun op => keyOpUse op == some "enc"
      | "enc" => fun op => keyOpUse op == some "sig"
      | _ => fun _ => false
    (ops.find? contradicts).map fun op => (u, op)
  | _, _ => none

/-- **May this JWK verify a signature?** RFC 7517 §4.3: `key_ops` "identifies
the operation(s) for which the key is intended to be used"; use of the member
is OPTIONAL. Absent: yes. Present: exactly when it is an array of strings
containing `verify` — so `["sign"]`, `[]`, and a `key_ops` that is not an
array of strings all say no. formality-cose's `P256Key.admitsEs256` is this
rule for COSE keys (RFC 9053 §2.1), and `JwkRefusal.keyOpsWithoutVerify` is
its refusal, so the two packages name one concept alike. -/
def JsonValue.keyOpsAllowVerify (v : JsonValue) : Bool :=
  match v.lookup "key_ops" with
  | none => true
  | some ops => (ops.asStringArray?).any (·.contains keyOpVerify)

/-- **The `key_ops` value repeated in one key's array, if any** (RFC 7517
§4.3: "Duplicate key operation values MUST NOT be present in the array").

The first value occurring again later, when `key_ops` is present and is an
array of strings; `none` when the member is absent, names each value once, or
is not an array of strings — a `key_ops` of the wrong type states no `verify`
either and is refused by `keyOpsAllowVerify`'s rule, so this reads only the
well-typed member. `Parse.firstRepeated` is the detector, so
`firstRepeated_eq_none_iff` turns "no duplicate" into a `Nodup` list. -/
def JsonValue.keyOpsDuplicate? (v : JsonValue) : Option String :=
  match v.lookup "key_ops" >>= JsonValue.asStringArray? with
  | none => none
  | some ops => Parse.firstRepeated ops

/-- RFC 7518 §6.3.1: an RSA public key's `n` and `e` — present, canonical
unpadded base64url, and an RS256 key (`Crypto.Rs256.PublicKey.ofBytes`).

A **non-minimal** `n` or `e` (RFC 7518 §2's Base64urlUInt with a leading zero
octet, a producer's violation) is read for its value, not refused: every rule
of `Crypto.Rs256.Fit` is on the value, and refusing it would refuse real
issuers with no attack to name. The decision is at `Jose.base64urlUInt`. -/
def readRsaKey (v : JsonValue) : Except JwkRefusal Crypto.Rs256.PublicKey := do
  let some nStr := v.strMember "n" | throw (.missingMember "n")
  let some eStr := v.strMember "e" | throw (.missingMember "e")
  let some n := Rfc4648.decode .base64urlUnpadded nStr | throw (.notBase64url "n")
  let some e := Rfc4648.decode .base64urlUnpadded eStr | throw (.notBase64url "e")
  (Crypto.Rs256.PublicKey.ofBytes n e).mapError .unfit

/-- RFC 7518 §6.2.1 for P-256: `x` and `y` present, canonical unpadded
base64url, **exactly 32 octets each** (§6.2.1.2/§6.2.1.3), and a point of the
curve — `Crypto.Es256.PublicKey.ofPoint?`, which decides `P256.OnCurve` itself
rather than asking OpenSSL, so no reader of a JWK Set rests on
`OpenSsl.pointCheck_iff` (the reasons are at that constructor). `crv` is the
caller's (`parseJwk`), because another curve is *ignored* rather than
refused. -/
def readEcPoint (v : JsonValue) : Except JwkRefusal Crypto.Es256.PublicKey := do
  let some xStr := v.strMember "x" | throw (.missingMember "x")
  let some yStr := v.strMember "y" | throw (.missingMember "y")
  let some xb := Rfc4648.decode .base64urlUnpadded xStr | throw (.notBase64url "x")
  let some yb := Rfc4648.decode .base64urlUnpadded yStr | throw (.notBase64url "y")
  let some x := p256Coord? xb | throw (.coordinateLength "x" xb.size)
  let some y := p256Coord? yb | throw (.coordinateLength "y" yb.size)
  match Crypto.Es256.PublicKey.ofPoint? x y with
  | none => throw .notOnCurve
  | some key => pure key

/-- The members' rules of `parseJwk`, **on an object whose names are distinct**
— which only `parseJwk` checks, so this is not a JWK reader by itself: on a
repeated name it reads the first. Separate so that `Jose.Theory`'s statements
about the members (`parseJwk_usable_offers`, …) are about one function, and
the distinctness rule about another. The names it reads are
`readJwkMemberNames`.

This is the reader *before* RFC 7517 §4.2's `use` type, §4.5's `kid` rule and
§4.3's `key_ops` rule, which `readJwkMembers` then applies to a key this one
accepted:
splitting them keeps "which key is ours" (`use`, `kty`, `alg`, `crv`) apart
from "may it verify" (`key_ops`), and RFC 7517 §4.2's `use: enc` a different
kind of statement from §4.3's — the first says the key is not for us
(ignored), the second that it is but not for verifying (refused, reported).

One rule of §4.3 *is* applied here, before the classification: when a JWK
states both `use` and `key_ops` and they disagree, the key's own statements no
longer say which purpose it serves, so it is refused (`JwkRefusal.
useKeyOpsInconsistent`) whatever it claims — the same treatment a repeated
`use` gets. An agreeing pair changes nothing, so a key the publisher wrote
`use: sig, key_ops: ["verify"]` for is read as before. -/
def readJwkCandidate (v : JsonValue) : JwkReading :=
  let kid := v.strMember "kid"
  let refuse (r : JwkRefusal) : JwkReading := .refused { kid, reason := r }
  match v.useKeyOpsMismatch with
  | some (u, op) =>
    -- RFC 7517 §4.3: the two members contradict each other, so the key cannot
    -- be classified — the disagreement is reported whatever the key claims.
    refuse (.useKeyOpsInconsistent u op)
  | none =>
    -- `use` and `alg`, if present, must be `sig` and the key type's algorithm.
    let offers (name want : String) : Bool := (v.strMember name).all (· == want)
    match v.strMember "kty" with
    | none => .ignored
    | some kty =>
      if !offers "use" "sig" then .ignored
      else if kty == "RSA" then
        if !offers "alg" Alg.rs256.wire then .ignored
        else match readRsaKey v with
          | .ok key => .usable { kid, key := .rs256 key }
          | .error r => refuse r
      else if kty == "EC" then
        if !offers "alg" Alg.es256.wire then .ignored
        else match v.strMember "crv" with
          | none => refuse (.missingMember "crv")
          | some crv =>
            if crv != "P-256" then .ignored
            else match readEcPoint v with
              | .ok key => .usable { kid, key := .es256 key }
              | .error r => refuse r
      else .ignored

/-- **RFC 7517 §4.2 over a reading**: a key this package would use, whose `use`
is present and not a string, is not used — it is refused and reported
(`JwkRefusal.useNotString`), never read as no restriction. A key that is not
ours (`.ignored`) or already refused keeps its answer: `use` decides *which*
keys are ours, so a malformed one on a key for another purpose is not ours to
fault (RFC 7517 §5).

`use: enc` is not a defect and never reaches this gate — it makes the key not
ours (`.ignored`), the publisher having said so. What this refuses is a `use`
that says nothing at all, which the candidate rules could only read as the
absence of a statement. -/
def JwkReading.requireUseString (v : JsonValue) : JwkReading → JwkReading
  | .usable k =>
    match v.lookup "use" with
    | none => .usable k
    | some u =>
      match u.asString? with
      | some _ => .usable k
      | none => .refused { kid := v.strMember "kid", reason := .useNotString }
  | other => other

/-- **RFC 7517 §4.5 over a reading**: a key this package would use, whose
`kid` is present and not a string, is not used — it is refused and reported
(`JwkRefusal.kidNotString`), never read as an unnamed key. A key that is not
ours (`.ignored`) or already refused keeps its answer: its `kid` is read only
to select among the keys we use, so a malformed one on a key for another
purpose is not ours to fault (RFC 7517 §5). -/
def JwkReading.requireKidString (v : JsonValue) : JwkReading → JwkReading
  | .usable k =>
    match v.lookup "kid" with
    | none => .usable k
    | some kid =>
      match kid.asString? with
      | some _ => .usable k
      | none => .refused { kid := none, reason := .kidNotString }
  | other => other

/-- **RFC 7517 §4.3 over a reading, the member's first rule: `key_ops` may
not repeat a value.** A key this package would use, whose `key_ops` names one
operation value twice, is not used — it is refused and reported
(`JwkRefusal.keyOpsDuplicate`), naming the repeated value. A key that is not
ours (`.ignored`) or already refused keeps its answer, so the rule narrows
nothing it should not (RFC 7517 §5).

The rule sits here, with `requireVerifyOp`, rather than with the candidate
rules: a duplicated `key_ops` leaves the key's purpose decidable (`use`,
`kty`, `alg` still say what it is), so unlike a repeated member name or a
`use`/`key_ops` contradiction it is the concern only of a key this package
would otherwise use. -/
def JwkReading.requireDistinctKeyOps (v : JsonValue) : JwkReading → JwkReading
  | .usable k =>
    match v.keyOpsDuplicate? with
    | some op => .refused { kid := v.strMember "kid", reason := .keyOpsDuplicate op }
    | none => .usable k
  | other => other

/-- **RFC 7517 §4.3 over a reading, the second rule**: a key this package
would use, whose publisher stated `key_ops` without `"verify"`, is not used to
verify — it is refused and reported (`JwkRefusal.keyOpsWithoutVerify`). A key
that is not ours (`.ignored`) or already refused keeps its answer, so the rule
narrows nothing it should not. -/
def JwkReading.requireVerifyOp (v : JsonValue) : JwkReading → JwkReading
  | .usable k =>
    if v.keyOpsAllowVerify then .usable k
    else .refused { kid := v.strMember "kid", reason := .keyOpsWithoutVerify }
  | other => other

/-- **The `key_ops` gate: both rules RFC 7517 §4.3 states about the member**,
in the order an operator reads the report — the values are distinct
(`requireDistinctKeyOps`: "Duplicate key operation values MUST NOT be present
in the array"), then the member permits verifying (`requireVerifyOp`). A
`key_ops` that is both duplicated and without `verify` is reported as the
malformed member it is, not as a key marked for another purpose. -/
def JwkReading.requireKeyOps (v : JsonValue) : JwkReading → JwkReading :=
  fun r => (r.requireDistinctKeyOps v).requireVerifyOp v

/-- **Read one JWK's members**: the candidate rules (`readJwkCandidate`,
§4.3's `use`/`key_ops` consistency among them), then §4.2's `use` type,
§4.5's `kid` type and §4.3's `key_ops` gate (distinct values, then `verify`)
on the key those rules would use. -/
def readJwkMembers (v : JsonValue) : JwkReading :=
  (((readJwkCandidate v).requireUseString v).requireKidString v).requireKeyOps v

/-- **The member names a JWK is read by**: RFC 7517 §4's `kty`, `use`, `alg`,
`kid` and §4.3's `key_ops`; RFC 7518 §6.3.1's `n`, `e`; §6.2.1's `crv`, `x`,
`y`. Every other member is ignored (RFC 7517 §4: "if not understood by
implementations encountering them, they MUST be ignored"), which
`Jose.Theory.parseJwk_congr` states. The private members of RFC 7518 §7.5 are
not in the list because they are not *read*: they are understood, and refuse
the whole set (`jwksOfKeys`). -/
@[expose] def readJwkMemberNames : List String :=
  ["kty", "use", "alg", "kid", "key_ops", "n", "e", "crv", "x", "y"]

/--
Read one JWK: a verification key bound to its algorithm, a key for some other
purpose, or a defective candidate.

**Ignored** (not for us) unless:
* `use` is absent or `"sig"` — RFC 7517 §4.2. A key published for *encryption*
  must never be pressed into service verifying signatures;
* `kty` is `"RSA"` or `"EC"` — we have no other verifier;
* `alg` is absent or the one algorithm this key type is used with here —
  `RS256` for RSA, `ES256` for EC — RFC 7517 §4.4. A key the publisher marked
  for a different algorithm (`PS256`, `ES384`) is not a candidate;
* for EC, `crv` is `"P-256"` (another curve is not understood here).

**Refused** (for us, but defective — or unclassifiable):
* any key whose member names repeat (RFC 7517 §4), checked first: with a
  repeated `kty` there is no saying whether the key is for us, and with a
  repeated `n` no saying which key it is;
* any key that states both `use` and `key_ops` and they **disagree** (RFC 7517
  §4.3: "if both are used, the information they convey MUST be consistent"),
  checked with the repeated names: the key's own statements contradict each
  other, so which purpose it serves is not decidable and it is reported
  whatever it claims to be. A pair that agrees is read as before; an extension
  operation value contradicts neither `use` (`keyOpUse`);
* any key that states `key_ops` without `"verify"` (RFC 7517 §4.3) — the
  publisher said what the key is for, and it is not verifying. Checked after
  `use`/`alg`/`kty` have decided the key is ours, so a key for another purpose
  stays `ignored` rather than being reported as a defect;
* any key that names one operation value twice in `key_ops` (RFC 7517 §4.3:
  "Duplicate key operation values MUST NOT be present in the array"), also on a
  key that is ours, and before the `verify` rule: the member is malformed
  before it can be read as stating a purpose. A repeated `verify` changes
  nothing `keyOpsAllowVerify` decides, so the rule's justification is stated
  at `JwkRefusal.keyOpsDuplicate`;
* a `key_ops` that is not an array of strings is a malformed member of a key
  that is ours: it does not state `verify`, and lands with the point above;
* a `kid` that is present and not a string (RFC 7517 §4.5: "The "kid" value is
  a case-sensitive string"). Checked with `key_ops`, on a key that is ours:
  refused, never read as an unnamed key;
* a `use` that is present and not a string (RFC 7517 §4.2: "The "use" value is
  a case-sensitive string"). Checked first, on a key that is ours: refused,
  never read as no restriction;
* RSA (RFC 7518 §6.3.1) unless `n` and `e` are present, decode as canonical
  unpadded base64url, and are a `Crypto.Rs256.PublicKey`: at least 2048 bits
  (RFC 7518 §3.3) and an odd `e ≥ 3` (RFC 8017 §3.1);
* EC (RFC 7518 §6.2.1) unless `crv`, `x` and `y` are present, `x` and `y`
  decode as canonical unpadded base64url to **exactly 32 octets** each
  (§6.2.1.2/§6.2.1.3), and `(x, y)` is a point of P-256 — `P256.OnCurve`,
  decided (`Crypto.Es256.PublicKey.ofPoint?`), so an invalid-curve key is
  refused here and has no inhabitant downstream.

**The algorithm is bound here, once.** An absent `alg` is not "any
algorithm": RSA keys are bound to RS256 and P-256 keys to ES256, the only
algorithm this package runs over each (RFC 8725 §3.1: "Each key MUST be used
with exactly one algorithm"). A present `alg` can only narrow — never move a key
to an algorithm its type is not bound to.

Neither ignoring nor refusing is an error for the set: a JWKS legitimately
contains keys for purposes we do not handle, and one such key must not make
the whole set unusable. The difference is that a refusal is *reported*
(`JwkSet.refused`).
-/
def parseJwk (v : JsonValue) : JwkReading :=
  match v.duplicateName? with
  | some n =>
    -- A repeated `kid` is reported as neither value.
    .refused { kid := if n == "kid" then none else v.strMember "kid", reason := .duplicateMember n }
  | none => readJwkMembers v

/-! ## Private key material in a received set

**The decision: a JWK Set carrying private key material is refused whole.**
Before 2026-10-16 `parseJwks` read `n` and `e` and silently ignored `d`, `p`,
`q`, `dp`, `dq`, `qi` — so a provider publishing its RSA *signing* key was
accepted as if nothing were wrong.

The sources, and why they point at refusal rather than at ignoring:

* **OpenID Connect Discovery 1.0 §3, `jwks_uri`:** "The JWK Set MUST NOT
  contain private or symmetric key values." For an OP the document we refuse is
  non-conforming, so refusing it costs no interoperability with any conforming
  peer — the "careful in what we refuse" condition of CLAUDE.md is met.
* **RFC 7517 §9.2:** "Private and symmetric keys MUST be protected from
  disclosure to unintended parties." A `jwks_uri` is served to anyone; a private
  member there *is* the disclosure. RFC 8414 §2 (plain OAuth AS metadata) has no
  sentence of its own on this, so for a non-OIDC AS the rule we enforce is
  §9.2's MUST seen from the receiving side — still a refusal only of a peer
  already in violation.
* **RFC 7517 §9.1:** trust in a key is no more than trust in how it was
  obtained. A key whose private half was published to the world authenticates
  nothing: *anyone* who fetched the set can sign. Ignoring the private members
  and keeping `n`/`e` — the old behaviour — would go on accepting tokens the
  whole internet can forge.
* **RFC 7517 §4 / §5 do not say otherwise.** §4's "MUST be ignored" covers
  members "not understood"; these members are registered and understood (RFC
  7518 §7.5, Information Class: Private). §5's "SHOULD ignore JWKs … out of the
  supported ranges" would at most drop the one key — but a publisher that leaks
  one signing key has shown it does not control its key material, and a silent
  partial acceptance hides that from the operator who must rotate. Refusal is
  loud; dropping is not. That last step (whole set, not one key) is our choice,
  a declared **Formality strengthening** over §5's per-key SHOULD.

Which members count: exactly those RFC 7518 §7.5 registers with Information
Class **Private**, *for the key's own `kty`* — plus RFC 8037 §2's OKP `d`. A
member name is private only relative to its key type (an `RSA` key's extension
member that happens to be called `k` is not a symmetric key), so the table is
per `kty` rather than a flat list of names. -/

/-- The members RFC 7518 §7.5 registers as **Private** for a key type (RFC
8037 §2 for `OKP`). An unregistered `kty` has none we can name. -/
@[expose] def privateMemberNames : (kty : String) → List String
  | "RSA" => ["d", "p", "q", "dp", "dq", "qi", "oth"]  -- RFC 7518 §6.3.2
  | "EC"  => ["d"]                                      -- RFC 7518 §6.2.2
  | "OKP" => ["d"]                                      -- RFC 8037 §2
  | "oct" => ["k"]                                      -- RFC 7518 §6.4.1
  | _     => []

/-- Does this JWK carry a private member for its key type?

Reads **every** member and **every** `kty`, not the first-wins `lookup`: a
duplicated `kty` or a duplicated `d` must not hide the material from this
check while some other JSON reader sees it. A key whose `kty` is absent or not
a string has no registered private members, so nothing is flagged — such a key
is ignored by `parseJwk` anyway. -/
def JsonValue.hasPrivateMember : JsonValue → Bool
  | .obj fields =>
    let ktys := fields.filterMap fun (n, v) => if n == "kty" then v.asString? else none
    fields.any fun (n, _) => ktys.any fun t => (privateMemberNames t).contains n
  | _ => false

/-- The rule over a set's `keys` array: refuse private material anywhere in it,
then keep the usable keys and report the refused ones.

**A defective key is dropped and reported; the rest of the set stands.** The
decision, and why it differs from private material's:

* **RFC 7517 §5:** "Implementations SHOULD ignore JWKs within a JWK Set that
  use "kty" (key type) values that are not understood by them, that are
  missing required members, or for which values are out of the supported
  ranges." A 1024-bit modulus is a value out of the supported range, word for
  word; a key without `n` is missing a required member. So the standard's
  answer is per key, and following it refuses no conforming peer.
* **Dropping it fails closed.** A dropped key verifies nothing: a token signed
  by it finds no candidate (`unknownKeyId` when it names the `kid`) or no
  verifying key. Refusing the whole set as well would add no security — the
  other keys are not weakened by a short neighbour — and would take down
  sign-in for every user of a provider rotating an old key out.
* **Private material is different in kind.** A set with a published `d` shows
  its publisher does not control its key material, which casts doubt on every
  key in it; a short key shows only that *that* key is weak. Hence that case
  refuses the whole set (above), and this one does not.
* **"Ignore" must not mean "silent".** RFC 7517 §5's SHOULD is about what to
  *use*; an operator still needs to know that the provider published a key
  this stack will not trust, before the day it is the only one. So a refused
  candidate is kept in `JwkSet.refused` (and in `noUsableKeys` when it was the
  only one), with its `kid` and the rule it broke. Keys that are simply not
  for us (another `kty`, `use: enc`) are not reported: that is the ordinary
  content of a JWKS, not a defect.

Split from `parseJwks` so the theorems in `Jose.Theory` are about this function
rather than about the text parser. -/
def jwksOfKeys (items : List JsonValue) : Except JwksError JwkSet :=
  match items.find? JsonValue.hasPrivateMember with
  | some bad => .error (.privateKeyMaterial (bad.lookup "kid" >>= JsonValue.asString?))
  | none =>
    let readings := items.map parseJwk
    let keys := readings.filterMap JwkReading.usable?
    let refused := readings.filterMap JwkReading.refused?
    if keys.isEmpty then .error (.noUsableKeys refused) else .ok { keys, refused }

/-- **Read a JWK Set object** (RFC 7517 §5): its member names distinct, a
`keys` member holding an array, and that array through `jwksOfKeys`. Every
other member is ignored — "if not understood by implementations encountering
them, they MUST be ignored" — by never being looked at
(`Jose.Theory.jwksOfJson_congr`). -/
def jwksOfJson (json : JsonValue) : Except JwksError JwkSet := do
  if let some n := json.duplicateName? then throw (.duplicateMember n)
  let keysVal ← match json.lookup "keys" with
    | some (.arr items) => pure items
    | _ => throw .noKeysArray
  jwksOfKeys keysVal

/-- Parse a JWK Set document. A set carrying private key material is refused
whole (`JwksError.privateKeyMaterial`; the reasons are in the section above),
and so is one whose member names repeat (`JwksError.duplicateMember`). -/
def parseJwks (document : String) : Except JwksError JwkSet := do
  let json ← match Json.parse document with
    | some (.obj f) => pure (JsonValue.obj f)
    | _ => throw .badJson
  jwksOfJson json

/--
Select the candidate keys for a token whose header carries `kid`.

**Why this returns a LIST rather than one key.** If the token names a `kid`, we
return the matching key(s) — normally exactly one. If it names none, we return
*every* key in the set, and the caller tries each. Trying every key is safe: a
signature either verifies under a key or it does not, and `kid` is a routing
hint, not a security control (RFC 7515 §4.1.4). Treating a `kid` mismatch as an
independent security failure would add a way to reject valid tokens during key
rotation without adding any security — Google rotates keys and a token signed
with a key still in the published set is legitimate.

**The one thing that would be wrong** is falling back to "try every key" when a
named `kid` is present but absent from the set. That is a key-rotation *miss*,
and the honest answer is to refetch the JWKS, not to hunt for a key that happens
to work. Hence: a named-but-absent `kid` yields the empty list.
-/
def selectKeys (set : JwkSet) (kid : Option String) : List Jwk :=
  match kid with
  | none => set.keys
  | some k => set.keys.filter (fun key => key.kid == some k)

/-! ## Publishing a JWK Set: public keys only

RFC 7517 §5 publishes a set so that others can **verify**; OIDC Discovery 1.0
§3 says the set at `jwks_uri` "MUST NOT contain private or symmetric key
values". Publishing `d` (or `k`) hands the signing key to everyone who fetches
the document.

**The rule is made unrepresentable rather than checked.** `PublishedJwks` is
the only thing this module serializes as a JWK Set, and it holds `PublicJwk`s,
which have no field a private member could come from: a `kid` and a
`VerificationKey`, whose constructors hold public key material only (an RSA
`n`/`e`, a P-256 point). The serializer's member names are a fixed list per
algorithm (`publicMemberNames`), and `Jose.Theory` proves those lists are
disjoint from the private ones and that what we publish passes our own
parser's rule.

**Where the private half lives.** In this stack it is `Crypto.SigningKey`
(`Crypto.RsaSign`): opaque PEM bytes, no `Repr`, no `ToString` — and this
package does not import `Crypto.RsaSign` at all, so no function here *can*
serialize one. A server's `SigningKey.load` returns `(SigningKey × RsaPublic)`
already split (and, since 2026-11-10, the key carries the same half as
`SigningKey.publicKey`), and a `PublicJwk` is built from it —
`Jose.SigningKey.publicJwk` in the producer's module does exactly that, for
RS256 and ES256 keys alike. (It holds a `VerificationKey`, whose key types —
`Crypto.Rs256.PublicKey`, which `Crypto.RsaPublic` abbreviates, and
`Crypto.Es256.PublicKey` — live in the *verify* modules `Crypto.Rsa` and
`Crypto.Es256`, so this module, and the
`Jose` root a relying party imports, keep not importing the signing module: a
relying party that parses JWK Sets must not bring a signer into scope. The
producer's half is `Jose.Rfc.Rfc7515.Sign`, which `Jose` does not import.)

**What the type does not guarantee.** For RSA, that the bytes in `n` are a
modulus and not, say, `d` passed by mistake: the key's proof says the bytes are a number of
at least 2048 bits, not which number. In the real
stack `n`/`e` come from OpenSSL (`Crypto.publicBytesOfPem`), and `SigningKey.load`
checks the key's own probe signature verifies under exactly that `(n, e)` — a
private exponent in `n` would fail that probe. That is a runtime check against
OpenSSL, not a theorem. For P-256 the type does no better — about half of
all 32-octet strings are the `x` of some point, so a scalar *could* be
published as one — but the mistake cannot be written: the scalar is a
`private` field of `Crypto.Es256.SigningKey`, read only by formality-crypto's
`sign`, and the key's public point comes from OpenSSL's `generate`. -/

/-- One public key as we publish it: RFC 7517 §4.5's `kid` and a
verification key — RSA (RFC 7518 §6.3.1: `n`, `e`) or P-256 (§6.2.1: `crv`,
`x`, `y`). `use: sig` (RFC 7517 §4.2) is fixed, and `kty` (§4.1) and `alg`
(§4.4) are functions of the key's constructor, so a published key cannot name
an algorithm other than the one our verifier binds it to
(`Jose.Theory.PublicJwk.toVerifierKey_alg`). **No field can hold private
material** — that absence is the guarantee.

Until 2026-11-10 the key was a `Crypto.Rs256.PublicKey`, so an ES256 signer
(`Jose.SigningKey .es256`) had nothing to publish. The key is now the very
type a verifier takes (`VerificationKey`), which carries each type's fitness:
an RSA key RFC 7518 §3.3 allows, a P-256 key that is a point of
the curve (`Crypto.Es256.PublicKey.onCurve`, the type a WebAuthn library's
credentials hold too) — strict in what we produce. -/
structure PublicJwk where
  /-- Always named: a verifier selects by `kid`, and OIDC Core §10.1.1's
  rotation scheme depends on it. -/
  kid : String
  /-- The key, bound to its one algorithm. In the running stack: `.rs256` of
  the `Crypto.RsaPublic` that `SigningKey.load` returned, or `.es256` of a
  `Crypto.Es256.SigningKey`'s `publicKey` (`Jose.SigningKey.publicJwk`). -/
  key : VerificationKey
  deriving @[expose] DecidableEq

/-- The member names a published key of algorithm `a` carries, in order. A
constant per algorithm: the serializer cannot emit a name not in its list. -/
@[expose] def publicMemberNames : Alg → List String
  | .rs256 => ["kty", "use", "alg", "kid", "n", "e"]
  | .es256 => ["kty", "use", "alg", "kid", "crv", "x", "y"]

/-- **The key-type members of a published key**: RSA's `n` and `e` are RFC
7518 §2's Base64urlUInt (`base64urlUInt`) — the key's *values*, in their
minimal octets, whatever octets the key was built from
(`Jose.Theory.PublicJwk.uint_members_minimal`; 65537 is `AQAB`,
`Jose.Theory.PublicJwk.e_aqab`). P-256's `x` and `y` are the opposite:
**the full 32 octets** of each coordinate (§6.2.1.2/§6.2.1.3,
`base64urlCoord`; `Jose.Theory.PublicJwk.coord_members_full`), and `crv` is
`P-256` (§6.2.1.1). -/
@[expose] def VerificationKey.publicMembers : VerificationKey → List (String × String)
  | .rs256 k => [("n", base64urlUInt k.n), ("e", base64urlUInt k.e)]
  | .es256 k => [("crv", "P-256"), ("x", base64urlCoord k.x), ("y", base64urlCoord k.y)]

/-- **The wire members of one published key** — the single definition both
renderings below are made from, so the theorems about it are theorems about
the document actually served. `kty` and `alg` are the key's constructor's
(`VerificationKey.kty`, `VerificationKey.alg`), never a value beside it. -/
@[expose] def PublicJwk.members (k : PublicJwk) : List (String × String) :=
  [ ("kty", k.key.kty), ("use", "sig"), ("alg", k.key.alg.wire)
  , ("kid", k.kid) ] ++ k.key.publicMembers

/-- The key as this package's JSON value — the shape `parseJwk` and
`JsonValue.hasPrivateMember` read. -/
@[expose] def PublicJwk.toJsonValue (k : PublicJwk) : JsonValue :=
  .obj (k.members.map fun (n, v) => (n, .str v))

/-- The same key as the verifier consumes it: built from the same value, not
re-parsed from the published document, and bound to the algorithm the
published `alg` member names (`Jose.Theory.PublicJwk.toVerifierKey_alg`). It
is the key's canonical form (`VerificationKey.canonical`) — the octets
`members` publishes — so our own reader reads the published key back as
exactly this one (`Jose.Theory.PublicJwk.parseJwk_reads_back`), not merely as
an equal value. -/
def PublicJwk.toVerifierKey (k : PublicJwk) : Jwk :=
  { kid := some k.kid, key := k.key.canonical }

/-- **A JWK Set fit to publish.** It can hold only `PublicJwk`s, so there is no
value of this type whose serialization carries a private member; and its keys'
`kid`s are distinct, so no value of it is a set in which one `kid` names two
keys (RFC 7517 §4.5: "different keys within the JWK Set SHOULD use distinct
"kid" values" — a best practice taken by type, strict in what we produce).

`kids_distinct` is discharged by `simp` when the list is written out, as every
publisher on the stack writes it (one key); a publisher rotating keys supplies
the proof, which is the point. -/
structure PublishedJwks where
  keys : List PublicJwk
  /-- RFC 7517 §4.5, by type. -/
  kids_distinct : (keys.map PublicJwk.kid).Nodup := by simp

/-- A set from keys whose `kid`s are not known to be distinct until run time
(a rotation read from configuration): the set, or `none` if two keys share a
`kid` — the publisher must not serve that set, so it does not get one. -/
def PublishedJwks.ofKeys? (keys : List PublicJwk) : Option PublishedJwks :=
  if h : (keys.map PublicJwk.kid).Nodup then some ⟨keys, h⟩ else none

/-- Each key's wire members — what `toJson` renders. -/
@[expose] def PublishedJwks.wire (s : PublishedJwks) : List (List (String × String)) :=
  s.keys.map PublicJwk.members

/-- **The JWK Set document** (RFC 7517 §5): one member, `keys`, an array of
the published keys, each rendered by `PublicJwk.toJsonValue` from its `members`
and nothing else — so the theorems about `members` (no private name, `kty` and
`alg` the key's own, minimal Base64urlUInt) are theorems about the document
served.

Lean-free since 2026-11-11. Until then this was `toJson :
Lean.Json`, built with `Lean.Json.mkObj`, which sorts each object's members.
Through formality-parse's bridge (`Rfc8259.JsonValue.toLean`, which
sorts the same way) the bytes are the old ones; but since 2026-11-12 no route
lowers a document through the bridge: `/jwks` is written by the web framework's
`jsonText`, members in `members`' order (`kty`, `use`, `alg`, `kid`, then the
key's) — the same JSON object as the old document (RFC 8259 §4: an object is
unordered), not the same bytes. All three are a build-time differential,
`Jose.LeanJson` (since 2026-11-12; until then `josetest` checked the bridge's bytes
and this docstring called them the served ones). Nothing signs a JWK Set. -/
@[expose] def PublishedJwks.toJson (s : PublishedJwks) : JsonValue :=
  .obj [("keys", .arr (s.keys.map PublicJwk.toJsonValue))]

/-- The key set a resource server or RP verifies with, built from the same
published value (so what is published and what is trusted are one fact). -/
def PublishedJwks.toJwkSet (s : PublishedJwks) : JwkSet :=
  { keys := s.keys.map PublicJwk.toVerifierKey }

/-! The conversions' laws: `toVerifierKey` and `toJwkSet` are hidden;
a client reads what they build through these, each the definition's own
equation, `(rfl)`. -/

@[simp] theorem PublicJwk.toVerifierKey_kid (k : PublicJwk) : k.toVerifierKey.kid = some k.kid := (rfl)

@[simp] theorem PublicJwk.toVerifierKey_key (k : PublicJwk) : k.toVerifierKey.key = k.key.canonical := (rfl)

@[simp] theorem PublishedJwks.toJwkSet_keys (s : PublishedJwks) :
    s.toJwkSet.keys = s.keys.map PublicJwk.toVerifierKey := (rfl)

end Jose
