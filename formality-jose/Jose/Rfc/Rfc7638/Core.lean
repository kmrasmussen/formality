-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7517
public import Parse.Distinct
public import Rfc8259.ValueFast

public section

/-!
# JWK Thumbprint (RFC 7638): everything but the digest

**The split (2026-11-12).** This module is the thumbprint *without*
the hash: the canonical form, a key's hash input, and the `JwkThumbprint` a `jkt`
is read into. The digest itself, `VerificationKey.thumbprint`, is in
`Jose.Rfc.Rfc7638`, over the host's `Crypto.Sha256.Backend` (since 2026-11-14;
until then it was OpenSSL's, in a `Jose.Rfc.Rfc7638.Openssl` now deleted). A
reader of `cnf.jkt` (the OAuth layer's `Rfc7800`, on every access token's path)
needs the type, not the hash, so it imports this module and its run-time
closure does not reach `Crypto.Hmac` — pinned in `Jose.All`.


"The thumbprint of a JSON Web Key (JWK) is computed as follows: 1. Construct a
JSON object … containing only the required members of a JWK representing the
key and with no whitespace or line breaks … and with the required members
ordered lexicographically by the Unicode code points of the member names. …
2. Hash the octets of the UTF-8 representation of this JSON object with a
cryptographic hash function H." (§3). With H = SHA-256 and the digest
base64url-encoded, the result is the **JWK SHA-256 Thumbprint**, the value of
RFC 9449's `cnf.jkt` and the identity a DPoP proof's key is bound by.

## Two halves, kept apart

* **The canonical form, over member lists** (`canonicalJson`) — the rule of
  §3 step 1 and §3.3 as a total function of a list of `(name, value)` string
  members and the key type's required names. It **refuses** a list naming a
  member twice (RFC 7517 §4), a member that is not required (§3: "containing
  only the required members"), a required member it lacks, and a name or
  value holding a character JSON must escape (§3.3: "MUST be represented
  without being escaped … thumbprints of JWKs that require such characters
  are not defined"). On success it prints the required members in their
  code-point order. `Jose.Theory.Thumbprint` proves it **order-independent**
  (`canonicalJson_perm`) and states exactly what it accepts
  (`canonicalJson_ok_iff`).

* **The thumbprint of a key** (`VerificationKey.thumbprint`) — of a *key*,
  never of a received document. The hash input is the canonical form of the
  key's own required members (`VerificationKey.thumbprintMembers`: `kty` and
  the members `PublicJwk` publishes), which are written from the key's
  values: an RSA key's `n` and `e` as RFC 7518 §2's minimal Base64urlUInt, a
  P-256 key's `x` and `y` as their full 32 octets. That is RFC 7638 §7's
  condition for a thumbprint to identify a key — "JWK Thumbprint values can
  only be relied upon to be unique for a given key if the implementation also
  validates that the correct representation of the key is used" — met by
  construction rather than by validation: an RSA key received with
  `"e":"AAEAAQ"` has the thumbprint of the same key written `"AQAB"`
  (`Jose.Theory.Thumbprint.thumbprint_value_congr`), and optional members
  (`kid`, `use`, `alg`) cannot reach the hash because a `VerificationKey` has
  none (§3.2.2).

The hash is SHA-256 by the host's `Crypto.Sha256.Backend`, applied in
`Jose.Rfc.Rfc7638`: nothing cryptographic is computed in this module, and what
is proved here is of the hash *input*. That every backend is FIPS 180-4's
SHA-256 is formality-crypto's (`Sha256.Backend.hash_eq`); RFC 9449 §6.1's
example thumbprint is a kernel-checked theorem
(`Jose.Theory.Thumbprint.thumbprint_rfc9449`), and the suite checks RFC 7638
§3.1's own example end to end.

**Only SHA-256.** §3.4 leaves the hash to the application; RFC 9449 §6.1 fixes
SHA-256 for `jkt`, and no other use exists on this stack, so there is no hash
parameter to get wrong.
-/

/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

* **Spelling** — `printMember`, `printMembers`, `printObject`,
  `VerificationKey.thumbprintMembers`, `thumbprintInput`: RFC 7638 §3's
  input, whose exact bytes are hashed; a thumbprint is that digest.
* **Tables** — `VerificationKey.requiredNames` (§3.2's required members).
* **Derived decidable equality.**
* **Hidden** — `escapeFree`, `canonicalRefusal`, `canonicalJson` (through
  `Jose.Theory.Thumbprint`'s laws) and the reader `JwkThumbprint.ofWire?`
  (through `ofWire?_wire`). -/

namespace Jose

/-! ## The canonical form (§3 step 1, §3.3) -/

/-- Why a member list has no RFC 7638 hash input. Carries a member *name*:
the input is a key's members, public by definition, and the name is what a
caller needs to see which rule failed. -/
inductive ThumbprintError where
  /-- A member name occurs twice (RFC 7517 §4: "The member names within a JWK
      MUST be unique"); which value to hash would be a parser's choice. -/
  | duplicateMember (name : String)
  /-- A member that is not one of the key type's required members (§3: the
      object contains "only the required members"). -/
  | extraMember (name : String)
  /-- A required member is absent. -/
  | missingMember (name : String)
  /-- A name or value holds a character JSON escapes — `"`, `\`, or a control
      character U+0000–U+001F (§3.3: "thumbprints of JWKs that require such
      characters are not defined by this specification"). -/
  | needsEscape (name : String)
  deriving Repr, @[expose] DecidableEq, Inhabited

def ThumbprintError.toString : ThumbprintError → String
  | .duplicateMember n => s!"member \"{n}\" occurs twice (RFC 7517 §4)"
  | .extraMember n => s!"member \"{n}\" is not a required member (RFC 7638 §3)"
  | .missingMember n => s!"required member \"{n}\" is absent (RFC 7638 §3.2)"
  | .needsEscape n => s!"member \"{n}\" holds a character JSON escapes (RFC 7638 §3.3)"

instance : ToString ThumbprintError := ⟨ThumbprintError.toString⟩

/-- **A string that JSON writes as itself**, between quotation marks: no
character RFC 8259 §7 requires to be escaped — quotation mark, reverse
solidus, U+0000 through U+001F, exactly RFC 7638 §3.3's list. The predicate is
formality-rfc8259's printer's own (`Rfc8259.JsonValue.Fast.needsEscape`:
"does `escapeChar` change `c`?"), not a second statement of the rule. -/
def escapeFree (s : String) : Bool := !s.toList.any Rfc8259.JsonValue.Fast.needsEscape

/-- One member, printed with no whitespace: `"name":"value"`. Exact JSON for
escape-free strings, which is the only case it is used in. -/
@[expose] def printMember (m : String × String) : String := "\"" ++ m.1 ++ "\":\"" ++ m.2 ++ "\""

/-- Members printed one after another, separated by `,` and nothing else. -/
@[expose] def printMembers : List (String × String) → String
  | [] => ""
  | [m] => printMember m
  | m :: rest => printMember m ++ "," ++ printMembers rest

/-- An object of string members, in the given order, with no whitespace or
line breaks (§3 step 1). -/
@[expose] def printObject (ms : List (String × String)) : String :=
  "{" ++ printMembers ms ++ "}"

/-- **Why a member list has no canonical form, if it has none** (§3, §3.3),
for a key type whose required member names are `required`. Checked in this
order: a repeated name, a name not in `required`, a required name absent, a
name or value needing an escape. `none` means the list is fit to hash. -/
def canonicalRefusal (required : List String) (members : List (String × String)) :
    Option ThumbprintError :=
  let names := members.map Prod.fst
  match Parse.firstRepeated names with
  | some n => some (.duplicateMember n)
  | none =>
  match names.find? (fun n => !required.contains n) with
  | some n => some (.extraMember n)
  | none =>
  match required.find? (fun n => !names.contains n) with
  | some n => some (.missingMember n)
  | none => (members.find? (fun m => !(escapeFree m.1 && escapeFree m.2))).map (.needsEscape ·.1)

/-- **The canonical JSON of a member list** (§3 step 1, §3.3), for a key type
whose required member names are `required`, listed in code-point order.

Refused as `canonicalRefusal` says. Accepted: the required members, in
`required`'s order, each with its value, printed with no whitespace. Because
the output is written by walking `required` and looking each name up, the
member list's own order cannot reach it
(`Jose.Theory.Thumbprint.canonicalJson_perm`). -/
def canonicalJson (required : List String) (members : List (String × String)) :
    Except ThumbprintError String :=
  match canonicalRefusal required members with
  | some e => .error e
  | none => .ok (printObject (required.map fun n => (n, (members.lookup n).getD "")))

/-! ## The thumbprint of a key (§3.2) -/

/-- **The required members of a key's type, in code-point order** (§3.2): for
an elliptic-curve public key `crv`, `kty`, `x`, `y`; for an RSA public key
`e`, `kty`, `n`. The constructor decides it — there is no `kty` string to
misread. -/
@[expose] def VerificationKey.requiredNames : VerificationKey → List String
  | .rs256 _ => ["e", "kty", "n"]
  | .es256 _ => ["crv", "kty", "x", "y"]

/-- **The key's required members, as this stack writes them**: `kty` and the
key-type members `PublicJwk` publishes (`VerificationKey.publicMembers`) — the
key's values, an RSA key's `n` and `e` in their minimal octets (RFC 7518 §2),
a P-256 key's coordinates in their full 32 octets (RFC 7518 §6.2.1.2). -/
@[expose] def VerificationKey.thumbprintMembers (k : VerificationKey) : List (String × String) :=
  ("kty", k.kty) :: k.publicMembers

/-- **The hash input** (§3 step 1): the canonical JSON of the key's required
members, written out per key type. `Jose.Theory.Thumbprint.canonicalJson_thumbprintMembers`
proves it is `canonicalJson` of `thumbprintMembers` — the general rule's
output, not a second definition of it. -/
@[expose] def VerificationKey.thumbprintInput (k : VerificationKey) : String :=
  printObject (k.requiredNames.map fun n => (n, (k.thumbprintMembers.lookup n).getD ""))

/-- **A JWK SHA-256 Thumbprint** (RFC 7638 §3 with H = SHA-256; RFC 9449
§6.1's `jkt`): the base64url encoding, unpadded, of the 32-octet digest.

Held as the wire string, which is what `jkt` is and what two parties compare.
Made from a key (`VerificationKey.thumbprint`) or read from the wire
(`ofWire?`, which accepts exactly the canonical unpadded base64url of 32
octets), so a comparison of two thumbprints so made is a comparison of
digests (`Rfc4648.decode_injective`). The constructor is public: a thumbprint
is public information, and no value of this type is evidence of anything —
the evidence is the certificate that carries one (`Oauth.DPoP.VerifiedDPoP`). -/
structure JwkThumbprint where
  wire : String
  deriving @[expose] DecidableEq, Repr

instance : ToString JwkThumbprint := ⟨JwkThumbprint.wire⟩

/-- Read a `jkt` value: canonical unpadded base64url of exactly 32 octets. -/
def JwkThumbprint.ofWire? (s : String) : Option JwkThumbprint :=
  match Rfc4648.decode .base64urlUnpadded s with
  | some b => if b.size = 32 then some ⟨s⟩ else none
  | none => none

/-- **`ofWire?` returns the string it was given** — the law a client cites in
place of the reader's body, which is hidden (an RFC 7800 `cnf` round trip
reads it). -/
theorem JwkThumbprint.ofWire?_wire {s : String} {t : JwkThumbprint}
    (h : JwkThumbprint.ofWire? s = some t) : t.wire = s := by
  unfold JwkThumbprint.ofWire? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

end Jose
