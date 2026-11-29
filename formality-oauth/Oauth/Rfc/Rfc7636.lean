-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc4648
public import Crypto.Sha256
public import Crypto.TimingSafeEq
public import Crypto.Random
import KernelDecide

public section
@[expose] section

/-!
# PKCE — Proof Key for Code Exchange (RFC 7636)

PKCE stops an attacker who has stolen an authorization code from redeeming it.
The client invents a secret (`code_verifier`), sends only its hash
(`code_challenge`) with the authorization request, and reveals the secret when
redeeming the code. A stolen code is useless without the secret.

## The transformation, verbatim from RFC 7636 §4.2

```
plain
   code_challenge = code_verifier

S256
   code_challenge = BASE64URL-ENCODE(SHA256(ASCII(code_verifier)))
```

"If the client is capable of using `S256`, it MUST use `S256`" — so `plain` is
not implemented here at all. Not offered-and-defaulted-away: **absent**. There
is no `CodeChallengeMethod` type to get wrong, because the only method this
package can emit is S256. RFC 7636 §7.2 explains that `plain` leaves the
challenge equal to the secret, so an attacker who sees the authorization request
has everything.

`challengeOf` is that line, term for term: `ascii` is §2's `ASCII(STRING)`,
`Crypto.Sha256.hash` is SHA-256 by the host's `Crypto.Sha256.Backend` — a
function with the proof that it is FIPS 180-4's (OpenSSL natively, the
definition itself in a Worker) — and
`.base64urlUnpadded` is §3's "Base64url Encoding" — RFC 4648 §5's table with
the trailing `=` omitted (`Rfc4648.base64urlUnpadded_scheme`). `challengeOf_s256`
states it; `ascii_eq_toUTF8` says that for a verifier `ASCII` is also its UTF-8,
so no reader of the octets can disagree.

## A malformed verifier has no inhabitant

RFC 7636 §4.1: `code-verifier = 43*128unreserved`. Were a
`CodeVerifier` any string, the ABNF would be a Boolean the authorization
server remembers to call (`isWellFormedVerifier`) and the client never does.
The structure carries `wellFormed`, so

* every verifier the client can send satisfies the ABNF — not by a check, by
  its type;
* the authorization server cannot compare a malformed one: `TokenRequest.decode`
  has to go through `CodeVerifier.ofString?`, and a request it refuses has no
  `CodeVerifier` to hand on;
* `ASCII(code_verifier)` is exact for every value (`ascii_eq_toUTF8`): the type
  rules out the non-ASCII string for which "ASCII" would mean nothing.

TheoDD-comment-required: made unrepresentable — `CodeVerifier.wellFormed`, so
a verifier outside RFC 7636 §4.1's ABNF has no inhabitant rather than being
refused by a check one side of the protocol called and the other did not.

## Verifier length and entropy

RFC 7636 §4.1 RECOMMENDS "that the output of a suitable random number
generator be used to create a 32-octet sequence. The octet sequence is then
base64url-encoded to produce a 43-octet URL safe string". `generateVerifier` is
`verifierOfOctets` applied to `Crypto.randomOctets 32`, whose type carries the
count; `verifierOfOctets_length` proves the 43 characters and the type the ABNF.
That the 256 bits are *unpredictable* is the kernel CSPRNG's property
(`uv_random`), not a statement about Lean code.

## Why the RP checks nothing here

PKCE is verified by the **authorization server**, not by us. Our obligations are
to generate a good verifier, derive the challenge correctly, and send the
verifier at redemption. `verifyChallenge` is the authorization-server side
(an authorization server's matching function).
-/

namespace Oauth

/--
The characters RFC 7636 §4.1 permits in a verifier:
`unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`.
-/
def isUnreservedChar (c : Char) : Bool :=
  (c ≥ 'A' && c ≤ 'Z') || (c ≥ 'a' && c ≤ 'z') || (c ≥ '0' && c ≤ '9') ||
  c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 7636 §4.1's ABNF, `code-verifier = 43*128unreserved`, as a test of a
string. -/
def wellFormedVerifier (s : String) : Bool :=
  43 ≤ s.length && s.length ≤ 128 && s.toList.all isUnreservedChar

/-- A PKCE code verifier: the secret, well formed by its type.

    A structure rather than a `String`, following the discipline of
    the OpenRouter client's key type. It derives **neither `Repr`
    nor `ToString`**, so `#eval`-ing one or splicing it into an `s!"..."` is a
    compile error rather than a disclosure. A leaked verifier plus a leaked code
    is a full account takeover, so it is treated like a key.

    `secret` is the only way out and is named to make a reader stop; `grep -rn
    '\.secret'` lists every place the raw value is touched. -/
structure CodeVerifier where
  secret : String
  /-- RFC 7636 §4.1: 43 to 128 characters, every one unreserved. -/
  wellFormed : wellFormedVerifier secret = true
  -- NO deriving Repr, NO ToString instance. That is the point.

/-- Read a verifier from outside (a token request, a cookie): `none` unless it
satisfies §4.1's ABNF. The only way to make a `CodeVerifier` from a string. -/
def CodeVerifier.ofString? (s : String) : Option CodeVerifier :=
  if h : wellFormedVerifier s = true then some ⟨s, h⟩ else none

theorem CodeVerifier.ofString?_secret (v : CodeVerifier) : CodeVerifier.ofString? v.secret = some v := by
  simp [CodeVerifier.ofString?, v.wellFormed]

theorem CodeVerifier.secret_of_ofString? {s : String} {v : CodeVerifier}
    (h : CodeVerifier.ofString? s = some v) : v.secret = s := by
  unfold CodeVerifier.ofString? at h
  split at h
  · cases h; rfl
  · cases h

/-- **`ofString?` refuses exactly the strings outside the ABNF.** -/
theorem CodeVerifier.ofString?_eq_none {s : String} :
    CodeVerifier.ofString? s = none ↔ wellFormedVerifier s = false := by
  unfold CodeVerifier.ofString?
  split <;> simp_all

/-- Every verifier is 43 to 128 characters long (§4.1). -/
theorem CodeVerifier.length_bounds (v : CodeVerifier) : 43 ≤ v.secret.length ∧ v.secret.length ≤ 128 := by
  have h := v.wellFormed
  simp only [wellFormedVerifier, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- Every character of every verifier is unreserved (§4.1). -/
theorem CodeVerifier.unreserved (v : CodeVerifier) : ∀ c ∈ v.secret.toList, isUnreservedChar c = true := by
  have h := v.wellFormed
  simp only [wellFormedVerifier, Bool.and_eq_true] at h
  intro c hc
  exact List.all_eq_true.mp h.2 c hc

/-- A PKCE code challenge: the hash. Public — it travels in the authorization
    URL, which is a browser redirect and therefore visible. Safe to print. -/
structure CodeChallenge where
  value : String
  deriving Repr, DecidableEq, Inhabited

instance : ToString CodeChallenge := ⟨fun c => c.value⟩

/-! ## `ASCII(STRING)` (§2) -/

/-- RFC 7636 §2: "ASCII(STRING) denotes the octets of the ASCII [RFC20]
representation of STRING where STRING is a sequence of zero or more ASCII
characters" — one octet per character, its code. Meaningful on ASCII strings,
which every `CodeVerifier` is (`CodeVerifier.ascii_chars`). -/
def ascii (s : String) : ByteArray := (s.toList.map fun c => c.toNat.toUInt8).toByteArray

theorem isUnreservedChar_ascii {c : Char} (h : isUnreservedChar c = true) : c.toNat < 128 := by
  simp only [isUnreservedChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with (((((⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩) | h) | h) | h) | h
  all_goals first
    | (subst h; decide)
    | (have h3 := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)
       have h4 : c.toNat = c.val.toNat := rfl
       have h5 : 'Z'.val.toNat = 90 ∧ 'z'.val.toNat = 122 ∧ '9'.val.toNat = 57 := ⟨rfl, rfl, rfl⟩
       omega)

/-- Every character of a verifier is ASCII. -/
theorem CodeVerifier.ascii_chars (v : CodeVerifier) : ∀ c ∈ v.secret.toList, c.toNat < 128 :=
  fun c hc => isUnreservedChar_ascii (v.unreserved c hc)

private theorem ofNat_toUInt8_ascii {c : Char} (h : c.toNat < 128) :
    Char.ofNat c.toNat.toUInt8.toNat = c := by
  have : c.toNat.toUInt8.toNat = c.toNat := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (show c.toNat < 256 by omega)]
  rw [this, Char.ofNat_toNat]

/-- **For an ASCII string, `ASCII` is its UTF-8**: the octets §2 names are the
octets `String.toUTF8` produces, so a hash of either is one hash. -/
theorem ascii_eq_toUTF8 (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) : s.toUTF8 = ascii s := by
  have hs : s = Rfc4648.asciiString (s.toList.map fun c => c.toNat.toUInt8) := by
    rw [Rfc4648.asciiString_eq, List.map_map]
    conv => lhs; rw [← String.ofList_toList (s := s)]
    congr 1
    conv => lhs; rw [← List.map_id s.toList]
    apply List.map_congr_left
    intro c hc
    exact (ofNat_toUInt8_ascii (h c hc)).symm
  have hb : ∀ b ∈ s.toList.map (fun c => c.toNat.toUInt8), b.toNat < 128 := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have := h c hc
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (show c.toNat < 256 by omega), this]
  rw [String.toUTF8_eq_toByteArray, hs, Rfc4648.asciiString_toByteArray _ hb]
  unfold ascii
  rw [← hs]

theorem CodeVerifier.ascii_eq_toUTF8 (v : CodeVerifier) : v.secret.toUTF8 = ascii v.secret :=
  Oauth.ascii_eq_toUTF8 v.secret v.ascii_chars

/-! ## S256 (§4.2) -/

/--
Derive the S256 challenge from a verifier:
`BASE64URL-ENCODE(SHA256(ASCII(code_verifier)))` (RFC 7636 §4.2), term for
term (`challengeOf_s256`).
-/
def challengeOf [Crypto.Sha256.Backend] (v : CodeVerifier) : CodeChallenge :=
  { value := Rfc4648.encodeString .base64urlUnpadded (Crypto.Sha256.hash (ascii v.secret)) }

/-- **S256 is the RFC's formula** (§4.2), with §3's base64url — RFC 4648 §5's
Table 2, the `=` padding omitted (`Rfc4648.base64urlUnpadded_scheme`) — §2's
`ASCII`, which for a verifier is its UTF-8 (`CodeVerifier.ascii_eq_toUTF8`),
and FIPS 180-4's SHA-256 (`Crypto.Prim.sha256Spec`), whatever the host's
backend (`Crypto.Sha256.hash_eq`). No axiom: stated over OpenSSL's `Crypto.sha256`,
an opaque the kernel could not evaluate, it would need one. -/
theorem challengeOf_s256 [Crypto.Sha256.Backend] (v : CodeVerifier) :
    (challengeOf v).value
      = Rfc4648.encodeString .base64urlUnpadded (Crypto.Prim.sha256Spec v.secret.toUTF8) := by
  rw [v.ascii_eq_toUTF8]; simp [challengeOf]

/-! ## Generating a verifier (§4.1) -/

/-- Every character of an unpadded base64url string is unreserved: Table 2 is
`A–Z a–z 0–9 - _`, a subset of RFC 3986 §2.3. -/
theorem base64urlUnpadded_unreserved (bs : ByteArray) :
    ∀ c ∈ (Rfc4648.encodeString .base64urlUnpadded bs).toList, isUnreservedChar c = true := by
  have htab : ∀ c ∈ Rfc4648.Alphabet.base64url.chars, isUnreservedChar c = true := by
    decide +kernel
  intro c hc
  exact htab c (Rfc4648.mem_encodeString_of_unpadded Rfc4648.base64urlUnpadded_padded bs c hc)

/-- The unpadded base64url encoding of `m` octets has `⌈8m/6⌉` characters. -/
theorem base64urlUnpadded_length (bs : ByteArray) :
    (Rfc4648.encodeString .base64urlUnpadded bs).length = (8 * bs.size + 5) / 6 := by
  rw [Rfc4648.length_encodeString_of_unpadded Rfc4648.base64urlUnpadded_padded,
    Rfc4648.base64urlUnpadded_bits, Rfc4648.sig_eq]
  omega

/-- **32 octets, base64url-encoded, are a well-formed 43-character verifier**
(§4.1: "a 32-octet sequence. The octet sequence is then base64url-encoded to
produce a 43-octet URL safe string to use as the code verifier"). -/
theorem octets_wellFormed (bs : ByteArray) (h : bs.size = 32) :
    wellFormedVerifier (Rfc4648.encodeString .base64urlUnpadded bs) = true := by
  have hl := base64urlUnpadded_length bs
  rw [h] at hl
  simp only [wellFormedVerifier, hl, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide, List.all_eq_true.mpr (base64urlUnpadded_unreserved bs)⟩

/-- The verifier of a 32-octet sequence: its base64url encoding (§4.1). -/
def verifierOfOctets (bs : {bs : ByteArray // bs.size = 32}) : CodeVerifier :=
  ⟨Rfc4648.encodeString .base64urlUnpadded bs.val, octets_wellFormed bs.val bs.property⟩

/-- **…of exactly 43 characters.** -/
theorem verifierOfOctets_length (bs : {bs : ByteArray // bs.size = 32}) :
    (verifierOfOctets bs).secret.length = 43 := by
  simp only [verifierOfOctets, base64urlUnpadded_length, bs.property]

/--
Generate a verifier: 32 CSPRNG bytes, base64url-encoded to 43 characters.

Exactly the construction RFC 7636 §4.1 recommends: `Crypto.randomOctets 32`
carries the count in its type, `verifierOfOctets` is the encoding. 256 bits are
drawn; that they are unpredictable is `uv_random`'s property.
-/
def generateVerifier : IO CodeVerifier := verifierOfOctets <$> Crypto.randomOctets 32

/-- **Every verifier `generateVerifier` returns is the base64url encoding of 32
octets the CSPRNG returned** — stated over the definition, so a change to it
(fewer octets, another encoding, a derived value) breaks this line. -/
theorem generateVerifier_eq : generateVerifier = verifierOfOctets <$> Crypto.randomOctets 32 := rfl

/-! ## Verification (§4.6), the authorization-server side -/

/--
Does `verifier` match `challenge`? RFC 7636 §4.6, S256:
`BASE64URL-ENCODE(SHA256(ASCII(code_verifier))) == code_challenge`.

Constant-time. A timing side channel here is genuinely far-fetched — the
challenge is public and the comparison is of two public-ish hashes — but the
comparison costs the same either way, and using `==` on anything adjacent to a
credential invites the next reader to copy the pattern somewhere it matters.
-/
def verifyChallenge [Crypto.Sha256.Backend] [Crypto.TimingSafeEq] (verifier : CodeVerifier)
    (challenge : CodeChallenge) : Bool :=
  Crypto.TimingSafeEq.eq (challengeOf verifier).value.toUTF8 challenge.value.toUTF8

/-- **Verification is the §4.6 comparison**: the S256 transformation of the
received verifier — FIPS 180-4's SHA-256, whatever the backend — compared to
the stored challenge by `Crypto.TimingSafeEq.eq` — the host's backend
(`CRYPTO_memcmp` natively, `decide` in the pure one), whose law says it decides
equality; the timing claim is the backend's prose. -/
theorem verifyChallenge_s256 [Crypto.Sha256.Backend] [Crypto.TimingSafeEq] (v : CodeVerifier)
    (c : CodeChallenge) :
    verifyChallenge v c = Crypto.TimingSafeEq.eq
      (Rfc4648.encodeString .base64urlUnpadded (Crypto.Prim.sha256Spec (ascii v.secret))).toUTF8
        c.value.toUTF8 := by
  simp [verifyChallenge, challengeOf]

/-! ## The appendices' vectors

All three are kernel-checked equations: Appendix A's base64url example,
Appendix B's verifier, and — since SHA-256 is a definition with backends — Appendix B's challenge,
which would otherwise need OpenSSL and be only the host suite's. -/

/-- Appendix A: "The octet sequence below encodes into the string below, which
when decoded, reproduces the octet sequence." -/
theorem appendixA_base64url :
    Rfc4648.encodeString .base64urlUnpadded ⟨#[3, 236, 255, 224, 193]⟩ = "A-z_4ME"
    ∧ Rfc4648.decode .base64urlUnpadded "A-z_4ME" = some ⟨#[3, 236, 255, 224, 193]⟩ := by
  have he : Rfc4648.encodeString .base64urlUnpadded ⟨#[3, 236, 255, 224, 193]⟩ = "A-z_4ME" := by
    rw [Rfc4648.encodeString_eq_ofList]
    show String.ofList ((Rfc4648.Encoding.base64urlUnpadded.scheme.encode [3, 236, 255, 224, 193]).map _) = _
    simp only [Rfc4648.Scheme.encode_bits6_cons3 _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
      Rfc4648.Scheme.encode_bits6_two _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
      Rfc4648.Scheme.padding_of_padded_false _ Rfc4648.base64urlUnpadded_padded, List.append_nil,
      List.cons_append, List.nil_append]
    decide +kernel
  exact ⟨he, he ▸ Rfc4648.decode_encodeString _ _⟩

/-- Appendix B's 32 octets. -/
def appendixBOctets : {bs : ByteArray // bs.size = 32} :=
  ⟨⟨#[116, 24, 223, 180, 151, 153, 224, 37, 79, 250, 96, 125, 216, 173,
      187, 186, 22, 212, 37, 77, 105, 214, 191, 240, 91, 88, 5, 88, 83,
      132, 141, 121]⟩, rfl⟩

/-- Appendix B: "Encoding this octet sequence as base64url provides the value
of the code_verifier" — through `verifierOfOctets`, the function
`generateVerifier` applies. -/
theorem appendixB_verifier :
    (verifierOfOctets appendixBOctets).secret = "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk" := by
  show Rfc4648.encodeString .base64urlUnpadded appendixBOctets.val = _
  rw [Rfc4648.encodeString_eq_ofList]
  show String.ofList ((Rfc4648.Encoding.base64urlUnpadded.scheme.encode [116, 24, 223, 180, 151, 153, 224, 37,
    79, 250, 96, 125, 216, 173, 187, 186, 22, 212, 37, 77, 105, 214, 191, 240, 91, 88, 5, 88, 83,
    132, 141, 121]).map _) = _
  simp only [Rfc4648.Scheme.encode_bits6_cons3 _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
    Rfc4648.Scheme.encode_bits6_two _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
    Rfc4648.Scheme.padding_of_padded_false _ Rfc4648.base64urlUnpadded_padded, List.append_nil,
    List.cons_append, List.nil_append]
  decide +kernel

/-- Appendix B's challenge as FIPS 180-4 computes it, closed, for the kernel.
`String.toUTF8`'s body is not exported to a `module`; `toByteArray` is the
string's own bytes, which the kernel reads. -/
private theorem appendixB_digest :
    Rfc4648.encodeString .base64urlUnpadded
        (Crypto.Prim.sha256Spec "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk".toUTF8)
      = "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM" := by
  rw [String.toUTF8_eq_toByteArray]
  have hd : (Crypto.Prim.sha256Spec "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk".toByteArray).data.toList
      = [19, 211, 30, 150, 26, 26, 216, 236, 47, 22, 177, 12, 76, 152, 46, 8, 118, 168, 120, 173,
         109, 241, 68, 86, 110, 225, 137, 74, 203, 112, 249, 195] := by kernel_decide
  rw [Rfc4648.encodeString_eq_ofList, hd]
  simp only [Rfc4648.Scheme.encode_bits6_cons3 _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
    Rfc4648.Scheme.encode_bits6_two _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
    Rfc4648.Scheme.padding_of_padded_false _ Rfc4648.base64urlUnpadded_padded, List.append_nil,
    List.cons_append, List.nil_append]
  kernel_decide

/-- **Appendix B: "the code_challenge … `E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM`"**
— the S256 challenge of Appendix B's verifier, under every SHA-256 backend.
A challenge that skipped the hash, hashed the wrong octets or padded its
base64url fails the build (`tool/mutations.sh` H1). -/
theorem appendixB_challenge [Crypto.Sha256.Backend] :
    (challengeOf (verifierOfOctets appendixBOctets)).value = "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM" := by
  rw [challengeOf_s256, appendixB_verifier]
  exact appendixB_digest

end Oauth
