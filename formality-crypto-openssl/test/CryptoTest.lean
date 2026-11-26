-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import CryptoOpenssl
public import CryptoOpenssl.RsaSign
public import CryptoOpenssl.Es256Sign
-- The suite runs the counters the kernel-decided vectors refute (`skipsPadding`);
-- the library does not import them (`CryptoAll`).
public import Crypto.Sha256.Vectors
public import Check
public import Std.Data.HashSet
public import Lean.Data.Json
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl
import all CryptoOpenssl.RsaSign
import all CryptoOpenssl.Es256Sign
import Crypto.Sealed.Core
import Crypto.Prim.Core

public section

/-!
# formality-crypto test suite

Published vectors, not self-consistency:

* **RFC 4231** HMAC-SHA256 test cases 1, 2, 3, 4, 5, 6, 7 (all of them,
  including the long-key and long-message cases).
* RFC 4648 lives in `formality-rfc4648` and is tested there (`rfc4648test`).
* Tamper tests: every single bit of a token's payload and signature flipped.

Exits non-zero if any check fails.
-/

open Crypto

/-- **This executable is a native host**: it chooses OpenSSL's HMAC as its
SECRET backend, as a native server's `Main` does,
and with it the public `Backend`.

**Why the secret operations are tested on OpenSSL only**: they take
`[HmacSha256.SecretBackend]`, and OpenSSL's is the only one there is — the
pure definition has none, by design (`Crypto.HmacSha256.Secret`). What the
pure definition is checked for is checked on **public** data: RFC 4231 and
RFC 5869's vectors through the specification itself (`Hkdf.extractSpec`,
`expandSpec`), and the differentials, whose keys are random test bytes, not
anyone's secret (`runHkdfTests`' second run, `runHmacBackendTests`). -/
instance : HmacSha256.SecretBackend := .openssl

/-- A test vector written in hex. Vectors are literals, so a malformed one is a
bug in this file: it panics. -/
def hex! (s : String) : ByteArray :=
  match Rfc4648.decode .base16Lower s with
  | some b => b
  | none => panic! s!"hex!: not lower-case hex: {s}"

/-- `n` repetitions of byte `b` (RFC 4231's long-key vectors). -/
def repeatByte (b : UInt8) (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n b)

/-- Failure counter, so one bad check does not hide the rest. -/
abbrev Counters := IO.Ref (Nat × Nat)

def check (c : Counters) (name : String) (ok : Bool) : IO Unit := do
  let (p, f) ← c.get
  if ok then
    c.set (p + 1, f)
  else
    c.set (p, f + 1)
    IO.eprintln s!"  FAIL: {name}"

def checkEq [BEq α] [ToString α] (c : Counters) (name : String) (actual expected : α) : IO Unit := do
  if actual == expected then
    check c name true
  else
    check c name false
    IO.eprintln s!"    expected: {expected}"
    IO.eprintln s!"    actual:   {actual}"

/-! ## RFC 4231 — HMAC-SHA256 test vectors

Verbatim from https://www.rfc-editor.org/rfc/rfc4231#section-4 -/

structure HmacVector where
  name : String
  key : ByteArray
  data : ByteArray
  expected : String   -- lowercase hex of the full 32-byte HMAC-SHA256

def hmacVectors : List HmacVector :=
  [ { name := "RFC 4231 case 1 (20-byte 0x0b key, \"Hi There\")"
    , key := repeatByte 0x0b 20
    , data := "Hi There".toUTF8
    , expected := "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7" }
  , { name := "RFC 4231 case 2 (short key \"Jefe\", tests key shorter than block)"
    , key := "Jefe".toUTF8
    , data := "what do ya want for nothing?".toUTF8
    , expected := "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" }
  , { name := "RFC 4231 case 3 (20-byte 0xaa key, 50 bytes of 0xdd)"
    , key := repeatByte 0xaa 20
    , data := repeatByte 0xdd 50
    , expected := "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe" }
  , { name := "RFC 4231 case 4 (25-byte key 0x01..0x19, 50 bytes of 0xcd)"
    , key := hex! "0102030405060708090a0b0c0d0e0f10111213141516171819"
    , data := repeatByte 0xcd 50
    , expected := "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b" }
  , { name := "RFC 4231 case 5 (truncation case — we check the FULL digest)"
    , key := repeatByte 0x0c 20
    , data := "Test With Truncation".toUTF8
      -- RFC 4231 lists only the 128-bit truncation a3b6167473100ee06e0c796c2955552b
      -- for case 5. The full digest below was computed by this implementation;
      -- the ASSERTION that matters and is vector-backed is the 16-byte prefix,
      -- checked separately in `runHmacTests`. This full value is a regression
      -- guard, NOT a published vector.
    , expected := "a3b6167473100ee06e0c796c2955552bfa6f7c0a6a8aef8b93f860aab0cd20c5" }
  , { name := "RFC 4231 case 6 (131-byte key — LONGER than the 64-byte block)"
    , key := repeatByte 0xaa 131
    , data := "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8
    , expected := "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" }
  , { name := "RFC 4231 case 7 (131-byte key AND 152-byte message)"
    , key := repeatByte 0xaa 131
    , data := ("This is a test using a larger than block-size key and a larger " ++
               "than block-size data. The key needs to be hashed before being " ++
               "used by the HMAC algorithm.").toUTF8
    , expected := "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2" }
  ]

def runHmacTests (c : Counters) : IO Unit := do
  IO.println "RFC 4231 HMAC-SHA256 vectors:"
  for v in hmacVectors do
    let got := Rfc4648.encodeString .base16Lower (hmacSha256 v.key v.data)
    checkEq c v.name got v.expected
  -- Case 5's published value is the 128-bit truncation; assert that explicitly.
  let c5 := hmacSha256 (repeatByte 0x0c 20) "Test With Truncation".toUTF8
  checkEq c "RFC 4231 case 5 — published 128-bit truncation"
    (Rfc4648.encodeString .base16Lower (c5.extract 0 16)) "a3b6167473100ee06e0c796c2955552b"
  -- Sanity: every digest is exactly 32 bytes, including for empty inputs.
  check c "hmacSha256 output is 32 bytes (empty key, empty message)"
    ((hmacSha256 ByteArray.empty ByteArray.empty).size == 32)
  -- Empty-key/empty-message HMAC-SHA256, a widely published value.
  checkEq c "HMAC-SHA256(empty key, empty message)"
    (Rfc4648.encodeString .base16Lower (hmacSha256 ByteArray.empty ByteArray.empty))
    "b613679a0814d9ec772f95d778c35fc5ff1697c493715653c6c712144292c5ad"
  -- NIST FIPS 180-4 SHA-256 vectors, to prove the digest FFI itself is wired right.
  checkEq c "SHA-256(\"abc\") — FIPS 180-4"
    (Rfc4648.encodeString .base16Lower (sha256 "abc".toUTF8))
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  checkEq c "SHA-256(\"\") — FIPS 180-4"
    (Rfc4648.encodeString .base16Lower (sha256 ByteArray.empty))
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-! ## RFC 4648

Moved to `formality-rfc4648`'s own suite (`rfc4648test`) on 2026-10-23, with
the codec: the URL-safe vectors, the rejection list, the canonical-tail
counts and the round trips now run there, against the one implementation. -/

/-! ## Secure random -/

def runRandomTests (c : Counters) : IO Unit := do
  IO.println "secure random:"
  let a ← randomBytes 32
  let b ← randomBytes 32
  checkEq c "randomBytes 32 returns 32 bytes" a.size 32
  check c "two 32-byte draws differ (P(collision) ≈ 2^-256)" (Rfc4648.encodeString .base16Lower a != Rfc4648.encodeString .base16Lower b)
  checkEq c "randomBytes 0 returns empty" (← randomBytes 0).size 0
  checkEq c "randomBytes 1 returns 1 byte" (← randomBytes 1).size 1
  checkEq c "randomBytes 1000 returns 1000 bytes" (← randomBytes 1000).size 1000
  -- The OpenSSL second source was removed 2026-09-14 (see ../FFI.md): it had no
  -- production caller and duplicated `Std.Internal.UV.System.random`, which the
  -- toolchain already ships. The cross-source check that lived here went with
  -- it; it was weak (any two draws from any non-degenerate source differ), and
  -- the zero-stub check below is the one that catches a broken CSPRNG.
  -- Very weak bias smoke-test: 4096 bytes should not be all-equal, and should
  -- cover a decent fraction of the byte space. This catches a stub returning
  -- zeros, not statistical weakness.
  let big ← randomBytes 4096
  let distinct := (big.toList.eraseDups).length
  check c s!"4096 random bytes cover >200 distinct values (got {distinct})" (distinct > 200)
  let t ← RootKey.generateEncoded
  checkEq c "RootKey.generateEncoded is 43 characters (32 bytes, unpadded base64url)" t.length 43

/-! ## Constant-time comparison -/

def runCtEqTests (c : Counters) : IO Unit := do
  IO.println "constant-time comparison:"
  check c "equal 32-byte arrays compare equal"
    (constantTimeEq (repeatByte 0xab 32) (repeatByte 0xab 32))
  check c "arrays differing in the LAST byte compare unequal"
    (!constantTimeEq (hex! (String.ofList (List.replicate 62 'a') ++ "aa"))
                     (hex! (String.ofList (List.replicate 62 'a') ++ "ab")))
  check c "arrays differing in the FIRST byte compare unequal"
    (!constantTimeEq (hex! ("ff" ++ String.ofList (List.replicate 62 'a')))
                     (hex! ("00" ++ String.ofList (List.replicate 62 'a'))))
  check c "different lengths compare unequal"
    (!constantTimeEq (repeatByte 0x00 32) (repeatByte 0x00 31))
  check c "empty vs empty compares equal"
    (constantTimeEq ByteArray.empty ByteArray.empty)
  check c "empty vs non-empty compares unequal"
    (!constantTimeEq ByteArray.empty (repeatByte 0x00 1))
  -- Agreement with structural equality across many random pairs.
  let mut agree := true
  for _ in [0:200] do
    let a ← randomBytes 32
    let b ← randomBytes 32
    if constantTimeEq a b != (Rfc4648.encodeString .base16Lower a == Rfc4648.encodeString .base16Lower b) then agree := false
    if !constantTimeEq a a then agree := false
  check c "constantTimeEq agrees with structural equality on 200 random pairs" agree

/-! ## HKDF-SHA256 — RFC 5869 Appendix A.1–A.3

Verbatim from https://www.rfc-editor.org/rfc/rfc5869#appendix-A (the SHA-256
cases; A.4–A.7 are SHA-1). Each was also re-derived with OpenSSL 3.6.2's
`openssl kdf … HKDF` on 2026-10-20 and agrees — the reference implementation as
a second oracle, recorded here so the suite needs no `openssl` binary. -/

def byteRange (lo hi : Nat) : ByteArray :=
  ⟨((List.range (hi + 1 - lo)).map (fun i => (lo + i).toUInt8)).toArray⟩

/-- RFC 5869's vectors through an HKDF: the secret API on the host's secret
backend (`Hkdf.extract`/`expand`), or the specification (`extractSpec`/
`expandSpec`, the pure definition — the vectors are public data). -/
def runHkdfTests (backend : String) (extract : ByteArray → ByteArray → ByteArray)
    (expand : (prk info : ByteArray) → (len : Nat) → len ≤ Hkdf.maxOutput → ByteArray)
    (c : Counters) : IO Unit := do
  let hkdf (salt ikm info : ByteArray) (len : Nat) (h : len ≤ Hkdf.maxOutput := by decide) :=
    expand (extract salt ikm) info len h
  IO.println s!"HKDF-SHA256 (RFC 5869), by {backend}:"
  -- A.1: basic.
  let ikm1 := repeatByte 0x0b 22
  let salt1 := byteRange 0x00 0x0c
  let info1 := byteRange 0xf0 0xf9
  checkEq c s!"{backend}: RFC 5869 A.1 PRK" (Rfc4648.encodeString .base16Lower (extract salt1 ikm1))
    "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
  checkEq c s!"{backend}: RFC 5869 A.1 OKM (L=42, two blocks)" (Rfc4648.encodeString .base16Lower (hkdf salt1 ikm1 info1 42))
    "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
  -- A.2: longer inputs and outputs (80-byte IKM/salt/info, three blocks).
  let ikm2 := byteRange 0x00 0x4f
  let salt2 := byteRange 0x60 0xaf
  let info2 := byteRange 0xb0 0xff
  checkEq c s!"{backend}: RFC 5869 A.2 PRK" (Rfc4648.encodeString .base16Lower (extract salt2 ikm2))
    "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
  checkEq c s!"{backend}: RFC 5869 A.2 OKM (L=82, three blocks)" (Rfc4648.encodeString .base16Lower (hkdf salt2 ikm2 info2 82))
    ("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
     "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
     "cc30c58179ec3e87c14c01d5c1f3434f1d87")
  -- A.3: zero-length salt and info. Also checks the claim in `extract`'s
  -- docstring: the empty salt IS RFC 5869's HashLen zero bytes.
  checkEq c s!"{backend}: RFC 5869 A.3 PRK (empty salt)" (Rfc4648.encodeString .base16Lower (extract .empty ikm1))
    "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
  checkEq c s!"{backend}: RFC 5869 A.3: empty salt = 32 zero bytes" (Rfc4648.encodeString .base16Lower (extract (repeatByte 0 32) ikm1))
    "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
  checkEq c s!"{backend}: RFC 5869 A.3 OKM (empty info)" (Rfc4648.encodeString .base16Lower (hkdf .empty ikm1 .empty 42))
    "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"
  checkEq c s!"{backend}: HKDF-Expand L=0 is empty" (expand (extract salt1 ikm1) info1 0 (by decide)).size 0
  checkEq c s!"{backend}: HKDF-Expand L=maxOutput is 8160 bytes"
    (expand (extract salt1 ikm1) info1 Hkdf.maxOutput (Nat.le_refl _)).size 8160

/-! ## Root keys and purpose-bound keys (`Crypto.MacKey`)

The derivation path end to end — `RootKey.parse` → HKDF-Extract with
`RootKey.salt` → HKDF-Expand with `0x01 ‖ label` — against OpenSSL, computed on
2026-10-20 with:

```
openssl kdf -keylen 32 -kdfopt digest:SHA256 -kdfopt hexkey:000102…1f \
  -kdfopt hexsalt:$(printf 'formality-crypto/RootKey/v1' | xxd -p) \
  -kdfopt hexinfo:01$(printf 'formality-crypto/test-vector/v1' | xxd -p) HKDF
```

(and `02…` for the ChaCha20-Poly1305 key). -/

def vectorPurpose : Purpose := ⟨"formality-crypto/test-vector/v1"⟩
def otherPurpose : Purpose := ⟨"formality-crypto/test-vector-other/v1"⟩

def isErr (r : Except RootKeyError RootKey) (e : RootKeyError) : Bool :=
  match r with | .error e' => e' == e | .ok _ => false

def runRootKeyTests (backend : String) (c : Counters) : IO Unit := do
  IO.println s!"root keys and purposes, on the {backend} secret backend:"
  -- base64url of the 32 bytes 0x00..0x1f.
  let text := "AAECAwQFBgcICQoLDA0ODxAREhMUFRYXGBkaGxwdHh8"
  checkEq c "the vector's text is the encoding of 0x00..0x1f" (Rfc4648.encodeString .base64urlUnpadded (byteRange 0 31)) text
  match RootKey.parse text with
  | .error e => check c s!"parse the vector key ({e})" false
  | .ok r =>
    checkEq c s!"{backend}: derive = OpenSSL HKDF (salt RootKey.salt, info 0x01 ‖ label)"
      (Rfc4648.encodeString .base16Lower (r.derive vectorPurpose).bytes)
      "f85f7dc6b53682e78be7b10e8c5edc575c59601e3590499303ad988688c95228"
    match r.deriveAead vectorPurpose .chacha20Poly1305 with
    | none => check c "deriveAead yields a key" false
    | some k =>
      checkEq c s!"{backend}: deriveAead = OpenSSL HKDF (info 0x02 ‖ label)" (Rfc4648.encodeString .base16Lower k.bytes)
        "de35327139300e6097dd7825ec3ea4bbd59dd80f9a4d31e74cc95df879182337"
    check c "a different purpose derives a different key"
      ((r.derive vectorPurpose).bytes != (r.derive otherPurpose).bytes)

  -- The text rule: accepted.
  for n in [32, 33, 48, 64] do
    check c s!"parse accepts {n} bytes of canonical base64url"
      ((RootKey.parse (Rfc4648.encodeString .base64urlUnpadded (byteRange 0 (n - 1)))).toBool)
  check c "parse accepts what generateEncoded produces" (RootKey.parse (← RootKey.generateEncoded)).toBool
  -- Refused, each with its reason.
  check c "parse refuses the empty string" (isErr (RootKey.parse "") .empty)
  check c "parse refuses \"a\" (a web application built on the stack accepted it until 2026-10-20)"
    (isErr (RootKey.parse "a") .notBase64url)
  check c "parse refuses \"changeme\" (6 bytes; another such application accepted it as 8)"
    (isErr (RootKey.parse "changeme") (.tooShort 6))
  check c "parse refuses 31 bytes" (isErr (RootKey.parse (Rfc4648.encodeString .base64urlUnpadded (byteRange 0 30))) (.tooShort 31))
  check c "parse refuses 65 bytes" (isErr (RootKey.parse (Rfc4648.encodeString .base64urlUnpadded (byteRange 0 64))) (.tooLong 65))
  check c "parse refuses a trailing newline (diagnosed as whitespace)"
    (isErr (RootKey.parse (text ++ "\n")) .whitespace)
  check c "parse refuses '=' padding" (isErr (RootKey.parse (text ++ "=")) .notBase64url)
  check c "parse refuses the standard alphabet ('+')"
    (isErr (RootKey.parse ("+" ++ (text.drop 1).toString)) .notBase64url)
  check c "parse refuses non-canonical trailing bits (…h8 → …h9)"
    (isErr (RootKey.parse ((text.dropEnd 1).toString ++ "9")) .notBase64url)
  -- 43 'A's is 32 zero bytes: well-formed, accepted. The rule is a format and
  -- a floor, not an entropy meter; this check records that limit honestly.
  check c "LIMIT: 43 'A's (32 zero bytes) is accepted — a format cannot measure entropy"
    ((RootKey.parse (String.ofList (List.replicate 43 'A'))).toBool)
  -- (That a refusal never carries the value is not tested: `RootKeyError`
  -- has no `String` field, so there is nothing to test.)

  -- Purpose separation, at run time (the type keeps the two apart at compile
  -- time; this is what happens if someone derives two keys and swaps bytes).
  let r ← RootKey.generate
  let now := 1750000000
  let tok := signToken (r.derive vectorPurpose) "x" (now + 60)
  check c "a token verifies under the purpose it was signed for"
    ((verifyTokenAt (r.derive vectorPurpose) tok now).toBool)
  check c "the SAME root's key for another purpose rejects it (badSignature)"
    (match verifyTokenAt (r.derive otherPurpose) tok now with | .error .badSignature => true | _ => false)
  let r2 ← RootKey.generate
  check c "another root's key for the same purpose rejects it"
    (match verifyTokenAt (r2.derive vectorPurpose) tok now with | .error .badSignature => true | _ => false)
  match r.deriveAead vectorPurpose .chacha20Poly1305, r.deriveAead vectorPurpose .aes256Gcm with
  | some a, some b =>
    check c "the MAC key and the AEAD keys for one label are pairwise distinct"
      (a.bytes != b.bytes && a.bytes != (r.derive vectorPurpose).bytes
        && b.bytes != (r.derive vectorPurpose).bytes)
  | _, _ => check c "deriveAead yields both keys" false

/-! ## Signed tokens -/

/-- The purpose the token tests sign under. -/
def tokenTestPurpose : Purpose := ⟨"formality-crypto/token-test/v1"⟩

def runTokenTests (c : Counters) : IO Unit := do
  IO.println "signed tokens:"
  let key := (← RootKey.generate).derive tokenTestPurpose
  let otherKey := (← RootKey.generate).derive tokenTestPurpose
  let future := 4102444800   -- 2100-01-01
  let past   := 1000000000   -- 2001-09-09
  let now    := 1750000000   -- mid-2025

  let tok := signToken key "user:12345" future
  match verifyTokenAt key tok now with
  | .ok p =>
    checkEq c "round-trip payload" p.payload "user:12345"
    checkEq c "round-trip expiry" p.expiresAt future
  | .error e => check c s!"round-trip verify (got {e})" false

  -- Wrong key.
  check c "verification fails under a DIFFERENT key"
    (match verifyTokenAt otherKey tok now with | .error .badSignature => true | _ => false)

  -- Expiry.
  let expiredTok := signToken key "user:12345" past
  check c "expired token is rejected"
    (match verifyTokenAt key expiredTok now with | .error (.expired _) => true | _ => false)
  check c "token expiring exactly NOW is rejected (expiry is exclusive)"
    (match verifyTokenAt key (signToken key "u" now) now with
     | .error (.expired _) => true | _ => false)
  check c "token expiring one second from now is accepted"
    (match verifyTokenAt key (signToken key "u" (now + 1)) now with | .ok _ => true | _ => false)
  -- An expired token with a BAD signature reports badSignature, not expired:
  -- we must not leak that an unauthenticated token was ever well-formed.
  check c "expired AND wrong-key token reports badSignature, not expired"
    (match verifyTokenAt otherKey expiredTok now with | .error .badSignature => true | _ => false)
  check c "verifyTokenIgnoringExpiry accepts an expired but validly-signed token"
    (match verifyTokenIgnoringExpiry key expiredTok with | .ok p => p.payload == "user:12345" | _ => false)

  -- Malformed shapes.
  for (bad, why) in [ ("", "empty string")
                    , ("nodot", "no separator")
                    , (".", "both halves empty")
                    , ("abc.", "empty signature")
                    , (".abc", "empty payload")
                    , ("a.b.c", "three parts") ] do
    check c s!"malformed token rejected: {why}"
      (match verifyTokenAt key bad now with | .error _ => true | .ok _ => false)

  -- Payloads with awkward characters survive the round-trip.
  for payload in [ "", "a", "user:1:2:3", "has.dots.in.it", "{\"sub\":\"x\",\"exp\":1}"
                 , "unicode: ünïcødé 🎉", "colon:and.dot", "\n\ttabs and newlines" ] do
    let t := signToken key payload future
    match verifyTokenAt key t now with
    | .ok p => checkEq c s!"payload round-trip: {payload.length} chars" p.payload payload
    | .error e => check c s!"payload round-trip ({e}): {payload}" false

/-- Every single bit of the token must be load-bearing. -/
def runTamperTests (c : Counters) : IO Unit := do
  IO.println "tamper tests (flip every bit):"
  let key := (← RootKey.generate).derive tokenTestPurpose
  let future := 4102444800
  let now := 1750000000
  let tok := signToken key "user:12345" future
  let bytes := tok.toUTF8

  let mut accepted := 0
  let mut tested := 0
  -- Flip each of the 8 bits of each byte of the token in turn. Any mutation
  -- must fail verification: either it breaks base64url decoding, or it breaks
  -- the MAC. None may verify.
  for i in [0:bytes.size] do
    for bit in [0:8] do
      let flipped := bytes.set! i (bytes[i]! ^^^ (1 <<< bit).toUInt8)
      tested := tested + 1
      match String.fromUTF8? flipped with
      | none => pure ()   -- not even a string; trivially rejected upstream
      | some s =>
        match verifyTokenAt key s now with
        | .ok _ => accepted := accepted + 1
                   IO.eprintln s!"    ACCEPTED tampered token (byte {i}, bit {bit}): {s}"
        | .error _ => pure ()
  IO.println s!"  ({tested} single-bit mutations tested)"
  checkEq c "no single-bit mutation of a token verifies" accepted 0

  -- Truncation and extension.
  let mut badTrunc := 0
  for n in [1:bytes.size] do
    let s := String.fromUTF8! (bytes.extract 0 n)
    match verifyTokenAt key s now with
    | .ok _ => badTrunc := badTrunc + 1
    | .error _ => pure ()
  checkEq c "no truncation of a token verifies" badTrunc 0
  check c "appending a character breaks verification"
    (match verifyTokenAt key (tok ++ "A") now with | .error _ => true | .ok _ => false)

  -- Swapping the signature from a DIFFERENT token must fail (cross-token splice).
  let tok2 := signToken key "user:99999" future
  let parts1 := tok.splitOn "."
  let parts2 := tok2.splitOn "."
  match parts1, parts2 with
  | [p1, _], [_, s2] =>
    check c "splicing another token's signature onto this payload fails"
      (match verifyTokenAt key s!"{p1}.{s2}" now with | .error .badSignature => true | _ => false)
  | _, _ => check c "splice test setup" false

  -- Re-signing a token with a MODIFIED expiry requires the key: prove that an
  -- attacker editing the expiry in place cannot keep the signature valid.
  let shortTok := signToken key "user:12345" (now + 10)
  match shortTok.splitOn ".", (signToken key "user:12345" future).splitOn "." with
  | [_, sigShort], [payLong, _] =>
    check c "long-expiry payload + short-expiry signature is rejected"
      (match verifyTokenAt key s!"{payLong}.{sigShort}" now with
       | .error .badSignature => true | _ => false)
  | _, _ => check c "expiry-splice test setup" false

/-! ## RS256 verification (RFC 7518 §3.3)

The fixture below is a **real** RSA-2048 signature, produced out-of-process by
OpenSSL's CLI over a genuine JWS signing input. Its modulus and exponent are in
JWKS form (RFC 7517), which is how a key actually arrives from Google.

The negative cases are the point: a verifier that returns `true` for a valid
signature but never returns `false` is indistinguishable from `fun _ => true`,
which is a complete authentication bypass. Each mutation below flips exactly one
thing and must be rejected. -/

/-- RSA-2048 modulus of the test key, big-endian (JWKS `n`, base64url-decoded). -/
def rsaTestN : ByteArray := (Rfc4648.decode .base64urlUnpadded "uQu_EYW-smVdc7wZbMSa39d9baOSRvUydCRsINhJq14uuBbyPjd0kdDeebpAN5cG1ySLK9mYu7OIeINcX1C3aUNc5lk60mx0176rIJPIlb129Lh5D328ySN_rC7CSOXvnuHdJJajrAouPQ6hsIieJN-oOY_1r0iiiI0JkEF4Eu8KKiPMXPPY55qRQiQIQqgSAzs74ddgluOkT4QNocrXJ2rDZV4ZR6HTXGq8WUz5KcfBg18qFKVi0YXcu4wOQHUdIOaycenthLqa82y3AVFlMpo6-BXHCo5_DVFS1yNWpDZDBK6ENbUn0lb7uk4iSizclX_dFc6u8HSAsOve7IGGNw").getD ByteArray.empty
/-- Public exponent 65537 (JWKS `e` = `AQAB`). -/
def rsaTestE : ByteArray := (Rfc4648.decode .base64urlUnpadded "AQAB").getD ByteArray.empty
/-- The JWS signing input: ASCII(BASE64URL(header) ++ "." ++ BASE64URL(payload)). -/
def rsaTestSigningInput : ByteArray := "eyJhbGciOiJSUzI1NiIsInR5cCI6IkpXVCIsImtpZCI6InRlc3Qta2V5LTEifQ.eyJpc3MiOiJodHRwczovL2FjY291bnRzLmdvb2dsZS5jb20iLCJzdWIiOiIxMjM0NTY3ODkwIiwiYXVkIjoiY2xpZW50LWFiYyIsImV4cCI6MjAwMDAwMDAwMCwiaWF0IjoxNjAwMDAwMDAwLCJub25jZSI6Im4teHl6IiwiZW1haWwiOiJhQGIuYyIsImVtYWlsX3ZlcmlmaWVkIjp0cnVlfQ".toUTF8
/-- The 256-byte RSASSA-PKCS1-v1_5 signature over `rsaTestSigningInput`. -/
def rsaTestSig : ByteArray := (Rfc4648.decode .base64urlUnpadded "NJDfYW7bhUlblFQMkniHfrzxixb_nSNEXzS5PYFv5fmJis-9-nR5tJ69v_1nvxNLqpWXX2Boj6r8KUuRvb_Oy_vWgH2A88gZXdp3wNQPbN6AN8KGJz_2ZK7wWFcT2EWKqMZhebQ9SAQiSBgLZOrhcm4SQffvM57M3y4JAWZtZdwPfLZby-sT1ykbvGTRM5Pvsie1tOju7N3T3dHtgx383ddSd5QyDZo3EmToZCJ_aTOYYeoJHfpHUyCiIy1tbfzcu5TRcP_aiRC5QpvhHyFSlT0K0JiyA0PzAatb-rzhtFJIHvR_gmje_g-A0UWhNZILlPRiwZVnYXS37sIuZpTURA").getD ByteArray.empty

def runRs256Tests (c : Counters) : IO Unit := do
  IO.println "RS256 verification (RFC 7518 §3.3)"

  -- Fixture sanity: if these decode wrong, every check below is vacuous.
  checkEq c "fixture modulus is 2048-bit (256 bytes)" rsaTestN.size 256
  checkEq c "fixture exponent is 3 bytes (65537)" rsaTestE.size 3
  checkEq c "fixture signature is 256 bytes" rsaTestSig.size 256

  match Rs256.PublicKey.ofBytes rsaTestN rsaTestE with
  | .error d => check c s!"the fixture is an RS256 key ({d})" false
  | .ok key =>
  check c "the fixture is an RS256 key" true

  -- THE positive case: a genuine OpenSSL-produced RS256 signature verifies.
  check c "valid RS256 signature is accepted"
    (rs256Verify key rsaTestSigningInput rsaTestSig)

  -- Negative controls. Each must be rejected.
  check c "signature over a DIFFERENT message is rejected"
    (!rs256Verify key (rsaTestSigningInput.push 88) rsaTestSig)

  check c "empty signature is rejected"
    (!rs256Verify key rsaTestSigningInput ByteArray.empty)

  -- An empty modulus or exponent is no longer a verifier input at all: it has
  -- no `Rs256.PublicKey`. The C still refuses one; Lean cannot
  -- reach it with one.
  checkEq c "empty modulus is not a key"
    (match Rs256.PublicKey.ofBytes ByteArray.empty rsaTestE with | .error d => some d | .ok _ => none)
    (some (.modulusTooShort 0))
  checkEq c "empty exponent is not a key"
    (match Rs256.PublicKey.ofBytes rsaTestN ByteArray.empty with | .error d => some d | .ok _ => none)
    (some .exponentEven)

  -- Wrong public exponent (65539 instead of 65537) under the same modulus: a
  -- fit key, just not this signature's.
  match Rs256.PublicKey.ofBytes rsaTestN ((Rfc4648.decode .base64urlUnpadded "AQAD").getD ByteArray.empty) with
  | .error d => check c s!"e = 65539 is a fit exponent ({d})" false
  | .ok wrongE =>
    check c "wrong public exponent is rejected"
      (!rs256Verify wrongE rsaTestSigningInput rsaTestSig)

  -- Flip one bit of the modulus: no longer the key that signed this.
  match Rs256.PublicKey.ofBytes (rsaTestN.set! 100 (rsaTestN.get! 100 ^^^ 1)) rsaTestE with
  | .error d => check c s!"a one-bit-corrupted modulus is still 2048 bits ({d})" false
  | .ok corrupt =>
    check c "one-bit-corrupted modulus is rejected"
      (!rs256Verify corrupt rsaTestSigningInput rsaTestSig)

  -- Flip every byte of the signature in turn; all 256 must be rejected. This is
  -- the check that would catch a verifier comparing only a prefix.
  let mut sigTampersRejected := 0
  for i in [0:rsaTestSig.size] do
    let bad := rsaTestSig.set! i (rsaTestSig.get! i ^^^ 0x01)
    if !rs256Verify key rsaTestSigningInput bad then
      sigTampersRejected := sigTampersRejected + 1
  checkEq c "all 256 single-bit signature tampers are rejected" sigTampersRejected 256

  -- Truncating the signature must not verify (length must be exact).
  check c "truncated signature is rejected"
    (!rs256Verify key rsaTestSigningInput
        (rsaTestSig.extract 0 255))

  -- An all-zero signature of the right length.
  check c "all-zero signature is rejected"
    (!rs256Verify key rsaTestSigningInput
        (ByteArray.mk (Array.replicate 256 0)))

/-! ## RS256 key fitness (`Rs256.PublicKey.ofBytes`)

RFC 7518 §3.3's floor and RFC 8017 §3.1's modulus and exponent rules, at their
boundaries. Moduli are built from a value (`2²⁰⁴⁷ + 1`, `2²⁰⁴⁶ + 1`), not from
key material: the rule is about the number, and the boundary is exact. The
real short keys (OpenSSL-generated 1024- and 2047-bit) are driven through the
JWK parser in `formality-jose`'s suite. -/

/-- `v` in exactly `w` big-endian octets. -/
def beOctets (w v : Nat) : ByteArray := ⟨(BigEndian.toBytes w v).toArray⟩

def defectOf (n e : ByteArray) : Option Rs256.Defect :=
  match Rs256.PublicKey.ofBytes n e with | .error d => some d | .ok _ => none

def runRs256KeyTests (c : Counters) : IO Unit := do
  IO.println "RS256 key fitness (RFC 7518 §3.3, RFC 8017 §3.1)"
  let n2048 := beOctets 256 (2 ^ 2047 + 1)
  let n2047 := beOctets 256 (2 ^ 2046 + 1)
  let aqab := beOctets 3 65537
  checkEq c "2048 bits exactly (2^2047 + 1) is fit" (defectOf n2048 aqab) none
  checkEq c "2047 bits is refused, as 2047 bits" (defectOf n2047 aqab) (some (.modulusTooShort 2047))
  checkEq c "the 2047-bit value in 256 octets: a leading zero octet does not count"
    (n2047.size, Rs256.bitLength n2047) (256, 2047)
  checkEq c "1024 bits is refused" (defectOf (beOctets 128 (2 ^ 1023 + 1)) aqab) (some (.modulusTooShort 1024))
  checkEq c "a 1024-bit value padded to 300 octets is still 1024 bits"
    (defectOf (beOctets 300 (2 ^ 1023 + 1)) aqab) (some (.modulusTooShort 1024))
  checkEq c "16384 bits (2048 octets) is fit" (defectOf (beOctets 2048 (2 ^ 16383 + 1)) aqab) none
  checkEq c "2049 octets is refused before any arithmetic"
    (defectOf (beOctets 2049 (2 ^ 2047 + 1)) aqab) (some (.modulusTooLong 2049))
  checkEq c "e = 3 is fit (RFC 8017 allows it; refusing it would refuse a conforming peer)"
    (defectOf n2048 (beOctets 1 3)) none
  checkEq c "e = 1 is refused (every hash encoding is its own signature)"
    (defectOf n2048 (beOctets 1 1)) (some (.exponentTooSmall 1))
  checkEq c "e = 65536 (even) is refused" (defectOf n2048 (beOctets 3 65536)) (some .exponentEven)
  checkEq c "e = 0 is refused" (defectOf n2048 (beOctets 1 0)) (some .exponentEven)
  checkEq c "e of 8 octets is fit" (defectOf n2048 (beOctets 8 (2 ^ 63 + 1))) none
  checkEq c "e of 9 octets is refused (the binding's bound)"
    (defectOf n2048 (beOctets 9 65537)) (some (.exponentTooLong 9))
  checkEq c "2^2047 (2048 bits, even) is refused: RFC 8017 §3.1's n is odd"
    (defectOf (beOctets 256 (2 ^ 2047)) aqab) (some .modulusEven)
  checkEq c "an even modulus is refused before its exponent is examined"
    (defectOf (beOctets 256 (2 ^ 2047)) (beOctets 1 1)) (some .modulusEven)
  checkEq c "a short even modulus is reported as short (the floor first)"
    (defectOf (beOctets 128 (2 ^ 1023)) aqab) (some (.modulusTooShort 1024))

/-! ## `e = 1`: the differential check that keeps `Fit.exponentMin` honest

`Rs256.Fit` refuses `e = 1` because OpenSSL does not: it validates no RSA
public key on import or use (RFC 8017 §6 leaves that to the application;
`EVP_PKEY_public_check` is OpenSSL's validator, and rejects `e = 1`). Under
`e = 1` the RSA public operation is the identity, so the PKCS#1 v1.5 encoding
of a message — computable by anyone, without a key — verifies as its own
signature.

That claim is about the linked OpenSSL, so it is measured here, on every run,
against the **C binding itself** (`lean_rs256_verify`, the function
`rs256Verify` calls), not stated once in a note. Two halves:

* the Lean side refuses the key (`ofBytes` → `exponentTooSmall 1`);
* the binding, handed the same key raw, accepts the keyless "signature".

If OpenSSL ever starts refusing `e = 1` at verify, the second half fails with a
message saying so. The `Fit` field stays (it is RFC 8017's rule, not a
workaround); what changes is the prose in `formality-crypto`'s `Crypto/RsaKey.lean`
("`e = 1` makes verification a no-op"), which says OpenSSL does not refuse it.

The raw binding below is **test-only**: a second Lean name for the existing C
symbol, so no new C is written. The library's own `rs256VerifyRaw` stays
`private`, and no library caller can reach the binding without a
`Rs256.PublicKey`. -/

/-- The C binding behind `rs256Verify`, without the `Rs256.PublicKey` in front
of it. Test-only: it exists to ask OpenSSL what it does with a key the type
refuses. -/
@[extern "lean_rs256_verify"]
opaque opensslRs256VerifyUnchecked
  (n : @& ByteArray) (e : @& ByteArray) (message : @& ByteArray) (signature : @& ByteArray) : Bool

/-- RFC 8017 §9.2 note 1: the DER `DigestInfo` prefix for SHA-256. -/
def sha256DigestInfoPrefix : ByteArray := hex! "3031300d060960864801650304020105000420"

/-- EMSA-PKCS1-v1_5-ENCODE(M, k) for SHA-256 (RFC 8017 §9.2):
`00 01 FF…FF 00 ‖ DigestInfo ‖ SHA-256(M)`, `k` octets. Keyless. -/
def emsaPkcs1v15Sha256 (k : Nat) (m : ByteArray) : ByteArray :=
  let t := sha256DigestInfoPrefix ++ sha256 m
  ByteArray.mk #[0, 1] ++ repeatByte 0xff (k - t.size - 3) ++ ByteArray.mk #[0] ++ t

def runRs256E1Differential (c : Counters) : IO Unit := do
  IO.println "RS256 e = 1 differential (OpenSSL vs Rs256.Fit)"
  let msg := rsaTestSigningInput
  let em := emsaPkcs1v15Sha256 256 msg
  let e1 := ByteArray.mk #[1]
  -- Fixture sanity: the encoding is a full-length, well-formed EMSA block, and
  -- the modulus is the real RSA-2048 one (odd, so OpenSSL's arithmetic runs).
  checkEq c "the keyless encoding is 256 octets" em.size 256
  check c "the keyless encoding is not the genuine signature" (em != rsaTestSig)
  -- The Lean half: no `Rs256.PublicKey` holds e = 1.
  checkEq c "Rs256.PublicKey.ofBytes refuses e = 1 under the real modulus"
    (defectOf rsaTestN e1) (some (.exponentTooSmall 1))
  -- The OpenSSL half: the binding, given e = 1 raw, accepts the encoding.
  let accepted := opensslRs256VerifyUnchecked rsaTestN e1 msg em
  check c "OpenSSL still accepts the keyless encoding under e = 1 (Fit.exponentMin is load-bearing)" accepted
  unless accepted do
    IO.eprintln "    OpenSSL now REFUSES e = 1 at verify. Keep `Fit.exponentMin` (RFC 8017 §3.1);"
    IO.eprintln "    update the prose in `formality-crypto`'s `Crypto/RsaKey.lean` that says"
    IO.eprintln "    it does not, and then invert this check."
  -- Controls: the acceptance is e = 1's, not the encoding's or the binding's.
  check c "the same encoding is refused under e = 3"
    (!opensslRs256VerifyUnchecked rsaTestN (ByteArray.mk #[3]) msg em)
  check c "the same encoding is refused under e = 65537"
    (!opensslRs256VerifyUnchecked rsaTestN rsaTestE msg em)
  check c "the raw binding agrees with rs256Verify on the genuine signature"
    (opensslRs256VerifyUnchecked rsaTestN rsaTestE msg rsaTestSig)
  check c "the encoding of a DIFFERENT message is refused under e = 1"
    (!opensslRs256VerifyUnchecked rsaTestN e1 (msg.push 88) em)
  -- OpenSSL refuses an even modulus only by arithmetic accident
  -- (Montgomery needs an odd one). Measured, so the claim is pinned too:
  -- under e = 1 the encoding would otherwise verify for any modulus above it.
  let nEven := rsaTestN.set! 255 (rsaTestN.get! 255 &&& 0xfe)
  check c "OpenSSL refuses e = 1 under an even modulus (no inverse), the only refusal it has"
    (!opensslRs256VerifyUnchecked nEven e1 msg em)
  checkEq c "Rs256.PublicKey.ofBytes refuses that even modulus (RFC 8017 §3.1)"
    (defectOf nEven rsaTestE) (some .modulusEven)

/-! ## PBKDF2-HMAC-SHA256 (RFC 6070-style vectors)

RFC 6070 publishes vectors for PBKDF2-HMAC-**SHA1**; the SHA-256 vectors below
are the same (P, S, c) inputs with SHA-256 as the PRF, which is the widely
cross-checked set (they appear in the Python `hashlib` test suite, Go's
`x/crypto/pbkdf2` tests and elsewhere). This matters for SCRAM-based
authentication: SCRAM-SHA-256's `Hi(str, salt, i)` is exactly
`pbkdf2Sha256 str salt i 32` (RFC 5802 §2.2), so an error here is an
authentication error there. -/
def runPbkdf2Tests (c : Counters) : IO Unit := do
  IO.println "PBKDF2-HMAC-SHA256 vectors"

  checkEq c "PBKDF2 P=password S=salt c=1 dkLen=32"
    (Rfc4648.encodeString .base16Lower (pbkdf2Sha256 "password".toUTF8 "salt".toUTF8 1 32))
    "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"

  checkEq c "PBKDF2 P=password S=salt c=2 dkLen=32"
    (Rfc4648.encodeString .base16Lower (pbkdf2Sha256 "password".toUTF8 "salt".toUTF8 2 32))
    "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"

  checkEq c "PBKDF2 P=password S=salt c=4096 dkLen=32"
    (Rfc4648.encodeString .base16Lower (pbkdf2Sha256 "password".toUTF8 "salt".toUTF8 4096 32))
    "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a"

  -- Multi-block output: dkLen 40 crosses the 32-byte hash boundary, so this
  -- exercises the block-concatenation path that a single-block test misses.
  checkEq c "PBKDF2 multi-block dkLen=40"
    (Rfc4648.encodeString .base16Lower (pbkdf2Sha256 "passwordPASSWORDpassword".toUTF8
                              "saltSALTsaltSALTsaltSALTsaltSALTsalt".toUTF8 4096 40))
    "348c89dbcbd32b2f32d814b8116e84cf2b17347ebc1800181c4e2a1fb8dd53e1c635518c7dac47e9"

  -- Structural properties, not vectors: length is respected, and changing any
  -- one input changes the output.
  check c "PBKDF2 respects dkLen 16"
    ((pbkdf2Sha256 "pw".toUTF8 "salt".toUTF8 10 16).size == 16)
  check c "PBKDF2 respects dkLen 64"
    ((pbkdf2Sha256 "pw".toUTF8 "salt".toUTF8 10 64).size == 64)
  check c "PBKDF2 differs on different password"
    (pbkdf2Sha256 "pw1".toUTF8 "salt".toUTF8 10 32
      != pbkdf2Sha256 "pw2".toUTF8 "salt".toUTF8 10 32)
  check c "PBKDF2 differs on different salt"
    (pbkdf2Sha256 "pw".toUTF8 "salt1".toUTF8 10 32
      != pbkdf2Sha256 "pw".toUTF8 "salt2".toUTF8 10 32)
  check c "PBKDF2 differs on different iteration count"
    (pbkdf2Sha256 "pw".toUTF8 "salt".toUTF8 10 32
      != pbkdf2Sha256 "pw".toUTF8 "salt".toUTF8 11 32)

/-! ## RS256 signing (`Crypto.RsaSign`) — differential against the `openssl` CLI

The key below is a THROWAWAY test key, generated for this suite on 2026-10-13
with `openssl genpkey -algorithm RSA -pkeyopt rsa_keygen_bits:2048`. It signs
nothing but these vectors; committing it is committing a fixture, not a secret.

The expected signature and modulus were produced by the reference
implementation, not by the code under test:

```
printf 'eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJ4In0' > msg
openssl dgst -sha256 -sign test.pem msg | xxd -p      # rsaSignExpectedHex
openssl rsa -in test.pem -noout -modulus              # rsaSignModulusHex
```

PKCS#1 v1.5 is deterministic, so byte equality with OpenSSL's CLI is the
differential oracle for `rs256Sign`, recorded so the suite needs no `openssl`
binary at run time (it is not on this machine's default PATH). -/

def rsaSignTestPem : String := "-----BEGIN PRIVATE KEY-----\nMIIEvQIBADANBgkqhkiG9w0BAQEFAASCBKcwggSjAgEAAoIBAQDOg4Xj+P1UEPsO\noA8cXgzUAEmfqszMI3Nj3BimDLMCLNzibHO1Q/XZNXJ1xtvIA0KMZ5o0a9r3nh7V\nnJcozRm2kaQ5a0kpxe4+zWVRxJcs9DyV4iwK0noVLt+DBc2rT2SIy2sj7v1JjITZ\nft8sRxm8aHQDRRPofrZftyBbQI0Qoilz/ixRlGctUCH9qUuO6MSF3blggR23slh/\n+dGxwWFKQHaTPT8sp9k3piyfvWPCccZpi9FKiJHH2dJ4TXYTLjZ1fPcmeujDocS7\nOJhWMtjLksXE58z3MUph4UUcERobHuEU1p/XsNESosIjzvTJld0GFuMw3dnoRtDK\nLwrOI2PXAgMBAAECggEAD+785xyAazqOLFA0KkOlaLwG8i9K8tsvXX6PVkx3iUzt\n0/h7Kvqt3s7tYGHx9iouOcgKkU3bDKziAyg8T3UXrUrqaVW6RONVIPpW/WqWIW1M\nuWHEdSdNLRI7Q5AwkK2k+5r6TsDzQPf7Dg7oaDGqLiu++7uaMB+KsbLe57uAxs4g\nkrdrHHiLxilJal6QS3ebJaud7Egj8mOxZkNXLiYgRTjxSsz8HUUfLSW2PxdwWq0g\nPsZQDS6GaUq1dQJqjV4bgkpNJWkAhBVYcJaBwFqntAdw/YTwhheci1V+a6Vptloo\n2l46AIkLu8KijBS2yxvITjxtqDnaG5oZ8bUmts5+8QKBgQD8fjPiS6bxQovpyl+Y\ntnATvHAPh8UsxabD4UZrU1LmGg4vtqGq8eDVop0EhKrNHolQVhjreqDyKOl1qYQf\nDvRz0oj4cHSrq3L083GTiUKRPwaK72mSKwnicrz3GXTzINhY5K9FKtXXV3jLlbBj\nd5ullmcYRKodv6J/lQCPyKq/UQKBgQDRYdSgP4JE2R6cnOYUdGKV8KbRUPJnvgsV\nv6W7s+a5//Zol8pWk8Tw4wihZRTLIrTmk4JZF5cLZEFNz5PfrBMJRIQvu8Nc6OdF\n8wQvdirG8d9IrsQrgZj1HOHXvH+uZNQTxJC+JVJxmjy0hoMSBnzD05bJsyTb2qoP\np36aaa22pwKBgB5OH3gX0G/Apv5mldbEfus/gMu8ZgQbrQpxrXwQQjDwC6faackU\nwwGhROtX6RA5jA2iZ9dLnqmyE2NV90+rAdgs+tem17oLF/8igQ1OOjkosWZXmfo7\nRDJzxw55dboAxTbWK9tHaucvzoXQ75zgrEPRq4oUI77yU1Sw06JuWWAhAoGBAL75\nKxUqN+gR3IDd/mDDsrOttomN+jqzNKsWjNSCBry5gIbvg4ap6uQHP3TtnCSXOEZi\nXm5iPMsQGxwca3SEHyzByIs9B7hzWZYMTFH5xpSEQbKqbJR99QQD3t2FuTNYFbMe\nAyLbKbIiCqJhWaUUM7HtCEhZ1BGPBLOYgrnWD7JbAoGAULL94DQw8lxaS6b07IO0\n+8yIEbADZmrKAcAv7tSuDKy/RSsbk1SNsnlSherSCU1aG6tkuSoZiTWWugEoPbYZ\nE3Srygu4QWrL0/0PEXtZEgFcjDAsLnbNR6LfZlSkOy9fYHN/ENvMnV3M7F1bskhC\n+0GRP7JEtkF3hhfRyRNTxXg=\n-----END PRIVATE KEY-----\n" -- gitleaks:allow: a key generated for this suite; it signs nothing outside it

def rsaSignShortPem : String := "-----BEGIN PRIVATE KEY-----\nMIICdwIBADANBgkqhkiG9w0BAQEFAASCAmEwggJdAgEAAoGBAMy7ti8fZcw+eVSg\ncJxISyHf/xJhzbYRjSO67hv77WHgIv/9senjLRRkg8XIXgEmr7ExNwTMZ85dR66k\ndHaN245Iz0Uot+xdiwcTYbyLqK6gbVYqc0Wwtztld2/GqZBd7Y6Hhy8Tl/elPbiK\nKtzJP49lmYjzSlAWFks/3h4dUB8jAgMBAAECgYBN3f8WwRxYqFJBS5xI9H4O7kD3\nXtd8rgQ+WLSDVDgfB76IGpd2W38jyG8N5H1MdshP3mYMnynEJVpEJCxfgujD8OkE\nji8+euvMUIHw8i1/3XGQzJfcuzCe6IbihbfXfSWZeL8QNy/MClhPuNasLixreoMF\nDJaZcyvRGnWU2U1jgQJBAOdrXS2nt84u8J2wqj7in+EAuyB+vGrCXWXbfmsZPE8u\ng9AyES4YmvtiDGaBqcvqYVexHa/wJgFclEEkW1IW88MCQQDierZCdxZdAuhNKXy9\nuRNMUcbfDyn+hbMJLuwICoihxCEvKXpuIoFECKKzAtlsSbjBvMt68HDDo01PTNcU\nPlEhAkEA3UKlwDUPZC81F1AGNkHvou1T/OmvtFNJgU2vPS7PntVWagS0sGIOLDO+\nr3NhqPnbQECzpbfyXnLpvK7KMV6IiQJBALzhfJmn+fWuVBDuVcNg0/Blj0c+vVYx\nKSSyhlUae+L10Hsly56IlmgoD5DeAnimbzjcfJNWbaUrz3Egc4vFgSECQGjiDuUh\nVTRT1ahmkPqxtjn2tgUbveQCkg3qXzf8ULn2hmHuSYNp85LI231qvgNXR73lyFH7\nz2ypwXl3/7QURAo=\n-----END PRIVATE KEY-----\n" -- gitleaks:allow: a key generated for this suite; it signs nothing outside it

def rsaSignEcPem : String := "-----BEGIN PRIVATE KEY-----\nMIGHAgEAMBMGByqGSM49AgEGCCqGSM49AwEHBG0wawIBAQQgwu1zJ/smwyD3YfL0\nMAQKJ/AgjlNpPtsenFf8EUZJQAChRANCAAStGRXH5Xq2e+DWJl4PCpYLLCBEXNAY\nMA2hkTjahEnsfO2BBHvB3aEcdLFTXLFi8sVwP59lYzvtwY+2Hq4Rw0B7\n-----END PRIVATE KEY-----\n" -- gitleaks:allow: a key generated for this suite; it signs nothing outside it

def rsaSignEncryptedPem : String := "-----BEGIN ENCRYPTED PRIVATE KEY-----\nMIIC5TBfBgkqhkiG9w0BBQ0wUjAxBgkqhkiG9w0BBQwwJAQQ1sA+HFD8ue010y4q\nzEJJmwICCAAwDAYIKoZIhvcNAgkFADAdBglghkgBZQMEASoEEMTT1uhKV/3V5lec\niQ1J/EAEggKAl1Ugsa1sk6HOxjY0myE+3kIVr3ZajySse3jCM2dd1Hjf/1Pt6z7y\nBrl6GYf2iiPzQjIgH7dDRvxrI7cwqQgfYpHEqKupvNeJeMAlywuvhUbtzFYUlZUn\nXPa4fGWkE2/iINsdtm0Acj0AeVM/m0y1nWq0faAbkjAItR8NJ5XDIwN9YqeXbHLS\n39bjps/QxdBzR55OKuCaLmUMEiTwYKrpFMjD30xh0Xdk4uFN1UYTVK9aqru6Pv9E\nUHvlCwXFA3XYlCNsic1/CT59yYvYSKH7S8m1EsOurNeAqK/OLEOXZZEKqMc3f5H2\nRQJa147l7xw/2OZmZ1KALWWgF+ZOJQUqEbXvp1MYVmLImN60VI8/wevzk3B+L2ge\n8Bm8fEyXhz0fAYx+n5l1uNBW54I6MXDIshQ3lB3XsEpfOEXt3LD8M6imBRyfxQ6Q\no/Quopy+PREVyLW49/P8njQgQCp+5gHSTsye9ooZ4YjyAJXMkY5sxywi29j2kMk3\nxcWPcSnvGHUMvOm4mKkgq76m1/kRK6ipIRGpgR07824udAi3J5H7ioWMQTDOe5Mz\n67w92D1NvU6nc59WvJ/XATDRwe/RoKmONOt54qzVUa106IsYCyQbpGtkU8A7bZjM\n4vZcvl2pVxmhNBEfDhXXuMqB11tpbjExrP8sfo9t0xcWjchunGNH+HSrtuZ0CvNn\n0k5wpUs2yMeg3Np9EHhnL6p16/mCIfnYCXXSDtMCgKGbWZ9vhqgi5NHJaphMAJr0\nD+0XUSWAHEBpfiq4zBhKGywavXUeiMsVafN1/Vp55O+8Jn1M8BhKdpKG8VN0Cgks\n6ODM5+6rr/24nWZVKXytXVymB/1Di9strA==\n-----END ENCRYPTED PRIVATE KEY-----\n" -- gitleaks:allow: a key generated for this suite; it signs nothing outside it

def rsaSignMessage : String := "eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJ4In0"

def rsaSignExpectedHex : String :=
  "a99632c4076e99aead0d68b8140db4d0bcabc9de1035d0ed34d2fc44bf14346ef214bc2e66b1171aa2ff7d82e2a69d42d2c283e34fea3624b127d8a6a40b35a27a1a2f9a0cc991598bec374232e68367f2aebc5f0401d6ef6dba2b70521708f41de64909289652ecad016a83af7568e7caf32b22d829560f69542ae4647a5cda389fd49fb8db2c32281b1a8382d6baaba52ed9d2d7f46ad62dcc958bd1c68c45c2f32cbd95f2cb6bfa2f8990e6cdd1dc39fdc7b5dd9cb4dd797443a17d7d420731e8d5f4ef367bbf448cba38751cdeac5b7e2421f219fc389351838f160e57a586395cf5ab4f681f88fb164f19a791cf02b01003c61b69e6a6ed50a8146d1fda"

def rsaSignModulusHex : String :=
  "ce8385e3f8fd5410fb0ea00f1c5e0cd400499faacccc237363dc18a60cb3022cdce26c73b543f5d9357275c6dbc803428c679a346bdaf79e1ed59c9728cd19b691a4396b4929c5ee3ecd6551c4972cf43c95e22c0ad27a152edf8305cdab4f6488cb6b23eefd498c84d97edf2c4719bc6874034513e87eb65fb7205b408d10a22973fe2c5194672d5021fda94b8ee8c485ddb960811db7b2587ff9d1b1c1614a4076933d3f2ca7d937a62c9fbd63c271c6698bd14a8891c7d9d2784d76132e36757cf7267ae8c3a1c4bb38985632d8cb92c5c4e7ccf7314a61e1451c111a1b1ee114d69fd7b0d112a2c223cef4c995dd0616e330ddd9e846d0ca2f0ace2363d7"

/-- The refusal, if any; `none` when the key loads. -/
def loadErr (pem : ByteArray) : Option SigningKeyError :=
  match SigningKey.load pem with
  | .ok _ => none
  | .error e => some e

def runRs256SignTests (c : Counters) : IO Unit := do
  IO.println "RS256 signing (differential vs openssl CLI)"
  match SigningKey.load rsaSignTestPem.toUTF8 with
  | .error e => check c s!"the 2048-bit test key loads ({e})" false
  | .ok (key, pub) =>
    check c "the 2048-bit test key loads" true
    checkEq c "derived modulus equals `openssl rsa -modulus`" (Rfc4648.encodeString .base16Lower pub.n) rsaSignModulusHex
    checkEq c "derived exponent is 65537 (AQAB)" (Rfc4648.encodeString .base16Lower pub.e) "010001"
    checkEq c "modulus is 2048 bits" (modulusBits pub.n) 2048
    let sig := rs256Sign key rsaSignMessage.toUTF8
    checkEq c "rs256Sign equals `openssl dgst -sha256 -sign`, byte for byte"
      (Rfc4648.encodeString .base16Lower sig) rsaSignExpectedHex
    check c "own signature verifies under the derived public key"
      (rs256Verify pub rsaSignMessage.toUTF8 sig)
    check c "signing is deterministic (PKCS#1 v1.5)"
      (rs256Sign key rsaSignMessage.toUTF8 == sig)
    check c "a different message gives a different signature"
      (rs256Sign key (rsaSignMessage ++ "x").toUTF8 != sig)
    check c "the signature does not verify a different message"
      (!rs256Verify pub (rsaSignMessage ++ "x").toUTF8 sig)
    check c "an empty message signs and verifies"
      (rs256Verify pub ByteArray.empty (rs256Sign key ByteArray.empty))
  match ← generateSigningKey with
  | .error e => check c s!"a generated key loads ({e})" false
  | .ok (_, k2, p2) =>
    check c "a generated 2048-bit key loads and self-verifies" (modulusBits p2.n == 2048)
    let m := "generated".toUTF8
    check c "a generated key's signature verifies under its public half"
      (rs256Verify p2 m (rs256Sign k2 m))
  match ← generateSigningKey 1024 with
  | .error (.unfitPublic (.modulusTooShort 1024)) => check c "generating a 1024-bit key is refused" true
  | _ => check c "generating a 1024-bit key is refused" false
  checkEq c "a 1024-bit key is refused (RFC 7518 §3.3)"
    (loadErr rsaSignShortPem.toUTF8) (some (.unfitPublic (.modulusTooShort 1024)))
  checkEq c "an EC key is refused, never used to sign under an RS256 header"
    (loadErr rsaSignEcPem.toUTF8) (some .unreadable)
  -- The test that matters operationally: OpenSSL's default passphrase callback
  -- reads the TERMINAL. Reaching the next line at all is the check that it did
  -- not block.
  checkEq c "an encrypted key is refused without prompting"
    (loadErr rsaSignEncryptedPem.toUTF8) (some .unreadable)
  checkEq c "garbage is refused"
    (loadErr "not a key".toUTF8) (some .unreadable)
  checkEq c "an empty buffer is refused"
    (loadErr ByteArray.empty) (some .unreadable)

/-! ## Signing as an interface (`Crypto.Sign`)

The native backends of `Rs256.Signer`/`Es256.Signer` and the native host's
answer to `Op.rs256Sign`/`Op.es256Sign` (`Prim.Openssl.interpSigning`). The
known answer is the one above: PKCS#1 v1.5 is deterministic, so the signer's
`Signed.bytes` must be `openssl dgst -sha256 -sign`'s, byte for byte —
through the interface, and through the effect. Each refusal the interface
promises is seen: a key that does not sign for the stated public half, a
purpose the host holds no key for. -/

open Crypto.Prim in
def runSignInterfaceTests (c : Counters) : IO Unit := do
  IO.println "signing as an interface (Crypto.Sign)"
  let m := rsaSignMessage.toUTF8
  match SigningKey.load rsaSignTestPem.toUTF8, (← generateSigningKey) with
  | .ok (key, pub), .ok (_, other, otherPub) =>
    let s : Rs256.Signer Id := Rs256.Signer.openssl key
    check c "Signer.openssl publishes the canonical public half" (s.publicKey == pub.canonical)
    match Id.run (s.sign m) with
    | none => check c "Signer.openssl signs the KAT message" false
    | some sig =>
      checkEq c "Signer.openssl: the KAT, byte for byte (openssl dgst -sha256 -sign)"
        (Rfc4648.encodeString .base16Lower sig.bytes) rsaSignExpectedHex
      checkEq c "Signed.size: k octets (RFC 8017 §8.2.2 step 1)" sig.bytes.size (rs256SigBytes pub)
    check c "rs256SignFor under another key's public half: refused"
      (rs256SignFor key otherPub m).isNone
    check c "rs256SignFor under its own public half: released" (rs256SignFor other otherPub m).isSome
    -- Through the effect: the native host with a signer table.
    let r ← RootKey.generate
    let p : Purpose := ⟨"formality-crypto/sign-test/v1"⟩
    let tbl := Openssl.Signers.single (rs := some (p, key))
    let a : Option (Rs256.Signed pub.canonical m) ← Openssl.interpSigning r tbl (.rs256Sign p pub.canonical m)
    checkEq c "Op.rs256Sign through interpSigning: the KAT"
      (a.map fun x => Rfc4648.encodeString .base16Lower x.bytes) (some rsaSignExpectedHex)
    let b : Option (Rs256.Signed otherPub m) ← Openssl.interpSigning r tbl (.rs256Sign p otherPub m)
    check c "Op.rs256Sign stating the wrong public half: refused" b.isNone
    let d : Option (Rs256.Signed pub m) ← Openssl.interpSigning r tbl (.rs256Sign ⟨"unheld"⟩ pub m)
    check c "Op.rs256Sign for a purpose the host holds no key for: refused" d.isNone
    let e : Option (Rs256.Signed pub m) ← Openssl.interp r (.rs256Sign p pub m)
    check c "interp (no signer table) refuses every signature" e.isNone
    let pr ← (Rs256.Signer.prim (fun o _ => Openssl.interpSigning r tbl o) p pub).sign m
    check c "Rs256.Signer.prim over the native host: the KAT"
      ((pr.map fun x => Rfc4648.encodeString .base16Lower x.bytes) == some rsaSignExpectedHex)
  | _, _ => check c "the test keys load" false
  -- ES256's PEM loader: the P-256 PKCS#8 fixture above loads
  -- and signs; an RSA key, garbage and nothing are refused, naming no key.
  let loaded (pem : String) : IO Bool := do
    return (← (Es256.SigningKey.load pem.toUTF8).toBaseIO) matches .ok _
  check c "Es256.SigningKey.load: a P-256 PKCS#8 key loads" (← loaded rsaSignEcPem)
  check c "Es256.SigningKey.load: an RSA key is refused" !(← loaded rsaSignTestPem)
  check c "Es256.SigningKey.load: garbage is refused" !(← loaded "not a key")
  check c "Es256.SigningKey.load: an encrypted key is refused without prompting" !(← loaded rsaSignEncryptedPem)
  match ← (Es256.SigningKey.load rsaSignEcPem.toUTF8).toBaseIO with
  | .ok lk =>
    let r ← (Es256.Signer.openssl lk).sign m
    check c "a loaded ES256 key signs, and the signature verifies at its point"
      (r.any fun x => Es256.verifyRaw lk.publicKey m x.raw)
  | .error _ => pure ()
  -- ES256: randomised, so sign-then-verify (natively) and the refusals.
  let ek ← Es256.generate
  let ek2 ← Es256.generate
  let es := Es256.Signer.openssl ek
  let mut ok := 0
  for i in List.range 16 do
    let mi := s!"es256 {i}".toUTF8
    match ← es.sign mi with
    | some sig =>
      if Es256.verifyRaw ek.publicKey mi sig.raw && !Es256.verifyRaw ek2.publicKey mi sig.raw then ok := ok + 1
    | none => pure ()
  checkEq c "Es256.Signer.openssl: 16 signatures verify (R ‖ S) and refuse another key" ok 16
  check c "Es256.signFor under another key's point: refused" (← Es256.signFor ek ek2.publicKey m).isNone
  let r ← RootKey.generate
  let p : Purpose := ⟨"formality-crypto/sign-test-ec/v1"⟩
  let tbl := Openssl.Signers.single (es := some (p, ek))
  let a : Option (Es256.Signed ek.publicKey m) ← Openssl.interpSigning r tbl (.es256Sign p ek.publicKey m)
  check c "Op.es256Sign through interpSigning: released and verifies"
    (a.any fun x => Es256.verifyRaw ek.publicKey m x.raw)
  let b : Option (Es256.Signed ek2.publicKey m) ← Openssl.interpSigning r tbl (.es256Sign p ek2.publicKey m)
  check c "Op.es256Sign stating the wrong point: refused" b.isNone

/-! ## AEAD — ChaCha20-Poly1305 and AES-256-GCM (`Crypto.Aead`)

Published vectors first, then the differential table, then misuse.

* **RFC 8439 §2.8.2** — the AEAD_CHACHA20_POLY1305 example ("Ladies and
  Gentlemen of the class of '99…"), ciphertext and tag verbatim.
* **AES-256-GCM** — test cases 13–16 of McGrew & Viega, *The Galois/Counter
  Mode of Operation (GCM)*, Appendix B: the AES-256 cases of the specification
  NIST standardised as SP 800-38D. (NIST's CAVP `gcmEncryptExtIV256.rsp` and
  Wycheproof's `aes_gcm_test.json` are not vendored yet; Wycheproof's
  `chacha20_poly1305_test.json` is, and runs in its own section below —
  "Wycheproof ChaCha20-Poly1305". Nothing is fetched at build time, by rule.)
* **Differential** — 24 vectors from `test/aead-oracle.py`: libsodium (an
  independent implementation) for every row, cross-checked when generated
  against the `openssl` CLI composed per RFC 8439 §2.8 (all 12 ChaCha rows in
  full; all 12 GCM ciphertext bodies; the GCM tags of the 2 empty-plaintext
  rows via GMAC — `openssl enc` refuses AEAD ciphers, so that is what the CLI
  can check).

The KATs call `Aead.Raw.openssl` with explicit nonces: a known answer needs a
known nonce, and that is exactly what the typed API refuses to accept. -/

open Crypto.Aead in
def aeadRaw (alg : Alg) : Raw.Scheme := Raw.openssl alg

structure AeadVector where
  alg : Crypto.Aead.Alg
  key : String
  nonce : String
  aad : String
  pt : String
  sealed : String   -- ciphertext ‖ tag, hex

def rfc8439Plain : String :=
  "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."

def aeadKats : List (String × AeadVector) :=
  [ ("RFC 8439 §2.8.2", ⟨.chacha20Poly1305,
      "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f",
      "070000004041424344454647", "50515253c0c1c2c3c4c5c6c7",
      Rfc4648.encodeString .base16Lower rfc8439Plain.toUTF8,
      "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116"
        ++ "1ae10b594f09e26a7e902ecbd0600691"⟩)
  , ("GCM test case 13 (AES-256, empty)", ⟨.aes256Gcm,
      "0000000000000000000000000000000000000000000000000000000000000000",
      "000000000000000000000000", "", "",
      "530f8afbc74536b9a963b4f1c4cb738b"⟩)
  , ("GCM test case 14 (AES-256, one zero block)", ⟨.aes256Gcm,
      "0000000000000000000000000000000000000000000000000000000000000000",
      "000000000000000000000000", "", "00000000000000000000000000000000",
      "cea7403d4d606b6e074ec5d3baf39d18" ++ "d0d1c8a799996bf0265b98b5d48ab919"⟩)
  , ("GCM test case 15 (AES-256, 64-byte plaintext)", ⟨.aes256Gcm,
      "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308",
      "cafebabefacedbaddecaf888", "",
      "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255",
      "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad"
        ++ "b094dac5d93471bdec1a502270e3cc6c"⟩)
  , ("GCM test case 16 (AES-256, AAD, 60-byte plaintext)", ⟨.aes256Gcm,
      "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308",
      "cafebabefacedbaddecaf888", "feedfacedeadbeeffeedfacedeadbeefabaddad2",
      "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
      "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662"
        ++ "76fc6ece0f4e1768cddf8853bb2d551b"⟩) ]

/-- Generated by `test/aead-oracle.py` (seed 8439). Inputs are seeded-random;
expected outputs are libsodium's, cross-checked against the openssl CLI as the
section header describes. Shapes cover empty plaintext and AAD, the 16-byte
Poly1305/GHASH block boundary (15/16/17), the 64-byte ChaCha20 block boundary
(63/64/65), and a multi-block 1000-byte message. -/
def aeadDiffVectors : List AeadVector :=
  [
    ⟨.chacha20Poly1305, "999991fd17054f74f65e1b7ccbfd59aede06eec4b87037b69bfa4a3d76203a08", "9c853ded7b6de7c810c98af5", "", "",
     "7e9923c770625a40e6dad432c3c996d0"⟩
  , ⟨.chacha20Poly1305, "6d2ba8e077d2f1ea40d019365f449c30d974c0ecf90d57669abb3acc4a4d3a79", "6ffbc252d6db446b668c8427", "0b5e8554230ece5206aad5dc", "",
     "bdc23835972b394d24ffb9c55d68eb6f"⟩
  , ⟨.chacha20Poly1305, "6cbb5644e2b55ac6359837e109b0b7ba52f299c4d13383da74ea5c080d182c18", "1f4e9dda0eff8c7f94607c47", "", "cc",
     "9f5c1e647551ee4d95119132ea5a2f0b69"⟩
  , ⟨.chacha20Poly1305, "4145e7d77149a3f64f2b1f2fac61d0bb2e5848f62c43b3486a2866c212f79d13", "009c62458d4b4f1c0ef1ffe0", "897ab2def9842956be144da33c3fd524", "590844bdbe0151b328b9cbbb551b90",
     "ac4eb9a23c8278966b1cda1d838a86c9270fea60d5583c4cd2d13aaa20b838"⟩
  , ⟨.chacha20Poly1305, "0d9f330cf80ff959f33591d0f44afcd54b60306201596668031ac5d1ab6d0b42", "9d86e91d19d0d1cdc108bac8", "eb", "449b3d72d8afe441e0d997bf1f393eea",
     "1a1324b8ce3c289660540616e4851068392f4c7ac5cdd47c96754a40b76b28a7"⟩
  , ⟨.chacha20Poly1305, "5d921ffb3dd065688a9f82128e072dea717ae6644ee45e03373deb594ba324d1", "2d245b0495b2b64171ad720e", "772f66796a6013a4c0504ea272efdeaf98", "f383fa1ff2b0ea9a886e25c5cc96e6057b",
     "499070433622718486b99256378295b5b4f96c6032a9aeef0a9b7bfa4861b9126b"⟩
  , ⟨.chacha20Poly1305, "8847d845d0b8818da4d36dc14c36933bede96a70a4416d6c35298dd5a88ca20f", "22ad13ce27ceef2885898f47", "", "d0766dd2af9d9b1fe36545da5cd78882abd5cc45b0bdf7e7dae31939df9dc664b6aa437ec284d732edf8db02fd56d8d3918161929385707074010f4bdee364",
     "b884d613c96c1f986010c3de7a84b86a097ba38468b2193f6fd52fb96db197e15f16d95c268f2c82a74382d2a5c80030307bc59848923398633cb3ab9eaf30ebbfc39d88d24bba7777f93620307c56"⟩
  , ⟨.chacha20Poly1305, "dbf0025a868e6b60b8cc7a869978fdc1bb8963e63336d01dc25838ad3a0f468d", "733e6076bd7040689f1b0849", "5d2c1326d24e3e8d21605f739da63c186c8f4549682c0a18d944aff74c6b7bd459c5c07eb85c8d3cefce15fb717471090cfdc9f0b73ce4f96871326b3fe4d767", "c5ca6bc44dc051cbe857abf65f6cc86e4aac0e2ead3d7922242baa556875b1f11b1ae1cb2a5eea6dc22a1d4b63ee257f3db4e6216218809b54c49b39a7d0584a",
     "535f70dd4e2268cc617484b6dab5a18aa8a1bf0f2a33b5a4024c1effd31f50206b25952baf88ac385d52269f685438f340d607a9135eec94fb94a645347f169eb4686d137166f6eaa970988fecf06b5d"⟩
  , ⟨.chacha20Poly1305, "44b839d8d07949bda0669be40874cb566b070e14b0978c2dc3e2becd25bf5eff", "f701c7e7ace846361de37428", "c9607fc7a275850c379b6bbb3a3c8e46816f2b5732c9c1173520d8ea380a02f6decdd8f3080455e3105c6a60d91118788586f38b93948223522ed5fd2d7a6eda8a303c327e4dab7155fdc74b40bfe0f15001894d63b1713c53c58eacc00e55b99297a831", "ee6fd040982825c7adb27611da4f98d17d9cf658a01a6c1b7376b99049b5915db7c450db2579e3f8abde9f0da1e81e53604336f9f0980598d0b4314b059cd3c975",
     "22f762f94f0ef6e0ad89a6a8384e6a53aad6744f7dba0b798041a79e19025fb60f9005c03bc3aa41736ea07169ce78e26cc29578af573f7b0f33248059aab5aa749c30980e92bd971c98deed783466bab6"⟩
  , ⟨.chacha20Poly1305, "d833988142410d84f1e6e259ba04589486ea090c9e801a08d8c2a4a3fefb096a", "fe3f1c93b5b3c1d6a1f4c382", "d280433b9ff0b8", "b4635992c1c6ad4b4cb446c086a8a7b0331130ea9ab0f8ca070b1b189651fce6eb6b5b26af0a2fa93c92bb542a3a3c28a8a3f5188893bf6fcc9bc054ce83c7d72cf3724086401d37e57867451ac5bbd1d8021421349db2443f27fa416f9ae844814abcf1c5fdb1702826c8d97eb32f344a45159f5afb6201d433b083e2eaa4203277ab4ae5beab5d38721102d429d685108f291837a5098177ac08d4fad5358e5c38b66df522df4930ca35d5821c61d7c5b9f742be1e2eb35facb63158c1c906896e79b68d3fdaa2e731e41c52d65c753292a2c6f4135d96d339cae69e1ea632729a6507ed9a38e3779f815207ca3cd8486e9018e4e8bde66fff4d8f237173",
     "6024710e54cca27e12cb4d89d3b10bbe92fba67dea2975879091bf9b28858b6f0a15cb4e4514354d387f7794e8ea11d3ff31f858ef2337b53fe721548a9054a48a46ad518fbcfd428f30a8036e0b582ab9b05a2002182bf5a82603ea06fc86cebc8d89eafc2a7019169e792426a6582abc5c157a8f12c6c1efc1ef953f35b1f76e9da33d34bbc7ec40a9ad7ad1e0e3c9452021210310faaa5cc4d13901b91760384b475302423ad6fb2d65c13f184038ea4086e338f95ec8e157e9fc55277fdd324e79507f60c1c3c76901dc4fcac62b1cdfd5954ed42d13b590e39af6f6db5ad7fa1ad9232cfecc2221303d0fa92f636a5c5cfeedef030443fdb131b898768fba6bcf256cc3d22ddbaa20dd23833c"⟩
  , ⟨.chacha20Poly1305, "d9bee072e044a8ae2d7dec6a23e57d872b06ba868e5d6d8c1a5caacdcfb25bff", "7175038c2841570b06da4f12", "ddcd55f151d1b85059bb324e56f8a3ad49543a332c81353040d8831d798c52ead8f8bc7fe13407b367b7abc1ed55579a81544069a3b16b0abf45af514080161cd8f63670d0bf7ae4e82d60b1adadbbd917baa21b0ba372da1ade2b0ff35d67345b459d751a8a4295e335d8d00c0f0a40d00832ad5e4f58b9edc6747968e4a6723e5126f8f768b550d6f17845c3fed4a89c45f3553fa77c1b7b5db55e257794e5852212be397b5551c96401d29caeb0e8b153db7213c24f9ef1d71e069534ec4ea6d08ff81700744c6ba56db1f6140828c742a02e85e9cef9fdff952cd609793880f31f6747d4ed145547ad859fff22b6f8495f81b459752a24cdc6cee710e562", "70c398da747447d62aee37df48bd11982365c6ec5ccbe8e59f407a7472bfde706a618823f930f8bf005d27ea08a98dc1f70ef1b225db60ce7fb7120ccb38ebae5a1d7d233cf63c57852a14917c1b43df659d2bef7031c1bc7f661c2396e36f3b3d2e3e8e31aa00a337fa179417526c889a938e9d6eb220f31431f494e9aea25171c17249e62243316057cc607be9b3f4110d2315564c194fd3a2ee0715693e864cb57b6a93c06fda2bbfb44d52a88786cfd548a7796718f9151ccc0708e6baeecb34abb9ba3f5ca147b4a775dbaeccfa56f6c1bbb63823a8c7bb4c12a43b316d7f9a8f2adaa32cf5b520f49fe068fdfc873c4d355250cb39f42e149f7a41b1e0",
     "2e304a12aaec8ebfd79685864c13708bd40d63d2665c1c1207a59f226e1717a6913c9479e3b4c2e54df3652bf4d465099afd01f571b38d6ecdc1ff45bfc2f4731967fa44893fc78143d459867c2fb59934612754c642e40fc102c9f3786fcace9f71e1d8ab67159a91b35ee7dfae6b55acf1b84ec1ae5176e5f4fd79fd97a8f570f031cd335aaa40774dfad70ffbaca3dd6ae97f47bd1b8bb301ed984e110df2dbbc11db62962f1c16fea7010fbeb65b1e2371593b57ace569b08e1d3df32a95c6b7da10ed362439555a020b18c542fe6873d9633dc1bbb1b5eff8a805e0e844dfedb8f2181f498d2380ffa0b91db9176498ce6f31f3bc86bc8c7f10a9bf47af1221bb538ae303a279d59468ee0de4cd"⟩
  , ⟨.chacha20Poly1305, "c6964198372bbe2b6a898bc909141ba4d804cb6dffe3897212204ee349b56903", "0cbd71387f4b9f10bace9059", "7ad315b9ee5ddd90e4deffe10e4728f0510520c5e82a58cc6fac0f6a1202eac6e6", "b9bc55498fc9a27e4265f4149444a842c72bf1c2cdec33835eaf9420e97122b75dc0d184ddb0d2d0d751cb475a453535fc73915c3540616a1866dd9756faa25f0e6691d23374fb0af3cb1f9c8abbc728a253615cf5709de10e802384e90babf0941590e8ad39504790ebf7795eb86ce26b0da51d7af07fa794e4cf722f7d64edc437026b245090c07928e467e817ab5f984f85898e9df8e634ede40a3e29e2560c5c7dc249ffda85645dec2f482e39eec229df1a938d346bab24156b874b0a8b8b8beb098698205ba11c520b5f9900d40932a7b0ef99262bac8ed7e78efb868056c1b5fa2b103948df2b0585a2f19252d1df58c8c7db2a5edd0cccc4faa2e908c26d3e4ebd4dbfe62731d6a1106d9b03611d1f3688d42bb5c85908886a7dba91c5651e2791e254f9fa3782cf42825fa1ec833d845349b95ecd140d1b2c537ede47df9fe7cb6967fcf7063dd62e4e36c87c32442c4483173a23bb758ac14c0d5a71a71b3198f4980b1a50b7469cafbfba3bcb718f9077d962261b85742c824b5aa5852ba0133a7be4e258dd8cd58e535ab689aa629b0688a4c0f3147c13f8a8ed305b8c82c6aa0fc0282dc64155ea8354a7413110eb25e2e55069117a557e11cdd22a4b840bba1461fe8845b9876fecec60424378ae9c93679db3361eec366e83695f373af4fec7b62baad724e3b92f60f62987ecbae1641fadd43923bd57d85da8ef24888eb3f58655fbb623bfbd84abbb7929c40ac060f4ebec55c3272126f640b8d5e04a94401374494007d085e9289a4a94cf34f924ada3e61185a156ef454f83754596c56f3582869876fa45f3ef22b137becffea7cfcd72c0b78cee2a17634a9dc025bb57615dcb6898bcf3795dd9582468d9c6d982e8fe770191c3fcae29d2188315ebdbb5c628349d7d42301378059779d4f51bc368b067dfd5d8cf5facae67c7a4904b0dfd870be0bd2a9fa4342ceaab3285dca6d7a066c65b6c52d6ad77d426df5a1f1edff386e7331b29a98f66443a0bcd8592cf079ba1818c0acdc20391b92a86c87b9948869c826755d43278d8f7ad15e3dacb0000703eb725cdc6b7fc55ae13f413cb38236221df1dba848424b9af30965d8abf7b7fc616b1c925e53aecef0b9456e10ab63ec6cb6b7b5855752139c477b6929beaac7a5915a5c6345ddb2e3dc1fa22254050c66cb6380ff90fd316fba9024cbbe1a3a679f5dc1f3aa0f88b92f365272a9ec895798ead65aca4cff01d441596a1afba697a785fb419aeaa362f0500c0669315ecdf6ece9fa5a17e7114d91cac50f894ccb4fd02bf28aa944eaf90b3b66c0bec52e3733b2e4a26e0655b7d7c8558b1850a0367c4b4337d7aabbee1fa6f6db7da88d1ceb0169c4a57d9f226271aaa0b77373f8de26df0e5a922798648",
     "6074c179105c746b5fa468a0542a70588d011935a52765510e98c34f8fcce1408fcd36bd825818df4a4f067a93c6dd8245a79f62ce99e9f6e3289c9d40e0cbb5d5cd6f2f3a3d827d4e40d31038d089b4fd8d9fcdb5fc5fc9b460762cab7274ef5b32e09abce5a1a11759aae0cf74acf0c904a420fec6249067b0fcc84e293bc2162a418afa75787174fe579aef1c1a3ff235767c91537cf952fde5568734c07da413419f7d5d40e2be4fd880502d673fbec30c0d4e84facda2fd668a11d859e8df9bac31b46aca175b7eacd650d36f032157d592450bae7433d45df39e0ccbf341e373a690e1d674029039a6033b10ecb25cc075a8c727f5ab93788310229114707db89f3b8f1ff44b5303342a946131a0f2ac23d2ea45b0071739705a8c2fd682cd8fd780d840edea5ec3d4f9fda5acf3690469c4d7332c9e059fe54a1893e093333ed18a84b2b4a92b1287e79991a1479eee28693055a09d82a9e3879c083cadf346fbfd8e74f9f7b28686a2af03217c78ead27b4b4f043858c7415b6600b8d157765978a9bba3f06129b43b8546702f31206d39ed1d600d1de415cf89738f9b07435a0e6b38094d287e890a4427908b35fd8ece4c43d16e32918bedc541588c1ffcc2464f26e8f3f97dd9ccb3eee3aa65d0a74368dbf349e020f125b73da955dea1f2475adba0eb303e9a3343355731e09b16f7a2fd56a611e233021b2f359d5631fa5bab2572eff14a3401aa2948e684e2389f04bebf2a351cd7bd168bda93c65dc41fa982d8f487ca211adad42e2d524c49cf29c7ddbbafbc03c48d9a4e42dd59ef923f8a21ccbc5c0f54d275ec60cda93f99606022969054b1f7f852ec99f048713c5f33516b472f7e41c4ea76b5ec71e2483c311bec8da071c48105c0503f94601fe6f28a3a0c692edb3b8e4d3a714a3f31963cd76861987ac2701bd41601ce63c9d62dfd3faced3df5c2152e6296959c21b831286bc1ab97a95867f8d3ffbf5281d0709d55e465dafc6dd616b5ff09655a21c904fa1ae3b18cbf07be9a216a2414a15aee18a732b7e6b5fea8e0f3456b6f21c98238e5c29f540601a5a43dcadb74f80539788fcbef0372e0a9f227e9cadb23ce9231322b43f14aef5e42d11b9030eebac386d02a1a900004175718ee076308f8baf4fb1df3f1d452459722632c77d41d5137640484599dda229e401b6192dea2b8dc5b8afb4c59337002eaef791fbbc1f5eea45d7b9da14252e22cdd5282d8dfedfae2ff393ff101df6dc07887cc7af3ad6bf9f62307706fd04f3c43aa74ff7b65ec32738b09b12492ddee7da7e1d916fa0a4631c243dc5c101f14c08570c7df0558f427f01779cd58499003f5c6ac00090f9c16dd8f1c969b631053416f66b8085a4be51f79328f3c5d4f3614052b9af2c4ead4d72d5afa8baa6b87bf0dfa0809"⟩
  , ⟨.aes256Gcm, "db6a4b2adb79aa9e56b5b88b5c3596e6b14f5440417a28449bf82c277bc75305", "f6ed1cc4bd808af99312bbcb", "", "",
     "e80c97acb3e57cc5691c457ce081b601"⟩
  , ⟨.aes256Gcm, "58a4ea301fcea9dfb52cd9db957091edae6767dea5c763e924f6e3a445ccc6a1", "f92a1c6fd5d2443bf546f157", "0d291dd1864d08df3baaff98", "",
     "13f0ff4e31a455bd63fd4c9e7998215d"⟩
  , ⟨.aes256Gcm, "f398c97abe435d7164a0467c19266dd7adcf89d78f17818d0b815f5beae132d0", "0e9360788c7aaa4073bb8086", "", "aa",
     "6823bee0cb4a94e1db4355146df6d4b096"⟩
  , ⟨.aes256Gcm, "b3a88e507ae86d1d89a3d40a177b8b9db04a866298aeb32f57ec7518200c3682", "a7fd0cb1516cd52f52bcbdfd", "45c00904d6bea0ee555d0782e0406c61", "29b2b757378b3bddf52f94c2c83b71",
     "24bd7930ea0df22c98a8cf30b1b39077afaed713917b9a9dc9865ddaaf0abb"⟩
  , ⟨.aes256Gcm, "586fbb74a80834fe40276afa888a062c2b17f7ec8b73e7259cc43e5da573a497", "4c2caf9bda3c910b9195ee6c", "39", "8ec205e1c8da5178add38833a1745d6d",
     "56e48ce72ad0e8e3198b0c09769adcac48c1d9dd2a78419d9832f5b00d7d8e70"⟩
  , ⟨.aes256Gcm, "02af93c06bc4a5d43e042957b893d3d91d5d907aa31936c60bc3c05ffaa68654", "bc067e96e5f9eab3e79930a6", "11302cf6b5cdd01e30bd042373c8e894ca", "f3d92ee6d4d4ee9c6b9c289b339aba75eb",
     "216ab71ac2291e21554daa5b319e28c70a342d9e17edb1cf4f8a6ff760eb80b073"⟩
  , ⟨.aes256Gcm, "0749a780d08e9f2fa6d69bf5245deea35893cbde194c919a6ac8ab67aa8d802d", "77871309a70d16c658d8e47c", "", "0ea0894d1edecdf930d37b26bac45d7ef66a3cb03bf38746f4f72fdfd67a0d5c2a973b14faa5364554ac4f7b7b02d5385c2e49188eaf1f84b69781c28b1cb2",
     "b844017508281293b3853d893cad5a2e8b279c36a003dda6da1f1cac2006c4e21feb0c12958dbc6dbea33189d60b911c5df6cf22bf0ba94835afeebdce1016ba8f8b777b129513db71b16639d5ed4f"⟩
  , ⟨.aes256Gcm, "2a5f901a47df0593d23fdf49a24cca8094bd0371e399fd2629d91fdb2363b94c", "265cbdc1900a8a78ccde74d6", "7d5c3b73c499796af634ac314f3ed7f7ad684167a0a4f7cef2b40886a9e61d86143c413ede07be59d260f0755da8f485b732911d269a0b765c57b8d1bb5908d0", "d38510069d37a7ee2f32e23cfefd9f10474520d82ba9694dc80ce0864e5cad6ff4ed92ae589dcd745fc42412a61de9f3c232cb3989330396300cf745e3d142e2",
     "6b5ff117009aeabdce58d2403bbf12c5705073d3066b4fc80a6c4a8b4a1c0c627ee657424aadb0b7f7194eb8d9396200f0cee73292403f904c487b9daf2002ddec56f0915a1be3ccc67ec3ede79bb127"⟩
  , ⟨.aes256Gcm, "0011f7b66c728a6f9ccff1daa2f8cd2db81c839279d0a03d3f011e8c0e29236b", "1cde3936dc3d1aa02d016329", "8743b5819c9fd06831fd81b6eeb68a8aaedcc4c7bd781030097a5c573dad92697a5d06ce2e39cdb935cd1e1d564e19624524b52030a6c32684e6dcdfe790c87d222d9adf95c9162a157d3cf38610b446aefd263655e99a6cc9ea611f9b3333797538fb0f", "13e0148536ac4878e0ccdeb5a7161d841d220f164e2b06cbd7945e7a9a27e6d8944085c9e64d92f4bf76f0861a8c632ab0b1675d8560c54f1e26ddeee9b12d8321",
     "5750d61634bbf935ffe165d7814276ed93feaef3819eac20fefdb39733f9d2cc984844eb6ef2adf1a0d6448aa2e819ea4521ed80b707471e1e672ad4b2a75a74364c4c073211dc5b00471a7aeeed5cfe1a"⟩
  , ⟨.aes256Gcm, "36364586004dcde5f7f4ab758bfaacc36539179cd631dac36eb0906d8dfc0c80", "85a705fa965992b22c8c7623", "348db03bf0f091", "651be10c26e0f73ad83997476d0f721a4322949901b137f9bc380d762b8e1ae6fc3627b035ce7d1a15289c8bb7db36520c08a875a8f9f241c0288f5e4eb1ddf402fb3f9aa04c74943505f58ca4a39f5dcda1354d44eeedb8221001fd565a4ef581ce116896bf698e028665902af226a573f4c33e34c76b59e57e73a5d6567240994ba8d20036c53ed518a120462dcdc63be09adc5281aa73b2766e431fcc24becb250c0024d2c48d9df46a871582915bc69428d3a96eeffd8d985b90459779b44c5b1cbb47f5407f03be15cbb5fa4328688fb55a0e8a2c70745c7f5866f80252f3d0cafdae489151ae6445fae73afbf83983518b29260d45f1da2e57b35ff6",
     "429cd984420ab3f025f5bc7a99dda3dbfe587afeb02c605d36cd4aee1c9b5c35bef7bf834de8fcd5e79edb8abdcaa6c2c2955d60ba2294424256307d5dea08f628e278afa52d810c8d4a90cae9c031c6b7be4d18f5eab87c8d06e7c1cbafcea7347d8afb28b22c9fdff99d72b1558f19d4c767b237ff7a3dd8b322f02f887c7c46682ccd422f38a4a8c2b7cdd52a7ec748758bd96a43bc7f5c3f11f3e3f41d7c5d47aa89537cdfdd67499fea002e6c8197c0180b99dd3d0aa87b013d110f3c730f55a36d681ec8c71050edffa7137254eb0a838c13c8faaaaa31207750422c75393951f59601e1491179d4e8f40d2585c3d6ffa793dadf6e159df5613c3eed9a52dfaa93c8f92cd674f913d97e13ff"⟩
  , ⟨.aes256Gcm, "ad2a1628fb69a1dbd705f95fe33781a015d3df3011a3b6034540bfdb4b59ada6", "c8d1ca5bdc6d7762792b22a8", "6804063dda5ad17340385c545041979c323984edba6ad10dfe4f06401efb637cf4482205759fbd927412bb3a015c302fbd9225ba34d8da39d28bf43109477aba0e27b26e9927fe87e6e4058c7ce3f2291955a031f2e009f15ef33058d23b51d89bed12f378d708c7bc782412d0829b7a4191f1c07baaf90710dcee8e12582f1f03a52ca60b57677bb98e0f3e02bdd87bbe7b4a13d167db2564fa7b10217df253f5340551f94c2b7e2e14d469cbbc891715146e73360054eecc55b3726ca13849936c0ee747943f7f98e2cb72d35a169c9eb961f6a3085a768b7d12d7592ce1c3df41f1e720d2d15f44f8d4252da2481f69250df65a92654854a91b5a867103dc", "6d4cf0e208aa25c4a73516681f675f42acadce866008a4b0efa40252eb40a9dcf6f763c102cae51a44f853dbe3e013dbe974d80f02c7b6bc680b64625cd20cf164976007cd49fee8e7a62e21b42af42f9f3eb952d34cd858bc218206636fffcad098ab1fbd89b8184cea68a7a7bd9fd638191aac29eebc05254b2a2a8ca3e0b71fddb416fd84f7e413e084b75c9ad6bced402ff4f1fa0db47f735cd392d6b93de4cb12b4a46bb183c94d5c3650000c21d7a24e8c2c87b732075e78cc00649ec024ddaffe109dc59c781833cb703c5c1743aadb976ef9857c6ad4c6f21b02700c2437ebcc95619c36230d94ab16cadae1cda764a6bb106a93d041d89f6a0434e3",
     "0e9ce625223a1b503d2d49db813a62907f94fec63bb42fc10c756e730b35e23b3b437de97d3167bdb7794e824e9e889f3a114bba6560bec502c5d58470539f242eedf58d4ba6f6f0f90403558b06bb8e6222da8f49ea2fb16fff0b58f9527733a3cf55cc5a4590e9404173327c3373e30a5e29a0e9a5a3b83bfd5a2f368b0cea3f31240bab4c701def949b963a210c9c40e759ee1a392c6bad585e39e349fc09464abe5b59cd077fdecd1367db3e7bec9c62f0ea4735d0a501dd4639a4c90cfbab11900237ec9b4456bc4ec380cd27ccd9cefcf95890fac82841b00cc1f66cfd496a8c3ab79f4faa93bf7b9984afc4884b7fc7d45a2dcd0d8386b3a78e0caae121a31704ae23eb87747ba1989c9fd45f"⟩
  , ⟨.aes256Gcm, "417d10e5628cf556963146f5ff3250dd0d88006ba17b26df03c98e81210eb5e1", "fdf05bc8eae360d078859a1d", "fac9ade07686a14bfd96dd574596ff0c9fb38e17ee1b1df5e72cb9c1f332e97978", "8c5aac1d842a30d0dc18f745ec683ac936604c914aa480f7a73f7687095262f905f98b5a4e48fd78e1c55f5a64baa030481416457efb158318d8de9326c5e31213ebb166107fda49e676d2313c1af888db108d146687636787fce86b31802fad5825de59ffab1fec8d1c07d625339273803f77be8ae3f4d2160f9b68eeb4a031c0cbb67a2b8205f5d405a32c1927880c7fe0e292375ba59444601e703af345c1807c0fc36f3f2137e6943bbc465bab80296ac8104fce1f65f583d6c2364a2cb3bda0097b52f672cbeef04d098e50ec554750361dba8e3856b6b674a9c73d0250c5f6f20d740206f7d3940b2d8eadd5dfe0cc9bfc1022fed1c4a8532a7a4bf547f4d7f0b0cb6a7809eae61a60a3b617d0635a755a0b47d0ec2a1042571507a25988b48681af5f4cb9c81162b64f7331746216e67646ca6d53de3fdd5eb720e3570ee0ddbd7a76f2dde47954c483ed2b7358a15a28a6923f443f44576805d6c540ece6a96e48bd3f9c72c9fa8baa1c0aadfb6ad02cea0ab803d3ee536dfde64e980d28c6b37a143cc028ba65852c186958d11e65e5c37d63f17f2926a1b130bd38b0eb9523dba517105b7b04d23ff97f50c92c49603dc944c984191077209657e90fcee9928334e3d62892f12bb6e38b24730baa024fe289845f9882bd4dd3be083edb636b27849b76c867c6e580d092ae0a676f7b31786d9814e82ed5e7ad59223ed3afb545d31a6702b507c3d9a4ee15b78fbb10ea0ede55e386b309215f1235438bad0a61f515d9e58d3fbed198498cd14a9cfecd3d8f0d8cbee36dd849c864754a40ae6ca48a994c1a64036d7d71db38f11aadd6be0e3726f26b4d851437239ad31c892fdf5ad12b34ee333914467f9493f6b3c2ba7914105e91f371fb7cd66a41f3d9936136d9e9102271bc8ab854f7301709b4f469aa044e1703d248facfb271eda50bea0c042fe67e533ef43707da165269df1d5bd15a503c002ec52ebc0484b5463fbcd49dbb9a0d7f3196a2fea0bbdba1d38aa311e9d6e2be41714873734dede69cc2e44a9342ff3fd5081465979ecdba09973d0b76d6973262437dd078f848cfc97de1121038b011c379a88be895440d0525ee965e6ea099a135de76df47893fe97a6a124cc51828a01209246927af936245660d21a857ff1e854924fb9bd04da0ee410df27b1316cbf64bb4da3a5f46c4725a1ea8bce25e936bc20467a786f3a8e44fc65a8392e7672bf5b718434c5b97589c4b099c70fd97c9d0642b735761bc76e64dc82cf54323362fcc536e299eb3fa795820da96bc1deaf9e2b8983b42053c01c8829d2b5f7b10caa3a3233911b9b0c6e704fc6c8b5929587f6f1d87b4c47f925f94c2e3688e2fcc23ed4c05ed3a1281643e05922d46a87e8e320b491a8af3f0a5",
     "2a78c4e4b891036c5c7665925b40f6cefb9fde214affc4996a3571bebc4e5e4dfb198cfe404c281e7f58d27809119ee721e20da4a95f54ad8c29e7e7221fa403ff6555612d6dbadd368e5bb799ef38e4c05771c5eef556d3c54ef5e5b2aae14775ce706895da2fab91f82c352adb6cee9e18f00cf6b0a9086330cff2d6a46b73e9762b6c34bcb08ce7813dcef6dfdb276a40a7f588623b40362a8c89fafaf558f6b43f2122cfe3e2376b2d0e962321fd1f139bc1cf9792d79cc8d4b108dd95380e3edd03baa7bce609097ca90e211b88b0580ea6ae2cdc2841f78a4e3bd5fee88677d4355b42a57fe111d05d14e11637749093329c57ec03ac0bd7d1b0bdecaf0961a55fc4d98fde9adce12bf87f8bd8919898c6ce862ddd2ca4d46ff8668c0fca038667dd9c430bce9c4c473b0376450126563c04944b2168623e84f9a7a5ce44e015cac9744cbb646dd1c69f912793d36d63bea033ea86a5bea7644de1fdaf98b53d093d70c6fd4b7f4d8d91da3deb2ea4e3255ce06cc1683b36aea76211723121593996fe6e4bc56caf450820f3d4f4daacc930056895f8dcebf7d13605975d11ff113776021f95daafc091e50ce4ef2577c5c903491694f655303a75ac46d3f1215c1cd245b1ff41304d77d27cee2a180629c6c3efad773aecce8c48be5292d4f6aaf3c798990b8dc0690288ff3a9f977a4f1a0c270f521d7b89bb8a85ce47773f0bb7f78f56850a227ad5b114f8125b3cd5a7b4e717e74dfeb5bc0cfccc78150720a530dc44ce660dc837586a0535b058ba29528edc0ccb91c9eae5f5d5503f1a3c69b4ba839ec5b8c3c5677871f25bf6173439106911b179fe8c936e6323c5e18a7373f65cf478523e4a51ea6a1e38a306fd1fb3a6b33bde0afa2b08bdc7832fc33697db7a53cbb8f163358a05f69cea87a55d120aea9fec8c668fde37025eacd6a8ffe646d9772cad46fc63ac37972cea0364148c3da0d0ddf03217c81576e2318e07365369aec5724b72886f8ee4d473c4b7f8f9f9853aee948f38eb100c1213200ceb12ec892adbdd78714d21be3317de6183cf100030f91af1a954a84818b4f2b8160cb105639945eecea01425ded868d6d553bd6fdb524f9d7a44d77efb11033bd92f0a4fe54da366f705d9d070274823eac430be508ff7180d926106b212fa209ad40c4859e73ccf0e0036391a3972656a7368ea6dcd1de4215539cea386c2dc9f45097556360084d7ac1ed2b3f44235ab9deb211af16f78c15b06291534e231670b21809975054f28e194f5d8d330f983f6b78b8a7c42d7c9418fa865e284effa5cc35551147d63f8ff158d9eca3726ce19529053ccb2b00e09babae92194e87fa7e028d3369ef36feac9355fc937272b1332584d21b28bd48dd8ccef587d491ba2a6fb287094114bcba7774ed5565a9c91"⟩
  ]

def runAeadVector (c : Counters) (name : String) (v : AeadVector) : IO Unit := do
  let k := hex! v.key
  let n := hex! v.nonce
  let a := hex! v.aad
  let p := hex! v.pt
  let s := aeadRaw v.alg
  checkEq c s!"{name}: seal" (Rfc4648.encodeString .base16Lower (s.encrypt k n a p)) v.sealed
  check c s!"{name}: open" (s.decrypt k n a (hex! v.sealed) == some p)

/-- Every way a sealed message can be wrong, against one vector. -/
def runAeadTamper (c : Counters) (name : String) (v : AeadVector) : IO Unit := do
  let k := hex! v.key
  let n := hex! v.nonce
  let a := hex! v.aad
  let ct := hex! v.sealed
  let s := aeadRaw v.alg
  let flip (b : ByteArray) (i : Nat) (bit : UInt8) : ByteArray :=
    b.set! i (b.get! i ^^^ bit)
  -- Every single-bit flip of ciphertext AND tag.
  let mut accepted := 0
  for i in [0:ct.size] do
    for j in [0:8] do
      if (s.decrypt k n a (flip ct i ((1 : UInt8) <<< j.toUInt8))).isSome then
        accepted := accepted + 1
  checkEq c s!"{name}: all {ct.size * 8} single-bit flips of ciphertext‖tag refused" accepted 0
  -- Every AAD byte.
  let mut aadAccepted := 0
  for i in [0:a.size] do
    if (s.decrypt k n (flip a i 0x01) ct).isSome then aadAccepted := aadAccepted + 1
  checkEq c s!"{name}: all {a.size} flipped AAD bytes refused" aadAccepted 0
  check c s!"{name}: extra AAD byte refused" (s.decrypt k n (a.push 0) ct).isNone
  if a.size > 0 then
    check c s!"{name}: truncated AAD refused" (s.decrypt k n (a.extract 0 (a.size - 1)) ct).isNone
  -- Every nonce byte.
  let mut nonceAccepted := 0
  for i in [0:n.size] do
    if (s.decrypt k (flip n i 0x80) a ct).isSome then nonceAccepted := nonceAccepted + 1
  checkEq c s!"{name}: all 12 flipped nonce bytes refused" nonceAccepted 0
  -- Wrong key: each key byte.
  let mut keyAccepted := 0
  for i in [0:k.size] do
    if (s.decrypt (flip k i 0x01) n a ct).isSome then keyAccepted := keyAccepted + 1
  checkEq c s!"{name}: all 32 one-bit-wrong keys refused" keyAccepted 0
  -- Every truncation, and an extension.
  let mut truncAccepted := 0
  for len in [0:ct.size] do
    if (s.decrypt k n a (ct.extract 0 len)).isSome then truncAccepted := truncAccepted + 1
  checkEq c s!"{name}: all {ct.size} truncations refused" truncAccepted 0
  check c s!"{name}: an appended byte is refused" (s.decrypt k n a (ct.push 0)).isNone
  -- The other algorithm, same bytes.
  let other := aeadRaw (if v.alg == .chacha20Poly1305 then .aes256Gcm else .chacha20Poly1305)
  check c s!"{name}: the other algorithm refuses it" (other.decrypt k n a ct).isNone
  -- The control: untampered, it opens. Without this the loops above could pass
  -- by refusing everything.
  check c s!"{name}: control — the untampered message opens" (s.decrypt k n a ct).isSome

def runAeadTests (c : Counters) : IO Unit := do
  IO.println "AEAD (RFC 8439, GCM spec test cases, libsodium differential, tamper)"
  let (p0, f0) ← c.get
  for (name, v) in aeadKats do runAeadVector c name v
  let mut i := 0
  for v in aeadDiffVectors do
    runAeadVector c s!"differential #{i} ({repr v.alg}, |p|={v.pt.length / 2}, |a|={v.aad.length / 2})" v
    i := i + 1
  checkEq c "differential table has 24 rows" aeadDiffVectors.length 24
  for (name, v) in aeadKats do
    if v.pt.length > 0 then runAeadTamper c name v
  -- Malformed key and nonce at the RAW layer: the C refuses, it does not read
  -- past a short buffer or truncate a long one.
  for alg in [Crypto.Aead.Alg.chacha20Poly1305, .aes256Gcm] do
    let s := aeadRaw alg
    let k := repeatByte 7 32
    let n := repeatByte 9 12
    check c s!"{repr alg}: 31-byte key refused by seal" (s.encrypt (repeatByte 7 31) n .empty .empty).isEmpty
    check c s!"{repr alg}: 33-byte key refused by seal" (s.encrypt (repeatByte 7 33) n .empty .empty).isEmpty
    check c s!"{repr alg}: 11-byte nonce refused by seal" (s.encrypt k (repeatByte 9 11) .empty .empty).isEmpty
    check c s!"{repr alg}: 16-byte nonce refused by seal" (s.encrypt k (repeatByte 9 16) .empty .empty).isEmpty
    let good := s.encrypt k n .empty "x".toUTF8
    check c s!"{repr alg}: 11-byte nonce refused by open" (s.decrypt k (repeatByte 9 11) .empty good).isNone
    check c s!"{repr alg}: empty input refused by open" (s.decrypt k n .empty .empty).isNone
    check c s!"{repr alg}: a bare tag of zeros refused" (s.decrypt k n .empty (repeatByte 0 16)).isNone
  -- The typed API.
  let kc ← Crypto.Aead.Key.generate .chacha20Poly1305
  let kg ← Crypto.Aead.Key.generate .aes256Gcm
  let msg := "the state a server parks in its client".toUTF8
  let aad := "formality-crypto test".toUTF8
  let b1 ← Crypto.Aead.seal kc aad msg
  let b2 ← Crypto.Aead.seal kc aad msg
  check c "typed: seal/open round trip (ChaCha20-Poly1305)" (Crypto.Aead.open kc aad b1 == some msg)
  let bg ← Crypto.Aead.seal kg aad msg
  check c "typed: seal/open round trip (AES-256-GCM)" (Crypto.Aead.open kg aad bg == some msg)
  check c "typed: two seals of one message draw different nonces" (b1.nonce != b2.nonce)
  check c "typed: … and so different ciphertexts" (b1.sealed != b2.sealed)
  checkEq c "typed: the box nonce is 96 bits" b1.nonce.size 12
  checkEq c "typed: ciphertext is plaintext + 16-byte tag" b1.sealed.size (msg.size + 16)
  check c "typed: the wrong AAD is refused" (Crypto.Aead.open kc "other".toUTF8 b1).isNone
  check c "typed: another key is refused" (Crypto.Aead.open (← Crypto.Aead.Key.generate .chacha20Poly1305) aad b1).isNone
  -- The same 32 bytes as a key of the other algorithm.
  match Crypto.Aead.Key.ofBytes? .aes256Gcm kc.bytes with
  | some kx =>
    check c "typed: the same key bytes under AES-256-GCM refuse a ChaCha box"
      (Crypto.Aead.open kx aad b1).isNone
  | none => check c "typed: Key.ofBytes? accepts 32 bytes" false
  check c "typed: Key.ofBytes? refuses 31 bytes" (Crypto.Aead.Key.ofBytes? .aes256Gcm (repeatByte 1 31)).isNone
  check c "typed: Key.ofBytes? refuses 33 bytes" (Crypto.Aead.Key.ofBytes? .aes256Gcm (repeatByte 1 33)).isNone
  check c "typed: Box.ofBytes? ∘ toBytes = some" (Crypto.Aead.Box.ofBytes? b1.toBytes == some b1)
  check c "typed: Box.ofBytes? refuses 11 bytes (no room for a nonce)"
    (Crypto.Aead.Box.ofBytes? (repeatByte 0 11)).isNone
  check c "typed: a 27-byte blob (nonce + 15 bytes, no room for a tag) is refused by open"
    (match Crypto.Aead.Box.ofBytes? (repeatByte 0 27) with
     | some bx => (Crypto.Aead.open kc aad bx).isNone
     | none => false)
  check c "typed: an empty plaintext seals to a bare tag and opens"
    (Crypto.Aead.open kc aad (← Crypto.Aead.seal kc aad .empty) == some .empty)
  -- sealWith under a fresh nonce agrees with open, and carries that nonce.
  let n ← Crypto.Aead.Nonce.fresh
  let bw := Crypto.Aead.sealWith kc n aad msg
  check c "typed: sealWith carries the nonce it was given" (bw.nonce == n.bytes)
  check c "typed: sealWith opens" (Crypto.Aead.open kc aad bw == some msg)
  -- Freshness smoke test: 4096 nonces, no repeats. (Proves nothing about
  -- entropy — it catches a stub returning a constant.)
  let mut seen : Std.HashSet String := {}
  for _ in [0:4096] do
    seen := seen.insert (Rfc4648.encodeString .base16Lower (← Crypto.Aead.Nonce.fresh).bytes)
  checkEq c "typed: 4096 fresh nonces are distinct" seen.size 4096
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} AEAD checks)"


/-! ## Sealed tokens (`Crypto.Sealed`, RFC 6265 §8.3)

The half the theorems cannot reach: that OpenSSL's AEAD behaves as the laws
say on these exact bytes, and that tampering, a foreign key and a foreign
purpose are refused by the real primitive rather than by the model. -/

def sealPurpose : Purpose := ⟨"formality-crypto/sealed-test/v1"⟩
def sealOtherPurpose : Purpose := ⟨"formality-crypto/sealed-test-other/v1"⟩

/-- `Except` has no `BEq`; compare verdicts by cases. -/
def sameVerdict (a b : Except Sealed.SealError TokenPayload) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error e, .error f => e == f
  | _, _ => false

def runSealedTests (c : Counters) (alg : Aead.Alg) : IO Unit := do
  IO.println s!"sealed tokens ({repr alg}):"
  let (p0, f0) ← c.get
  let r ← RootKey.generate
  let some k := r.deriveSeal sealPurpose alg
    | check c "deriveSeal yields a key" false
  let some kOther := r.deriveSeal sealOtherPurpose alg
    | check c "deriveSeal yields the other purpose's key" false
  let some kRoot2 := (← RootKey.generate).deriveSeal sealPurpose alg
    | check c "deriveSeal under a second root" false
  -- Same bytes as `deriveAead`: one derivation, two typings.
  match r.deriveAead sealPurpose alg with
  | some a => check c "deriveSeal's key is deriveAead's key" (a.bytes == k.key.bytes)
  | none => check c "deriveAead yields a key" false
  check c "two purposes derive different sealing keys" (k.key.bytes != kOther.key.bytes)
  check c "the sealing key differs from the MAC key for the same label"
    (k.key.bytes != (r.derive sealPurpose).bytes)
  let now := 1750000000
  let secret := "sub=42\x1femail=alice@example.com"
  let tok := k.seal (← Aead.Nonce.fresh) secret (now + 60)
  check c "round trip under the key and purpose it was sealed for"
    (sameVerdict (k.openAt tok now) (.ok ⟨secret, now + 60⟩))
  check c "the token is unpadded base64url (cookie-octets, no '.')"
    ((Rfc4648.decode .base64urlUnpadded tok).isSome && !tok.contains '.')
  check c "the plaintext is not in the token (not even its base64url)"
    ((tok.splitOn "alice").length == 1
      && (tok.splitOn (Rfc4648.encodeString .base64urlUnpadded secret.toUTF8)).length == 1)
  checkEq c "length: base64url of 1 + 12 + (16 + |label| + |payload|) + 16 bytes"
    tok.length (Rfc4648.encodeString .base64urlUnpadded
      (ByteArray.mk (Array.replicate (1 + 12 + 16 + sealPurpose.label.utf8ByteSize
        + secret.utf8ByteSize + 16) 0))).length
  check c "expired at the instant of expiry"
    (sameVerdict (k.openAt tok (now + 60)) (.error (.expired (now + 60))))
  check c "another purpose's key (same root) refuses it as unauthentic"
    (match kOther.openAt tok now with | .error .unauthentic => true | _ => false)
  check c "another root's key (same purpose) refuses it as unauthentic"
    (match kRoot2.openAt tok now with | .error .unauthentic => true | _ => false)
  -- Two sealings of one payload differ: the nonce is fresh each time.
  let tok2 := k.seal (← Aead.Nonce.fresh) secret (now + 60)
  check c "two sealings of one payload are different tokens" (tok != tok2)
  -- Tamper: every byte of the decoded token, XOR 1, re-encoded.
  match Rfc4648.decode .base64urlUnpadded tok with
  | none => check c "the token decodes" false
  | some raw =>
    let mut allRefused := true
    for i in [0:raw.size] do
      let t := raw.set! i (raw.get! i ^^^ 1)
      match k.openAt (Rfc4648.encodeString .base64urlUnpadded t) now with
      | .ok _ => allRefused := false
      | .error _ => pure ()
    check c s!"each of the {raw.size} bytes flipped is refused" allRefused
    for n in [0, 1, 12, 13, 28, raw.size - 1] do
      check c s!"truncated to {n} bytes is refused"
        (!(k.openAt (Rfc4648.encodeString .base64urlUnpadded (raw.extract 0 n)) now).toBool)
    checkEq c "the first byte is the format's version" (raw.get! 0) (Sealed.version alg)
    -- Every other first byte: refused as malformed, before the AEAD is consulted.
    let mut otherVersionsRefused := true
    for v in [0:256] do
      if v != (Sealed.version alg).toNat then
        unless sameVerdict (k.openAt (Rfc4648.encodeString .base64urlUnpadded
            (raw.set! 0 v.toUInt8)) now) (.error .malformed) do
          otherVersionsRefused := false
    check c "each of the 255 other version bytes is malformed" otherVersionsRefused
  -- The old format: an HMAC-signed token, even under the very purpose.
  let old := signToken (r.derive sealPurpose) secret (now + 60)
  check c "a signToken token (the previous format) is malformed, never opened"
    (sameVerdict (k.openAt old now) (.error .malformed))
  -- The other algorithm's format: under the same root and
  -- purpose, a token of the other AEAD is malformed, never opened — both ways.
  let other : Aead.Alg := if alg == .aes256Gcm then .chacha20Poly1305 else .aes256Gcm
  match r.deriveSeal sealPurpose other with
  | none => check c "deriveSeal yields the other algorithm's key" false
  | some kAlt =>
    check c "the other algorithm's key is different bytes (KeyUse octet)"
      (kAlt.key.bytes != k.key.bytes)
    check c "a token of the other algorithm's format is malformed (openAt_other_alg)"
      (sameVerdict (k.openAt (kAlt.seal (← Aead.Nonce.fresh) secret (now + 60)) now) (.error .malformed))
    check c "…and this format's token is malformed to the other algorithm's reader"
      (sameVerdict (kAlt.openAt tok now) (.error .malformed))
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} sealed-token checks)"

/-! ## ES256 — ECDSA P-256 / SHA-256 (`Crypto.Es256`)

Published vectors through the real FFI, and the two axioms tested as
differential oracles:

* **RFC 6979 A.2.5** — the P-256 key and its SHA-256 signatures over "sample"
  and "test" (`spec/rfc6979-deterministic-ecdsa.txt`). Deterministic ECDSA is
  a signing procedure; here its outputs are verification vectors. The "sample"
  signature has `s > n/2`: a published, valid high-S signature.
* **Wycheproof** (`test/wycheproof/`, Apache-2.0, `PROVENANCE.md`) — all 484
  ASN.1 cases through `Sig.Der.parse` + `verifyDer` and all 262 P1363 cases
  through `Sig.Raw.parse` + `verifyRaw`; the verdict must equal Wycheproof's
  `result` for every case. BER-encoded signatures are among the `invalid`
  ones, so the DER reader's strictness is exercised against a corpus written
  to break lenient readers.
* **`OpenSsl.pointCheck_iff`** — OpenSSL's answer against `P256.OnCurve`
  (Lean `Nat` arithmetic) for every uncompressed point in Wycheproof's
  `ecdh_secp256r1_ecpoint_test.json`, every ECDSA test key, and each key with
  `y` moved off the curve.
* **`OpenSsl.verify_negS`** — for every valid vector, `(r, n − s)` verifies too.

A missing file, or a file with fewer cases than its own `numberOfTests`, is a
failure: an empty corpus must not pass. -/

open Crypto.Es256 Crypto.BigEndian in
/-- A coordinate from hex of any width (Wycheproof writes `wx`/`wy` as ASN.1
integers, so with a leading `00` when the top bit is set): its value, in 32
octets, if it fits. -/
def coordOfHex? (h : String) : Option Crypto.P256.Coord :=
  let v := ofBytes (hex! h).data.toList
  if v < 256 ^ 32 then some ⟨toBytes 32 v, length_toBytes _ _⟩ else none

open Crypto.Es256 in
def keyOfHex? (x y : String) : Option PublicKey := do
  PublicKey.ofCoords? (← coordOfHex? x) (← coordOfHex? y)

def jsonStr (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

def readWycheproof (c : Counters) (file : String) : IO (Option Lean.Json) := do
  let path : System.FilePath := "test" / "wycheproof" / file
  if !(← path.pathExists) then
    check c s!"Wycheproof {file} is present (a missing corpus is a failure)" false
    return none
  match Lean.Json.parse (← IO.FS.readFile path) with
  | .error e => check c s!"Wycheproof {file} parses as JSON ({e})" false; return none
  | .ok j => return some j

/-- Every `(group, test)` of a Wycheproof file. -/
def wycheproofCases (j : Lean.Json) : List (Lean.Json × Lean.Json) :=
  let groups := (j.getObjValAs? (Array Lean.Json) "testGroups").toOption.getD #[]
  groups.toList.flatMap fun g =>
    ((g.getObjValAs? (Array Lean.Json) "tests").toOption.getD #[]).toList.map (g, ·)

open Crypto.Es256 in
def runEs256Rfc6979 (c : Counters) : IO Unit := do
  IO.println "ES256: RFC 6979 A.2.5 (P-256, SHA-256)"
  let some key := keyOfHex? "60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"
      "7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"
    | check c "RFC 6979 A.2.5's public key is accepted as a point of P-256" false
  check c "RFC 6979 A.2.5's public key is accepted as a point of P-256" true
  let vectors : List (String × String × String) :=
    [ ("sample", "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716",
                 "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8")
    , ("test",   "f1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367",
                 "019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083") ]
  for (m, r, s) in vectors do
    match Sig.Raw.parse (hex! (r ++ s)) with
    | .error e => check c s!"RFC 6979 \"{m}\": r ‖ s parses ({repr e})" false
    | .ok raw =>
      check c s!"RFC 6979 \"{m}\": verifies as r ‖ s" (verifyRaw key m.toUTF8 raw)
      let der := raw.toDer
      check c s!"RFC 6979 \"{m}\": its DER spelling parses back to it"
        (match Sig.Der.parse der.bytes with | .ok d => d == der | .error _ => false)
      check c s!"RFC 6979 \"{m}\": verifies as DER" (verifyDer key m.toUTF8 der)
      check c s!"RFC 6979 \"{m}\": (r, n − s) verifies too (verify_negS)"
        (verify key m.toUTF8 raw.signature.negS)
      check c s!"RFC 6979 \"{m}\": refused over another message"
        (!verifyRaw key (m ++ ".").toUTF8 raw)
      for i in [0, 31, 32, 63] do
        let flipped := (hex! (r ++ s)).set! i ((hex! (r ++ s)).get! i ^^^ 1)
        check c s!"RFC 6979 \"{m}\": octet {i} flipped is refused"
          (match Sig.Raw.parse flipped with | .ok f => !verifyRaw key m.toUTF8 f | .error _ => true)
  -- The published "sample" signature is high-S: the evidence for not refusing it.
  match Sig.Raw.parse (hex! "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8") with
  | .ok raw =>
    check c "RFC 6979 \"sample\" has s > n/2 (a published valid high-S signature)"
      (decide (raw.signature.s.val > Crypto.P256.n / 2))
  | .error _ => check c "RFC 6979 \"sample\" parses" false

open Crypto.Es256 in
/-- One Wycheproof ECDSA file. `decode` is the encoding's parser; the verdict
must be Wycheproof's for every case. -/
def runEs256Wycheproof (c : Counters) (file : String) (label : String)
    (decode : ByteArray → Option Signature) (encode : Signature → ByteArray) : IO Unit := do
  let some j ← readWycheproof c file | return
  let cases := wycheproofCases j
  let declared := (j.getObjValAs? Nat "numberOfTests").toOption.getD 0
  checkEq c s!"Wycheproof {label}: every declared case is read" cases.length declared
  let mut agree := 0
  let mut accepted := 0
  let mut refusedByParser := 0
  let mut refusedByOpenSsl := 0
  let mut highS := 0
  for (g, t) in cases do
    let pk := g.getObjValD "publicKey"
    let tc := (t.getObjValAs? Nat "tcId").toOption.getD 0
    let some key := keyOfHex? (jsonStr pk "wx") (jsonStr pk "wy")
      | check c s!"Wycheproof {label} tc {tc}: the group's key is a point" false
    let msg := hex! (jsonStr t "msg")
    let sigBytes := hex! (jsonStr t "sig")
    let expected := jsonStr t "result" == "valid"
    let verdict ← match decode sigBytes with
      | none => refusedByParser := refusedByParser + 1; pure false
      | some sig =>
        -- What parses is what is printed (the `bytes_of_parse` theorems, at run time).
        unless encode sig == sigBytes do
          check c s!"Wycheproof {label} tc {tc}: a parsed signature re-encodes to its input" false
        let v := verify key msg sig
        if !v then refusedByOpenSsl := refusedByOpenSsl + 1
        if v then
          check c s!"Wycheproof {label} tc {tc}: (r, n − s) verifies too (verify_negS)"
            (verify key msg sig.negS)
          if sig.s.val > Crypto.P256.n / 2 then highS := highS + 1
        pure v
    if verdict == expected then agree := agree + 1
    else check c s!"Wycheproof {label} tc {tc} ({jsonStr t "comment"}): verdict {verdict}, Wycheproof says {jsonStr t "result"}" false
    if verdict then accepted := accepted + 1
  let valid := (cases.filter fun (_, t) => jsonStr t "result" == "valid").length
  checkEq c s!"Wycheproof {label}: every verdict is Wycheproof's" agree cases.length
  checkEq c s!"Wycheproof {label}: exactly the valid cases are accepted" accepted valid
  check c s!"Wycheproof {label}: the corpus has both outcomes" (valid > 0 && valid < cases.length)
  check c s!"Wycheproof {label}: valid high-S signatures are among the accepted" (highS > 0)
  IO.println s!"  {label}: {cases.length} cases, {accepted} valid accepted, {refusedByParser} refused by the parser, {refusedByOpenSsl} by OpenSSL; {highS} accepted with s > n/2"

open Crypto.Es256 Crypto.P256 in
/-- `OpenSsl.pointCheck_iff`, as a differential test. -/
def runP256PointCheck (c : Counters) : IO Unit := do
  IO.println "P-256: OpenSSL's point check against OnCurve"
  let mut pts : List (String × Coord × Coord) := []
  -- Wycheproof's encoded points: every uncompressed one (04 ‖ x ‖ y).
  if let some j ← readWycheproof c "ecdh_secp256r1_ecpoint_test.json" then
    for (_, t) in wycheproofCases j do
      let b := (hex! (jsonStr t "public")).data.toList
      if b.length = 65 ∧ b.head? = some 4 then
        let x := (b.drop 1).take 32
        let y := b.drop 33
        if hx : x.length = 32 then
          if hy : y.length = 32 then
            pts := (s!"ecpoint tc {(t.getObjValAs? Nat "tcId").toOption.getD 0}", ⟨x, hx⟩, ⟨y, hy⟩) :: pts
  -- Every ECDSA test key, and the same key with y + 1: off the curve.
  if let some j ← readWycheproof c "ecdsa_secp256r1_sha256_test.json" then
    for g in (j.getObjValAs? (Array Lean.Json) "testGroups").toOption.getD #[] do
      let pk := g.getObjValD "publicKey"
      if let (some x, some y) := (coordOfHex? (jsonStr pk "wx"), coordOfHex? (jsonStr pk "wy")) then
        pts := ("ecdsa key", x, y) :: pts
        let y' := (y.val + 1) % 256 ^ 32
        pts := ("ecdsa key, y + 1", x, ⟨Crypto.BigEndian.toBytes 32 y', Crypto.BigEndian.length_toBytes _ _⟩) :: pts
  -- The generator, and a coordinate equal to p (out of range: SEC1 §2.3.4).
  let enc (v : Nat) : Coord := ⟨Crypto.BigEndian.toBytes 32 v, Crypto.BigEndian.length_toBytes _ _⟩
  pts := ("G", enc gx, enc gy) :: ("x = p", enc p, enc gy) :: ("(0, 0)", enc 0, enc 0) :: pts
  let mut agree := 0
  let mut ctorsAgree := 0
  let mut on := 0
  for (name, x, y) in pts do
    let ffi := OpenSsl.pointCheck x y
    let spec := decide (OnCurve x.val y.val)
    if ffi == spec then agree := agree + 1
    else check c s!"point check {name}: OpenSSL says {ffi}, OnCurve says {spec}" false
    if spec then on := on + 1
    -- The two key constructors (`ofCoords?`: OpenSSL's check; `ofPoint?`: the
    -- definition decided in Lean) give the same key, or both refuse —
    -- `ofCoords?_eq_ofPoint?`, observed.
    let same := match PublicKey.ofCoords? x y, PublicKey.ofPoint? x y with
      | some a, some b => a.x == b.x && a.y == b.y
      | none, none => true
      | _, _ => false
    if same then ctorsAgree := ctorsAgree + 1
    else check c s!"point check {name}: ofCoords? and ofPoint? disagree" false
  checkEq c "point check: OpenSSL agrees with OnCurve on every point" agree pts.length
  checkEq c "point check: ofCoords? (OpenSSL) and ofPoint? (Lean) agree on every point" ctorsAgree pts.length
  check c "point check: both outcomes occur" (on > 0 && on < pts.length)
  check c "point check: over 300 points" (pts.length > 300)
  IO.println s!"  {pts.length} points, {on} on the curve, {pts.length - on} not"

/-! ## ES256 signing (`Crypto.Es256Sign`)

ECDSA is randomised, so there is no byte-for-byte oracle as for RS256. The
oracle is the verifier this suite already checks against RFC 6979 and
Wycheproof: every signature is read by the proved DER reader and must verify
under the key's public half, and must NOT verify a changed message or under
another key. -/
open Crypto.Es256 in
def runEs256SignTests (c : Counters) : IO Unit := do
  IO.println "ES256: signing (sign, then the checked verifier)"
  let k ← generate
  let k2 ← generate
  check c "two generated keys differ" (k.publicKey.x.1 != k2.publicKey.x.1)
  let mut good := 0
  let mut bad := 0
  for i in List.range 32 do
    let m := s!"message {i} {String.ofList (List.replicate i 'x')}".toUTF8
    let sig ← sign k m
    match Sig.Der.parse sig with
    | .error _ => bad := bad + 1
    | .ok d =>
      if verifyDer k.publicKey m d && !verifyDer k.publicKey (m.push 0) d && !verifyDer k2.publicKey m d then
        good := good + 1
      else bad := bad + 1
  checkEq c "32 signatures: DER, verify, refuse a changed message and another key" good 32
  checkEq c "no signature failed" bad 0
  let e ← sign k ByteArray.empty
  check c "an empty message signs and verifies"
    (match Sig.Der.parse e with | .ok d => verifyDer k.publicKey ByteArray.empty d | .error _ => false)

open Crypto.Es256 in
def runEs256Tests (c : Counters) : IO Unit := do
  let (p0, f0) ← c.get
  runEs256Rfc6979 c
  IO.println "ES256: Wycheproof"
  runEs256Wycheproof c "ecdsa_secp256r1_sha256_test.json" "ASN.1 DER"
    (fun b => (Sig.Der.parse b).toOption.map (·.signature)) (fun s => (Sig.Der.mk s).bytes)
  runEs256Wycheproof c "ecdsa_secp256r1_sha256_p1363_test.json" "P1363 r ‖ s"
    (fun b => (Sig.Raw.parse b).toOption.map (·.signature)) (fun s => (Sig.Raw.mk s).bytes)
  runP256PointCheck c
  runEs256SignTests c
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} ES256 checks)"

/-! ## Wycheproof ChaCha20-Poly1305 (`Crypto.Aead`, then `Crypto.Sealed` on top)

All 325 cases of Wycheproof's `chacha20_poly1305_test.json` (`test/wycheproof/`,
Apache-2.0, `PROVENANCE.md`), through the real FFI. The corpus has three kinds
of case, and each is held to a different, stated standard:

* **valid** (256: the RFC 7539 known answer, pseudorandom sizes, and edge cases
  for the Poly1305 key, the Poly1305 arithmetic, the ciphertext and the final
  tag addition). Sealing under the case's key and nonce must produce exactly
  `ct ‖ tag`; the typed `Aead.open` must return exactly `msg`, both from a
  `Box` and from the wire blob `iv ‖ ct ‖ tag` through `Box.ofBytes?`; and the
  same box with tag bit 127 flipped must be refused (a per-case control that
  the acceptance is the tag's doing).
* **invalid, `ModifiedTag`** (60: single and double bit flips, an all-zero and
  an all-one tag, over three messages). `Aead.open` must refuse. As a check on
  the case itself, our sealing of its inputs must reproduce its ciphertext body
  and differ from it only in the tag — so a refusal is a refusal *of the tag*.
* **invalid, `InvalidNonceSize`** (9: nonces of 0, 8, 11, 13, 14, 16, 20, 24
  and 32 bytes). These are where the typed API and the wire differ, and both
  halves are counted:
  - **sealing is refused by type.** `Aead.Nonce` has a private constructor and
    a field `size_eq : bytes.size = 12`, so no nonce of another size exists to
    pass to `sealWith`; the branch that counts such a case carries the proof
    (`nonce_unrepresentable`). The raw layer, which does take a `ByteArray`,
    must still refuse at run time (an empty result).
  - **opening is refused at run time.** A `Box` read off the wire carries its
    nonce as a `ByteArray`, so a wrong-sized one *is* representable there, and
    the C (`aead_fetch`'s IV-length check) must refuse it. Wycheproof's cases
    have an empty ciphertext, which `open` refuses for being shorter than a
    tag whatever the nonce; so the case's nonce is also tried against a
    sealing under its 12-byte truncation or zero-padding — the box a binding
    that skipped the length check would accept.

**`Crypto.Sealed` on top.** A sealed token fixes its own AAD and plaintext
layout, so Wycheproof's ciphertexts cannot be fed to `openOver` as they stand.
What does carry over is the case's `(key, nonce)` — which alone determines the
one-time Poly1305 key, so the `EdgeCasePolyKey` cases transport exactly — and
the `ModifiedTag` cases' tag modifications. So: every valid case's key and
nonce seal a token (built by `sealedTokenAt`, which *is* `sealOver` at any
nonce with those bytes: `sealOver_eq_sealedTokenAt`, by `rfl`) that must open
to its payload; every `ModifiedTag` case's modification is applied to such a
token's tag twice — as Wycheproof's XOR difference (exact for the bit flips)
and as Wycheproof's literal tag (exact for the all-zero and all-one ones) —
and both must be refused as `unauthentic`, not merely refused; and every
wrong-sized nonce framed into a token must be refused.

**Not covered: XChaCha20-Poly1305** (`xchacha20_poly1305_test.json`, 24-byte
nonces). `Aead.Alg` does not have it, because OpenSSL does not provide it and
the standing rule forbids building it from HChaCha20 (`Crypto.Aead`'s module
docstring). The file is not vendored: run against this binding every one of
its cases — valid ones included — is refused for its nonce length, which would
be a count, not a conformance result.

A missing file, or a case count other than its own `numberOfTests`, is a
failure: an empty corpus must not pass. -/

/-- **No `Nonce` has bytes of any length but 12.** The type-level refusal the
Wycheproof `InvalidNonceSize` cases are counted against: `sealWith` takes a
`Nonce`, so a sealing under such bytes cannot be written. -/
theorem nonce_unrepresentable {b : ByteArray} (h : b.size ≠ Crypto.Aead.nonceBytes)
    (n : Crypto.Aead.Nonce) : n.bytes ≠ b :=
  fun e => h (e ▸ n.size_eq)

/-- The sealed token `sealOver` makes, with the nonce as raw bytes — the only
way to seal under a *published* nonce, since `Nonce`'s constructor is private. -/
def sealedTokenAt (sch : Crypto.Aead.Raw.Scheme) (alg : Crypto.Aead.Alg) (key : ByteArray)
    (p : Purpose) (nonce : ByteArray) (payload : String) (e : Nat) : String :=
  Rfc4648.encodeString .base64urlUnpadded
    (Sealed.frame alg ⟨nonce, sch.encrypt key nonce (Sealed.aad alg)
      (Sealed.encodePlain e p.label.toUTF8 payload.toUTF8)⟩)

/-- `sealedTokenAt` is `sealOver`, for every scheme, key, purpose and nonce: a
token built here at a Wycheproof nonce is the token the real sealer makes at
any `Nonce` with those bytes. -/
theorem sealOver_eq_sealedTokenAt (sch : Crypto.Aead.Raw.Scheme) (alg : Crypto.Aead.Alg)
    (key : ByteArray) (p : Purpose) (n : Crypto.Aead.Nonce) (payload : String) (e : Nat) :
    Sealed.sealOver sch alg key p n payload e = sealedTokenAt sch alg key p n.bytes payload e := (rfl)

/-- Byte-wise XOR of two equal-length strings (the shorter length otherwise). -/
def xorBytes (a b : ByteArray) : ByteArray :=
  ⟨(a.data.zip b.data).map fun (x, y) => x ^^^ y⟩

/-- Replace a token's trailing 16 bytes (its AEAD tag) by `f` of them. -/
def mapTokenTag (tok : String) (f : ByteArray → ByteArray) : Option String := do
  let raw ← Rfc4648.decode .base64urlUnpadded tok
  guard (raw.size ≥ Crypto.Aead.tagBytes)
  let cut := raw.size - Crypto.Aead.tagBytes
  return Rfc4648.encodeString .base64urlUnpadded (raw.extract 0 cut ++ f (raw.extract cut raw.size))

/-- The 12 bytes a binding without a nonce-length check would have used: the
first 12, zero-padded. -/
def nonceAs12 (n : ByteArray) : ByteArray :=
  n.extract 0 Crypto.Aead.nonceBytes ++ repeatByte 0 (Crypto.Aead.nonceBytes - n.size)

def wycheproofAeadPurpose : Purpose := ⟨"formality-crypto/wycheproof-sealed/v1"⟩

open Crypto.Aead in
def runWycheproofChaCha (c : Counters) : IO Unit := do
  IO.println "AEAD: Wycheproof ChaCha20-Poly1305 (Crypto.Aead, then Crypto.Sealed)"
  let (p0, f0) ← c.get
  let some j ← readWycheproof c "chacha20_poly1305_test.json" | return
  checkEq c "Wycheproof ChaCha20-Poly1305: the file is the CHACHA20-POLY1305 corpus"
    (jsonStr j "algorithm") "CHACHA20-POLY1305"
  let cases := wycheproofCases j
  let declared := (j.getObjValAs? Nat "numberOfTests").toOption.getD 0
  checkEq c "Wycheproof ChaCha20-Poly1305: every declared case is read" cases.length declared
  let s := Raw.openssl .chacha20Poly1305
  let now := 1750000000
  let e := now + 60
  let mut agree := 0
  let mut validAccepted := 0
  let mut tagRefused := 0
  let mut nonceSealRefusedByType := 0
  let mut nonceOpenRefused := 0
  let mut sealedOpened := 0
  let mut sealedTagRefused := 0
  let mut sealedNonceRefused := 0
  let mut unknown := 0
  for (g, t) in cases do
    let tc := (t.getObjValAs? Nat "tcId").toOption.getD 0
    let what := s!"Wycheproof ChaCha20-Poly1305 tc {tc} ({jsonStr t "comment"})"
    let flags := (t.getObjValAs? (Array String) "flags").toOption.getD #[]
    let ivBits := (g.getObjValAs? Nat "ivSize").toOption.getD 0
    let key := hex! (jsonStr t "key")
    let iv := hex! (jsonStr t "iv")
    let aad := hex! (jsonStr t "aad")
    let msg := hex! (jsonStr t "msg")
    let ct := hex! (jsonStr t "ct")
    let tag := hex! (jsonStr t "tag")
    let sealed := ct ++ tag
    -- The group's sizes are the case's: a corpus edited out of shape fails here.
    unless iv.size * 8 == ivBits && key.size == keyBytes do
      check c s!"{what}: the case's sizes are its group's" false
    let some k := Key.ofBytes? .chacha20Poly1305 key
      | check c s!"{what}: a 256-bit key is a Key" false
    let token := sealedTokenAt s .chacha20Poly1305 key wycheproofAeadPurpose iv (jsonStr t "msg") e
    match jsonStr t "result", flags.contains "InvalidNonceSize" with
    | "valid", _ =>
      let sealOk := s.encrypt key iv aad msg == sealed
      let openOk := Crypto.Aead.open k aad ⟨iv, sealed⟩ == some msg
      let wireOk := match Box.ofBytes? (iv ++ sealed) with
        | some b => b == ⟨iv, sealed⟩ && Crypto.Aead.open k aad b == some msg
        | none => false
      let flipped := sealed.set! (sealed.size - 1) (sealed.get! (sealed.size - 1) ^^^ 0x80)
      let controlOk := (Crypto.Aead.open k aad ⟨iv, flipped⟩).isNone
      unless sealOk do check c s!"{what}: sealing reproduces ct ‖ tag" false
      unless openOk do check c s!"{what}: open returns msg" false
      unless wireOk do check c s!"{what}: open of the wire blob iv ‖ ct ‖ tag returns msg" false
      unless controlOk do check c s!"{what}: with tag bit 127 flipped it is refused" false
      if sealOk && openOk && wireOk && controlOk then
        agree := agree + 1; validAccepted := validAccepted + 1
      -- Sealed: the case's key and nonce carry a token that opens.
      match Sealed.openOver s .chacha20Poly1305 key wycheproofAeadPurpose token now with
      | .ok v =>
        if v.payload == jsonStr t "msg" && v.expiresAt == e then sealedOpened := sealedOpened + 1
        else check c s!"{what}: Sealed opens to the payload and expiry sealed" false
      | .error err => check c s!"{what}: Sealed: a token under this key and nonce opens ({err})" false
    | "invalid", false =>
      -- ModifiedTag: the body is ours, the tag is not, and open refuses.
      let ours := s.encrypt key iv aad msg
      let bodyOk := ours.size == sealed.size && ours.extract 0 ct.size == ct
        && ours.extract ct.size ours.size != tag
      let refused := (Crypto.Aead.open k aad ⟨iv, sealed⟩).isNone
        && (s.decrypt key iv aad sealed).isNone
      unless flags.contains "ModifiedTag" do
        check c s!"{what}: an invalid 96-bit-nonce case is a ModifiedTag case" false
      unless bodyOk do check c s!"{what}: our sealing differs from the case in the tag only" false
      unless refused do check c s!"{what}: the modified tag is refused" false
      if bodyOk && refused then agree := agree + 1; tagRefused := tagRefused + 1
      -- Sealed: transport the modification onto a sealed token's tag, both ways.
      let ourTag := ours.extract ct.size ours.size
      let delta := xorBytes ourTag tag
      let viaXor := mapTokenTag token (xorBytes delta)
      let viaLiteral := mapTokenTag token (fun _ => tag)
      let unauthentic (o : Option String) : Bool := match o with
        | some tk => match Sealed.openOver s .chacha20Poly1305 key wycheproofAeadPurpose tk now with
          | .error .unauthentic => true
          | _ => false
        | none => false
      let control := Sealed.openOver s .chacha20Poly1305 key wycheproofAeadPurpose token now matches .ok _
      if unauthentic viaXor && unauthentic viaLiteral && control then
        sealedTagRefused := sealedTagRefused + 1
      else check c s!"{what}: Sealed: the modified tag (XOR and literal) is refused as unauthentic, the unmodified token opens" false
    | "invalid", true =>
      if h : iv.size ≠ nonceBytes then
        -- Refused by type: there is no `Nonce` with these bytes.
        have _noNonce : ∀ n : Nonce, n.bytes ≠ iv := nonce_unrepresentable h
        nonceSealRefusedByType := nonceSealRefusedByType + 1
        let rawSealRefused := (s.encrypt key iv aad msg).isEmpty
        -- Opening: what Wycheproof gives, and the sealing a length-blind binding
        -- would accept (under the nonce truncated or padded to 12 bytes).
        let lax := s.encrypt key (nonceAs12 iv) aad "wycheproof".toUTF8
        let openRefused := (Crypto.Aead.open k aad ⟨iv, sealed⟩).isNone
          && (Crypto.Aead.open k aad ⟨iv, lax⟩).isNone
          && Crypto.Aead.open k aad ⟨nonceAs12 iv, lax⟩ == some "wycheproof".toUTF8
        unless rawSealRefused do check c s!"{what}: the raw layer refuses to seal under it" false
        unless openRefused do
          check c s!"{what}: open refuses it, also against a sealing under its 12-byte truncation/padding (which opens under that)" false
        if rawSealRefused && openRefused then
          agree := agree + 1; nonceOpenRefused := nonceOpenRefused + 1
        -- Sealed: a token framing the wrong-sized nonce is refused.
        let tk := Rfc4648.encodeString .base64urlUnpadded (Sealed.frame .chacha20Poly1305 ⟨iv,
          s.encrypt key (nonceAs12 iv) (Sealed.aad .chacha20Poly1305)
            (Sealed.encodePlain e wycheproofAeadPurpose.label.toUTF8 "x".toUTF8)⟩)
        if Sealed.openOver s .chacha20Poly1305 key wycheproofAeadPurpose tk now matches .error _ then
          sealedNonceRefused := sealedNonceRefused + 1
        else check c s!"{what}: Sealed: a token framing this nonce is refused" false
      else check c s!"{what}: an InvalidNonceSize case has a nonce of another size" false
    | r, _ => unknown := unknown + 1; check c s!"{what}: result {r} is valid or invalid" false
  let count (p : Lean.Json × Lean.Json → Bool) := (cases.filter p).length
  let valid := count fun (_, t) => jsonStr t "result" == "valid"
  let nonceCases := count fun (_, t) =>
    ((t.getObjValAs? (Array String) "flags").toOption.getD #[]).contains "InvalidNonceSize"
  let tagCases := cases.length - valid - nonceCases
  checkEq c "Wycheproof ChaCha20-Poly1305: every verdict is Wycheproof's" agree cases.length
  checkEq c "Wycheproof ChaCha20-Poly1305: exactly the valid cases are accepted" validAccepted valid
  checkEq c "Wycheproof ChaCha20-Poly1305: every modified tag is refused" tagRefused tagCases
  checkEq c "Wycheproof ChaCha20-Poly1305: every wrong-sized nonce: sealing refused by type"
    nonceSealRefusedByType nonceCases
  checkEq c "Wycheproof ChaCha20-Poly1305: every wrong-sized nonce: opening refused at run time"
    nonceOpenRefused nonceCases
  check c "Wycheproof ChaCha20-Poly1305: the corpus has all three kinds"
    (valid > 0 && tagCases > 0 && nonceCases > 0 && unknown == 0)
  checkEq c "Wycheproof → Sealed: every valid case's key and nonce seal a token that opens"
    sealedOpened valid
  checkEq c "Wycheproof → Sealed: every modified tag, transported, is refused as unauthentic"
    sealedTagRefused tagCases
  checkEq c "Wycheproof → Sealed: every wrong-sized nonce, framed, is refused"
    sealedNonceRefused nonceCases
  IO.println s!"  {cases.length} cases: {validAccepted} valid accepted; {tagRefused} modified tags refused; {nonceCases} wrong-sized nonces, sealing refused by type ({nonceSealRefusedByType}), opening refused at run time ({nonceOpenRefused})"
  IO.println s!"  Sealed on top: {sealedOpened} tokens opened, {sealedTagRefused} modified tags refused (XOR and literal), {sealedNonceRefused} wrong-sized nonces refused"
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} Wycheproof AEAD checks)"

/-! ## AES-256-GCM against NIST CAVP and Wycheproof

AES-256-GCM became the default AEAD on 2026-11-12, and every cookie and sealed
state moves to it, so it is held to the published corpora in full:

* **NIST CAVP**, *GCM Test Vectors (SP 800-38D)*, `gcmtestvectors.zip`
  (CAVS 14.0, generated 2012-08-31), `test/nist-cavp/` with its
  `PROVENANCE.md`: the two AES-256 files, unmodified.
  `gcmEncryptExtIV256.rsp` — every case with a 96-bit IV and a 128-bit tag
  (375): sealing reproduces `CT ‖ Tag`, and typed `open` returns `PT`.
  `gcmDecrypt256.rsp` — the same 375: each `FAIL` case (191) refused, every
  other one opened to its `PT`.
  The other sections (IVs of 8 and 1024 bits, tags of 32–120 bits; 7500 of
  7875 cases per file) are not this interface: a `Nonce` is 96 bits and a tag
  128, by type. Each is counted, and its IV refused by the raw layer.
* **Wycheproof** `aes_gcm_test.json` (C2SP `d17cc89f`, as the ChaCha20 file):
  every AES-256 case with a 96-bit IV (39 valid, 27 invalid) agrees with
  Wycheproof's verdict; the rest are counted — 128/192-bit keys refused by
  type (`Aead.Key` is 32 bytes), other IV sizes refused by type for sealing
  and at run time by the raw layer.

A missing file, or fewer applicable cases than stated, fails: an empty corpus
must not pass. -/

structure GcmCase where
  ivBits : Nat
  tagBits : Nat
  key : ByteArray := .empty
  iv : ByteArray := .empty
  pt : ByteArray := .empty
  aad : ByteArray := .empty
  ct : ByteArray := .empty
  tag : ByteArray := .empty
  fail : Bool := false

/-- A NIST CAVP `.rsp` file's cases. Bracketed lines set the section's sizes;
`Count` starts a case; `FAIL` marks a decryption that must be refused. -/
def parseGcmRsp (text : String) : Array GcmCase := Id.run do
  let mut ivBits := 0
  let mut tagBits := 0
  let mut out : Array GcmCase := #[]
  let mut cur : Option GcmCase := none
  for raw in text.splitOn "\n" do
    let line := String.ofList (raw.toList.filter (fun ch => ch != '\r' && ch != '[' && ch != ']'))
    match line.splitOn " = " with
    | ["IVlen", v] => ivBits := v.toNat!
    | ["Taglen", v] => tagBits := v.toNat!
    | ["Count", _] =>
      if let some c := cur then out := out.push c
      cur := some { ivBits, tagBits }
    | ["Key", v] => cur := cur.map ({ · with key := hex! v })
    | ["IV", v] => cur := cur.map ({ · with iv := hex! v })
    | ["PT", v] => cur := cur.map ({ · with pt := hex! v })
    | ["AAD", v] => cur := cur.map ({ · with aad := hex! v })
    | ["CT", v] => cur := cur.map ({ · with ct := hex! v })
    | ["Tag", v] => cur := cur.map ({ · with tag := hex! v })
    | ["FAIL"] => cur := cur.map ({ · with fail := true })
    | _ => pure ()
  if let some c := cur then out := out.push c
  return out

/-- The lines `PT = ` with an empty value read as `["PT", ""]`, which
`hex!` decodes to the empty array; `"PT ="` without the space never occurs in
the files (checked by the applicable-case counts below). -/
def readNist (c : Counters) (file : String) : IO (Array GcmCase) := do
  let path : System.FilePath := "test" / "nist-cavp" / file
  unless ← path.pathExists do
    check c s!"NIST CAVP {file} is present (a missing corpus is a failure)" false
    return #[]
  return parseGcmRsp (← IO.FS.readFile path)

open Crypto.Aead in
def runNistGcm (c : Counters) : IO Unit := do
  IO.println "AES-256-GCM: NIST CAVP (SP 800-38D, gcmtestvectors.zip)"
  let (p0, f0) ← c.get
  let s := Raw.openssl .aes256Gcm
  -- Encryption.
  let enc ← readNist c "gcmEncryptExtIV256.rsp"
  checkEq c "NIST gcmEncryptExtIV256: 7875 cases read" enc.size 7875
  let mut encOk := 0
  let mut encApplicable := 0
  let mut encOutside := 0
  for v in enc do
    if v.ivBits == 96 && v.tagBits == 128 then
      encApplicable := encApplicable + 1
      let some k := Key.ofBytes? .aes256Gcm v.key | check c "a NIST key is 32 bytes" false
      let sealOk := s.encrypt v.key v.iv v.aad v.pt == v.ct ++ v.tag
      let openOk := Crypto.Aead.open k v.aad ⟨v.iv, v.ct ++ v.tag⟩ == some v.pt
      if sealOk && openOk then encOk := encOk + 1
      else check c s!"NIST encrypt (IV 96, tag 128, PT {v.pt.size} B, AAD {v.aad.size} B): seal = CT ‖ Tag and open = PT" false
    else
      encOutside := encOutside + 1
      -- Outside the interface: a 96-bit `Nonce` and a 128-bit tag by type. A
      -- non-96-bit IV is also refused by the raw layer at run time.
      if v.ivBits != 96 && !(s.encrypt v.key v.iv v.aad v.pt).isEmpty then
        check c s!"NIST encrypt, IV {v.ivBits} bits: the raw layer refuses the IV" false
  checkEq c "NIST encrypt: 375 cases with a 96-bit IV and 128-bit tag" encApplicable 375
  checkEq c "NIST encrypt: every applicable case seals to CT ‖ Tag and opens to PT" encOk 375
  checkEq c "NIST encrypt: 7500 cases outside the interface, counted" encOutside 7500
  -- Decryption.
  let dec ← readNist c "gcmDecrypt256.rsp"
  checkEq c "NIST gcmDecrypt256: 7875 cases read" dec.size 7875
  let mut decApplicable := 0
  let mut failRefused := 0
  let mut passOpened := 0
  let mut fails := 0
  for v in dec do
    if v.ivBits == 96 && v.tagBits == 128 then
      decApplicable := decApplicable + 1
      let some k := Key.ofBytes? .aes256Gcm v.key | check c "a NIST key is 32 bytes" false
      let got := Crypto.Aead.open k v.aad ⟨v.iv, v.ct ++ v.tag⟩
      if v.fail then
        fails := fails + 1
        if got.isNone then failRefused := failRefused + 1
        else check c "NIST decrypt FAIL case: refused" false
      else
        if got == some v.pt then passOpened := passOpened + 1
        else check c "NIST decrypt valid case: opens to PT" false
  checkEq c "NIST decrypt: 375 cases with a 96-bit IV and 128-bit tag" decApplicable 375
  checkEq c "NIST decrypt: 191 FAIL cases among them" fails 191
  checkEq c "NIST decrypt: every FAIL case is refused" failRefused 191
  checkEq c "NIST decrypt: every other case opens to its PT" passOpened 184
  IO.println s!"  encrypt: {encOk}/{encApplicable} applicable ({encOutside} outside the interface); decrypt: {passOpened} opened, {failRefused} FAIL refused"
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} NIST CAVP checks)"

open Crypto.Aead in
def runWycheproofAesGcm (c : Counters) : IO Unit := do
  IO.println "AES-256-GCM: Wycheproof aes_gcm_test.json"
  let (p0, f0) ← c.get
  let some j ← readWycheproof c "aes_gcm_test.json" | return
  checkEq c "Wycheproof AES-GCM: the file is the AES-GCM corpus" (jsonStr j "algorithm") "AES-GCM"
  let cases := wycheproofCases j
  let declared := (j.getObjValAs? Nat "numberOfTests").toOption.getD 0
  checkEq c "Wycheproof AES-GCM: every declared case is read" cases.length declared
  let s := Raw.openssl .aes256Gcm
  let mut validOk := 0
  let mut invalidRefused := 0
  let mut keyByType := 0
  let mut ivOutside := 0
  for (g, t) in cases do
    let tc := (t.getObjValAs? Nat "tcId").toOption.getD 0
    let keyBits := (g.getObjValAs? Nat "keySize").toOption.getD 0
    let ivBits := (g.getObjValAs? Nat "ivSize").toOption.getD 0
    let key := hex! (jsonStr t "key")
    let iv := hex! (jsonStr t "iv")
    let aad := hex! (jsonStr t "aad")
    let msg := hex! (jsonStr t "msg")
    let sealed := hex! (jsonStr t "ct") ++ hex! (jsonStr t "tag")
    let what := s!"Wycheproof AES-GCM tc {tc} ({jsonStr t "comment"})"
    if keyBits != 256 then
      -- AES-128/192: no `Key .aes256Gcm` holds such a key.
      if (Key.ofBytes? .aes256Gcm key).isNone then keyByType := keyByType + 1
      else check c s!"{what}: a {keyBits}-bit key is not a Key" false
    else
      let some k := Key.ofBytes? .aes256Gcm key | check c s!"{what}: a 256-bit key is a Key" false
      if ivBits != 96 then
        ivOutside := ivOutside + 1
        if !(s.encrypt key iv aad msg).isEmpty || (Crypto.Aead.open k aad ⟨iv, sealed⟩).isSome then
          check c s!"{what}: a {ivBits}-bit IV is refused by the raw layer, both ways" false
      else match jsonStr t "result" with
        | "valid" =>
          if s.encrypt key iv aad msg == sealed && Crypto.Aead.open k aad ⟨iv, sealed⟩ == some msg then
            validOk := validOk + 1
          else check c s!"{what}: seals to ct ‖ tag and opens to msg" false
        | _ =>
          if (Crypto.Aead.open k aad ⟨iv, sealed⟩).isNone then invalidRefused := invalidRefused + 1
          else check c s!"{what}: refused" false
  checkEq c "Wycheproof AES-256-GCM, 96-bit IV: every valid case seals and opens" validOk 39
  checkEq c "Wycheproof AES-256-GCM, 96-bit IV: every invalid case is refused" invalidRefused 27
  checkEq c "Wycheproof AES-128/192-GCM: refused by type (Key is 32 bytes)" keyByType 211
  checkEq c "Wycheproof AES-256-GCM, other IV sizes: outside the interface, refused" ivOutside 39
  IO.println s!"  AES-256 / 96-bit IV: {validOk} valid accepted, {invalidRefused} invalid refused; {keyByType} other key sizes refused by type; {ivOutside} other IV sizes refused"
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} Wycheproof AES-GCM checks)"

/-! ## SHA-256 as a definition, and its backends

`Crypto.Fips180_4.sha256` is the specification; `Sha256.Backend.pure` runs it,
`Sha256.Backend.openssl` is OpenSSL's, related by `sha256_standard`. Checked
here, through the **compiled** definition (never `native_decide`):

* NIST CAVP's byte-oriented SHA-256 files (`shabytetestvectors.zip`, see
  `nist-cavp/PROVENANCE.md`): `SHA256ShortMsg.rsp` (65 messages, 0–64 bytes),
  `SHA256LongMsg.rsp` (64 messages, up to 6 400 bytes) and `SHA256Monte.rsp`
  (SHAVS §6.4's Monte Carlo test: 100 checkpoints of 1 000 chained hashes),
  each through BOTH backends;
* a differential of the two backends over every length from 0 to 1 000 bytes
  (each padding case: a message that leaves room for the length in its last
  block, one that does not, and every boundary), over 2 000 messages of
  random length and content from the CSPRNG, and over one 1 MiB message;
* the interface: `Sha256.hash` under either instance, and `Prim.Openssl.answer`
  of `Op.sha256` against the pure backend's `digest`.

A missing file, or a count other than stated, fails: an empty corpus must not
pass. -/

/-- A CAVP short/long message file's `(Len, Msg, MD)` cases. `Len` is in BITS;
a `Len = 0` case carries `Msg = 00`, which is not the message. -/
def parseShaRsp (text : String) : Array (Nat × ByteArray × String) := Id.run do
  let mut out := #[]
  let mut len := 0
  let mut msg := ByteArray.empty
  for raw in text.splitOn "\n" do
    let line := String.ofList (raw.toList.filter (· != '\r'))
    match line.splitOn " = " with
    | ["Len", v] => len := v.toNat!
    | ["Msg", v] => msg := (hex! v).extract 0 (len / 8)
    | ["MD", v] => out := out.push (len, msg, v)
    | _ => pure ()
  return out

/-- The `Seed` and the 100 checkpoint digests of `SHA256Monte.rsp`. -/
def parseShaMonte (text : String) : String × Array String := Id.run do
  let mut seed := ""
  let mut mds := #[]
  for raw in text.splitOn "\n" do
    let line := String.ofList (raw.toList.filter (· != '\r'))
    match line.splitOn " = " with
    | ["Seed", v] => seed := v
    | ["MD", v] => mds := mds.push v
    | _ => pure ()
  return (seed, mds)

/-- SHAVS §6.4 (the byte-oriented SHA-2 Monte Carlo test): from the seed, 100
checkpoints, each the last of 1 000 digests of the three digests before it. -/
def shaMonte (h : ByteArray → ByteArray) (seed : ByteArray) : Array ByteArray := Id.run do
  let mut seed := seed
  let mut out := #[]
  for _ in [0:100] do
    let mut md0 := seed
    let mut md1 := seed
    let mut md2 := seed
    for _ in [0:1000] do
      let md3 := h (md0 ++ md1 ++ md2)
      md0 := md1
      md1 := md2
      md2 := md3
    seed := md2
    out := out.push md2
  return out

def hexLower (b : ByteArray) : String := Rfc4648.encodeString .base16Lower b

/-- A deterministic message of `n` bytes that is not all one value. -/
def lengthProbe (n : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => UInt8.ofNat (i * 31 + n * 7 + 1)⟩

open Crypto.Sha256 in
def runSha256Tests (c : Counters) : IO Unit := do
  IO.println "SHA-256: FIPS 180-4 as a definition, and its backends"
  let (p0, f0) ← c.get
  let pure := Backend.pure.hash
  let ossl := Backend.openssl.hash
  -- NIST CAVP short and long messages, through both backends.
  for (file, expected) in [("SHA256ShortMsg.rsp", 65), ("SHA256LongMsg.rsp", 64)] do
    let path : System.FilePath := "test" / "nist-cavp" / file
    unless ← path.pathExists do
      check c s!"NIST CAVP {file} is present (a missing corpus is a failure)" false
      continue
    let cases := parseShaRsp (← IO.FS.readFile path)
    checkEq c s!"NIST {file}: {expected} cases read" cases.size expected
    let mut ok := 0
    for (len, msg, md) in cases do
      checkEq c s!"NIST {file}: Len = {len} is {len / 8} bytes" (msg.size * 8) len
      if hexLower (pure msg) == md && hexLower (ossl msg) == md then ok := ok + 1
      else check c s!"NIST {file} Len = {len}: pure and OpenSSL give MD" false
    checkEq c s!"NIST {file}: every case, pure and OpenSSL" ok expected
  -- NIST CAVP Monte Carlo.
  let montePath : System.FilePath := "test" / "nist-cavp" / "SHA256Monte.rsp"
  if ← montePath.pathExists then
    let (seed, mds) := parseShaMonte (← IO.FS.readFile montePath)
    checkEq c "NIST SHA256Monte.rsp: 100 checkpoints read" mds.size 100
    let gotPure := (shaMonte pure (hex! seed)).map hexLower
    let gotOssl := (shaMonte ossl (hex! seed)).map hexLower
    check c "NIST SHA256Monte.rsp: all 100 checkpoints, pure" (gotPure == mds)
    check c "NIST SHA256Monte.rsp: all 100 checkpoints, OpenSSL" (gotOssl == mds)
  else
    check c "NIST CAVP SHA256Monte.rsp is present (a missing corpus is a failure)" false
  -- Differential: every length 0..1000, every padding case.
  let mut agree := 0
  for n in [0:1001] do
    let m := lengthProbe n
    if pure m == ossl m then agree := agree + 1
    else check c s!"pure = OpenSSL at length {n}: {hexLower m}" false
  checkEq c "pure = OpenSSL at every length 0..1000" agree 1001
  -- Differential: random messages from the CSPRNG.
  let mut agreeR := 0
  for _ in [0:2000] do
    let len := (← randomOctets 2).1.foldl (fun a b => a * 256 + b.toNat) 0 % 4097
    let m := (← randomOctets len).1
    if pure m == ossl m then agreeR := agreeR + 1
    else check c s!"pure = OpenSSL on a random message: {hexLower m}" false
  checkEq c "pure = OpenSSL on 2000 random messages (0..4096 bytes)" agreeR 2000
  let big := (← randomOctets (1024 * 1024)).1
  check c "pure = OpenSSL on a random 1 MiB message" (pure big == ossl big)
  -- The interface: either instance, and the effect operation's native answer.
  let viaPure := (let _ : Backend := .pure; Sha256.hash "abc".toUTF8)
  let viaOssl := (let _ : Backend := .openssl; Sha256.hash "abc".toUTF8)
  checkEq c "Sha256.hash under .pure: FIPS 180-4 \"abc\"" (hexLower viaPure)
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  check c "Sha256.hash: .pure and .openssl agree" (viaPure == viaOssl)
  let r ← RootKey.generate
  let ans := Prim.Openssl.answerPure r (.sha256 big) rfl
  check c "Op.sha256's native answer = the pure backend's digest" (ans.val == (Backend.pure.digest big).val)
  check c "the counter backends really differ (truncating, skipsPadding)"
    (truncating "abc".toUTF8 != pure "abc".toUTF8 && skipsPadding "abc".toUTF8 != pure "abc".toUTF8)
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} SHA-256 checks)"

/-- **Throughput of the two backends**, natively (`cryptotest --bench`). Each
message differs from the last in its first byte, and every digest's first
byte is folded into the result, so no call is hoisted or dropped. -/
def benchSha256 : IO Unit := do
  IO.println "SHA-256 throughput, this machine (pure = Crypto.Fips180_4.sha256 compiled; OpenSSL = EVP_Digest):"
  for (size, iters) in [(32, 200000), (64, 200000), (1024, 20000), (65536, 400), (1048576, 25)] do
    let base := (← randomOctets size).1
    for (name, h) in [("pure   ", Crypto.Sha256.Backend.pure.hash), ("OpenSSL", Crypto.sha256)] do
      let t0 ← IO.monoNanosNow
      let mut acc : UInt8 := 0
      for i in [0:iters] do
        let m := base.set! 0 (UInt8.ofNat i)
        acc := acc ^^^ (h m).get! 0
      let t1 ← IO.monoNanosNow
      let ns := (t1 - t0).toFloat / iters.toFloat
      let mbs := size.toFloat * 1000.0 / ns
      IO.println s!"  {name} {size} B: {ns / 1000.0} µs/hash, {mbs} MB/s (acc {acc})"

/-! ## The crypto primitives as an interface (`Crypto.Prim`)

The native host of `Crypto.Prim.Op` (`Prim.Openssl.interp`), and the native
half of each law: what the per-primitive axioms claim, checked on vectors. -/

/-- FIPS 180-4's SHA-256 examples (NIST CSRC "Example Algorithms"): "abc",
the empty message, and the 448-bit message. -/
def sha256Vectors : List (String × String) :=
  [ ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  , ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  , ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") ]

def primPurpose : Purpose := ⟨"formality-crypto/prim-test/v1"⟩
def primOtherPurpose : Purpose := ⟨"formality-crypto/prim-test-other/v1"⟩

open Crypto.Prim in
def runPrimTests (c : Counters) : IO Unit := do
  IO.println "crypto primitives as an interface (Crypto.Prim):"
  let (p0, f0) ← c.get
  let r ← RootKey.generate
  let run (o : Op) : IO o.Ret := Openssl.interp r o
  -- Names: the dispatch table a Worker driver checks at boot.
  checkEq c "Op.names: ten distinct names" Op.names.eraseDups.length 10
  -- SHA-256 (FIPS 180-4) and its size law.
  for (m, h) in sha256Vectors do
    let d : ByteArray := (← run (.sha256 m.toUTF8)).val
    checkEq c s!"sha256 \"{m.take 8}…\" (FIPS 180-4 example)" (Rfc4648.encodeString .base16Lower d) h
    checkEq c "sha256_size: 32 bytes" d.size 32
    -- The ticketed digest, NATIVELY: the ticket is unused and
    -- OpenSSL hashes the message (on a Worker, host/glue.c reads the driver's).
    checkEq c s!"ticketSha256 natively: \"{m.take 8}…\"" (Rfc4648.encodeString .base16Lower (ticketSha256 3 m.toUTF8)) h
  -- HMAC: RFC 4231 through the interface, and the RFC 2104 law over OpenSSL's SHA-256.
  for v in hmacVectors do
    let d : ByteArray ← run (.hmacSha256 v.key v.data)
    checkEq c s!"hmacSha256 {v.name} (RFC 4231)" ((Rfc4648.encodeString .base16Lower d).take v.expected.length) v.expected
    checkEq c s!"hmac_rfc2104 natively: {v.name}" (Rfc4648.encodeString .base16Lower (hmacOver Crypto.sha256 v.key v.data))
      (Rfc4648.encodeString .base16Lower d)
  -- A key longer than the block (RFC 2104: hashed first) and one of exactly 64 bytes.
  for n in [63, 64, 65, 131] do
    checkEq c s!"hmac_rfc2104 natively: {n}-byte key"
      (Rfc4648.encodeString .base16Lower (hmacOver Crypto.sha256 (repeatByte 0xaa n) "m".toUTF8))
      (Rfc4648.encodeString .base16Lower (Crypto.hmacSha256 (repeatByte 0xaa n) "m".toUTF8))
  -- AEAD through the interface: the host draws the nonce.
  let pt := "the session".toUTF8
  let ad := "ad".toUTF8
  let b1 : Aead.Box ← run (.aeadSeal primPurpose ad pt)
  let b2 : Aead.Box ← run (.aeadSeal primPurpose ad pt)
  checkEq c "aeadSeal: a 12-byte nonce" b1.nonce.size 12
  check c "aeadSeal: two sealings draw two nonces" (b1.nonce != b2.nonce && b1.sealed != b2.sealed)
  let o1 : Option ByteArray ← run (.aeadOpen primPurpose ad b1)
  check c "aeadOpen of aeadSeal: the plaintext (Answers.open_seal)" (o1 == some pt)
  let oOther : Option ByteArray ← run (.aeadOpen primOtherPurpose ad b1)
  check c "aeadOpen under another purpose's key: refused" oOther.isNone
  let oAad : Option ByteArray ← run (.aeadOpen primPurpose "AD".toUTF8 b1)
  check c "aeadOpen with other associated data: refused" oAad.isNone
  let flipped : Aead.Box := ⟨b1.nonce, b1.sealed.set! 0 (b1.sealed.get! 0 ^^^ 1)⟩
  let oFlip : Option ByteArray ← run (.aeadOpen primPurpose ad flipped)
  check c "aeadOpen of a flipped bit: refused" oFlip.isNone
  -- The interface's key is the SealKey's (keyOf_deriveSeal), and its token is SealKey.seal's.
  match r.deriveSeal primPurpose .aes256Gcm with
  | none => check c "deriveSeal yields the purpose's AES-256-GCM key" false
  | some k =>
    check c "keyOf = deriveSeal's key" (k.key.bytes == Openssl.keyOf r primPurpose)
    let now := 1750000000
    let b : Aead.Box ← run (.aeadSeal primPurpose (Sealed.aad .aes256Gcm) (Sealed.plaintext primPurpose "x" (now + 60)))
    check c "a token sealed through the interface opens with SealKey.openAt"
      (sameVerdict (k.openAt (Sealed.encodeBox .aes256Gcm b) now) (.ok ⟨"x", now + 60⟩))
  -- RS256 through the interface, and the length law (RFC 8017 §8.2.2 step 1).
  match Rs256.PublicKey.ofBytes rsaTestN rsaTestE with
  | .error _ => check c "the RS256 fixture is a key" false
  | .ok key =>
    checkEq c "rs256SigBytes of the fixture key: 256" (rs256SigBytes key) 256
    let ok : Bool ← run (.rs256Verify key rsaTestSigningInput rsaTestSig)
    check c "rs256Verify: the known answer" ok
    let longer : Bool ← run (.rs256Verify key rsaTestSigningInput (ByteArray.mk #[0] ++ rsaTestSig))
    let shorter : Bool ← run (.rs256Verify key rsaTestSigningInput (rsaTestSig.extract 1 rsaTestSig.size))
    check c "rs256_length natively: a signature one octet longer (a leading 0) is refused" (!longer)
    check c "rs256_length natively: one octet shorter is refused" (!shorter)
    -- The ticketed read (Crypto.Prim.Ticket, decision #136), NATIVELY: the
    -- ticket is unused and the arguments are verified by OpenSSL, so it agrees
    -- with the native verifier (on a Worker, host/glue.c reads the driver's).
    check c "ticketRs256 natively: the known answer" (ticketRs256 0 key rsaTestSigningInput rsaTestSig)
    check c "ticketRs256 natively: a flipped message is refused"
      (!ticketRs256 7 key (rsaTestSigningInput.set! 3 0) rsaTestSig)
  -- ES256 at coordinates: the RFC 6979 A.2.5 key, off the curve.
  match coordOfHex? "60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6",
      coordOfHex? "7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299",
      coordOfHex? "7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462298" with
  | some x, some y, some y' =>
    check c "the RFC 6979 key is on the curve" (decide (P256.OnCurve x.val y.val))
    check c "its perturbation is not" (!decide (P256.OnCurve x.val y'.val))
    let sig : Es256.Signature := ⟨⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩
    let off : Bool ← run (.es256Verify x y' "m".toUTF8 sig)
    check c "es256_offCurve natively: off the curve, false" (!off)
    check c "ticketEs256 natively: off the curve, false" (!ticketEs256 0 x y' "m".toUTF8 sig)
  | _, _, _ => check c "the RFC 6979 coordinates parse" false
  -- Timing-safe equality decides equality.
  for (a, b) in [("", ""), ("abc", "abc"), ("abc", "abd"), ("abc", "ab")] do
    let eq : Bool ← run (.timingSafeEqual a.toUTF8 b.toUTF8)
    checkEq c s!"timingSafeEqual \"{a}\" \"{b}\"" eq (a == b)
  -- Random: the length asked for, and not a constant.
  let x : ByteArray ← run (.random 32)
  let y : ByteArray ← run (.random 32)
  checkEq c "random 32: 32 bytes" x.size 32
  check c "random 32 twice: different" (x != y)
  let z : ByteArray ← run (.random 0)
  checkEq c "random 0: empty" z.size 0
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} interface checks)"


/-! ## HMAC-SHA256 as an interface, and key derivation on every backend

RFC 4231 through each backend and through the interface; the differential of
the pure backend (the specification, compiled) against OpenSSL's, for HMAC and
for HKDF; and key derivation across backends — a root parsed on one, keys
derived on the other, a cookie sealed under one key opening under the other. -/

/-- HKDF-Expand over the HMAC `H`, at a run-time length. -/
def expandOn (H : ByteArray → ByteArray → ByteArray) (prk info : ByteArray) (len : Nat) :
    Option ByteArray :=
  if h : len ≤ Hkdf.maxOutput then some (Hkdf.expandOver H prk info len h) else none

/-- HKDF-Expand by the secret API (`Hkdf.expand`, on this host's secret backend). -/
def expandSecret (prk info : ByteArray) (len : Nat) : Option ByteArray :=
  if h : len ≤ Hkdf.maxOutput then some (Hkdf.expand prk info len h) else none

/-- A random length below `n`, from two CSPRNG bytes. -/
def randomBelow (n : Nat) : IO Nat := do
  return (← randomOctets 2).1.foldl (fun a b => a * 256 + b.toNat) 0 % n

def runHmacBackendTests (c : Counters) : IO Unit := do
  IO.println "HMAC-SHA256 backends (Crypto.HmacSha256) and key derivation on each:"
  let (p0, f0) ← c.get
  let backends : List (String × HmacSha256.Backend) := [("pure", .pure), ("OpenSSL", .openssl)]
  -- RFC 4231, all seven cases, through each backend and through `HmacSha256.mac`.
  for (name, b) in backends do
    for v in hmacVectors do
      checkEq c s!"{name}: {v.name}" (Rfc4648.encodeString .base16Lower (b.mac v.key v.data)) v.expected
      checkEq c s!"HmacSha256.mac at {name}: {v.name}"
        (Rfc4648.encodeString .base16Lower (@HmacSha256.mac b v.key v.data)) v.expected
    checkEq c s!"{name}: RFC 4231 case 5, the published 128-bit truncation"
      (Rfc4648.encodeString .base16Lower ((b.mac (repeatByte 0x0c 20) "Test With Truncation".toUTF8).extract 0 16))
      "a3b6167473100ee06e0c796c2955552b"
  -- The differential: every key length from 0 to 200 bytes (the block is 64,
  -- so short, exact and hashed keys), each with a random message.
  let mut agree := true
  for n in [0:201] do
    let k := (← randomOctets n).1
    let m := (← randomOctets (← randomBelow 300)).1
    if HmacSha256.Backend.pure.mac k m != Crypto.hmacSha256 k m then
      agree := false
      IO.eprintln s!"    pure ≠ OpenSSL at a {n}-byte key"
  check c "differential: pure = OpenSSL HMAC at every key length 0..200" agree
  -- …and 1 000 random pairs (key 0..160 bytes, message 0..2048 bytes).
  let mut agree2 := true
  for _ in [0:1000] do
    let k := (← randomOctets (← randomBelow 161)).1
    let m := (← randomOctets (← randomBelow 2049)).1
    if HmacSha256.Backend.pure.mac k m != Crypto.hmacSha256 k m then agree2 := false
  check c "differential: pure = OpenSSL HMAC on 1000 random (key, message) pairs" agree2
  -- HKDF-Expand, the pure backend against OpenSSL's: every length 0..96
  -- (zero to three blocks), and 100 random lengths up to the maximum.
  let prk := (← randomOctets 32).1
  let info := (← randomOctets 40).1
  let mut agree3 := true
  for len in (List.range 97) ++ [Hkdf.maxOutput] do
    if expandOn HmacSha256.Backend.pure.mac prk info len != expandSecret prk info len then
      agree3 := false
  for _ in [0:100] do
    let len ← randomBelow (Hkdf.maxOutput + 1)
    let i := (← randomOctets (← randomBelow 100)).1
    if expandOn HmacSha256.Backend.pure.mac prk i len != expandSecret prk i len then
      agree3 := false
  check c "differential: pure HKDF-Expand = the secret backend's at lengths 0..96, 8160 and 100 random" agree3
  -- Key derivation on the secret backend, against the specification computed
  -- on the test's own bytes. Previously this parsed and derived on the
  -- pure backend too; it has no `SecretBackend`, so the specification — the
  -- same function, by `rfl` — is what the secret backend is compared with.
  let text ← RootKey.generateEncoded
  match RootKey.parse text, RootKey.decodeIkm text with
  | .ok r, .ok ikm =>
    let prk := Hkdf.extractSpec RootKey.salt ikm
    check c "parse: the PRK is the specification's HKDF-Extract of the decoded text (RootKey.parse_prk)"
      (r.prk == prk)
    check c "derive: the MAC key is the specification's HKDF-Expand (MacKey.derive_bytes_spec)"
      ((r.derive vectorPurpose).bytes == Hkdf.expandSpec prk (vectorPurpose.info .mac) 32)
    match r.deriveSeal vectorPurpose .aes256Gcm with
    | some k =>
      check c "deriveSeal: the AES-256-GCM key is the specification's (RootKey.deriveSeal_bytes)"
        (k.key.bytes == Hkdf.expandSpec prk (vectorPurpose.info (.aead .aes256Gcm)) 32)
      check c "the native host's key (Prim.Openssl.keyOf) is the derived SealKey"
        (k.key.bytes == Prim.Openssl.keyOf r vectorPurpose)
    | none => check c "deriveSeal yields a key" false
  | _, _ => check c "parse accepts generateEncoded's text" false
  let (p1, f1) ← c.get
  IO.println s!"  ({p1 + f1 - p0 - f0} HMAC-backend checks)"

def benchHmac : IO Unit := do
  IO.println "HMAC-SHA256 and key derivation, this machine (pure = Prim.hmacSha256Spec compiled; OpenSSL = HMAC()):"
  let key := (← randomOctets 32).1
  for (size, iters) in [(32, 100000), (1024, 20000), (65536, 400)] do
    let base := (← randomOctets size).1
    for (name, b) in [("pure   ", (HmacSha256.Backend.pure : HmacSha256.Backend)), ("OpenSSL", .openssl)] do
      let t0 ← IO.monoNanosNow
      let mut acc : UInt8 := 0
      for i in [0:iters] do
        let m := base.set! 0 (UInt8.ofNat i)
        acc := acc ^^^ (b.mac key m).get! 0
      let t1 ← IO.monoNanosNow
      IO.println s!"  {name} HMAC, {size} B message: {(t1 - t0).toFloat / iters.toFloat / 1000.0} µs (acc {acc})"
  let r ← RootKey.generate
  -- One HKDF-Expand block: the pure definition (`Hkdf.expandSpec`, public
  -- timing only — there is no pure `deriveSeal`) and the secret
  -- backend's `deriveSeal`.
  let iters := 20000
  let t0 ← IO.monoNanosNow
  let mut acc : UInt8 := 0
  for i in [0:iters] do
    acc := acc ^^^ (Hkdf.expandSpec r.prk ((⟨s!"bench/{i % 7}"⟩ : Purpose).info (.aead .aes256Gcm)) 32).get! 0
  let t1 ← IO.monoNanosNow
  IO.println s!"  pure    HKDF-Expand, one block (expandSpec): {(t1 - t0).toFloat / iters.toFloat / 1000.0} µs (acc {acc})"
  let t2 ← IO.monoNanosNow
  for i in [0:iters] do
    match r.deriveSeal ⟨s!"bench/{i % 7}"⟩ .aes256Gcm with
    | some k => acc := acc ^^^ k.key.bytes.get! 0
    | none => pure ()
  let t3 ← IO.monoNanosNow
  IO.println s!"  OpenSSL deriveSeal (one HKDF-Expand block): {(t3 - t2).toFloat / iters.toFloat / 1000.0} µs (acc {acc})"

def main (args : List String) : IO UInt32 := do
  if args == ["--bench"] then
    benchSha256
    benchHmac
    return 0
  let c ← IO.mkRef (0, 0)
  runHmacTests c
  runRandomTests c
  runCtEqTests c
  -- The secret API on the secret backend; then the specification on the
  -- same public vectors (see the instance's docstring for why both).
  runHkdfTests "secret OpenSSL" Hkdf.extract
    (fun prk info len h => Hkdf.expand prk info len h) c
  runHkdfTests "spec pure"
    Hkdf.extractSpec (fun prk info len h => Hkdf.expandSpec prk info len h) c
  runRootKeyTests "OpenSSL" c
  runTokenTests c
  runTamperTests c
  runRs256Tests c
  runRs256KeyTests c
  runRs256E1Differential c
  runRs256SignTests c
  runSignInterfaceTests c
  runPbkdf2Tests c
  runAeadTests c
  runSealedTests c .aes256Gcm
  runSealedTests c .chacha20Poly1305
  runEs256Tests c
  runWycheproofChaCha c
  runNistGcm c
  runWycheproofAesGcm c
  runPrimTests c
  runSha256Tests c
  runHmacBackendTests c
  let (passed, failed) ← c.get
  -- The count reaches the CI gate as a typed `Check.Outcome`, not a log line.
  Check.reportCounts "formality-crypto" passed failed
