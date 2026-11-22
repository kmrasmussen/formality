-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Crypto.Pure
import Check

/-!
# `lake exe cryptopuretest` — published vectors through the pure definitions

Every vector here is run through code this package defines and nothing else:
`Sha256.Backend.pure`, `HmacSha256.Backend.pure`, `Hkdf.extractSpec` and
`Hkdf.expandSpec`. The package links no C, so no answer of a host is consulted;
what this suite states is that the specifications, **as compiled code**, give
the published answers. (The kernel-decided vectors, `Crypto.Sha256.Vectors`
and `Crypto.HmacSha256.Vectors`, say the same of the definitions as terms.)

| algorithm | source | vectors |
|---|---|---|
| SHA-256 | NIST CAVP `SHA256ShortMsg.rsp` | 65 messages, 0–64 bytes |
| SHA-256 | NIST CAVP `SHA256LongMsg.rsp` | 64 messages, up to 6 400 bytes |
| SHA-256 | NIST CAVP `SHA256Monte.rsp` (SHAVS §6.4) | 100 checkpoints of 1 000 chained digests |
| HMAC-SHA256 | RFC 4231 §4.2–4.8 | cases 1–7; case 5 is the published 128-bit truncation |
| HKDF-SHA256 | RFC 5869 Appendix A.1–A.3 | PRK and OKM of each |

A missing file, or a count other than the one stated, fails: an empty corpus
must not pass. The files in `test/nist-cavp/` are copies, byte for byte, of the
ones a native host's suite runs (hashes in `test/nist-cavp/PROVENANCE.md`), so
both packages answer the same published corpus.
-/

open Check Crypto

/-- A test vector in lower-case hex. A literal, so a malformed one is a defect
of this file: it panics. -/
def hex! (s : String) : ByteArray :=
  match Rfc4648.decode .base16Lower s with
  | some b => b
  | none => panic! s!"hex!: not lower-case hex: {s}"

def hexLower (b : ByteArray) : String := Rfc4648.encodeString .base16Lower b

def repeatByte (b : UInt8) (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n b)

def byteRange (lo hi : Nat) : ByteArray :=
  ⟨((List.range (hi + 1 - lo)).map (fun i => (lo + i).toUInt8)).toArray⟩

/-- The SHA-256 under test: the pure backend's function. -/
def sha : ByteArray → ByteArray := Sha256.Backend.pure.hash
/-- The HMAC-SHA256 under test: the pure backend's function. -/
def hmac : ByteArray → ByteArray → ByteArray := HmacSha256.Backend.pure.mac

/-! ## NIST CAVP -/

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

/-- SHAVS §6.4: from the seed, 100 checkpoints, each the last of 1 000 digests
of the three digests before it. -/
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

def corpus (file : String) : System.FilePath := "test" / "nist-cavp" / file

def sha256Rsp : CheckM Unit := do
  for (file, expected) in [("SHA256ShortMsg.rsp", 65), ("SHA256LongMsg.rsp", 64)] do
    unless ← (corpus file).pathExists do
      check s!"NIST CAVP {file} is present (a missing corpus is a failure)" false
      continue
    let cases := parseShaRsp (← IO.FS.readFile (corpus file))
    checkEq s!"NIST {file}: {expected} cases read" cases.size expected
    let mut ok := 0
    for (len, msg, md) in cases do
      checkEq s!"NIST {file}: Len = {len} is {len / 8} bytes" (msg.size * 8) len
      if hexLower (sha msg) == md then ok := ok + 1
      else check s!"NIST {file} Len = {len}: pure SHA-256 gives MD" false
    checkEq s!"NIST {file}: every case through the pure backend" ok expected
  let monte := corpus "SHA256Monte.rsp"
  if ← monte.pathExists then
    let (seed, mds) := parseShaMonte (← IO.FS.readFile monte)
    checkEq "NIST SHA256Monte.rsp: 100 checkpoints read" mds.size 100
    let got := (shaMonte sha (hex! seed)).map hexLower
    check "NIST SHA256Monte.rsp: all 100 checkpoints through the pure backend" (got == mds)
  else
    check "NIST CAVP SHA256Monte.rsp is present (a missing corpus is a failure)" false

/-- FIPS 180-4's two published messages, and the empty message (SHAVS). -/
def sha256Fips : CheckM Unit := do
  checkEq "SHA-256(\"abc\") — FIPS 180-4" (hexLower (sha "abc".toUTF8))
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  checkEq "SHA-256(\"\")" (hexLower (sha ByteArray.empty))
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-! ## RFC 4231 §4 -/

structure HmacVector where
  name : String
  key : ByteArray
  data : ByteArray
  /-- Lower-case hex of what the RFC publishes: the full tag, or for case 5
  only its leftmost 128 bits. -/
  expected : String

def hmacVectors : List HmacVector :=
  [ { name := "RFC 4231 case 1 (20-byte 0x0b key, \"Hi There\")"
    , key := repeatByte 0x0b 20
    , data := "Hi There".toUTF8
    , expected := "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7" }
  , { name := "RFC 4231 case 2 (short key \"Jefe\")"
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
  , { name := "RFC 4231 case 6 (131-byte key, longer than the block)"
    , key := repeatByte 0xaa 131
    , data := "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8
    , expected := "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" }
  , { name := "RFC 4231 case 7 (131-byte key and 152-byte message)"
    , key := repeatByte 0xaa 131
    , data := ("This is a test using a larger than block-size key and a larger " ++
               "than block-size data. The key needs to be hashed before being " ++
               "used by the HMAC algorithm.").toUTF8
    , expected := "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2" }
  ]

def hmacRfc4231 : CheckM Unit := do
  for v in hmacVectors do
    checkEq v.name (hexLower (hmac v.key v.data)) v.expected
  -- Case 5: the RFC publishes only the leftmost 128 bits of the tag.
  let c5 := hmac (repeatByte 0x0c 20) "Test With Truncation".toUTF8
  checkEq "RFC 4231 case 5 (truncation): the published 128 bits"
    (hexLower (c5.extract 0 16)) "a3b6167473100ee06e0c796c2955552b"
  checkEq "RFC 4231 case 5: the tag itself is 32 bytes" c5.size 32

/-! ## RFC 5869 Appendix A.1–A.3 (the SHA-256 cases) -/

def hkdfRfc5869 : CheckM Unit := do
  let hkdf (salt ikm info : ByteArray) (len : Nat) (h : len ≤ Hkdf.maxOutput := by decide) :=
    Hkdf.expandSpec (Hkdf.extractSpec salt ikm) info len h
  let ikm1 := repeatByte 0x0b 22
  let salt1 := byteRange 0x00 0x0c
  let info1 := byteRange 0xf0 0xf9
  checkEq "RFC 5869 A.1 PRK" (hexLower (Hkdf.extractSpec salt1 ikm1))
    "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
  checkEq "RFC 5869 A.1 OKM (L=42)" (hexLower (hkdf salt1 ikm1 info1 42))
    "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
  let ikm2 := byteRange 0x00 0x4f
  let salt2 := byteRange 0x60 0xaf
  let info2 := byteRange 0xb0 0xff
  checkEq "RFC 5869 A.2 PRK" (hexLower (Hkdf.extractSpec salt2 ikm2))
    "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
  checkEq "RFC 5869 A.2 OKM (L=82)" (hexLower (hkdf salt2 ikm2 info2 82))
    ("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
     "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
     "cc30c58179ec3e87c14c01d5c1f3434f1d87")
  checkEq "RFC 5869 A.3 PRK (empty salt)" (hexLower (Hkdf.extractSpec .empty ikm1))
    "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
  checkEq "RFC 5869 A.3 OKM (empty salt, empty info)" (hexLower (hkdf .empty ikm1 .empty 42))
    "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"

public def main : IO UInt32 :=
  Check.main "cryptopuretest"
    [ ("SHA-256: FIPS 180-4", sha256Fips)
    , ("SHA-256: NIST CAVP ShortMsg, LongMsg, Monte", sha256Rsp)
    , ("HMAC-SHA256: RFC 4231 cases 1-7", hmacRfc4231)
    , ("HKDF-SHA256: RFC 5869 A.1-A.3", hkdfRfc5869) ]
