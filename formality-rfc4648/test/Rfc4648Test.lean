-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc4648
-- `import all` (FP-npwac33f): both `Spec`s' `rejects` are the kernel
-- EVALUATING the codec on closed data, and the codec's bodies are not exposed
-- (exposure means interface). This package's own suite sees its own bodies.
import all Rfc4648.Digits
import all Rfc4648.Alphabet
import all Rfc4648.Codec
import all Rfc4648.Encoding
import Spec
import Check

/-!
# `lake exe rfc4648test` — the suite, and the two properties' teeth

The library's guarantees are theorems (`Rfc4648.Codec`, `Rfc4648.Vectors`).
This suite adds what a theorem cannot: the `String`/`ByteArray` entry points
run as compiled code (the theorems are about the same definitions, but the
compiler is not the kernel), large inputs, and the two `Formality.Spec`s —
which live here because the library imports nothing but Lean core.

* `strictSpec` — "every string the decoder accepts is the canonical encoding
  of what it decodes to". Counter: a decoder that tolerates line breaks, as
  MIME does and as `predictable-machines/lean4-base64` does (considered and
  declined on 2026-10-23 for this reason, among others).
* `basicSpec` — "the encoder's output decodes as §4 base64". Counter:
  base64url without padding — exactly what `Oauth.basicAuthHeader` sent as
  `"client_secret_basic"` credentials until 2026-09-27.
-/

open Rfc4648 Check

namespace Rfc4648Test

/-- An ASCII string's bytes. -/
def ascii (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)

set_option maxRecDepth 100000

/-- §3.3/§3.5 as a property of decoders: whatever a decoder accepts is the
canonical §4 encoding of what it returns. -/
def strictSpec : Formality.Spec (List UInt8 → Option (List UInt8)) where
  prop d := ∀ cs bs, d cs = some bs → Encoding.base64.scheme.encode bs = cs
  impl := Encoding.base64.scheme.decode
  satisfies := fun cs _ h => Encoding.base64.scheme.encode_decode cs h
  counter := fun cs => Encoding.base64.scheme.decode (cs.filter (· != 10))
  rejects := by
    intro h
    have := h (ascii "Zg==\n") (ascii "f") (by decide +kernel)
    revert this
    decide +kernel

/-- RFC 7617 §2 as a property of encoders: credentials are §4 base64. -/
def basicSpec : Formality.Spec (List UInt8 → List UInt8) where
  prop e := ∀ bs, Encoding.base64.scheme.decode (e bs) = some bs
  impl := Encoding.base64.scheme.encode
  satisfies := Encoding.base64.scheme.decode_encode
  counter := Encoding.base64urlUnpadded.scheme.encode
  rejects := by
    intro h
    have := h [0xfb, 0xff]
    revert this
    decide +kernel

def allEncodings : List Encoding :=
  [.base64, .base64url, .base64urlUnpadded, .base32, .base32hex, .base16, .base16Lower]

/-- §10, through the compiled `String` API. -/
def vectors : CheckM Unit := do
  let inputs := ["", "f", "fo", "foo", "foob", "fooba", "foobar"]
  let table : List (Encoding × List String) :=
    [ (.base64, ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"])
    , (.base32, ["", "MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB", "MZXW6YTBOI======"])
    , (.base32hex, ["", "CO======", "CPNG====", "CPNMU===", "CPNMUOG=", "CPNMUOJ1", "CPNMUOJ1E8======"])
    , (.base16, ["", "66", "666F", "666F6F", "666F6F62", "666F6F6261", "666F6F626172"]) ]
  for (e, outs) in table do
    for (i, o) in inputs.zip outs do
      checkEq s!"{reprStr e} encode \"{i}\"" (encode e i.toUTF8).toString o
      checkEq s!"{reprStr e} decode \"{o}\"" ((decode e o).map (String.fromUTF8! ·)) (some i)

/-- Strictness: every leniency RFC 4648 permits a decoder is declined. -/
def strictness : CheckM Unit := do
  let refused : List (Encoding × String × String) :=
    [ (.base64, "Zg", "unpadded (§3.2)")
    , (.base64, "Zg=", "too little padding")
    , (.base64, "Zg===", "excess padding (§3.3 MAY, declined)")
    , (.base64, "Zg==Zm8=", "padding before the end (§3.3 MAY, declined)")
    , (.base64, "Zh==", "non-zero pad bits (§3.5 MAY, taken)")
    , (.base64, "Zm9v\n", "a line feed (§3.3 MUST)")
    , (.base64, "Zm9v\r\n", "CRLF (§3.3 MUST)")
    , (.base64, " Zm9v", "a space (§3.3 MUST)")
    , (.base64, "-_8=", "the §5 alphabet in §4 text")
    , (.base64, "====", "padding only")
    , (.base64url, "+/8=", "the §4 alphabet in §5 text")
    , (.base64urlUnpadded, "Zg==", "padding in unpadded text")
    , (.base64urlUnpadded, "Z", "a length no encoder produces")
    , (.base64urlUnpadded, "QR", "non-zero pad bits")
    , (.base32, "MY=====", "seven `=` for a two-character tail")
    , (.base32, "MZ======", "non-zero pad bits")
    , (.base32, "my======", "lower case (Table 3 is upper case)")
    , (.base32hex, "MY======", "a Table 3 string that is not Table 4 canonical")
    , (.base16, "666f", "lower case in strict upper-case Base 16")
    , (.base16Lower, "666F", "upper case in strict lower-case Base 16")
    , (.base16, "666", "an odd length")
    , (.base16, "6G", "not a hex digit")
    , (.base64, "Zm9vé", "a non-ASCII character") ]
  for (e, s, why) in refused do
    check s!"{reprStr e} refuses {repr s}: {why}" (decode e s).isNone
  check "§5 alphabet: 0xfbff is +/8= in §4, -_8= in §5"
    ((encode .base64 (ByteArray.mk #[0xfb, 0xff])).toString == "+/8="
      && (encode .base64url (ByteArray.mk #[0xfb, 0xff])).toString == "-_8="
      && (encode .base64urlUnpadded (ByteArray.mk #[0xfb, 0xff])).toString == "-_8")

/-- Every byte value, every encoding, both directions; and a megabyte. -/
def roundTrips : CheckM Unit := do
  let all := ByteArray.mk ((List.range 256).map (·.toUInt8)).toArray
  for e in allEncodings do
    let t := encode e all
    check s!"{reprStr e}: all 256 byte values round-trip"
      ((decode e t.toString).map (·.data.toList) == some all.data.toList)
    check s!"{reprStr e}: Text.parse? of an encoding is that text"
      ((Text.parse? e t.toString).map (·.bytes.data.toList) == some all.data.toList)
    let mut ok := true
    for n in [0:40] do
      let bs := ByteArray.mk ((List.range n).map (fun i => (i * 37 + n * 11).toUInt8)).toArray
      if (decode e (encode e bs).toString).map (·.data.toList) != some bs.data.toList then ok := false
    check s!"{reprStr e}: every length 0..39 round-trips" ok
  let big := ByteArray.mk ((List.range 1000000).map (fun i => (i * 7919 % 256).toUInt8)).toArray
  let s := (encode .base64 big).toString
  checkEq "1 MB: encoded length is 4 ⌈n/3⌉" s.length 1333336
  check "1 MB round-trips" ((decode .base64 s).map (·.size) == some 1000000)

def hex : CheckM Unit := do
  let b := ByteArray.mk #[0xde, 0xad, 0xbe, 0xef, 0x00, 0x0f]
  checkEq "base16Lower" (encode .base16Lower b).toString "deadbeef000f"
  checkEq "base16" (encode .base16 b).toString "DEADBEEF000F"

end Rfc4648Test

open Rfc4648Test in
public def main : IO UInt32 := do
  match ← selfCheck with
  | .error e => IO.eprintln e; return 2
  | .ok () => pure ()
  let mut st : State := {}
  st := st.add (← suite "§10 vectors (compiled)" vectors)
  st := st.add (← suite "strictness" strictness)
  st := st.add (← suite "round trips" roundTrips)
  st := st.add (← suite "base16" hex)
  report "rfc4648test" st
