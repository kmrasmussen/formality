-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc4648.Encoding
-- `import all` (FP-npwac33f): each vector is the kernel EVALUATING the codec,
-- whose bodies are not exposed — exposure means interface, and evaluating a
-- body is not using an interface. A package's own proofs see its own bodies;
-- a client that wants to evaluate on closed data does it from a non-module
-- file (NOTES.md, "What is exposed, and why").
import all Rfc4648.Digits
import all Rfc4648.Alphabet
import all Rfc4648.Codec
import all Rfc4648.Encoding

/-!
# `Rfc4648.Vectors` — RFC 4648 §10, every test vector a kernel-checked theorem

§10 lists 28 vectors: BASE64, BASE32, BASE32-HEX and BASE16 of the
seven prefixes of `"foobar"`. Each is a theorem below, proved by the kernel
evaluating the encoder (`decide +kernel`; no `native_decide`, so no compiled
code is trusted). The inputs and outputs are ASCII strings, written as the RFC
writes them; `ascii` reads one as its bytes.

The decoding direction needs no vectors of its own: `Scheme.decode_encode`
says every one of them decodes back.
-/

public section

namespace Rfc4648.Vectors

/-- An ASCII string's bytes. -/
def ascii (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)

set_option maxRecDepth 100000

/-- `BASE64("") = ""` (§10). -/
theorem base64_empty : Encoding.base64.scheme.encode (ascii "") = ascii "" := by
  decide +kernel

/-- `BASE64("f") = "Zg=="` (§10). -/
theorem base64_f : Encoding.base64.scheme.encode (ascii "f") = ascii "Zg==" := by
  decide +kernel

/-- `BASE64("fo") = "Zm8="` (§10). -/
theorem base64_fo : Encoding.base64.scheme.encode (ascii "fo") = ascii "Zm8=" := by
  decide +kernel

/-- `BASE64("foo") = "Zm9v"` (§10). -/
theorem base64_foo : Encoding.base64.scheme.encode (ascii "foo") = ascii "Zm9v" := by
  decide +kernel

/-- `BASE64("foob") = "Zm9vYg=="` (§10). -/
theorem base64_foob : Encoding.base64.scheme.encode (ascii "foob") = ascii "Zm9vYg==" := by
  decide +kernel

/-- `BASE64("fooba") = "Zm9vYmE="` (§10). -/
theorem base64_fooba : Encoding.base64.scheme.encode (ascii "fooba") = ascii "Zm9vYmE=" := by
  decide +kernel

/-- `BASE64("foobar") = "Zm9vYmFy"` (§10). -/
theorem base64_foobar : Encoding.base64.scheme.encode (ascii "foobar") = ascii "Zm9vYmFy" := by
  decide +kernel

/-- `BASE32("") = ""` (§10). -/
theorem base32_empty : Encoding.base32.scheme.encode (ascii "") = ascii "" := by
  decide +kernel

/-- `BASE32("f") = "MY======"` (§10). -/
theorem base32_f : Encoding.base32.scheme.encode (ascii "f") = ascii "MY======" := by
  decide +kernel

/-- `BASE32("fo") = "MZXQ===="` (§10). -/
theorem base32_fo : Encoding.base32.scheme.encode (ascii "fo") = ascii "MZXQ====" := by
  decide +kernel

/-- `BASE32("foo") = "MZXW6==="` (§10). -/
theorem base32_foo : Encoding.base32.scheme.encode (ascii "foo") = ascii "MZXW6===" := by
  decide +kernel

/-- `BASE32("foob") = "MZXW6YQ="` (§10). -/
theorem base32_foob : Encoding.base32.scheme.encode (ascii "foob") = ascii "MZXW6YQ=" := by
  decide +kernel

/-- `BASE32("fooba") = "MZXW6YTB"` (§10). -/
theorem base32_fooba : Encoding.base32.scheme.encode (ascii "fooba") = ascii "MZXW6YTB" := by
  decide +kernel

/-- `BASE32("foobar") = "MZXW6YTBOI======"` (§10). -/
theorem base32_foobar : Encoding.base32.scheme.encode (ascii "foobar") = ascii "MZXW6YTBOI======" := by
  decide +kernel

/-- `BASE32-HEX("") = ""` (§10). -/
theorem base32hex_empty : Encoding.base32hex.scheme.encode (ascii "") = ascii "" := by
  decide +kernel

/-- `BASE32-HEX("f") = "CO======"` (§10). -/
theorem base32hex_f : Encoding.base32hex.scheme.encode (ascii "f") = ascii "CO======" := by
  decide +kernel

/-- `BASE32-HEX("fo") = "CPNG===="` (§10). -/
theorem base32hex_fo : Encoding.base32hex.scheme.encode (ascii "fo") = ascii "CPNG====" := by
  decide +kernel

/-- `BASE32-HEX("foo") = "CPNMU==="` (§10). -/
theorem base32hex_foo : Encoding.base32hex.scheme.encode (ascii "foo") = ascii "CPNMU===" := by
  decide +kernel

/-- `BASE32-HEX("foob") = "CPNMUOG="` (§10). -/
theorem base32hex_foob : Encoding.base32hex.scheme.encode (ascii "foob") = ascii "CPNMUOG=" := by
  decide +kernel

/-- `BASE32-HEX("fooba") = "CPNMUOJ1"` (§10). -/
theorem base32hex_fooba : Encoding.base32hex.scheme.encode (ascii "fooba") = ascii "CPNMUOJ1" := by
  decide +kernel

/-- `BASE32-HEX("foobar") = "CPNMUOJ1E8======"` (§10). -/
theorem base32hex_foobar : Encoding.base32hex.scheme.encode (ascii "foobar") = ascii "CPNMUOJ1E8======" := by
  decide +kernel

/-- `BASE16("") = ""` (§10). -/
theorem base16_empty : Encoding.base16.scheme.encode (ascii "") = ascii "" := by
  decide +kernel

/-- `BASE16("f") = "66"` (§10). -/
theorem base16_f : Encoding.base16.scheme.encode (ascii "f") = ascii "66" := by
  decide +kernel

/-- `BASE16("fo") = "666F"` (§10). -/
theorem base16_fo : Encoding.base16.scheme.encode (ascii "fo") = ascii "666F" := by
  decide +kernel

/-- `BASE16("foo") = "666F6F"` (§10). -/
theorem base16_foo : Encoding.base16.scheme.encode (ascii "foo") = ascii "666F6F" := by
  decide +kernel

/-- `BASE16("foob") = "666F6F62"` (§10). -/
theorem base16_foob : Encoding.base16.scheme.encode (ascii "foob") = ascii "666F6F62" := by
  decide +kernel

/-- `BASE16("fooba") = "666F6F6261"` (§10). -/
theorem base16_fooba : Encoding.base16.scheme.encode (ascii "fooba") = ascii "666F6F6261" := by
  decide +kernel

/-- `BASE16("foobar") = "666F6F626172"` (§10). -/
theorem base16_foobar : Encoding.base16.scheme.encode (ascii "foobar") = ascii "666F6F626172" := by
  decide +kernel

end Rfc4648.Vectors
