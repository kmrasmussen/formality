-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Cose.Rfc9053.Ec2
-- `import all` (FP-ptjentba): the package's own proofs reason about its
-- siblings' bodies, which no other package sees (NOTES.md, "What is exposed,
-- and why").
import all Cose.Rfc9053.Ec2
-- PENDING a plain file (FP-ptjentba): every theorem below is the kernel
-- EVALUATING formality-rfc8949's decoders on RFC 9052's bytes, which needs
-- their bodies, and they are not exposed. This is the one module in the tree
-- that switches rfc8949's module boundary off, on purpose and declared: the
-- end state is a plain `Cose/KernelChecked.lean` under a plain census root
-- `Cose.All` (formality-rfc9112's shape, FP-dza201wz), which needs two pin
-- rows in formality-lake's `BuildGraph/Tree.lean` (NOTES.md, "What is
-- exposed, and why").
import all Rfc8949.Decode
import all Rfc8949.Valid
import all Rfc8949.Ctap2

/-!
# `Cose.Vectors` — RFC 9052 Appendix C.7, every key a kernel-checked theorem

Appendix C.7.1 lists four public COSE keys and C.7.2 seven private ones, in
CBOR diagnostic notation, with the size of each set's binary encoding (481
and 816 bytes). The byte lists below were transcribed from the diagnostic
notation by a script, keeping the RFC's entry order; `pubSet_length` and
`privSet_length` check the transcription against the sizes the RFC states.

What the theorems say (`decide +kernel`, no `native_decide`):

* the three P-256 public keys (1, 2, 4) are read by `decode` (any valid
  CBOR) with the RFC's coordinates and `kid`, and so are the same keys with
  their entries in canonical order (`pub1c`, … , also transcribed by the
  script) by `decodeCtap2` and `decodeDet`;
* **they are not CTAP2-canonical, nor RFC 8949 §4.2.1-deterministic**: the
  RFC writes `-1` before `1`, and both orders put `1` (`0x01`) first. So
  `decodeCtap2` and `decodeDet` refuse the RFC's own examples. A finding about strictness: an RP
  that enforces WebAuthn's SHOULD-reject on CTAP2 form refuses COSE keys
  written as RFC 9052 writes them;
* key 3, on P-521 (`crv` 3), is refused as `curve`;
* every C.7.2 key is refused: the EC2 ones carry `d` (`privateKey`), the
  symmetric ones are `kty` 4 (`keyType`).
-/

public section

namespace Cose.Vectors

open Rfc8949 Cose.Ec2

/-- Appendix C.7.1, key 1, in the order the RFC lists its entries. -/
def pub1 : List UInt8 := [
  165, 32, 1, 33, 88, 32, 101, 237, 165, 161, 37, 119, 194, 186, 232, 41, 67, 127, 227, 56, 112,
  26, 16, 170, 163, 117, 225, 187, 91, 93, 225, 8, 222, 67, 156, 8, 85, 29, 34, 88, 32, 30, 82,
  237, 117, 112, 17, 99, 247, 249, 228, 13, 223, 159, 52, 27, 61, 201, 186, 134, 10, 247, 224,
  202, 124, 167, 233, 238, 205, 0, 132, 209, 156, 1, 2, 2, 88, 36, 109, 101, 114, 105, 97, 100,
  111, 99, 46, 98, 114, 97, 110, 100, 121, 98, 117, 99, 107, 64, 98, 117, 99, 107, 108, 97, 110,
  100, 46, 101, 120, 97, 109, 112, 108, 101]

/-- Appendix C.7.1, key 2, in the order the RFC lists its entries. -/
def pub2 : List UInt8 := [
  165, 32, 1, 33, 88, 32, 186, 197, 177, 28, 173, 143, 153, 249, 199, 43, 5, 207, 75, 158, 38,
  210, 68, 220, 24, 159, 116, 82, 40, 37, 90, 33, 154, 134, 214, 160, 158, 255, 34, 88, 32, 32,
  19, 139, 248, 45, 193, 182, 213, 98, 190, 15, 165, 74, 183, 128, 74, 58, 100, 182, 215, 44,
  207, 237, 107, 111, 182, 237, 40, 187, 252, 17, 126, 1, 2, 2, 66, 49, 49]

/-- Appendix C.7.1, key 3, in the order the RFC lists its entries. -/
def pub3 : List UInt8 := [
  165, 32, 3, 33, 88, 66, 0, 114, 153, 44, 179, 172, 8, 236, 243, 229, 198, 61, 237, 236, 13, 81,
  168, 193, 247, 158, 242, 248, 47, 148, 243, 199, 55, 191, 93, 231, 152, 102, 113, 234, 198, 37,
  254, 130, 87, 187, 208, 57, 70, 68, 202, 170, 58, 175, 143, 39, 164, 88, 95, 187, 202, 208,
  242, 69, 118, 32, 8, 94, 92, 143, 66, 173, 34, 88, 66, 1, 220, 166, 148, 123, 206, 136, 188,
  87, 144, 72, 90, 201, 116, 39, 52, 43, 195, 95, 136, 125, 134, 214, 90, 8, 147, 119, 226, 71,
  230, 11, 170, 85, 228, 232, 80, 30, 42, 218, 87, 36, 172, 81, 214, 144, 144, 8, 3, 62, 188, 16,
  172, 153, 155, 157, 127, 92, 194, 81, 159, 63, 225, 234, 29, 148, 117, 1, 2, 2, 88, 30, 98,
  105, 108, 98, 111, 46, 98, 97, 103, 103, 105, 110, 115, 64, 104, 111, 98, 98, 105, 116, 111,
  110, 46, 101, 120, 97, 109, 112, 108, 101]

/-- Appendix C.7.1, key 4, in the order the RFC lists its entries. -/
def pub4 : List UInt8 := [
  165, 32, 1, 33, 88, 32, 152, 245, 10, 79, 246, 192, 88, 97, 200, 134, 13, 19, 166, 56, 234, 86,
  195, 245, 173, 117, 144, 187, 251, 240, 84, 225, 199, 180, 217, 29, 98, 128, 34, 88, 32, 240,
  20, 0, 176, 137, 134, 120, 4, 184, 233, 252, 150, 195, 147, 33, 97, 241, 147, 79, 66, 35, 6,
  145, 112, 217, 36, 183, 224, 59, 248, 34, 187, 1, 2, 2, 88, 33, 112, 101, 114, 101, 103, 114,
  105, 110, 46, 116, 111, 111, 107, 64, 116, 117, 99, 107, 98, 111, 114, 111, 117, 103, 104, 46,
  101, 120, 97, 109, 112, 108, 101]

/-- Appendix C.7.2, key 1, in the order the RFC lists its entries. -/
def priv1 : List UInt8 := [
  166, 1, 2, 2, 88, 36, 109, 101, 114, 105, 97, 100, 111, 99, 46, 98, 114, 97, 110, 100, 121, 98,
  117, 99, 107, 64, 98, 117, 99, 107, 108, 97, 110, 100, 46, 101, 120, 97, 109, 112, 108, 101,
  32, 1, 33, 88, 32, 101, 237, 165, 161, 37, 119, 194, 186, 232, 41, 67, 127, 227, 56, 112, 26,
  16, 170, 163, 117, 225, 187, 91, 93, 225, 8, 222, 67, 156, 8, 85, 29, 34, 88, 32, 30, 82, 237,
  117, 112, 17, 99, 247, 249, 228, 13, 223, 159, 52, 27, 61, 201, 186, 134, 10, 247, 224, 202,
  124, 167, 233, 238, 205, 0, 132, 209, 156, 35, 88, 32, 175, 249, 7, 201, 159, 154, 211, 170,
  230, 196, 205, 242, 17, 34, 188, 226, 189, 104, 181, 40, 62, 105, 7, 21, 74, 217, 17, 132, 15,
  162, 8, 207]

/-- Appendix C.7.2, key 2, in the order the RFC lists its entries. -/
def priv2 : List UInt8 := [
  166, 1, 2, 2, 66, 49, 49, 32, 1, 33, 88, 32, 186, 197, 177, 28, 173, 143, 153, 249, 199, 43, 5,
  207, 75, 158, 38, 210, 68, 220, 24, 159, 116, 82, 40, 37, 90, 33, 154, 134, 214, 160, 158, 255,
  34, 88, 32, 32, 19, 139, 248, 45, 193, 182, 213, 98, 190, 15, 165, 74, 183, 128, 74, 58, 100,
  182, 215, 44, 207, 237, 107, 111, 182, 237, 40, 187, 252, 17, 126, 35, 88, 32, 87, 201, 32,
  119, 102, 65, 70, 232, 118, 118, 12, 149, 32, 208, 84, 170, 147, 195, 175, 176, 78, 48, 103, 5,
  219, 96, 144, 48, 133, 7, 180, 211]

/-- Appendix C.7.2, key 3, in the order the RFC lists its entries. -/
def priv3 : List UInt8 := [
  166, 1, 2, 2, 88, 30, 98, 105, 108, 98, 111, 46, 98, 97, 103, 103, 105, 110, 115, 64, 104, 111,
  98, 98, 105, 116, 111, 110, 46, 101, 120, 97, 109, 112, 108, 101, 32, 3, 33, 88, 66, 0, 114,
  153, 44, 179, 172, 8, 236, 243, 229, 198, 61, 237, 236, 13, 81, 168, 193, 247, 158, 242, 248,
  47, 148, 243, 199, 55, 191, 93, 231, 152, 102, 113, 234, 198, 37, 254, 130, 87, 187, 208, 57,
  70, 68, 202, 170, 58, 175, 143, 39, 164, 88, 95, 187, 202, 208, 242, 69, 118, 32, 8, 94, 92,
  143, 66, 173, 34, 88, 66, 1, 220, 166, 148, 123, 206, 136, 188, 87, 144, 72, 90, 201, 116, 39,
  52, 43, 195, 95, 136, 125, 134, 214, 90, 8, 147, 119, 226, 71, 230, 11, 170, 85, 228, 232, 80,
  30, 42, 218, 87, 36, 172, 81, 214, 144, 144, 8, 3, 62, 188, 16, 172, 153, 155, 157, 127, 92,
  194, 81, 159, 63, 225, 234, 29, 148, 117, 35, 88, 66, 0, 8, 81, 56, 221, 171, 245, 202, 151,
  95, 88, 96, 249, 26, 8, 233, 29, 109, 95, 154, 118, 173, 64, 24, 118, 106, 71, 102, 128, 181,
  92, 211, 57, 232, 171, 108, 114, 181, 250, 205, 178, 162, 165, 10, 194, 91, 208, 134, 100, 125,
  211, 226, 230, 233, 158, 132, 202, 44, 54, 9, 253, 241, 119, 254, 178, 109]

/-- Appendix C.7.2, key 4, in the order the RFC lists its entries. -/
def priv4 : List UInt8 := [
  163, 1, 4, 2, 74, 111, 117, 114, 45, 115, 101, 99, 114, 101, 116, 32, 88, 32, 132, 155, 87, 33,
  157, 174, 72, 222, 100, 109, 7, 219, 181, 51, 86, 110, 151, 102, 134, 69, 124, 20, 145, 190,
  58, 118, 220, 234, 108, 66, 113, 136]

/-- Appendix C.7.2, key 5, in the order the RFC lists its entries. -/
def priv5 : List UInt8 := [
  166, 1, 2, 32, 1, 2, 88, 33, 112, 101, 114, 101, 103, 114, 105, 110, 46, 116, 111, 111, 107,
  64, 116, 117, 99, 107, 98, 111, 114, 111, 117, 103, 104, 46, 101, 120, 97, 109, 112, 108, 101,
  33, 88, 32, 152, 245, 10, 79, 246, 192, 88, 97, 200, 134, 13, 19, 166, 56, 234, 86, 195, 245,
  173, 117, 144, 187, 251, 240, 84, 225, 199, 180, 217, 29, 98, 128, 34, 88, 32, 240, 20, 0, 176,
  137, 134, 120, 4, 184, 233, 252, 150, 195, 147, 33, 97, 241, 147, 79, 66, 35, 6, 145, 112, 217,
  36, 183, 224, 59, 248, 34, 187, 35, 88, 32, 2, 209, 247, 230, 242, 108, 67, 212, 134, 141, 135,
  206, 178, 53, 49, 97, 116, 10, 172, 241, 247, 22, 54, 71, 152, 75, 82, 42, 132, 141, 241, 195]

/-- Appendix C.7.2, key 6, in the order the RFC lists its entries. -/
def priv6 : List UInt8 := [
  163, 1, 4, 2, 75, 111, 117, 114, 45, 115, 101, 99, 114, 101, 116, 50, 32, 80, 132, 155, 87,
  134, 69, 124, 20, 145, 190, 58, 118, 220, 234, 108, 66, 113]

/-- Appendix C.7.2, key 7, in the order the RFC lists its entries. -/
def priv7 : List UInt8 := [
  163, 1, 4, 2, 88, 36, 48, 49, 56, 99, 48, 97, 101, 53, 45, 52, 100, 57, 98, 45, 52, 55, 49, 98,
  45, 98, 102, 100, 54, 45, 101, 101, 102, 51, 49, 52, 98, 99, 55, 48, 51, 55, 32, 88, 32, 132,
  155, 87, 33, 157, 174, 72, 222, 100, 109, 7, 219, 181, 51, 86, 110, 151, 102, 134, 69, 124, 20,
  145, 190, 58, 118, 220, 234, 108, 66, 113, 136]

/-- `pub1`'s `x`. -/
def pub1x : List UInt8 := [
  101, 237, 165, 161, 37, 119, 194, 186, 232, 41, 67, 127, 227, 56, 112, 26, 16, 170, 163, 117,
  225, 187, 91, 93, 225, 8, 222, 67, 156, 8, 85, 29]

/-- `pub1`'s `y`. -/
def pub1y : List UInt8 := [
  30, 82, 237, 117, 112, 17, 99, 247, 249, 228, 13, 223, 159, 52, 27, 61, 201, 186, 134, 10, 247,
  224, 202, 124, 167, 233, 238, 205, 0, 132, 209, 156]

/-- `pub1`'s `kid`, "meriadoc.brandybuck@buckland.example". -/
def pub1kid : List UInt8 := [109, 101, 114, 105, 97, 100, 111, 99, 46, 98, 114, 97, 110, 100, 121, 98, 117, 99, 107, 64, 98, 117, 99, 107, 108, 97, 110, 100, 46, 101, 120, 97, 109, 112, 108, 101]

/-- `pub2`'s `x`. -/
def pub2x : List UInt8 := [
  186, 197, 177, 28, 173, 143, 153, 249, 199, 43, 5, 207, 75, 158, 38, 210, 68, 220, 24, 159,
  116, 82, 40, 37, 90, 33, 154, 134, 214, 160, 158, 255]

/-- `pub2`'s `y`. -/
def pub2y : List UInt8 := [
  32, 19, 139, 248, 45, 193, 182, 213, 98, 190, 15, 165, 74, 183, 128, 74, 58, 100, 182, 215, 44,
  207, 237, 107, 111, 182, 237, 40, 187, 252, 17, 126]

/-- `pub2`'s `kid`, "11". -/
def pub2kid : List UInt8 := [49, 49]

/-- `pub4`'s `x`. -/
def pub4x : List UInt8 := [
  152, 245, 10, 79, 246, 192, 88, 97, 200, 134, 13, 19, 166, 56, 234, 86, 195, 245, 173, 117,
  144, 187, 251, 240, 84, 225, 199, 180, 217, 29, 98, 128]

/-- `pub4`'s `y`. -/
def pub4y : List UInt8 := [
  240, 20, 0, 176, 137, 134, 120, 4, 184, 233, 252, 150, 195, 147, 33, 97, 241, 147, 79, 66, 35,
  6, 145, 112, 217, 36, 183, 224, 59, 248, 34, 187]

/-- `pub4`'s `kid`, "peregrin.took@tuckborough.example". -/
def pub4kid : List UInt8 := [112, 101, 114, 101, 103, 114, 105, 110, 46, 116, 111, 111, 107, 64, 116, 117, 99, 107, 98, 111, 114, 111, 117, 103, 104, 46, 101, 120, 97, 109, 112, 108, 101]

/-- C.7.1 key 1, its entries in canonical order (1, 2, −1, −2, −3): the same key as
`pub1`, written as CTAP2 and RFC 8949 §4.2.1 require. -/
def pub1c : List UInt8 := [
  165, 1, 2, 2, 88, 36, 109, 101, 114, 105, 97, 100, 111, 99, 46, 98, 114, 97, 110, 100, 121, 98,
  117, 99, 107, 64, 98, 117, 99, 107, 108, 97, 110, 100, 46, 101, 120, 97, 109, 112, 108, 101,
  32, 1, 33, 88, 32, 101, 237, 165, 161, 37, 119, 194, 186, 232, 41, 67, 127, 227, 56, 112, 26,
  16, 170, 163, 117, 225, 187, 91, 93, 225, 8, 222, 67, 156, 8, 85, 29, 34, 88, 32, 30, 82, 237,
  117, 112, 17, 99, 247, 249, 228, 13, 223, 159, 52, 27, 61, 201, 186, 134, 10, 247, 224, 202,
  124, 167, 233, 238, 205, 0, 132, 209, 156]

/-- C.7.1 key 2, its entries in canonical order (1, 2, −1, −2, −3): the same key as
`pub2`, written as CTAP2 and RFC 8949 §4.2.1 require. -/
def pub2c : List UInt8 := [
  165, 1, 2, 2, 66, 49, 49, 32, 1, 33, 88, 32, 186, 197, 177, 28, 173, 143, 153, 249, 199, 43, 5,
  207, 75, 158, 38, 210, 68, 220, 24, 159, 116, 82, 40, 37, 90, 33, 154, 134, 214, 160, 158, 255,
  34, 88, 32, 32, 19, 139, 248, 45, 193, 182, 213, 98, 190, 15, 165, 74, 183, 128, 74, 58, 100,
  182, 215, 44, 207, 237, 107, 111, 182, 237, 40, 187, 252, 17, 126]

/-- C.7.1 key 4, its entries in canonical order (1, 2, −1, −2, −3): the same key as
`pub4`, written as CTAP2 and RFC 8949 §4.2.1 require. -/
def pub4c : List UInt8 := [
  165, 1, 2, 2, 88, 33, 112, 101, 114, 101, 103, 114, 105, 110, 46, 116, 111, 111, 107, 64, 116,
  117, 99, 107, 98, 111, 114, 111, 117, 103, 104, 46, 101, 120, 97, 109, 112, 108, 101, 32, 1,
  33, 88, 32, 152, 245, 10, 79, 246, 192, 88, 97, 200, 134, 13, 19, 166, 56, 234, 86, 195, 245,
  173, 117, 144, 187, 251, 240, 84, 225, 199, 180, 217, 29, 98, 128, 34, 88, 32, 240, 20, 0, 176,
  137, 134, 120, 4, 184, 233, 252, 150, 195, 147, 33, 97, 241, 147, 79, 66, 35, 6, 145, 112, 217,
  36, 183, 224, 59, 248, 34, 187]

/-- The public key set as the RFC encodes it: an array of the four keys. -/
def pubSet : List UInt8 := [132] ++ pub1 ++ pub2 ++ pub3 ++ pub4

/-- The private key set. -/
def privSet : List UInt8 := [135] ++ priv1 ++ priv2 ++ priv3 ++ priv4 ++ priv5 ++ priv6 ++ priv7

/-- "Size of binary file is 481 bytes" (C.7.1). -/
theorem pubSet_length : pubSet.length = 481 := by decide +kernel

/-- "Size of binary file is 816 bytes" (C.7.2). -/
theorem privSet_length : privSet.length = 816 := by decide +kernel

/-- What a decoded key is, without its proofs. -/
def shape (k : P256Key) : List UInt8 × List UInt8 × Common := (k.x.1, k.y.1, k.common)

/-- The error a reader gave, if it refused. -/
def err? : Except Error P256Key → Option Error
  | .error e => some e
  | .ok _ => none

/-- C.7.1 key 1 ("meriadoc.brandybuck@buckland.example"): read, with the
RFC's coordinates and kid; refused as not canonical by the strict readers;
its entries in canonical order are accepted by them, as the same key. -/
theorem c71_1 :
    (decode pub1).toOption.map shape = some (pub1x, pub1y, { kid := some pub1kid }) ∧
    (decodeCtap2 pub1).isOk = false ∧ (decodeDet pub1).isOk = false ∧
    (decodeCtap2 pub1c).toOption.map shape = some (pub1x, pub1y, { kid := some pub1kid }) ∧
    (decodeDet pub1c).toOption.map shape = some (pub1x, pub1y, { kid := some pub1kid }) := by
  decide +kernel

/-- C.7.1 key 2 ("11"). -/
theorem c71_2 :
    (decode pub2).toOption.map shape = some (pub2x, pub2y, { kid := some pub2kid }) ∧
    (decodeCtap2 pub2).isOk = false ∧ (decodeDet pub2).isOk = false ∧
    (decodeCtap2 pub2c).toOption.map shape = some (pub2x, pub2y, { kid := some pub2kid }) := by
  decide +kernel

/-- C.7.1 key 3 ("bilbo.baggins@hobbiton.example"): P-521, refused. -/
theorem c71_3 : err? (decode pub3) = some (.curve (.uint 3)) := by decide +kernel

/-- C.7.1 key 4 ("peregrin.took@tuckborough.example"). -/
theorem c71_4 :
    (decode pub4).toOption.map shape = some (pub4x, pub4y, { kid := some pub4kid }) ∧
    (decodeCtap2 pub4).isOk = false ∧ (decodeDet pub4).isOk = false ∧
    (decodeCtap2 pub4c).toOption.map shape = some (pub4x, pub4y, { kid := some pub4kid }) := by
  decide +kernel

/-- C.7.2: the EC2 private keys are refused for their `d`. -/
theorem c72_ec2 :
    err? (decode priv1) = some .privateKey ∧ err? (decode priv2) = some .privateKey ∧
    err? (decode priv3) = some .privateKey ∧ err? (decode priv5) = some .privateKey := by
  decide +kernel

/-- C.7.2: the symmetric keys (`kty` 4) are not EC2. -/
theorem c72_symmetric :
    err? (decode priv4) = some (.keyType (.uint 4)) ∧ err? (decode priv6) = some (.keyType (.uint 4)) ∧
    err? (decode priv7) = some (.keyType (.uint 4)) := by
  decide +kernel

end Cose.Vectors
