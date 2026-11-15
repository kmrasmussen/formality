-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Valid
-- `import all` (FP-ptjentba): the package's own proofs reason about its
-- siblings' bodies, which no other package sees (NOTES.md, "What is exposed,
-- and why").
import all Rfc8949.Decode
import all Rfc8949.Float
import all Rfc8949.Deterministic
import all Rfc8949.Valid

/-!
# `Rfc8949.Vectors` — Appendix A, every example a kernel-checked theorem

RFC 8949's Table 6 lists 81 data items in diagnostic notation with their
encodings. Each is a theorem below, proved by evaluation (`decide +kernel`: no
`native_decide`, no compiled code trusted), stating two things about the
encoded bytes:

1. `decode` accepts them, and the data item they denote is the one the
   diagnostic column names (`Item.value`, so a float is the binary64 it
   widens to, and an indefinite-length string is its chunks' concatenation);
2. whether the deterministic decoder accepts them: every example in preferred
   serialization is accepted (and so, by `decodeDet_canonical`, *is* the
   deterministic encoding of its value), and the 17 that are not — the 11
   indefinite-length examples and the six binary32/binary64 spellings of
   Infinity, NaN and -Infinity, which binary16 holds — are refused.

The diagnostic column is transcribed by a script, not by hand: integers
beyond 64 bits become bignums (tags 2 and 3) as the RFC's note says, text in
`"\u…"` notation becomes its UTF-8, and a decimal float becomes the binary64
that CPython's correctly rounded `float()` reads it as — that reading is the
one step here no theorem covers (there is no decimal-to-binary conversion in
this library); the bits it gives agree with the RFC's own encodings on all 22
float examples.
-/

public section

namespace Rfc8949.Vectors

open Rfc8949

/-- Appendix A: `0` is `0x00`. -/
theorem a01 : (decode 64 [0]).toOption.map Item.value = some (.uint 0) ∧
    (decodeDet 64 [0]).isOk = true := by decide +kernel

/-- Appendix A: `1` is `0x01`. -/
theorem a02 : (decode 64 [1]).toOption.map Item.value = some (.uint 1) ∧
    (decodeDet 64 [1]).isOk = true := by decide +kernel

/-- Appendix A: `10` is `0x0a`. -/
theorem a03 : (decode 64 [10]).toOption.map Item.value = some (.uint 10) ∧
    (decodeDet 64 [10]).isOk = true := by decide +kernel

/-- Appendix A: `23` is `0x17`. -/
theorem a04 : (decode 64 [23]).toOption.map Item.value = some (.uint 23) ∧
    (decodeDet 64 [23]).isOk = true := by decide +kernel

/-- Appendix A: `24` is `0x1818`. -/
theorem a05 : (decode 64 [24, 24]).toOption.map Item.value = some (.uint 24) ∧
    (decodeDet 64 [24, 24]).isOk = true := by decide +kernel

/-- Appendix A: `25` is `0x1819`. -/
theorem a06 : (decode 64 [24, 25]).toOption.map Item.value = some (.uint 25) ∧
    (decodeDet 64 [24, 25]).isOk = true := by decide +kernel

/-- Appendix A: `100` is `0x1864`. -/
theorem a07 : (decode 64 [24, 100]).toOption.map Item.value = some (.uint 100) ∧
    (decodeDet 64 [24, 100]).isOk = true := by decide +kernel

/-- Appendix A: `1000` is `0x1903e8`. -/
theorem a08 : (decode 64 [25, 3, 232]).toOption.map Item.value = some (.uint 1000) ∧
    (decodeDet 64 [25, 3, 232]).isOk = true := by decide +kernel

/-- Appendix A: `1000000` is `0x1a000f4240`. -/
theorem a09 : (decode 64 [26, 0, 15, 66, 64]).toOption.map Item.value = some (.uint 1000000) ∧
    (decodeDet 64 [26, 0, 15, 66, 64]).isOk = true := by decide +kernel

/-- Appendix A: `1000000000000` is `0x1b000000e8d4a51000`. -/
theorem a10 : (decode 64 [27, 0, 0, 0, 232, 212, 165, 16, 0]).toOption.map Item.value = some (.uint 1000000000000) ∧
    (decodeDet 64 [27, 0, 0, 0, 232, 212, 165, 16, 0]).isOk = true := by decide +kernel

/-- Appendix A: `18446744073709551615` is `0x1bffffffffffffffff`. -/
theorem a11 : (decode 64 [27, 255, 255, 255, 255, 255, 255, 255, 255]).toOption.map Item.value = some (.uint 18446744073709551615) ∧
    (decodeDet 64 [27, 255, 255, 255, 255, 255, 255, 255, 255]).isOk = true := by decide +kernel

/-- Appendix A: `18446744073709551616` is `0xc249010000000000000000`. -/
theorem a12 : (decode 64 [194, 73, 1, 0, 0, 0, 0, 0, 0, 0, 0]).toOption.map Item.value = some (.tag 2 (.bytes [1, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (decodeDet 64 [194, 73, 1, 0, 0, 0, 0, 0, 0, 0, 0]).isOk = true := by decide +kernel

/-- Appendix A: `-18446744073709551616` is `0x3bffffffffffffffff`. -/
theorem a13 : (decode 64 [59, 255, 255, 255, 255, 255, 255, 255, 255]).toOption.map Item.value = some (.nint 18446744073709551615) ∧
    (decodeDet 64 [59, 255, 255, 255, 255, 255, 255, 255, 255]).isOk = true := by decide +kernel

/-- Appendix A: `-18446744073709551617` is `0xc349010000000000000000`. -/
theorem a14 : (decode 64 [195, 73, 1, 0, 0, 0, 0, 0, 0, 0, 0]).toOption.map Item.value = some (.tag 3 (.bytes [1, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (decodeDet 64 [195, 73, 1, 0, 0, 0, 0, 0, 0, 0, 0]).isOk = true := by decide +kernel

/-- Appendix A: `-1` is `0x20`. -/
theorem a15 : (decode 64 [32]).toOption.map Item.value = some (.nint 0) ∧
    (decodeDet 64 [32]).isOk = true := by decide +kernel

/-- Appendix A: `-10` is `0x29`. -/
theorem a16 : (decode 64 [41]).toOption.map Item.value = some (.nint 9) ∧
    (decodeDet 64 [41]).isOk = true := by decide +kernel

/-- Appendix A: `-100` is `0x3863`. -/
theorem a17 : (decode 64 [56, 99]).toOption.map Item.value = some (.nint 99) ∧
    (decodeDet 64 [56, 99]).isOk = true := by decide +kernel

/-- Appendix A: `-1000` is `0x3903e7`. -/
theorem a18 : (decode 64 [57, 3, 231]).toOption.map Item.value = some (.nint 999) ∧
    (decodeDet 64 [57, 3, 231]).isOk = true := by decide +kernel

/-- Appendix A: `0.0` is `0xf90000`. -/
theorem a19 : (decode 64 [249, 0, 0]).toOption.map Item.value = some (.float 0x0000000000000000) ∧
    (decodeDet 64 [249, 0, 0]).isOk = true := by decide +kernel

/-- Appendix A: `-0.0` is `0xf98000`. -/
theorem a20 : (decode 64 [249, 128, 0]).toOption.map Item.value = some (.float 0x8000000000000000) ∧
    (decodeDet 64 [249, 128, 0]).isOk = true := by decide +kernel

/-- Appendix A: `1.0` is `0xf93c00`. -/
theorem a21 : (decode 64 [249, 60, 0]).toOption.map Item.value = some (.float 0x3ff0000000000000) ∧
    (decodeDet 64 [249, 60, 0]).isOk = true := by decide +kernel

/-- Appendix A: `1.1` is `0xfb3ff199999999999a`. -/
theorem a22 : (decode 64 [251, 63, 241, 153, 153, 153, 153, 153, 154]).toOption.map Item.value = some (.float 0x3ff199999999999a) ∧
    (decodeDet 64 [251, 63, 241, 153, 153, 153, 153, 153, 154]).isOk = true := by decide +kernel

/-- Appendix A: `1.5` is `0xf93e00`. -/
theorem a23 : (decode 64 [249, 62, 0]).toOption.map Item.value = some (.float 0x3ff8000000000000) ∧
    (decodeDet 64 [249, 62, 0]).isOk = true := by decide +kernel

/-- Appendix A: `65504.0` is `0xf97bff`. -/
theorem a24 : (decode 64 [249, 123, 255]).toOption.map Item.value = some (.float 0x40effc0000000000) ∧
    (decodeDet 64 [249, 123, 255]).isOk = true := by decide +kernel

/-- Appendix A: `100000.0` is `0xfa47c35000`. -/
theorem a25 : (decode 64 [250, 71, 195, 80, 0]).toOption.map Item.value = some (.float 0x40f86a0000000000) ∧
    (decodeDet 64 [250, 71, 195, 80, 0]).isOk = true := by decide +kernel

/-- Appendix A: `3.4028234663852886e+38` is `0xfa7f7fffff`. -/
theorem a26 : (decode 64 [250, 127, 127, 255, 255]).toOption.map Item.value = some (.float 0x47efffffe0000000) ∧
    (decodeDet 64 [250, 127, 127, 255, 255]).isOk = true := by decide +kernel

/-- Appendix A: `1.0e+300` is `0xfb7e37e43c8800759c`. -/
theorem a27 : (decode 64 [251, 126, 55, 228, 60, 136, 0, 117, 156]).toOption.map Item.value = some (.float 0x7e37e43c8800759c) ∧
    (decodeDet 64 [251, 126, 55, 228, 60, 136, 0, 117, 156]).isOk = true := by decide +kernel

/-- Appendix A: `5.960464477539063e-8` is `0xf90001`. -/
theorem a28 : (decode 64 [249, 0, 1]).toOption.map Item.value = some (.float 0x3e70000000000000) ∧
    (decodeDet 64 [249, 0, 1]).isOk = true := by decide +kernel

/-- Appendix A: `0.00006103515625` is `0xf90400`. -/
theorem a29 : (decode 64 [249, 4, 0]).toOption.map Item.value = some (.float 0x3f10000000000000) ∧
    (decodeDet 64 [249, 4, 0]).isOk = true := by decide +kernel

/-- Appendix A: `-4.0` is `0xf9c400`. -/
theorem a30 : (decode 64 [249, 196, 0]).toOption.map Item.value = some (.float 0xc010000000000000) ∧
    (decodeDet 64 [249, 196, 0]).isOk = true := by decide +kernel

/-- Appendix A: `-4.1` is `0xfbc010666666666666`. -/
theorem a31 : (decode 64 [251, 192, 16, 102, 102, 102, 102, 102, 102]).toOption.map Item.value = some (.float 0xc010666666666666) ∧
    (decodeDet 64 [251, 192, 16, 102, 102, 102, 102, 102, 102]).isOk = true := by decide +kernel

/-- Appendix A: `Infinity` is `0xf97c00`. -/
theorem a32 : (decode 64 [249, 124, 0]).toOption.map Item.value = some (.float 0x7ff0000000000000) ∧
    (decodeDet 64 [249, 124, 0]).isOk = true := by decide +kernel

/-- Appendix A: `NaN` is `0xf97e00`. -/
theorem a33 : (decode 64 [249, 126, 0]).toOption.map Item.value = some (.float 0x7ff8000000000000) ∧
    (decodeDet 64 [249, 126, 0]).isOk = true := by decide +kernel

/-- Appendix A: `-Infinity` is `0xf9fc00`. -/
theorem a34 : (decode 64 [249, 252, 0]).toOption.map Item.value = some (.float 0xfff0000000000000) ∧
    (decodeDet 64 [249, 252, 0]).isOk = true := by decide +kernel

/-- Appendix A: `Infinity` is `0xfa7f800000`. -/
theorem a35 : (decode 64 [250, 127, 128, 0, 0]).toOption.map Item.value = some (.float 0x7ff0000000000000) ∧
    (decodeDet 64 [250, 127, 128, 0, 0]).isOk = false := by decide +kernel

/-- Appendix A: `NaN` is `0xfa7fc00000`. -/
theorem a36 : (decode 64 [250, 127, 192, 0, 0]).toOption.map Item.value = some (.float 0x7ff8000000000000) ∧
    (decodeDet 64 [250, 127, 192, 0, 0]).isOk = false := by decide +kernel

/-- Appendix A: `-Infinity` is `0xfaff800000`. -/
theorem a37 : (decode 64 [250, 255, 128, 0, 0]).toOption.map Item.value = some (.float 0xfff0000000000000) ∧
    (decodeDet 64 [250, 255, 128, 0, 0]).isOk = false := by decide +kernel

/-- Appendix A: `Infinity` is `0xfb7ff0000000000000`. -/
theorem a38 : (decode 64 [251, 127, 240, 0, 0, 0, 0, 0, 0]).toOption.map Item.value = some (.float 0x7ff0000000000000) ∧
    (decodeDet 64 [251, 127, 240, 0, 0, 0, 0, 0, 0]).isOk = false := by decide +kernel

/-- Appendix A: `NaN` is `0xfb7ff8000000000000`. -/
theorem a39 : (decode 64 [251, 127, 248, 0, 0, 0, 0, 0, 0]).toOption.map Item.value = some (.float 0x7ff8000000000000) ∧
    (decodeDet 64 [251, 127, 248, 0, 0, 0, 0, 0, 0]).isOk = false := by decide +kernel

/-- Appendix A: `-Infinity` is `0xfbfff0000000000000`. -/
theorem a40 : (decode 64 [251, 255, 240, 0, 0, 0, 0, 0, 0]).toOption.map Item.value = some (.float 0xfff0000000000000) ∧
    (decodeDet 64 [251, 255, 240, 0, 0, 0, 0, 0, 0]).isOk = false := by decide +kernel

/-- Appendix A: `false` is `0xf4`. -/
theorem a41 : (decode 64 [244]).toOption.map Item.value = some (.simple 20) ∧
    (decodeDet 64 [244]).isOk = true := by decide +kernel

/-- Appendix A: `true` is `0xf5`. -/
theorem a42 : (decode 64 [245]).toOption.map Item.value = some (.simple 21) ∧
    (decodeDet 64 [245]).isOk = true := by decide +kernel

/-- Appendix A: `null` is `0xf6`. -/
theorem a43 : (decode 64 [246]).toOption.map Item.value = some (.simple 22) ∧
    (decodeDet 64 [246]).isOk = true := by decide +kernel

/-- Appendix A: `undefined` is `0xf7`. -/
theorem a44 : (decode 64 [247]).toOption.map Item.value = some (.simple 23) ∧
    (decodeDet 64 [247]).isOk = true := by decide +kernel

/-- Appendix A: `simple(16)` is `0xf0`. -/
theorem a45 : (decode 64 [240]).toOption.map Item.value = some (.simple 16) ∧
    (decodeDet 64 [240]).isOk = true := by decide +kernel

/-- Appendix A: `simple(255)` is `0xf8ff`. -/
theorem a46 : (decode 64 [248, 255]).toOption.map Item.value = some (.simple 255) ∧
    (decodeDet 64 [248, 255]).isOk = true := by decide +kernel

/-- Appendix A: `0("2013-03-21T20:04:00Z")` is `0xc074323031332d30332d32315432303a30343a30305a`. -/
theorem a47 : (decode 64 [192, 116, 50, 48, 49, 51, 45, 48, 51, 45, 50, 49, 84, 50, 48, 58, 48, 52, 58, 48, 48, 90]).toOption.map Item.value = some (.tag 0 (.text [50, 48, 49, 51, 45, 48, 51, 45, 50, 49, 84, 50, 48, 58, 48, 52, 58, 48, 48, 90])) ∧
    (decodeDet 64 [192, 116, 50, 48, 49, 51, 45, 48, 51, 45, 50, 49, 84, 50, 48, 58, 48, 52, 58, 48, 48, 90]).isOk = true := by decide +kernel

/-- Appendix A: `1(1363896240)` is `0xc11a514b67b0`. -/
theorem a48 : (decode 64 [193, 26, 81, 75, 103, 176]).toOption.map Item.value = some (.tag 1 (.uint 1363896240)) ∧
    (decodeDet 64 [193, 26, 81, 75, 103, 176]).isOk = true := by decide +kernel

/-- Appendix A: `1(1363896240.5)` is `0xc1fb41d452d9ec200000`. -/
theorem a49 : (decode 64 [193, 251, 65, 212, 82, 217, 236, 32, 0, 0]).toOption.map Item.value = some (.tag 1 (.float 0x41d452d9ec200000)) ∧
    (decodeDet 64 [193, 251, 65, 212, 82, 217, 236, 32, 0, 0]).isOk = true := by decide +kernel

/-- Appendix A: `23(h'01020304')` is `0xd74401020304`. -/
theorem a50 : (decode 64 [215, 68, 1, 2, 3, 4]).toOption.map Item.value = some (.tag 23 (.bytes [1, 2, 3, 4])) ∧
    (decodeDet 64 [215, 68, 1, 2, 3, 4]).isOk = true := by decide +kernel

/-- Appendix A: `24(h'6449455446')` is `0xd818456449455446`. -/
theorem a51 : (decode 64 [216, 24, 69, 100, 73, 69, 84, 70]).toOption.map Item.value = some (.tag 24 (.bytes [100, 73, 69, 84, 70])) ∧
    (decodeDet 64 [216, 24, 69, 100, 73, 69, 84, 70]).isOk = true := by decide +kernel

/-- Appendix A: `32("http://www.example.com")` is `0xd82076687474703a2f2f7777772e6578616d706c652e636f6d`. -/
theorem a52 : (decode 64 [216, 32, 118, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109]).toOption.map Item.value = some (.tag 32 (.text [104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109])) ∧
    (decodeDet 64 [216, 32, 118, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109]).isOk = true := by decide +kernel

/-- Appendix A: `h''` is `0x40`. -/
theorem a53 : (decode 64 [64]).toOption.map Item.value = some (.bytes []) ∧
    (decodeDet 64 [64]).isOk = true := by decide +kernel

/-- Appendix A: `h'01020304'` is `0x4401020304`. -/
theorem a54 : (decode 64 [68, 1, 2, 3, 4]).toOption.map Item.value = some (.bytes [1, 2, 3, 4]) ∧
    (decodeDet 64 [68, 1, 2, 3, 4]).isOk = true := by decide +kernel

/-- Appendix A: `""` is `0x60`. -/
theorem a55 : (decode 64 [96]).toOption.map Item.value = some (.text []) ∧
    (decodeDet 64 [96]).isOk = true := by decide +kernel

/-- Appendix A: `"a"` is `0x6161`. -/
theorem a56 : (decode 64 [97, 97]).toOption.map Item.value = some (.text [97]) ∧
    (decodeDet 64 [97, 97]).isOk = true := by decide +kernel

/-- Appendix A: `"IETF"` is `0x6449455446`. -/
theorem a57 : (decode 64 [100, 73, 69, 84, 70]).toOption.map Item.value = some (.text [73, 69, 84, 70]) ∧
    (decodeDet 64 [100, 73, 69, 84, 70]).isOk = true := by decide +kernel

/-- Appendix A: `"\"\\"` is `0x62225c`. -/
theorem a58 : (decode 64 [98, 34, 92]).toOption.map Item.value = some (.text [34, 92]) ∧
    (decodeDet 64 [98, 34, 92]).isOk = true := by decide +kernel

/-- Appendix A: `"\u00fc"` is `0x62c3bc`. -/
theorem a59 : (decode 64 [98, 195, 188]).toOption.map Item.value = some (.text [195, 188]) ∧
    (decodeDet 64 [98, 195, 188]).isOk = true := by decide +kernel

/-- Appendix A: `"\u6c34"` is `0x63e6b0b4`. -/
theorem a60 : (decode 64 [99, 230, 176, 180]).toOption.map Item.value = some (.text [230, 176, 180]) ∧
    (decodeDet 64 [99, 230, 176, 180]).isOk = true := by decide +kernel

/-- Appendix A: `"\ud800\udd51"` is `0x64f0908591`. -/
theorem a61 : (decode 64 [100, 240, 144, 133, 145]).toOption.map Item.value = some (.text [240, 144, 133, 145]) ∧
    (decodeDet 64 [100, 240, 144, 133, 145]).isOk = true := by decide +kernel

/-- Appendix A: `[]` is `0x80`. -/
theorem a62 : (decode 64 [128]).toOption.map Item.value = some (.array []) ∧
    (decodeDet 64 [128]).isOk = true := by decide +kernel

/-- Appendix A: `[1, 2, 3]` is `0x83010203`. -/
theorem a63 : (decode 64 [131, 1, 2, 3]).toOption.map Item.value = some (.array [.uint 1, .uint 2, .uint 3]) ∧
    (decodeDet 64 [131, 1, 2, 3]).isOk = true := by decide +kernel

/-- Appendix A: `[1, [2, 3], [4, 5]]` is `0x8301820203820405`. -/
theorem a64 : (decode 64 [131, 1, 130, 2, 3, 130, 4, 5]).toOption.map Item.value = some (.array [.uint 1, .array [.uint 2, .uint 3], .array [.uint 4, .uint 5]]) ∧
    (decodeDet 64 [131, 1, 130, 2, 3, 130, 4, 5]).isOk = true := by decide +kernel

/-- Appendix A: `[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]` is `0x98190102030405060708090a0b0c0d0e0f101112131415161718181819`. -/
theorem a65 : (decode 64 [152, 25, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 25]).toOption.map Item.value = some (.array [.uint 1, .uint 2, .uint 3, .uint 4, .uint 5, .uint 6, .uint 7, .uint 8, .uint 9, .uint 10, .uint 11, .uint 12, .uint 13, .uint 14, .uint 15, .uint 16, .uint 17, .uint 18, .uint 19, .uint 20, .uint 21, .uint 22, .uint 23, .uint 24, .uint 25]) ∧
    (decodeDet 64 [152, 25, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 25]).isOk = true := by decide +kernel

/-- Appendix A: `{}` is `0xa0`. -/
theorem a66 : (decode 64 [160]).toOption.map Item.value = some (.map []) ∧
    (decodeDet 64 [160]).isOk = true := by decide +kernel

/-- Appendix A: `{1: 2, 3: 4}` is `0xa201020304`. -/
theorem a67 : (decode 64 [162, 1, 2, 3, 4]).toOption.map Item.value = some (.map [(.uint 1, .uint 2), (.uint 3, .uint 4)]) ∧
    (decodeDet 64 [162, 1, 2, 3, 4]).isOk = true := by decide +kernel

/-- Appendix A: `{"a": 1, "b": [2, 3]}` is `0xa26161016162820203`. -/
theorem a68 : (decode 64 [162, 97, 97, 1, 97, 98, 130, 2, 3]).toOption.map Item.value = some (.map [(.text [97], .uint 1), (.text [98], .array [.uint 2, .uint 3])]) ∧
    (decodeDet 64 [162, 97, 97, 1, 97, 98, 130, 2, 3]).isOk = true := by decide +kernel

/-- Appendix A: `["a", {"b": "c"}]` is `0x826161a161626163`. -/
theorem a69 : (decode 64 [130, 97, 97, 161, 97, 98, 97, 99]).toOption.map Item.value = some (.array [.text [97], .map [(.text [98], .text [99])]]) ∧
    (decodeDet 64 [130, 97, 97, 161, 97, 98, 97, 99]).isOk = true := by decide +kernel

/-- Appendix A: `{"a": "A", "b": "B", "c": "C", "d": "D", "e": "E"}` is `0xa56161614161626142616361436164614461656145`. -/
theorem a70 : (decode 64 [165, 97, 97, 97, 65, 97, 98, 97, 66, 97, 99, 97, 67, 97, 100, 97, 68, 97, 101, 97, 69]).toOption.map Item.value = some (.map [(.text [97], .text [65]), (.text [98], .text [66]), (.text [99], .text [67]), (.text [100], .text [68]), (.text [101], .text [69])]) ∧
    (decodeDet 64 [165, 97, 97, 97, 65, 97, 98, 97, 66, 97, 99, 97, 67, 97, 100, 97, 68, 97, 101, 97, 69]).isOk = true := by decide +kernel

/-- Appendix A: `(_ h'0102', h'030405')` is `0x5f42010243030405ff`. -/
theorem a71 : (decode 64 [95, 66, 1, 2, 67, 3, 4, 5, 255]).toOption.map Item.value = some (.bytes [1, 2, 3, 4, 5]) ∧
    (decodeDet 64 [95, 66, 1, 2, 67, 3, 4, 5, 255]).isOk = false := by decide +kernel

/-- Appendix A: `(_ "strea", "ming")` is `0x7f657374726561646d696e67ff`. -/
theorem a72 : (decode 64 [127, 101, 115, 116, 114, 101, 97, 100, 109, 105, 110, 103, 255]).toOption.map Item.value = some (.text [115, 116, 114, 101, 97, 109, 105, 110, 103]) ∧
    (decodeDet 64 [127, 101, 115, 116, 114, 101, 97, 100, 109, 105, 110, 103, 255]).isOk = false := by decide +kernel

/-- Appendix A: `[_ ]` is `0x9fff`. -/
theorem a73 : (decode 64 [159, 255]).toOption.map Item.value = some (.array []) ∧
    (decodeDet 64 [159, 255]).isOk = false := by decide +kernel

/-- Appendix A: `[_ 1, [2, 3], [_ 4, 5]]` is `0x9f018202039f0405ffff`. -/
theorem a74 : (decode 64 [159, 1, 130, 2, 3, 159, 4, 5, 255, 255]).toOption.map Item.value = some (.array [.uint 1, .array [.uint 2, .uint 3], .array [.uint 4, .uint 5]]) ∧
    (decodeDet 64 [159, 1, 130, 2, 3, 159, 4, 5, 255, 255]).isOk = false := by decide +kernel

/-- Appendix A: `[_ 1, [2, 3], [4, 5]]` is `0x9f01820203820405ff`. -/
theorem a75 : (decode 64 [159, 1, 130, 2, 3, 130, 4, 5, 255]).toOption.map Item.value = some (.array [.uint 1, .array [.uint 2, .uint 3], .array [.uint 4, .uint 5]]) ∧
    (decodeDet 64 [159, 1, 130, 2, 3, 130, 4, 5, 255]).isOk = false := by decide +kernel

/-- Appendix A: `[1, [2, 3], [_ 4, 5]]` is `0x83018202039f0405ff`. -/
theorem a76 : (decode 64 [131, 1, 130, 2, 3, 159, 4, 5, 255]).toOption.map Item.value = some (.array [.uint 1, .array [.uint 2, .uint 3], .array [.uint 4, .uint 5]]) ∧
    (decodeDet 64 [131, 1, 130, 2, 3, 159, 4, 5, 255]).isOk = false := by decide +kernel

/-- Appendix A: `[1, [_ 2, 3], [4, 5]]` is `0x83019f0203ff820405`. -/
theorem a77 : (decode 64 [131, 1, 159, 2, 3, 255, 130, 4, 5]).toOption.map Item.value = some (.array [.uint 1, .array [.uint 2, .uint 3], .array [.uint 4, .uint 5]]) ∧
    (decodeDet 64 [131, 1, 159, 2, 3, 255, 130, 4, 5]).isOk = false := by decide +kernel

/-- Appendix A: `[_ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]` is `0x9f0102030405060708090a0b0c0d0e0f101112131415161718181819ff`. -/
theorem a78 : (decode 64 [159, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 25, 255]).toOption.map Item.value = some (.array [.uint 1, .uint 2, .uint 3, .uint 4, .uint 5, .uint 6, .uint 7, .uint 8, .uint 9, .uint 10, .uint 11, .uint 12, .uint 13, .uint 14, .uint 15, .uint 16, .uint 17, .uint 18, .uint 19, .uint 20, .uint 21, .uint 22, .uint 23, .uint 24, .uint 25]) ∧
    (decodeDet 64 [159, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 25, 255]).isOk = false := by decide +kernel

/-- Appendix A: `{_ "a": 1, "b": [_ 2, 3]}` is `0xbf61610161629f0203ffff`. -/
theorem a79 : (decode 64 [191, 97, 97, 1, 97, 98, 159, 2, 3, 255, 255]).toOption.map Item.value = some (.map [(.text [97], .uint 1), (.text [98], .array [.uint 2, .uint 3])]) ∧
    (decodeDet 64 [191, 97, 97, 1, 97, 98, 159, 2, 3, 255, 255]).isOk = false := by decide +kernel

/-- Appendix A: `["a", {_ "b": "c"}]` is `0x826161bf61626163ff`. -/
theorem a80 : (decode 64 [130, 97, 97, 191, 97, 98, 97, 99, 255]).toOption.map Item.value = some (.array [.text [97], .map [(.text [98], .text [99])]]) ∧
    (decodeDet 64 [130, 97, 97, 191, 97, 98, 97, 99, 255]).isOk = false := by decide +kernel

/-- Appendix A: `{_ "Fun": true, "Amt": -2}` is `0xbf6346756ef563416d7421ff`. -/
theorem a81 : (decode 64 [191, 99, 70, 117, 110, 245, 99, 65, 109, 116, 33, 255]).toOption.map Item.value = some (.map [(.text [70, 117, 110], .simple 21), (.text [65, 109, 116], .nint 1)]) ∧
    (decodeDet 64 [191, 99, 70, 117, 110, 245, 99, 65, 109, 116, 33, 255]).isOk = false := by decide +kernel

/-- The bignum examples denote ±2^64 (§3.4.3). -/
theorem a12_bignum : Bignum.value? (.tag 2 (.bytes [1, 0, 0, 0, 0, 0, 0, 0, 0])) = some (2 ^ 64) := (rfl)
theorem a14_bignum : Bignum.value? (.tag 3 (.bytes [1, 0, 0, 0, 0, 0, 0, 0, 0])) = some (-1 - 2 ^ 64) := (rfl)

end Rfc8949.Vectors
