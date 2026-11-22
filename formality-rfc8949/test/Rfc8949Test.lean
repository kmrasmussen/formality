-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8949
-- `import all`: the `Spec`s' `rejects` and the counters'
-- verdicts are the kernel EVALUATING the codec on closed bytes, which needs
-- its bodies; the owner's suite sees them, no client does (a client sees a
-- body only where it is interface).
import all Rfc8949.Bytes
import Spec
import Check

/-!
# `rfc8949test` — compiled checks, hostile inputs, the float oracle, and the properties' teeth

The guarantees are theorems (`Rfc8949.WellFormed`, `Rfc8949.Deterministic`,
`Rfc8949.Vectors`). This suite adds what a theorem cannot:

* the compiled decoder on hostile inputs — a megabyte of nesting, a declared
  length of 2^64 − 1, a count of 2^64 − 1, a million-element array — finishing
  promptly and without a stack overflow (the theorems are about the
  definitions; the compiler is not the kernel, and stack depth is not a
  theorem);
* the **float oracle**: `Float.widen32` against the hardware's binary32 →
  binary64 conversion (`Float32.toFloat`, opaque to the kernel) on every
  exponent and a sweep of significands, NaNs excepted (the hardware quiets a
  signalling NaN, which RFC 8949 §4.1's zero-padding rule does not);
* the **`ByteArray` path, compiled**: the entry points of `Rfc8949.Bytes` run
  the fast code (`@[csimp]`); its equality with the reference is a theorem
  about the definitions, so the suite checks the compiled code against the
  compiled reference on every vector, every truncation and every single-byte
  deletion of them, at four nesting limits, errors included;
* seven `Formality.Spec`s:
  - `detSpec` — "whatever the deterministic decoder accepts is the
    deterministic encoding of what it returns". Counter: the plain decoder,
    which accepts `0x1817` (23 in a one-byte argument) — the non-shortest
    re-encoding that lets one signed value have two spellings;
  - `floatSpec` — "a value binary16 can hold is encoded in binary16". Counter:
    an encoder that always writes binary64, as a naive one does;
  - `encodeSpec` — "the encoder's output decodes to its input's deterministic
    item, for every input its type admits". Counter: the
    encoder total over `Value` that this package exported until 2026-11-17,
    whose output for `.uint (2 ^ 64)` decodes to `.uint 0`;
  - `encodeCheckedSpec` — "whatever the checked deterministic encoder emits is
    well-formed". Counter: the unchecked `some ∘ encode ∘ toDet`,
    which emits `f8 18` for simple value 24 — §3.3's "MUST NOT";
  - `itemEncodeSpec` — "decoding what the run-time item encoder wrote gives
    the item back, for every input its type admits". Counter:
    the run-time item encoder of before 2026-11-17, `encode` over every
    `Item`, whose bytes for `.uint .w1 300` (`18 2c`) decode to 44;
  - `fastSpec` — "a `ByteArray` decoder is the reference on the array's bytes".
    Counter: the index walk with the trailing-bytes check left out, the slip a
    position-returning loop invites (the item ends, the caller forgets to
    compare its end with the array's);
  - `forwardSpec` — "what the decoder read, the run-time encoder writes back"
    (§5.3's forwarding, at the `ByteArray` entry point). Counter: the same
    decoder with an encoder that re-spells every item in §4.2.1's deterministic
    form, which turns `1817` (23 in a one-byte argument) into `17` — the
    normalisation §5.3 forbids a layer that does not process the data.
-/

open Rfc8949 Check

namespace Rfc8949Test

set_option maxRecDepth 100000

/-- §4.2.1, the decoder's side: what it accepts is canonical. -/
def detSpec : Formality.Spec (List UInt8 → Except Error Item) where
  prop dec := ∀ bs x, dec bs = .ok x → x.value.encodeDet? = some bs
  impl := decodeDet 64
  satisfies := fun bs x h => decodeDet_canonical 64 bs x h
  counter := decode 64
  rejects := by
    intro h
    have := h [0x18, 0x17] (.uint .w1 23) (by rfl)
    revert this
    decide +kernel

/-- §4.2.1, the encoder's side, for floats. -/
def floatSpec : Formality.Spec (Nat → Item) where
  prop enc := ∀ h, h < 2 ^ 16 → ∃ b, enc (Float.widen16 h) = .float .half b
  impl := detFloat
  satisfies := fun h hh => (detFloat_shortest (Float.widen16 h)).1 ⟨h, hh, rfl⟩
  counter := fun x => .float .double x
  rejects := by
    intro h
    obtain ⟨b, hb⟩ := h 0x3e00 (by decide)
    cases hb

/-- An encoder as a client meets it: the type it accepts, what each input
means in the data model, and the bytes. -/
structure EncoderApi where
  Dom : Type
  meaning : Dom → Value
  enc : Dom → List UInt8

/-- **§2/§3, the encoder's side: the output is the well-formed
CBOR of the input, for every input the encoder's type admits.** The impl is
the public encoder over `EncodableValue`; the counter is the total encoder
over `Value` exported until 2026-11-17, which maps `.uint (2 ^ 64)` to
`1b 00…00` — a well-formed encoding of `0`, silent corruption. The two have
the same body; the property separates them by their *domain*, which is the
point: the defect was the type. -/
def encodeSpec : Formality.Spec EncoderApi where
  prop E := ∀ d, decode (E.enc d).length (E.enc d) = .ok (E.meaning d).toDet
  impl := ⟨EncodableValue, EncodableValue.value, EncodableValue.encodeDet⟩
  satisfies := EncodableValue.decode_encodeDet
  counter := ⟨Value, id, fun v => encode v.toDet⟩
  rejects := by
    intro h
    have := congrArg (fun r : Except Error Item => r.toOption.map Item.value) (h (.uint (2 ^ 64)))
    revert this
    decide +kernel

/-- §3.3, the encoder's side: an encoder "MUST NOT issue two-byte sequences
that start with 0xf8 … and continue with a byte less than 0x20" — and, more
generally, whatever the checked encoder emits is well-formed. -/
def encodeCheckedSpec : Formality.Spec (Value → Option (List UInt8)) where
  prop enc := ∀ v bs, enc v = some bs → WellFormed bs
  impl := Value.encodeDet?
  satisfies := fun _ _ h => Value.wellFormed_of_encodeDet? h
  counter := fun v => some (encode v.toDet)
  rejects := by
    intro h
    obtain ⟨x, hx⟩ := (wellFormed_iff _).mp (h (.simple 24) [0xf8, 0x18] (by decide +kernel))
    have := congrArg Except.isOk hx
    simp only [Except.isOk, Except.toBool] at this
    revert this
    decide +kernel

/-- An item encoder as a client meets it: the type it accepts, the item each
input is, and the bytes. -/
structure ItemEncoderApi where
  Dom : Type
  item : Dom → Item
  enc : Dom → ByteArray

/-- **§3, the run-time item encoder: decoding its output gives
the item back, for every input its type admits.** The impl is `encodeBytes`
over `ShapedItem`; the counter is the run-time encoder of before
2026-11-17 — the same bytes, `encode` through the conversion, over every
`Item` — which writes `.uint .w1 300` as `18 2c`, the integer 44. As with
`encodeSpec`, the two share a body and are separated by their domain: the
defect was the type. -/
def itemEncodeSpec : Formality.Spec ItemEncoderApi where
  prop E := ∀ d, decodeBytes (E.enc d).size (E.enc d) = .ok (E.item d)
  impl := ⟨ShapedItem, ShapedItem.item, encodeBytes⟩
  satisfies := decodeBytes_encodeBytes
  counter := ⟨Item, id, fun x => ⟨(encode x).toArray⟩⟩
  rejects := by
    intro h
    have := congrArg (fun r : Except Error Item => r.toOption.map Item.value) (h (.uint .w1 300))
    revert this
    decide +kernel

/-- The fast decoder's entry point, with the end-of-input comparison
forgotten. -/
def forgetsTrailing (d : Nat) (b : ByteArray) : Except Error Item :=
  match Fast.itemAt b d b.size 0 with
  | .ok (x, _) => .ok x
  | .error e => .error e

/-- `Rfc8949.Bytes`: what the compiler runs is the reference. -/
def fastSpec : Formality.Spec (Nat → ByteArray → Except Error Item) where
  prop dec := ∀ d b, dec d b = decode d b.data.toList
  impl := Fast.decodeBytes
  satisfies := fun d b => (Fast.decodeBytes_eq d b).symm
  counter := forgetsTrailing
  rejects := by
    intro h
    -- `0x00 0x00`: one item and a trailing byte
    have := congrArg Except.isOk (h 1 ⟨#[0, 0]⟩)
    revert this
    decide +kernel

/-- A decoder and an item encoder as a forwarding layer pairs them: what comes
out of the decoder, and what it writes back. -/
structure ForwardApi where
  dec : Nat → ByteArray → Except Error Item
  enc : (x : Item) → shaped x = true → ByteArray

/-- The plausible slip §5.3 names: an encoder that re-spells every item in
§4.2.1's deterministic form instead of forwarding it as-is. `1817` (23 in a
one-byte argument) comes back as `17`. -/
def normalising (x : ShapedItem) : ByteArray := ⟨(encode x.item.value.toDet).toArray⟩

/-- **§5.3, forwarding at the `ByteArray` entry point: what the decoder read,
the run-time encoder writes.** The impl is `decodeBytes` with `encodeBytes`;
the counter is the same decoder with an encoder that normalises to §4.2.1's
form, which turns `1817` into `17` — what §5.3 says a forwarding layer MUST
NOT do. -/
def forwardSpec : Formality.Spec ForwardApi where
  prop F := ∀ d b x hs, F.dec d b = .ok x → F.enc x hs = b
  impl := ⟨decodeBytes, fun x hs => encodeBytes ⟨x, hs⟩⟩
  satisfies := fun d b x hs h => encodeBytes_decodeBytes hs h
  counter := ⟨decodeBytes, fun x hs => normalising ⟨x, hs⟩⟩
  rejects := by
    intro h
    -- `0x18 0x17`: 23 in a one-byte argument, which the normaliser re-spells `17`
    have := congrArg ByteArray.toList (h 64 ⟨#[0x18, 0x17]⟩ (.uint .w1 23) rfl (by rfl))
    revert this
    decide +kernel

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- Bytes from hex. -/
def hex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: r => (hexDigit a * 16 + hexDigit b).toUInt8 :: go r
    | _ => []
  go s.toList

/-- Did the decoder fail with exactly `e`? -/
def failsWith {α : Type} (r : Except Error α) (e : Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- Appendix A through the compiled decoder (the theorems are kernel-evaluated). -/
def compiledVectors : CheckM Unit := do
  let table : List (String × Bool) :=
    [("00", true), ("1903e8", true), ("1bffffffffffffffff", true), ("3bffffffffffffffff", true),
     ("f93e00", true), ("fb3ff199999999999a", true), ("f90001", true), ("fa7f800000", false),
     ("c249010000000000000000", true), ("62c3bc", true), ("98190102030405060708090a0b0c0d0e0f101112131415161718181819", true),
     ("a56161614161626142616361436164614461656145", true), ("5f42010243030405ff", false),
     ("9f018202039f0405ffff", false), ("bf6346756ef563416d7421ff", false)]
  for (h, det) in table do
    let bs := hex h
    match decode 64 bs with
    | .ok x =>
      check s!"{h}: re-encodes byte for byte (the run-time encoder)"
        (x.toShaped?.map ShapedItem.encode == some bs)
      check s!"{h}: deterministic = {det}" (x.deterministic == det)
    | .error e => failWith s!"{h}: decodes" (reprStr e)

/-- Inputs built to hurt a decoder. -/
def hostile : CheckM Unit := do
  -- a megabyte of `[[[[…` : refused at the limit, no recursion past it
  let deep := List.replicate 1000000 (0x81 : UInt8)
  check "1 MB of nested arrays: tooDeep at limit 64" (failsWith (decode 64 deep) .tooDeep)
  -- …and of nested tags
  let tags := List.replicate 1000000 (0xc6 : UInt8)
  check "1 MB of nested tags: tooDeep" (failsWith (decode 64 tags) .tooDeep)
  -- a byte string declaring 2^64 - 1 bytes, holding 3
  check "declared length 2^64-1: eof, nothing allocated"
    (failsWith (decode 64 [0x5b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1, 2, 3]) .eof)
  -- an array declaring 2^64 - 1 items, holding none
  check "declared count 2^64-1: eof"
    (failsWith (decode 64 [0x9b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) .eof)
  -- a million-element array: the loop is tail recursive
  let big := [0x9a, 0x00, 0x0f, 0x42, 0x40] ++ List.replicate 1000000 (0 : UInt8)
  check "a 1,000,000-element array decodes" (match decode 64 big with
    | .ok (.array _ xs) => xs.length == 1000000 | _ => false)
  -- the same, indefinite
  let bigI := [0x9f] ++ List.replicate 1000000 (0 : UInt8) ++ [0xff]
  check "a 1,000,000-element indefinite array decodes" (match decode 64 bigI with
    | .ok (.arrayIndef xs) => xs.length == 1000000 | _ => false)
  -- the failure classes of §3 / Appendix F
  let refused : List (String × Error) :=
    [("1c", .reserved 28), ("1f", .indefinite 0), ("3f", .indefinite 1), ("df", .indefinite 6),
     ("ff", .unexpectedBreak), ("f818", .badSimple 24), ("8201ff", .unexpectedBreak),
     ("5f6100ff", .badChunk), ("5f5f4000ffff", .badChunk), ("bf00ff", .unexpectedBreak),
     ("18", .eof), ("4201", .eof), ("8301", .eof), ("0000", .trailing)]
  for (h, e) in refused do
    check s!"{h} refused: {reprStr e}" (failsWith (decode 64 (hex h)) e)

/-- `widen32` against the hardware conversion. -/
def floatOracle : CheckM Unit := do
  let mut bad : Array String := #[]
  let mut n := 0
  for e in List.range 256 do
    for m in [0, 1, 2, 3, 0x400000, 0x7fffff, 0x123456, 0x0f0f0f, 0x555555, 0x2aaaaa, 0x000100, 0x400001] do
      for s in [0, 1] do
        let f := s * 2 ^ 31 + e * 2 ^ 23 + m
        let isNaN := e == 255 && m != 0
        unless isNaN do
          n := n + 1
          let hw := (Float32.ofBits f.toUInt32).toFloat.toBits.toNat
          if hw != Float.widen32 f then bad := bad.push s!"{f}: model {Float.widen32 f}, hardware {hw}"
  check s!"widen32 = hardware on {n} binary32 patterns (all exponents, NaN excepted)" bad.isEmpty
    (", ".intercalate (bad.toList.take 5))
  -- binary16 has no hardware type here: check widen16 through widen32 instead,
  -- on all 65536 patterns: a binary16 is a binary32 with its fields re-biased
  let mut bad16 := 0
  for h in List.range 65536 do
    let s := h / 2 ^ 15 % 2
    let e := h / 2 ^ 10 % 32
    let m := h % 2 ^ 10
    unless e == 31 && m != 0 do
      -- the binary32 holding the same value, via the hardware: x = (-1)^s m 2^(e-25) or …
      let v : Float := if e == 0 then m.toFloat * Float.ofScientific 1 true 0 / (2 ^ 24 : Float)
        else if e == 31 then (1 : Float) / 0 else (1024 + m).toFloat * (2 : Float) ^ (e.toFloat - 25)
      let v := if s == 1 then -v else v
      if v.toBits.toNat != Float.widen16 h then bad16 := bad16 + 1
  check "widen16 = (-1)^s · m · 2^(e-25) (hardware arithmetic) on all 65536 binary16 patterns, NaN excepted"
    (bad16 == 0) s!"{bad16} differ"
  -- the §4.1 NaN rule: zero-padding on the right
  check "NaN 0xf97e00 widens to 0x7ff8000000000000" (Float.widen16 0x7e00 == 0x7ff8000000000000)
  check "a binary16 NaN payload is kept, shifted" (Float.widen16 0x7c01 == 0x7ff0040000000000)

/-- The deterministic encoder, compiled, on values with unordered maps. -/
def encoder : CheckM Unit := do
  let v : Value := .map [(.text [0x62], .uint 2), (.uint 10, .uint 0), (.text [0x61], .uint 1),
    (.nint 0, .null), (.uint 100, .false_)]
  -- §4.2.1's example order: 10 (0x0a), 100 (0x1864), -1 (0x20), "a", "b"
  check "encodeDet sorts keys bytewise, as §4.2.1's example" (v.encodeDet? == some (hex "a50a001864f420f6616101616202"))
  -- `[]` stands for a refusal below: no CBOR data item is zero bytes, so a
  -- refused value fails every decoding check.
  let det (v : Value) : List UInt8 := v.encodeDet?.getD []
  match decodeDet 64 (det v) with
  | .ok x => check "encodeDet output is accepted by decodeDet" (x.value.encodeDet? == some (det v))
  | .error e => failWith "encodeDet output is accepted by decodeDet" (reprStr e)
  check "…and by Ctap2.decode: scalar keys, so bytewise order is CTAP2's (decode_encodeDet)"
    (Ctap2.decode (det v)).isOk
  check "an array key breaks the agreement: [0, 0] vs [1000] sort differently (ctap2_vs_bytewise_arrays)"
    (!(Ctap2.decode (det (Value.map [(.array [.uint 0, .uint 0], .uint 0), (.array [.uint 1000], .uint 1)]))).isOk)
  check "1.5 → f93e00" ((Value.float 0x3ff8000000000000).encodeDet? == some (hex "f93e00"))
  check "1000000.5 → fa49742408" ((Value.float 0x412e848100000000).encodeDet? == some (hex "fa49742408"))
  check "1.1 stays binary64" ((Value.float 0x3ff199999999999a).encodeDet? == some (hex "fb3ff199999999999a"))
  check "encodeDet? refuses simple value 24 (§3.3: f8 18 MUST NOT be issued)"
    ((Value.simple 24).encodeDet? == none)
  check "encodeDet? refuses 2^64, which the old total encoder truncated to 0"
    ((Value.uint (2 ^ 64)).encodeDet? == none)
  check "…as it did: encode ∘ toDet on 2^64 is 1b 00…00, the encoding of 0 (encodeSpec's counter)"
    (encode (Value.uint (2 ^ 64)).toDet == hex "1b0000000000000000")
  check "no EncodableValue holds 2^64, simple 24, simple 300 or float bits 2^64"
    ([Value.uint (2 ^ 64), .nint (2 ^ 64), .simple 24, .simple 31, .simple 300, .float (2 ^ 64),
      .tag (2 ^ 64) (.uint 0), .array [.uint (2 ^ 64)]].all (·.toEncodable?.isNone))
  -- The run-time item encoder takes only shaped items.
  check "no ShapedItem holds .uint .w1 300, .simple .w1 24, .simple .imm 24, a w1-headed 256-byte string"
    ([Item.uint .w1 300, .simple .w1 24, .simple .w1 31, .simple .imm 24, .nint .imm 24,
      .bytes .w1 (List.replicate 256 0), .tag .w1 256 (.uint .imm 0), .array .imm [.uint .w1 300],
      .float .half (2 ^ 16)].all (·.toShaped?.isNone))
  check "…which the old run-time encoder spelled 18 2c (44) and f8 18 (§3.3's MUST NOT) (itemEncodeSpec's counter)"
    (encode (.uint .w1 300) == hex "182c" && encode (.simple .w1 24) == hex "f818")
  check "a shaped .uint .w2 300 encodes as 19 012c through encodeBytes"
    ((Item.uint .w2 300).toShaped?.map (fun s => (encodeBytes s).data.toList) == some (hex "19012c"))
  check "encodeDet? on 2^64 - 1 and -2^64 is the nine-byte head"
    ((Value.uint (2 ^ 64 - 1)).encodeDet? == some (hex "1bffffffffffffffff") &&
      (Value.nint (2 ^ 64 - 1)).encodeDet? == some (hex "3bffffffffffffffff"))
  check "encodeDet? on simple 32 is f820" ((Value.simple 32).encodeDet? == some (hex "f820"))
  check "duplicate keys are refused by decodeDet"
    (failsWith (decodeDet 64 (hex "a201000100")) .notDeterministic)
  check "duplicate keys are invalid" (failsWith (decodeValid 64 (hex "a201000100")) .invalid)
  check "invalid UTF-8 (0x62c0ae, §5.2's example) is well-formed but invalid"
    ((decode 64 (hex "62c0ae")).isOk && failsWith (decodeValid 64 (hex "62c0ae")) .invalid)
  check "tag 1 over a byte string is invalid" (failsWith (decodeValid 64 (hex "c140")) .invalid)
  check "a bignum with leading zeroes decodes (§3.4.3)"
    (match decode 64 (hex "c2490000000000000000ff") with
     | .ok x => Bignum.value? x.value == some 255 | _ => false)

/-- The two results agree: the same error, or items with the same encoding
(`encode_injective`: for decoded, hence shaped, items that is the same item). -/
def sameResult (r s : Except Error Item) : Bool :=
  match r, s with
  | .ok x, .ok y => encode x == encode y
  | .error e, .error e' => e == e'
  | _, _ => false

/-- The compiled fast path against the compiled reference. -/
def bytesPath : CheckM Unit := do
  let seeds : List String :=
    ["00", "1903e8", "1bffffffffffffffff", "3bffffffffffffffff", "f93e00", "fb3ff199999999999a",
     "c249010000000000000000", "62c3bc", "98190102030405060708090a0b0c0d0e0f101112131415161718181819",
     "a56161614161626142616361436164614461656145", "5f42010243030405ff", "9f018202039f0405ffff",
     "bf6346756ef563416d7421ff", "7f657374726561646d696e67ff", "d818456449455446", "f818", "f820",
     "1c", "1f", "3f", "df", "ff", "8201ff", "5f6100ff", "5f5f4000ffff", "bf00ff", "0000",
     "a201000100", "a2616201616100", "c2490000000000000000ff", "83010203", "8301820203820405"]
  let mut n := 0
  let mut bad : Array String := #[]
  for h in seeds do
    let bs := hex h
    let variants := (List.range (bs.length + 1)).map (bs.take ·) ++
      (List.range bs.length).map (fun i => bs.take i ++ bs.drop (i + 1))
    for v in variants do
      for d in [0, 1, 2, 64] do
        n := n + 1
        let b : ByteArray := ⟨v.toArray⟩
        unless sameResult (decodeBytes d b) (decode d v) do bad := bad.push s!"decode {d} {v}"
        unless sameResult (decodeDetBytes d b) (decodeDet d v) do bad := bad.push s!"decodeDet {d} {v}"
        if let .ok x := decode d v then
          match x.toShaped? with
          | some s =>
            unless (encodeBytes s).data.toList == encode x do bad := bad.push s!"encodeBytes {v}"
          | none => bad := bad.push s!"decoded but not shaped {v}"
  check s!"fast = reference, compiled, on {n} inputs × 2 decoders (values, errors, re-encodings)"
    bad.isEmpty (", ".intercalate (bad.toList.take 5))
  let enc (v : Value) : Bool :=
    (v.encodeDetBytes?.map (·.data.toList)) == v.encodeDet? && v.encodeDet?.isSome
  check "encodeDetBytes = encodeDet on a map with unordered keys"
    (enc (.map [(.text [0x62], .uint 2), (.uint 10, .uint 0), (.text [0x61], .uint 1),
      (.nint 0, .null), (.uint 100, .false_)]))
  check "encodeDetBytes = encodeDet on floats, a tag, 2^64 - 1"
    (enc (.array [.float 0x3ff8000000000000, .float 0x412e848100000000, .float 0x3ff199999999999a,
      .tag 1 (.uint 1363896240), .uint (2 ^ 64 - 1), .nint (2 ^ 64 - 1)]))
  -- the hostile inputs, through the ByteArray path
  let deep : ByteArray := ⟨Array.replicate 1000000 0x81⟩
  check "1 MB of nested arrays, ByteArray path: tooDeep" (failsWith (decodeBytes 64 deep) .tooDeep)
  check "declared length 2^64-1, ByteArray path: eof"
    (failsWith (decodeBytes 64 ⟨#[0x5b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1, 2, 3]⟩) .eof)
  check "declared count 2^64-1, ByteArray path: eof"
    (failsWith (decodeBytes 64 ⟨#[0x9b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]⟩) .eof)
  let big : ByteArray := ⟨#[0x9a, 0x00, 0x0f, 0x42, 0x40] ++ Array.replicate 1000000 0⟩
  check "a 1,000,000-element array, ByteArray path" (match decodeBytes 64 big with
    | .ok (.array _ xs) => xs.length == 1000000 | _ => false)
  let bigI : ByteArray := ⟨#[0x9f] ++ Array.replicate 1000000 0 ++ #[0xff]⟩
  check "a 1,000,000-element indefinite array, ByteArray path" (match decodeBytes 64 bigI with
    | .ok (.arrayIndef xs) => xs.length == 1000000 | _ => false)
  -- the fast encoder's list loops are tail calls
  check "a 1,000,000-element array encodes through encodeBytes"
    (match (Item.array .w4 (List.replicate 1000000 (.uint .imm 0))).toShaped? with
     | some s => (encodeBytes s).size == 1000005
     | none => false)

end Rfc8949Test

open Rfc8949Test in
public def main : IO UInt32 := do
  match ← selfCheck with
  | .error e => IO.eprintln e; return 2
  | .ok () => pure ()
  let mut st : State := {}
  st := st.add (← suite "Appendix A, compiled" compiledVectors)
  st := st.add (← suite "hostile inputs" hostile)
  st := st.add (← suite "float oracle" floatOracle)
  st := st.add (← suite "deterministic encoder, validity" encoder)
  st := st.add (← suite "ByteArray path" bytesPath)
  report "rfc8949test" st
