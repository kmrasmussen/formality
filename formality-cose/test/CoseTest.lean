-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Cose
-- `import all`: the `Spec`s' `rejects` and the refusal
-- checks are the kernel evaluating the package's own readers on closed
-- values, which needs their bodies; the owner's suite sees them, no client
-- does (a client sees a body only where it is interface).
import all Cose.Rfc9053.Ec2
import all Cose.Use
import Spec
import Check

/-!
# `cosetest` — the compiled decoder, WebAuthn's key, refusals, and the properties' teeth

The guarantees are theorems (`Cose.Rfc9053.Ec2`, `Cose.Use`, `Cose.Vectors`).
This suite adds what a theorem cannot — the compiled code on the inputs (the
compiler is not the kernel) — and five `Formality.Spec`s, each with the
mistake someone would actually make as its counter:

* `unknownSpec` — "a key with a label the reader does not understand is
  refused". Counter: Postel's reader, which drops what it does not
  understand and reads the rest (`dropUnknown`) — the obvious "be liberal"
  implementation, and the one that lets a future restricting parameter be
  silently ignored.
* `coordSpec` — "a coordinate that is not 32 bytes is refused". Counter: the
  reader that left-pads a short coordinate (`padX`) — the workaround for
  encoders that strip leading zeroes, which RFC 9053 §7.1.1 forbids ("Leading-
  zero octets MUST be preserved").
* `algSpec` — "a key whose `alg` names another algorithm is not admitted for
  ES256". Counter: an admission that checks `key_ops` and forgets `alg`.
* `keyOpsSpec` — "a key whose `key_ops` omit `verify` is not admitted".
  Counter: an admission that checks `alg` and forgets `key_ops`.
* `labelSpec` — "a `tstr / int` parameter is read only as a label CBOR can
  carry". Counter: the reader of before 2026-11-17, which took
  any integer or text — `.uint (2 ^ 64)` as `alg`, which the encoder then
  wrote as `0`.
-/

open Rfc8949 Cose Cose.Ec2 Check

namespace CoseTest

set_option maxRecDepth 100000

/-- The x-coordinate of RFC 9052 C.7.1's first key — also the example WebAuthn
L3 §6.5.1.1 gives for an ES256 credential public key. -/
def ex : List UInt8 :=
  [101, 237, 165, 161, 37, 119, 194, 186, 232, 41, 67, 127, 227, 56, 112, 26, 16, 170, 163, 117,
   225, 187, 91, 93, 225, 8, 222, 67, 156, 8, 85, 29]

def ey : List UInt8 :=
  [30, 82, 237, 117, 112, 17, 99, 247, 249, 228, 13, 223, 159, 52, 27, 61, 201, 186, 134, 10, 247,
   224, 202, 124, 167, 233, 238, 205, 0, 132, 209, 156]

/-- WebAuthn's ES256 credential public key, `{1: 2, 3: -7, -1: 1, -2: x, -3: y}`, as entries. -/
def webauthnEntries : List (Value × Value) :=
  [(.uint 1, .uint 2), (.uint 3, .nint 6), (.nint 0, .uint 1), (.nint 1, .bytes ex), (.nint 2, .bytes ey)]

/-- …and as the bytes an authenticator sends (CTAP2 canonical). -/
def webauthnBytes : List UInt8 :=
  [0xa5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20] ++ ex ++ [0x22, 0x58, 0x20] ++ ey

/-- Does a reader accept? -/
def accepts (v : Value) : Bool := (ofValue v).isOk

theorem accepts_false {v : Value} (h : ∀ k, ofValue v ≠ .ok k) : accepts v = false := by
  unfold accepts
  cases e : ofValue v with
  | error _ => rfl
  | ok k => exact absurd e (h k)

/-- Postel's reader: drop the entries it does not understand, read the rest. -/
def dropUnknown : Value → Value
  | .map kvs => .map (kvs.filter fun kv => (labelOf kv).all known)
  | v => v

/-- RFC 9052 §7 / the declared strengthening `cose-unknown-labels`: an unknown label is refused. -/
def unknownSpec : Formality.Spec (Value → Bool) where
  prop f := ∀ kvs kv l, kv ∈ kvs → labelOf kv = some l → known l = false → f (.map kvs) = false
  impl := accepts
  satisfies := fun _ _ _ hkv hl hu => accepts_false (ofValue_unknown hkv hl hu)
  counter := fun v => accepts (dropUnknown v)
  rejects := by
    intro h
    have := h (webauthnEntries ++ [(.uint 100, .uint 0)]) (.uint 100, .uint 0) (.int 100)
      (by simp) rfl (by decide)
    revert this
    decide +kernel

/-- The leading-zero "fix": pad a short x-coordinate to 32 bytes. -/
def padX : Value → Value
  | .map kvs => .map (kvs.map fun kv =>
      match labelOf kv, kv.2 with
      | some (.int (-2)), .bytes b => (kv.1, .bytes (List.replicate (32 - b.length) 0 ++ b))
      | _, _ => kv)
  | v => v

/-- RFC 9053 §7.1.1: a coordinate is exactly 32 bytes, leading zeroes kept. -/
def coordSpec : Formality.Spec (Value → Bool) where
  prop f := ∀ kvs b, find kvs xL = some (.bytes b) → b.length ≠ 32 → f (.map kvs) = false
  impl := accepts
  satisfies := by
    intro kvs b hx hl
    apply accepts_false
    intro k hk
    obtain ⟨hx', _, hlen, _⟩ := ofValue_coords hk
    rw [hx] at hx'
    simp only [Option.some.injEq, Value.bytes.injEq] at hx'
    exact hl (hx' ▸ hlen)
  counter := fun v => accepts (padX v)
  rejects := by
    intro h
    have := h [(.uint 1, .uint 2), (.nint 0, .uint 1), (.nint 1, .bytes ex.tail), (.nint 2, .bytes ey)]
      ex.tail rfl (by decide)
    revert this
    decide +kernel

/-- The `tstr / int` reader without the `Label.wf` check. -/
def readLabelUnchecked (l : Label) : Option Value → Except Cose.Error (Option Label)
  | none => .ok none
  | some v =>
    match Label.ofValue? v with
    | some x => .ok (some x)
    | none => .error (.badValue l)

/-- a label parameter is one CBOR can carry. -/
def labelSpec : Formality.Spec (Label → Option Value → Except Cose.Error (Option Label)) where
  prop r := ∀ l o x, r l o = .ok (some x) → x.wf = true
  impl := readLabel
  satisfies := fun l o x h => by simpa using ((readLabel_iff l o (some x)).mp h).2
  counter := readLabelUnchecked
  rejects := by
    intro h
    have := h algL (some (.uint (2 ^ 64))) (.int (2 ^ 64)) rfl
    revert this
    decide

/-- A key with the given `alg` and `key_ops`, which `decide` shows CBOR can
carry (`P256Key.wf`). -/
def keyWith (alg : Option Label) (ops : List Label)
    (hw : ({ alg, keyOps := ops } : Common).wf = true := by decide) : P256Key :=
  { common := { alg, keyOps := ops }, x := ⟨ex, rfl⟩, y := ⟨ey, rfl⟩, wf := hw }

/-- The same, checked at run time (`P256Key.mk?`): for text labels, whose
UTF-8 check `decide` does not see through. -/
def keyWith? (alg : Option Label) (ops : List Label) : Option P256Key :=
  P256Key.mk? { alg, keyOps := ops } ⟨ex, rfl⟩ ⟨ey, rfl⟩

/-- RFC 9052 §7.1: a key whose `alg` is another algorithm is not used. -/
def algSpec : Formality.Spec (P256Key → Bool) where
  prop f := ∀ k a, k.common.alg = some a → a ≠ Alg.es256.label → f k = false
  impl := P256Key.admitsEs256
  satisfies := by
    intro k a ha hne
    have : (a == Alg.es256.label) = false := by simpa using hne
    simp only [P256Key.admitsEs256, ha, Option.all_some, this, Bool.false_and]
  counter := fun k => k.common.keyOps.isEmpty || k.common.keyOps.contains KeyOp.verify
  rejects := by
    intro h
    have := h (keyWith (some Alg.edDSA.label) []) Alg.edDSA.label rfl (by decide)
    revert this
    decide

/-- RFC 9053 §2.1: a key whose `key_ops` omit `verify` does not verify. -/
def keyOpsSpec : Formality.Spec (P256Key → Bool) where
  prop f := ∀ k, k.common.keyOps ≠ [] → KeyOp.verify ∉ k.common.keyOps → f k = false
  impl := P256Key.admitsEs256
  satisfies := by
    intro k hn hv
    cases e : P256Key.admitsEs256 k with
    | false => rfl
    | true =>
      exact absurd (Es256Key.keyOps ⟨k, e⟩) (by simp only [not_or]; exact ⟨hn, hv⟩)
  counter := fun k => k.common.alg.all (· == Alg.es256.label)
  rejects := by
    intro h
    have := h (keyWith none [KeyOp.sign]) (by decide) (by decide)
    revert this
    decide

instance : BEq (Except Cose.Error P256Key) where
  beq a b := match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

/-- Did the reader fail with exactly `e`? -/
def failsWith {α : Type} (r : Except Cose.Error α) (e : Cose.Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- The map of WebAuthn's key with one entry changed or added. -/
def tweak (f : List (Value × Value) → List (Value × Value)) : Value := .map (f webauthnEntries)

def set (l : Value) (v : Value) (kvs : List (Value × Value)) : List (Value × Value) :=
  kvs.map fun kv => if kv.1 == l then (l, v) else kv

/-- WebAuthn's key through the compiled readers. -/
def webauthn : CheckM Unit := do
  match decodeCtap2 webauthnBytes with
  | .ok k =>
    check "WebAuthn's ES256 key: decodeCtap2 reads it" true
    check "  its coordinates are the bytes sent" (k.x.1 == ex && k.y.1 == ey)
    check "  alg is ES256 (-7)" (k.common.alg == some Alg.es256.label)
    check "  re-encoded byte for byte (encode is CTAP2's encoding)" (k.encode == webauthnBytes)
    check "  admitted for ES256 verification" (Es256Key.ofKey k).isOk
  | .error _ => failWith "WebAuthn's ES256 key: decodeCtap2 reads it" "refused"
  check "decodeDet reads it too (CTAP2 = bytewise order on integer labels)" (decodeDet webauthnBytes).isOk
  check "decode reads it too" (decode webauthnBytes).isOk
  -- the same key, entries in another order
  let shuffled := [0xa5, 0x20, 0x01, 0x01, 0x02, 0x03, 0x26, 0x21, 0x58, 0x20] ++ ex ++
    [0x22, 0x58, 0x20] ++ ey
  check "entries out of canonical order: decodeCtap2 refuses (CBOR notDeterministic)"
    (failsWith (decodeCtap2 shuffled) (.cbor .notDeterministic))
  check "…decode reads it, as the same key"
    (match decode shuffled, decode webauthnBytes with | .ok a, .ok b => a == b | _, _ => false)

/-- Every refusal, by the error it gives. -/
def refusals : CheckM Unit := do
  let cases : List (String × Value × Cose.Error) :=
    [ ("x of 31 bytes", tweak (set (.nint 1) (.bytes ex.tail)), .coordinate xL 31),
      ("x of 33 bytes", tweak (set (.nint 1) (.bytes (0 :: ex))), .coordinate xL 33),
      ("y of 0 bytes", tweak (set (.nint 2) (.bytes [])), .coordinate yL 0),
      ("y compressed (true)", tweak (set (.nint 2) .true_), .compressedPoint),
      ("x a boolean", tweak (set (.nint 1) .false_), .badValue xL),
      ("unknown label 100", tweak (· ++ [(.uint 100, .uint 0)]), .unknownLabel (.uint 100)),
      ("unknown label -5", tweak (· ++ [(.nint 4, .bytes [])]), .unknownLabel (.nint 4)),
      ("text label \"x\"", tweak (· ++ [(.text [120], .uint 0)]), .unknownLabel (.text [120])),
      ("private key d (-4)", tweak (· ++ [(.nint 3, .bytes ex)]), .privateKey),
      ("a float as a label (§1.5)", tweak (· ++ [(.float 0, .uint 0)]), .badLabel (.float 0)),
      ("label 1 twice (§9)", tweak (· ++ [(.uint 1, .uint 2)]), .duplicateLabel),
      ("kty OKP (1)", tweak (set (.uint 1) (.uint 1)), .keyType (.uint 1)),
      ("kty RSA (3)", tweak (set (.uint 1) (.uint 3)), .keyType (.uint 3)),
      ("kty as text", tweak (set (.uint 1) (.text [69, 67, 50])), .keyType (.text [69, 67, 50])),
      ("crv P-384 (2)", tweak (set (.nint 0) (.uint 2)), .curve (.uint 2)),
      ("no kty", tweak (·.filter (·.1 != .uint 1)), .missing ktyL),
      ("no crv", tweak (·.filter (·.1 != .nint 0)), .missing crvL),
      ("no y", tweak (·.filter (·.1 != .nint 2)), .missing yL),
      ("key_ops empty", tweak (· ++ [(.uint 4, .array [])]), .emptyKeyOps),
      ("key_ops not an array", tweak (· ++ [(.uint 4, .uint 2)]), .badValue keyOpsL),
      ("kid not a byte string", tweak (· ++ [(.uint 2, .text [49])]), .badValue kidL),
      ("alg a byte string", tweak (set (.uint 3) (.bytes [])), .badValue algL),
      ("not a map", .array [], .notAMap) ]
  for (name, v, e) in cases do
    check s!"refused: {name}" (failsWith (ofValue v) e)
  -- through bytes: a duplicate label is invalid CBOR before it is a COSE error
  check "duplicate label in bytes: refused as invalid CBOR (RFC 8949 §5.6)"
    (failsWith (decode [0xa2, 0x01, 0x02, 0x01, 0x02]) (.cbor .invalid))
  check "1 MB of nested maps: refused at CTAP2's depth"
    (failsWith (decodeCtap2 (List.replicate 1000000 (0xa1 : UInt8))) (.cbor .tooDeep))
  -- admission
  check "alg EdDSA (-8): read, not admitted for ES256"
    (match Es256Key.ofKey (keyWith (some Alg.edDSA.label) []) with
     | .error (.algMismatch a) => a == Alg.edDSA.label | _ => false)
  check "key_ops [sign]: not admitted for verification"
    (match Es256Key.ofKey (keyWith none [KeyOp.sign]) with
     | .error .keyOpsWithoutVerify => true | _ => false)
  check "key_ops [sign, verify], no alg: admitted"
    (Es256Key.ofKey (keyWith none [KeyOp.sign, KeyOp.verify])).isOk
  check "alg as text: read, not admitted"
    ((ofValue (tweak (set (.uint 3) (.text [69, 83])))).isOk &&
      (match keyWith? (some (.text [69, 83])) [] with
       | some k => !(Es256Key.ofKey k).isOk | none => false))
  -- what no decoder returns and no encoder can write back
  check "alg as text of invalid UTF-8 (0xc0ae): refused (Label.wf)"
    (failsWith (ofValue (tweak (set (.uint 3) (.text [0xc0, 0xae])))) (.badValue algL))
  check "alg 2^64: refused (Label.wf; the old encoder wrote it as 0)"
    (failsWith (ofValue (tweak (set (.uint 3) (.uint (2 ^ 64))))) (.badValue algL))
  check "key_ops holding -2^64 - 1: refused (Label.wf)"
    (failsWith (ofValue (tweak (· ++ [(.uint 4, .array [.nint (2 ^ 64)])]))) (.badValue keyOpsL))
  check "a key with alg 2^64 cannot be built (P256Key.mk?)"
    (keyWith? (some (.int (2 ^ 64))) []).isNone

/-- A key with every common parameter, a text `alg` and `key_ops` entry, a
300-byte Base IV (a two-byte length head), and a coordinate of zero bytes. -/
def bigKey? : Option P256Key :=
  P256Key.mk? { kid := some [1, 2, 3], alg := some (.text [69, 83, 50, 53, 54]),
                keyOps := [KeyOp.verify, .text [118]], baseIV := some (List.replicate 300 7) }
    ⟨ex, rfl⟩ ⟨List.replicate 32 0, rfl⟩

/-- Round trips, compiled, over keys with every common parameter. -/
def roundTrips : CheckM Unit := do
  let some bigKey := bigKey? | failWith "bigKey is a key CBOR can carry" "P256Key.mk? refused it"
  let keys : List P256Key :=
    [ keyWith none [], keyWith (some Alg.es256.label) [], keyWith none [KeyOp.verify],
      bigKey ]
  for k in keys do
    check s!"round trip ({k.encode.length} bytes): decodeCtap2, decodeDet, decode"
      (decodeCtap2 k.encode == .ok k && decodeDet k.encode == .ok k && decode k.encode == .ok k)
  check "a coordinate of 32 zero bytes is kept as 32 zero bytes (no integer re-encoding)"
    (match decodeCtap2 bigKey.encode with
     | .ok k => k.y.1 == List.replicate 32 0 | _ => false)

end CoseTest

open CoseTest in
public def main : IO UInt32 := do
  match ← selfCheck with
  | .error e => IO.eprintln e; return 2
  | .ok () => pure ()
  let mut st : State := {}
  st := st.add (← suite "WebAuthn's ES256 key, compiled" webauthn)
  st := st.add (← suite "refusals" refusals)
  st := st.add (← suite "round trips, compiled" roundTrips)
  report "cosetest" st
