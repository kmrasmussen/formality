-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Effects.Slots
import Effects.Declared
import Check

/-!
# `steptest` — the program-as-data boundary, compiled

The guarantees are theorems (`Effects.Step`, `Effects.Boundary`,
`Effects.Slots`, `Effects.Declared`). This suite adds what a theorem cannot
say about compiled code:

* **the wire against the standard**: the codecs' bytes against RFC 8949
  Appendix A, so a host's off-the-shelf CBOR decoder reads what this side
  writes (the theorems are about this side's own decoder only);
* **hostile bytes**: a megabyte of nesting, a lying length, trailing bytes,
  non-deterministic spellings, invalid UTF-8 — refused, promptly, without a
  stack overflow;
* **200 programs in flight** in one slot table, resumed in a pseudo-random
  interleaving by the reference host, each ending exactly where driving it
  alone ends; slots freed and reused, and the stale handles inert;
* **one program, two hosts**: a program over a declared primitive, run by
  the native interpreter with a `Registration` bound (`Program.toExtend`) and
  across the byte boundary by the reference host, with the same result;
* **negative controls**: the earlier experiment's index-only table, run,
  delivers a late
  answer to the wrong request (the `Slots.stale` counter, seen to fail live);
  a host that answers with the wrong type faults instead of continuing;
* **cost**: microseconds per crossing, and the time to move a 1 MiB body
  through the codec — printed, not asserted (a timing threshold in a gate is a
  flaky gate).

The executable is declared slim in the gate (`formality-effects/gate.json`):
every module it reaches is Lean-free at run time, and the library modules say so
themselves (`#lean_free_at_runtime`).
-/

open Effects Check

namespace StepTest

/-! ## A signature for the tests -/

inductive DemoOp where
  | now
  | random (n : UInt32)
  | log (msg : String)
  | echo (b : ByteArray)

inductive DemoKind where
  | clock | entropy | log | echo
  deriving DecidableEq

def DemoOp.Ret : DemoOp → Type
  | .now => UInt64
  | .random _ => ByteArray
  | .log _ => Unit
  | .echo _ => ByteArray

def DemoOp.kind : DemoOp → DemoKind
  | .now => .clock
  | .random _ => .entropy
  | .log _ => .log
  | .echo _ => .echo

def demo : Sig where
  Op := DemoOp
  Ret := DemoOp.Ret
  Kind := DemoKind
  kind := DemoOp.kind
  kinds := [.clock, .entropy, .log, .echo]
  mem_kinds k := by cases k <;> simp

/-- The fields of each operation, by constructor index. -/
def DemoField : Fin 4 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => UInt32
  | ⟨2, _⟩ => String
  | ⟨3, _⟩ => ByteArray

def fieldCodec : (i : Fin 4) → Codec (DemoField i)
  | ⟨0, _⟩ => Codec.unit
  | ⟨1, _⟩ => Codec.uint32
  | ⟨2, _⟩ => Codec.string
  | ⟨3, _⟩ => Codec.bytes

def DemoOp.toSigma : DemoOp → (i : Fin 4) × DemoField i
  | .now => ⟨0, ()⟩
  | .random n => ⟨1, (n : UInt32)⟩
  | .log m => ⟨2, (m : String)⟩
  | .echo b => ⟨3, (b : ByteArray)⟩

def DemoOp.ofSigma : (i : Fin 4) × DemoField i → DemoOp
  | ⟨⟨0, _⟩, _⟩ => .now
  | ⟨⟨1, _⟩, n⟩ => .random n
  | ⟨⟨2, _⟩, m⟩ => .log m
  | ⟨⟨3, _⟩, b⟩ => .echo b

/-- An operation is `[constructor, fields]`. -/
def opCodec : Codec DemoOp :=
  (Codec.tagged fieldCodec).iso DemoOp.ofSigma DemoOp.toSigma
    (fun s => match s with
      | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl | ⟨⟨2, _⟩, _⟩ => rfl | ⟨⟨3, _⟩, _⟩ => rfl)
    (fun o => by cases o <;> rfl)

def retCodec : (o : DemoOp) → Codec o.Ret
  | .now => Codec.uint64
  | .random _ => Codec.bytes
  | .log _ => Codec.unit
  | .echo _ => Codec.bytes

instance : Sig.Wire demo where
  op := opCodec
  ret := retCodec

/-- A host's answers, pure: a fixed clock, deterministic "entropy", echo. -/
def answer : (o : demo.Op) → demo.Ret o
  | .now => (1762905600 : UInt64)
  | .random n => ⟨Array.replicate n.toNat (UInt8.ofNat (n.toNat % 251))⟩
  | .log _ => ()
  | .echo b => b

/-- Perform an operation of `demo`; every kind is permitted. -/
def ask (o : DemoOp) : Program demo demo.every o.Ret := Program.perform (σ := demo) o (demo.mem_kinds _)

/-- Request `i`: a few operations, depending on `i`, and a result that reads
every answer. -/
def prog (i : Nat) : Program demo demo.every String := do
  let t : UInt64 ← ask .now
  let mut acc := s!"{i}@{t}"
  for j in [0:i % 5 + 1] do
    let r : ByteArray ← ask (.random (UInt32.ofNat (i + j)))
    let e : ByteArray ← ask (.echo r)
    acc := acc ++ s!":{e.size}"
  let _ ← ask (.log acc)
  pure acc

def expected (i : Nat) : String := Id.run ((prog i).interp (m := Id) answer)

def hex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 :=
    if c.isDigit then (c.toNat - '0'.toNat).toUInt8 else (c.toNat - 'a'.toNat + 10).toUInt8
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for k in [0:cs.size / 2] do
    out := out.push (digit cs[2 * k]! * 16 + digit cs[2 * k + 1]!)
  pure out

def toHex (b : ByteArray) : String :=
  b.foldl (init := "") fun acc x =>
    let d (n : UInt8) : Char := if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
    acc.push (d (x / 16)) |>.push (d (x % 16))

/-! ## The wire against RFC 8949 Appendix A -/

def appendixA : CheckM Unit := do
  checkEq "uint64 0" (toHex (Codec.uint64.encode 0)) "00"
  checkEq "uint64 23" (toHex (Codec.uint64.encode 23)) "17"
  checkEq "uint64 24" (toHex (Codec.uint64.encode 24)) "1818"
  checkEq "uint64 1000000" (toHex (Codec.uint64.encode 1000000)) "1a000f4240"
  checkEq "uint64 2^64-1" (toHex (Codec.uint64.encode 18446744073709551615)) "1bffffffffffffffff"
  checkEq "false" (toHex (Codec.bool.encode false)) "f4"
  checkEq "true" (toHex (Codec.bool.encode true)) "f5"
  checkEq "unit is null" (toHex (Codec.unit.encode ())) "f6"
  checkEq "text IETF" (toHex (Codec.string.encode "IETF")) "6449455446"
  checkEq "text empty" (toHex (Codec.string.encode "")) "60"
  checkEq "text ü" (toHex (Codec.string.encode "ü")) "62c3bc"
  checkEq "bytes 01020304" (toHex (Codec.bytes.encode (hex "01020304"))) "4401020304"
  checkEq "array [1,2,3]" (toHex ((Codec.list Codec.uint64).encode [1, 2, 3])) "83010203"
  -- A pair is a two-element array, so `(1, ([2,3], [4,5]))` nests one deeper
  -- than Appendix A's three-element `[1, [2, 3], [4, 5]]`.
  checkEq "pair (1, ([2,3],[4,5]))"
    (toHex ((Codec.uint64.prod ((Codec.list Codec.uint64).prod (Codec.list Codec.uint64))).encode
      (1, [2, 3], [4, 5])))
    "820182820203820405"
  -- And back.
  checkEq "decode 1000000" (Codec.uint64.decode (hex "1a000f4240")) (some 1000000)
  checkEq "decode IETF" (Codec.string.decode (hex "6449455446")) (some "IETF")
  checkEq "decode (1, ([2,3],[4,5]))"
    ((Codec.uint64.prod ((Codec.list Codec.uint64).prod (Codec.list Codec.uint64))).decode
      (hex "820182820203820405"))
    (some (1, [2, 3], [4, 5]))
  checkEq "Appendix A's three-element array is not a pair"
    ((Codec.uint64.prod ((Codec.list Codec.uint64).prod (Codec.list Codec.uint64))).decode
      (hex "8301820203820405"))
    none
  -- Beyond 64 bits, §3.4.3 bignums (Appendix A's own vectors), and the
  -- 64-bit boundaries on either side in major types 0 and 1.
  checkEq "nat 2^64-1 is major type 0" (toHex (Codec.nat.encode 18446744073709551615)) "1bffffffffffffffff"
  checkEq "nat 2^64 is a tag-2 bignum" (toHex (Codec.nat.encode 18446744073709551616)) "c249010000000000000000"
  checkEq "int -2^64 is major type 1" (toHex (Codec.int.encode (-18446744073709551616))) "3bffffffffffffffff"
  checkEq "int -2^64-1 is a tag-3 bignum" (toHex (Codec.int.encode (-18446744073709551617))) "c349010000000000000000"
  checkEq "decode 2^64" (Codec.nat.decode (hex "c249010000000000000000")) (some 18446744073709551616)
  checkEq "decode -2^64-1" (Codec.int.decode (hex "c349010000000000000000")) (some (-18446744073709551617))
  for k in [64, 65, 100, 1000, 8000] do
    checkEq s!"nat 2^{k} round trip" (Codec.nat.decode (Codec.nat.encode (2 ^ k))) (some (2 ^ k))
    checkEq s!"int -2^{k}-1 round trip" (Codec.int.decode (Codec.int.encode (-2 ^ k - 1))) (some (-2 ^ k - 1))
  -- An operation, as a host reads it: `[constructor, fields]`.
  checkEq "op now" (toHex (opCodec.encode .now)) "8200f6"
  checkEq "op random 16" (toHex (opCodec.encode (.random 16))) "820110"
  checkEq "op log \"hi\"" (toHex (opCodec.encode (.log "hi"))) "8202626869"

def refusals : CheckM Unit := do
  -- §4.2.1: 23 has one spelling.
  checkEq "non-shortest 23 refused" (Codec.uint64.decode (hex "1817")) none
  checkEq "trailing byte refused" (Codec.uint64.decode (hex "1700")) none
  checkEq "empty input refused" (Codec.uint64.decode .empty) none
  checkEq "indefinite array refused" ((Codec.list Codec.uint64).decode (hex "9f0102ff")) none
  checkEq "2^32 is not a UInt32" (Codec.uint32.decode (hex "1b0000000100000000")) none
  checkEq "invalid UTF-8 refused" (Codec.string.decode (hex "62c328")) none
  -- §3.4.3's preferred serialization is the only one read.
  checkEq "a bignum for 2^56 (fits major type 0) refused" (Codec.nat.decode (hex "c2480100000000000000")) none
  -- §3.4.3: "Decoders that understand these tags MUST be able to decode
  -- bignums that do have leading zeroes" (accepted).
  checkEq "a bignum with a leading zero is read (§3.4.3)" (Codec.nat.decode (hex "c24a00010000000000000000")) (some 18446744073709551616)
  checkEq "…inside an array too" ((Codec.list Codec.nat).decode (hex "81c24a00010000000000000000")) (some [18446744073709551616])
  checkEq "a leading-zero bignum for an integer that fits is still refused" (Codec.nat.decode (hex "c24900ffffffffffffffff")) none
  checkEq "a tag-3 bignum is not a nat" (Codec.nat.decode (hex "c349010000000000000000")) none
  checkEq "a tag-2 bignum is not a UInt64" (Codec.uint64.decode (hex "c249010000000000000000")) none
  checkEq "byte string is not text" (Codec.string.decode (hex "4449455446")) none
  checkEq "length past the end refused" (Codec.bytes.decode (hex "5affffffff00")) none
  checkEq "unknown constructor refused" (opCodec.decode (hex "8204f6")).isNone true
  checkEq "constructor with wrong field refused" (opCodec.decode (hex "820160")).isNone true
  -- A megabyte of nesting: refused at the codec's depth, not recursed into.
  let deep := (ByteArray.mk (Array.replicate 1000000 0x81)).push 0
  let t0 ← IO.monoNanosNow
  checkEq "1 MiB of nesting refused" ((Codec.list Codec.uint64).decode deep) none
  let t1 ← IO.monoNanosNow
  check "nesting refused promptly (< 5 s)" (t1 - t0 < 5000000000) s!"{(t1 - t0) / 1000000} ms"

/-! ## One program across the boundary -/

def boundary : CheckM Unit := do
  for i in [0:12] do
    let p := prog i
    checkEq s!"driveWire = interp, program {i}"
      (match p.toStep.driveWire (Step.refHost answer) with
        | .ok s => s | .error _ => "fault") (expected i)
    checkEq s!"traceWire = trace, program {i}"
      ((p.toStep.traceWire (Step.refHost answer)).length) ((p.trace answer).length)
  -- A host whose clock answer is a byte string, not an integer: a fault, with
  -- the request it could not answer, never a value.
  let wrongType (q : ByteArray) : ByteArray :=
    if q == Step.encodeOp (σ := demo) .now then Codec.bytes.encode (hex "00") else Step.refHost answer q
  match (prog 3).toStep.driveWire wrongType with
  | .ok _ => failWith "wrong-type answer must fault" "it produced a value"
  | .error f =>
    checkEq "fault names the request" (toHex f.request) (toHex (Step.encodeOp (σ := demo) .now))
    checkEq "fault carries the reply" (toHex f.answer) "4100"
  -- `request` is the host's view: `none` exactly when finished.
  checkEq "finished step has no request" ((Step.done (σ := demo) "x").request).isNone true
  -- A stateful host, in `StateM`: the clock advances per reading. Driving
  -- over the wire equals interpreting (`interpWire_of_serves`), compiled.
  let tick : (o : demo.Op) → StateM UInt64 (demo.Ret o) := fun o =>
    match o with
    | .now => do let t ← get; set (t + 1); pure t
    | o => pure (answer o)
  let hostM : ByteArray → StateM UInt64 ByteArray := Step.refHostM tick
  let viaWire := ((prog 4).toStep.interpWire hostM).run.run 100
  let direct := ((prog 4).interp tick).run 100
  checkEq "stateful host: same result"
    (match viaWire.1 with | .ok s => s | .error _ => "fault") direct.1
  checkEq "stateful host: same final state" viaWire.2 direct.2

/-! ## Two hundred in flight -/

/-- A small deterministic generator, for the interleaving. -/
def lcg (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def runInterleaved (n : Nat) (seed : UInt64) :
    Slots (Run demo String) × Array Handle × Nat := Id.run do
  let mut t : Slots (Run demo String) := .empty
  let mut hs : Array Handle := #[]
  for i in [0:n] do
    let (h, t') := t.start (prog i).toStep
    t := t'
    hs := hs.push h
  let mut pending := hs
  let mut rng := seed
  let mut crossings := 0
  -- Every iteration either resumes a pending slot or retires one, so
  -- `pending.size + remaining operations` falls; the bound is generous.
  for _ in [0:n * 100] do
    if pending.isEmpty then break
    rng := lcg rng
    let j := (rng >>> 33).toNat % pending.size
    let h := pending[j]!
    match t.get h with
    | some (.ok s) =>
      match s.request with
      | some q =>
        t := t.resume h (Step.refHost answer q)
        crossings := crossings + 1
      | none => pending := pending.eraseIdx! j
    | _ => pending := pending.eraseIdx! j
  pure (t, hs, crossings)

def resultOf (t : Slots (Run demo String)) (h : Handle) : String :=
  match t.get h with
  | some (.ok (.done s)) => s
  | some (.ok (.ask _ _)) => "still asking"
  | some (.error _) => "fault"
  | none => "no slot"

def concurrency : CheckM Unit := do
  let (t, hs, crossings) := runInterleaved 200 0x5eed
  let mut ok := 0
  for i in [0:hs.size] do
    if resultOf t hs[i]! == expected i then ok := ok + 1
    else failWith s!"slot {i}" s!"got {resultOf t hs[i]!}, expected {expected i}"
  checkEq "200 interleaved programs, each its sequential result" ok 200
  check "the interleaving crossed many times" (crossings > 1000) s!"{crossings} crossings"
  -- A second seed: a different interleaving, the same results.
  let (t2, hs2, _) := runInterleaved 200 0xfeed
  check "another interleaving, the same results"
    ((List.range 200).all fun i => resultOf t2 hs2[i]! == resultOf t hs[i]!)
  -- Free every even slot, start fresh programs: they reuse the freed cells.
  let mut t3 := t
  for i in [0:200:2] do t3 := t3.free hs[i]!
  let mut fresh : Array Handle := #[]
  for i in [0:100] do
    let (h, t') := t3.start (prog (1000 + i)).toStep
    t3 := t'
    fresh := fresh.push h
  checkEq "freed cells are reused" (fresh.all fun h => h.index < 200) true
  checkEq "stale handles name nothing" ((List.range 100).all fun i => (t3.get hs[2 * i]!).isNone) true
  -- A late answer on a stale handle changes nothing anywhere.
  let late := t3.resume hs[0]! (Codec.uint64.encode 7)
  checkEq "late answer on a stale handle is inert"
    ((fresh.toList ++ hs.toList).all fun h => resultOf late h == resultOf t3 h) true
  checkEq "odd slots untouched by all of it"
    ((List.range 100).all fun i => resultOf t3 hs[2 * i + 1]! == expected (2 * i + 1)) true

/-- **Negative control**: the earlier experiment's index-only table, run. A
late answer
meant for a finished request reaches the request now in its cell. -/
def indexOnlyControl : CheckM Unit := do
  let T := Slots.indexOnly (Run demo String)
  let s₀ : Slots (Run demo String) := .empty
  let r₁ : Nat × Slots (Run demo String) := T.alloc s₀ (.ok (prog 1).toStep)
  let a : Nat := r₁.1
  let s₂ : Slots (Run demo String) := T.free r₁.2 a
  let r₃ : Nat × Slots (Run demo String) := T.alloc s₂ (.ok (prog 2).toStep)
  let b : Nat := r₃.1
  let s₃ := r₃.2
  checkEq "index-only: the new request got the old cell" (a == b) true
  checkEq "index-only: the old id names the NEW request (the defect)" (T.get s₃ a).isSome true
  -- The same sequence on the generation table.
  let (h, t₁) := (Slots.empty : Slots (Run demo String)).start (prog 1).toStep
  let (h', t₃) := (t₁.free h).start (prog 2).toStep
  checkEq "generations: same cell" (h.index == h'.index) true
  checkEq "generations: the old handle names nothing" (t₃.get h).isNone true

/-! ## One program, two hosts -/

inductive CounterOp where
  | peek
  | bump

def counter : Primitive where
  Op := CounterOp
  Ret _ := Nat
  kind
    | .peek => ⟨.net, .observe⟩
    | .bump => ⟨.net, .mutate⟩
  inert
    | .peek => True
    | .bump => False
  admissible o h := by
    cases o with
    | peek => trivial
    | bump => exact absurd rfl h
  nonempty _ := ⟨0⟩

def counterOpCodec : Codec CounterOp :=
  Codec.bool.iso (fun b => if b then .bump else .peek) (fun | .peek => false | .bump => true)
    (fun b => by cases b <;> rfl) (fun o => by cases o <;> rfl)

def catalog : Catalog where
  entries := [⟨counter, ⟨"counter", counterOpCodec, fun _ => Codec.nat⟩⟩]
  distinct := by simp

abbrev demoC : Sig := demo.declare catalog

def counterIdx : Fin catalog.size := ⟨0, by decide⟩

/-- Read the clock, bump the peer's counter twice, peek. -/
def twoHostProg : Program demoC demoC.every (UInt64 × Nat) := do
  let t : UInt64 ← Program.perform (σ := demoC) (.base .now) (demoC.mem_kinds _)
  let _ ← Program.perform (σ := demoC) (.prim counterIdx .bump) (demoC.mem_kinds _)
  let _ ← Program.perform (σ := demoC) (.prim counterIdx .bump) (demoC.mem_kinds _)
  let n : Nat ← Program.perform (σ := demoC) (.prim counterIdx .peek) (demoC.mem_kinds _)
  pure (t, n)

def twoHosts : CheckM Unit := do
  -- Native: a `Registration` over an `IO.Ref`, bound with `toExtend`, run by
  -- the ordinary `Sig.extend` interpreter.
  let cell ← IO.mkRef (40 : Nat)
  let live : Registration counter := Registration.register counter fun
    | .peek => cell.get
    | .bump => do cell.modify (· + 1); cell.get
  let natives : catalog.Natives := fun i => match i with | ⟨0, _⟩ => live
  let handleExt : (o : demo.extend.Op) → IO (demo.extend.Ret o) := fun o =>
    match o with
    | .base o => pure (answer o)
    | .registered _ r o => r.run o
  let native ← (twoHostProg.toExtend natives).interp handleExt
  -- Worker: across the byte boundary, the host a function of its state.
  let workerAnswer : (o : demoC.Op) → StateM Nat (demoC.Ret o) := fun o =>
    match o with
    | .base o => pure (answer o)
    | .prim ⟨0, _⟩ .peek => get
    | .prim ⟨0, _⟩ .bump => do modify (· + 1); get
  let (r, _) := (twoHostProg.toStep.interpWire (Step.refHostM workerAnswer)).run.run 40
  match r with
  | .ok worker => checkEq "native and Worker agree" (toString worker) (toString native)
  | .error _ => failWith "worker host faulted" ""
  checkEq "native result" (toString native) "(1762905600, 42)"
  -- What the Worker host sees for a declared operation: `[1, name, op]`.
  checkEq "declared op on the wire" (toHex (Step.encodeOp (σ := demoC) (.prim counterIdx .bump)))
    "830167636f756e746572f5"

/-! ## Cost -/

def loopProg (n : Nat) : Program demo demo.every UInt64 := do
  let mut s : UInt64 := 0
  for _ in [0:n] do
    let t : UInt64 ← ask .now
    s := s + t
  pure s

def cost : CheckM Unit := do
  let n := 100000
  let (h, t) := (Slots.empty : Slots (Run demo UInt64)).start (loopProg n).toStep
  let t0 ← IO.monoNanosNow
  let mut tbl := t
  let mut k := 0
  for _ in [0:n + 1] do
    match tbl.get h with
    | some (.ok s) =>
      match s.request with
      | some q => tbl := tbl.resume h (Step.refHost answer q); k := k + 1
      | none => break
    | _ => break
  let t1 ← IO.monoNanosNow
  checkEq "100000 crossings completed" k n
  checkEq "and computed the sum"
    (match tbl.get h with | some (.ok (.done s)) => s | _ => 0) (UInt64.ofNat n * 1762905600)
  IO.println s!"  cost: {(t1 - t0) / n} ns per crossing (request, reference host, resume), native"
  let body := ByteArray.mk (Array.replicate (1 <<< 20) 0xab)
  let t2 ← IO.monoNanosNow
  let enc := Codec.bytes.encode body
  let back := Codec.bytes.decode enc
  let t3 ← IO.monoNanosNow
  checkEq "1 MiB body round trip" (back.map (·.size)) (some (1 <<< 20))
  IO.println s!"  cost: {(t3 - t2) / 1000000} ms to encode and decode a 1 MiB body"

end StepTest

open StepTest in
public def main : IO UInt32 :=
  Check.main "steptest"
    [ ("RFC 8949 Appendix A", appendixA)
    , ("refusals and hostile bytes", refusals)
    , ("one program across the boundary", boundary)
    , ("200 programs in flight", concurrency)
    , ("negative control: the index-only table", indexOnlyControl)
    , ("one program, two hosts", twoHosts)
    , ("cost", cost) ]
