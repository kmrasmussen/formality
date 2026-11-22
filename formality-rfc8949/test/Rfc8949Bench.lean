-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8949

/-!
# `rfc8949bench` — the List reference against the ByteArray path, measured

Not run by CI (a timing is not a check). Three workloads, each at an
encoded size of about 1 KiB, 64 KiB and 1 MiB:

* **body** — one byte string, the shape of a request or response body crossing
  a typed codec boundary — the workload that motivated the ByteArray path:
  through the List reference, a 1 MiB body took 141–191 ms;
* **uints** — an array of small unsigned integers, all head and no payload;
* **records** — an array of two-entry maps (`{"id": n, "name": "item-n"}`),
  text keys sorted by the deterministic encoder.

For each: the deterministic encoding of a `Value` to a `ByteArray`, and the
deterministic decoding of that `ByteArray` back, both through the List
reference (`EncodableValue.encodeDet`, `decodeDet` over `b.data.toList`, written out
here so no `@[csimp]` replaces them) and through the ByteArray entry points
(`EncodableValue.encodeDetBytes`, `decodeDetBytes`). Median of 7 trials, each trial
enough repetitions to reach milliseconds.
-/

open Rfc8949

def body (n : Nat) : Value := .bytes (List.replicate n 0xab)

def uints (n : Nat) : Value := .array ((List.range (n / 3)).map fun i => .uint (i % 65536))

def records (n : Nat) : Value :=
  .array ((List.range (n / 20)).map fun i =>
    .map [(.text "name".toUTF8.data.toList, .text s!"item-{i}".toUTF8.data.toList),
          (.text "id".toUTF8.data.toList, .uint i)])

/-- The reference encoder, as a client's CBOR encoding was written before the
ByteArray path existed. -/
def refEncode (v : EncodableValue) : ByteArray := ⟨v.encodeDet.toArray⟩

/-- The reference decoder, likewise. -/
def refDecode (b : ByteArray) : Bool := (decodeDet 64 b.data.toList).isOk

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

/-- `v`, unless `i` is a number no loop reaches: an input the compiler cannot
float out of a timing loop as a closed term. -/
@[noinline] def pick (i : Nat) (v : EncodableValue) : EncodableValue :=
  if i == 1000000007 then ⟨.uint 0, by decide⟩ else v

/-- Likewise for bytes. -/
@[noinline] def pickB (i : Nat) (b : ByteArray) : ByteArray := if i == 1000000007 then .empty else b

/-- Nanoseconds per call, median of 7 trials of `reps` calls. -/
def timeNs (reps : Nat) (f : Nat → Bool) : IO (Nat × Bool) := do
  let mut ts := #[]
  let mut ok := true
  for _ in [0:7] do
    let t0 ← IO.monoNanosNow
    for i in [0:reps] do ok := ok && f i
    let t1 ← IO.monoNanosNow
    ts := ts.push ((t1 - t0) / reps)
  return (median ts, ok)

def fmt (ns : Nat) : String :=
  if ns ≥ 1000000 then s!"{ns / 1000000}.{(ns / 100000) % 10} ms"
  else if ns ≥ 1000 then s!"{ns / 1000}.{(ns / 100) % 10} µs"
  else s!"{ns} ns"

def row (name : String) (v : Value) (reps : Nat) : IO Unit := do
  let some v := v.toEncodable? | throw <| IO.userError s!"{name}: not encodable"
  let enc := refEncode v
  let fast := EncodableValue.encodeDetBytes v
  unless enc.data == fast.data do throw <| IO.userError s!"{name}: the two encoders disagree"
  let (re, ok1) ← timeNs reps fun i => (refEncode (pick i v)).size > 0
  let (fe, ok2) ← timeNs reps fun i => (EncodableValue.encodeDetBytes (pick i v)).size > 0
  let (rd, ok3) ← timeNs reps fun i => refDecode (pickB i enc)
  let (fd, ok4) ← timeNs reps fun i => (decodeDetBytes 64 (pickB i enc)).isOk
  unless ok1 && ok2 && ok3 && ok4 do throw <| IO.userError s!"{name}: a run failed"
  IO.println s!"| {name} | {enc.size} | {fmt re} | {fmt fe} | {fmt rd} | {fmt fd} | {fmt (re + rd)} | {fmt (fe + fd)} |"

/-- A typed codec's byte-string round trip, end to end, through the List
reference: a `ByteArray` body into a `Value`, encoded, decoded, and back to a
`ByteArray` — the path measured at 141–191 ms for 1 MiB. -/
def codecRef (b : ByteArray) : Option Nat :=
  match (Value.bytes b.data.toList).toEncodable? with
  | none => none
  | some v =>
    match decodeDet 64 (refEncode v).data.toList with
    | .ok x => match x.value with | .bytes l => some l.toArray.size | _ => none
    | .error _ => none

def codecFast (b : ByteArray) : Option Nat :=
  match (Value.bytes b.data.toList).encodeDetBytes? with
  | none => none
  | some e =>
    match decodeDetBytes 64 e with
    | .ok x => match x.value with | .bytes l => some l.toArray.size | _ => none
    | .error _ => none

def codecRow (size reps : Nat) : IO Unit := do
  let body := ByteArray.mk (Array.replicate size 0xab)
  let (r, ok1) ← timeNs reps fun i => (codecRef (pickB i body)) == some size
  let (f, ok2) ← timeNs reps fun i => (codecFast (pickB i body)) == some size
  unless ok1 && ok2 do throw <| IO.userError "codec round trip failed"
  IO.println s!"| {size / 1024} KiB | {fmt r} | {fmt f} |"

/-- One cold call, as `steptest` measures it: the first megabyte-sized
allocation of a fresh process, page faults included. -/
def cold (which : String) : IO Unit := do
  let body := ByteArray.mk (Array.replicate (1 <<< 20) 0xab)
  let t0 ← IO.monoNanosNow
  let r := if which == "list" then codecRef body else codecFast body
  let t1 ← IO.monoNanosNow
  IO.println s!"cold Codec.bytes round trip, 1 MiB, {which}: {fmt (t1 - t0)} ({r})"

def main (args : List String) : IO Unit := do
  if let [which] := args then cold which; return
  -- A run-time value, so no workload is a closed term the compiler can hoist.
  let t ← IO.monoNanosNow
  let k := if t == 0 then 1 else 1024
  IO.println "| workload | bytes | encode (List) | encode (ByteArray) | decode (List) | decode (ByteArray) | round trip (List) | round trip (ByteArray) |"
  IO.println "|---|---|---|---|---|---|---|---|"
  for (size, reps) in [(k, 2000), (64 * k, 30), (1024 * k, 3)] do
    row s!"body {size / 1024} KiB" (body size) reps
    row s!"uints {size / 1024} KiB" (uints size) reps
    row s!"records {size / 1024} KiB" (records size) reps
  IO.println ""
  IO.println "| Codec.bytes round trip | List | ByteArray |"
  IO.println "|---|---|---|"
  for (size, reps) in [(k, 2000), (64 * k, 30), (1024 * k, 3)] do
    codecRow size reps
