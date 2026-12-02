-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Boundary
public import Effects.Bounded
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Bounded

public section

/-! **Exposed bodies**: `maxLine`, `Op.Ret`, `σ`, `OpField`, `opField`,
`Op.toSigma`, `Op.ofSigma`, `opCodec`, `retCodec`. A signature and its wire
format, which the totality proofs reduce (`decide` on `maxLine`). -/

/-!
# `EffectsExample.TotalWire` — a signature whose every message crosses, by type

Compile time over run time. A small host signature — a
clock, a log, a key-value read — whose payloads carry their bounds
(`Effects.Bounded`): a log line is `Text maxLine` (1024), a key `Text 256`, a
value `Bytes 65536`, the clock a `UInt64`. Its wire is a `Sig.TotalWire`, each
totality obligation one `by decide` on a literal bound, and so:

* driving a program across a reference host is the program's own `interp`,
  for **every** answer function — no `Fits` premise anywhere
  (`driveWire_any`);
* the module never sends the empty-bytes refusal (`Step.encodeOp_ne_empty`);
* where unbounded data enters — a line a caller formats, bytes read from
  outside — the entry point (`Bounded.ofString`, `ofByteArray`) returns the
  bounded value or a typed `Oversize`, and the program that logs is written
  over the bounded value (`logLine`). Building a line from bounded parts needs
  no check at all (`Text.append`, `greeting`).
-/

namespace EffectsExample.TotalWire

open Effects Effects.Bounded

/-- **The longest log line**, in bytes of UTF-8: the one place the bound is
chosen. -/
@[expose] def maxLine : Nat := 1024

/-- The operations. -/
inductive Op where
  /-- The clock, in Unix milliseconds. -/
  | now
  /-- One line to the operator's log. -/
  | log (line : Text maxLine)
  /-- The value stored under a key. -/
  | get (key : Text 256)

/-- What each answers. -/
@[expose] def Op.Ret : Op → Type
  | .now => UInt64
  | .log _ => Unit
  | .get _ => Bytes 65536

inductive Kind where
  | clock
  | log
  | store
  deriving DecidableEq

@[expose] def σ : Sig where
  Op := Op
  Ret := Op.Ret
  Kind := Kind
  kind | .now => .clock | .log _ => .log | .get _ => .store
  kinds := [.clock, .log, .store]
  mem_kinds k := by cases k <;> simp

/-- The fields of each operation, by constructor index. -/
@[expose] def OpField : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Text maxLine
  | ⟨2, _⟩ => Text 256

@[expose] def opField : (i : Fin 3) → Codec (OpField i)
  | ⟨0, _⟩ => Codec.unit
  | ⟨1, _⟩ => Codec.textLe maxLine
  | ⟨2, _⟩ => Codec.textLe 256

@[expose] def Op.toSigma : Op → (i : Fin 3) × OpField i
  | .now => ⟨0, ()⟩
  | .log l => ⟨1, (l : Text maxLine)⟩
  | .get k => ⟨2, (k : Text 256)⟩

@[expose] def Op.ofSigma : (i : Fin 3) × OpField i → Op
  | ⟨⟨0, _⟩, _⟩ => .now
  | ⟨⟨1, _⟩, l⟩ => .log l
  | ⟨⟨2, _⟩, k⟩ => .get k

@[expose] def opCodec : Codec Op :=
  (Codec.tagged opField).iso Op.ofSigma Op.toSigma
    (fun s => match s with | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl | ⟨⟨2, _⟩, _⟩ => rfl)
    (fun o => by cases o <;> rfl)

@[expose] def retCodec : (o : Op) → Codec o.Ret
  | .now => Codec.uint64
  | .log _ => Codec.unit
  | .get _ => Codec.bytesLe 65536

/-- **The wire, total**: every obligation is a bound on a literal. -/
instance wire : Sig.TotalWire σ where
  op := opCodec
  ret := retCodec
  op_total o := (Codec.iso_fits _ _ _ _ _ o).mpr <| Codec.tagged_total (by decide) (fun
    | ⟨0, _⟩ => Codec.unit_total
    | ⟨1, _⟩ => Codec.textLe_total (by decide)
    | ⟨2, _⟩ => Codec.textLe_total (by decide)) _
  ret_total
    | .now => Codec.uint64_total
    | .log _ => Codec.unit_total
    | .get _ => Codec.bytesLe_total (by decide)

/-! ## Programs over bounded payloads -/

/-- A line built from bounded parts: no check, the bound is the sum. -/
def greeting (name : Text 256) : Text maxLine :=
  Text.weaken (by decide) (Text.append (⟨"hello, ", by decide⟩ : Text 7) name)

/-- **The entry point**: a line a caller formatted from anything is bounded
here, once, or refused with its size — never sent oversized, never a late
fault. -/
def logLine (s : String) : Except Oversize (Program σ σ.every Unit) :=
  (ofString maxLine s).map fun l => Program.perform (σ := σ) (.log l) (σ.mem_kinds _)

/-- Read a key, and log what was read. -/
def readAndLog (k : Text 256) : Program σ σ.every Nat := do
  let v ← Program.perform (σ := σ) (.get k) (σ.mem_kinds _)
  Program.perform (σ := σ) (.log (greeting k)) (σ.mem_kinds _)
  return v.val.size

/-- **Across the boundary, for every way of answering**: the reference host
of any answer function serves the program exactly — the `Fits` premises
`refHost_answers` carries are discharged by the types. -/
theorem driveWire_any (answer : (o : σ.Op) → σ.Ret o) (p : Program σ σ.every α) :
    p.toStep.driveWire (Step.refHost answer) = .ok (Id.run (p.interp (m := Id) answer)) :=
  Program.driveWire_toStep (Step.refHost_answers_total answer) p

/-- And no operation it sends is the empty refusal. -/
theorem never_refused (o : σ.Op) : Step.encodeOp o ≠ .empty := Step.encodeOp_ne_empty o

end EffectsExample.TotalWire
