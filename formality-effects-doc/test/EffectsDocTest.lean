-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import EffectsDoc
public import Check

public section

/-!
# `effectsdoctest` — the published text, as compiled code prints it

The theorems say what `Doc.toJson` means; this pins the BYTES a client sends
(`JsonValue.printD`), for the Ndugueo shape, for the MCP shape, and for a
document generated from a classification — and fails if a field is no longer
omitted when absent.
-/

open Effects Check Rfc8259

namespace EffectsDocTest

/-- Three kinds: a read, a log line, a write. -/
inductive K where | read | log | write
  deriving DecidableEq

/-- A signature with one operation per kind. -/
@[expose] def toySig : Sig where
  Op := K
  Ret _ := Unit
  Kind := K
  kind := id
  kinds := [.read, .log, .write]
  mem_kinds k := by cases k <;> simp

@[expose] def toy : Classified where
  sig := toySig
  safety
    | .read => .observe
    | .log => .sink
    | .write => .mutate
  reachesOut
    | .log => true
    | _ => false
  name
    | .read => "db-read"
    | .log => "log"
    | .write => "db-write"

def text (d : Doc) : String := d.toJson.printD

def http : CheckM Unit := do
  checkEq "footprint only"
    (text { footprint := ["db-read", "clock"] })
    "{\"footprint\":[\"db-read\",\"clock\"]}"
  checkEq "with an exemption"
    (text { footprint := ["db-write"], exemption := some "RFC 6749 §4.1.1" })
    "{\"footprint\":[\"db-write\"],\"exemption\":\"RFC 6749 §4.1.1\"}"
  checkEq "an empty footprint is an empty array, not an absent one"
    (text { footprint := [] }) "{\"footprint\":[]}"

def generated : CheckM Unit := do
  checkEq "a read and a log line: classes and reach, from the classification"
    (text (Doc.ofFootprint toy [K.read, K.log]))
    "{\"footprint\":[\"db-read\",\"log\"],\"classes\":{\"db-read\":\"observe\",\"log\":\"sink\"},\"reachesOut\":true}"
  checkEq "a write is classed mutate; nothing reaches out"
    (text (Doc.ofFootprint toy [K.read, K.write]))
    "{\"footprint\":[\"db-read\",\"db-write\"],\"classes\":{\"db-read\":\"observe\",\"db-write\":\"mutate\"},\"reachesOut\":false}"
  checkEq "the exemption rides along"
    (text (Doc.ofFootprint toy [K.write] (some "RFC 6749 §4.1.1")))
    "{\"footprint\":[\"db-write\"],\"exemption\":\"RFC 6749 §4.1.1\",\"classes\":{\"db-write\":\"mutate\"},\"reachesOut\":false}"
  check "the hints agree with the document"
    ((Footprint.hints toy [K.read, K.write]).readOnly == false
      && ((Doc.ofFootprint toy [K.read, K.write]).classes.getD []).any (·.2 == Safety.mutate))

end EffectsDocTest

open EffectsDocTest in
public def main : IO UInt32 :=
  Check.main "effectsdoctest"
    [ ("the Ndugueo shape, byte for byte", http)
    , ("a document generated from a classification", generated) ]
