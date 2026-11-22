#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-rfc8949's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Rfc8949` library, where the theorem that rules it out is stated. Run
# under a memory cap: a mutated proof can make elaboration use far more
# memory than the original does.
# The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's.
#
# Started 2026-11-11 with the ByteArray path: `Rfc8949.Bytes`' fast encoder
# and decoder, each proved equal to the List reference and installed with
# `@[csimp]`, so a fast-path slip that the equality did not catch would be
# compiled into every caller. The package's earlier hand-run mutations
# (against the Appendix A vectors) were not transcribed here.
MUT_LIBS=(Rfc8949)
mutations() {
# The decoder's leaves: reading the head and the bytes after it.
mutate "B1 takeAt's guard is off by one (refuses a string that ends exactly at the end)" Rfc8949/Bytes.lean \
  '  if n ≤ b.size - i then .ok (sliceList b i n [], i + n) else .error .eof' \
  '  if n < b.size - i then .ok (sliceList b i n [], i + n) else .error .eof' breaks
mutate "B2 beAt accumulates little-endian" Rfc8949/Bytes.lean \
  '(acc * 256 + b[i].toNat)' \
  '(acc + b[i].toNat * 256)' breaks
mutate "B3 readHeadAt reads additional information 27 as a 4-byte argument" Rfc8949/Bytes.lean \
  '    else if ai = 27 then readArgAt b mt .w8 (i + 1)' \
  '    else if ai = 27 then readArgAt b mt .w4 (i + 1)' breaks
mutate "B4 sliceList reads one byte past each position" Rfc8949/Bytes.lean \
  '  | k + 1, acc => if h : i + k < b.size then sliceList b i k (b[i + k] :: acc) else acc' \
  '  | k + 1, acc => if h : i + k + 1 < b.size then sliceList b i k (b[i + k + 1] :: acc) else acc' breaks
# The loops.
mutate "B5 seqNAt returns a definite array's items in reverse" Rfc8949/Bytes.lean \
  '  | 0, i, acc => .ok (acc.reverse, i)' \
  '  | 0, i, acc => .ok (acc, i)' breaks
mutate "B6 untilBreakAt resumes at the break byte, not past it" Rfc8949/Bytes.lean \
  '      if b[i] = breakByte then .ok (acc.reverse, i + 1)' \
  '      if b[i] = breakByte then .ok (acc.reverse, i)' breaks
# The entry points.
mutate "B7 decodeBytes tolerates one trailing byte" Rfc8949/Bytes.lean \
  '  | .ok (x, j) => if b.size ≤ j then .ok x else .error .trailing' \
  '  | .ok (x, j) => if b.size ≤ j + 1 then .ok x else .error .trailing' breaks
mutate "B8 the fast deterministic decoder skips §4.2.1's check" Rfc8949/Bytes.lean \
  '  | .ok x => if x.deterministic then .ok x else .error .notDeterministic
  | .error e => .error e

theorem decodeDetBytes_eq' \
  '  | .ok x => .ok x
  | .error e => .error e

theorem decodeDetBytes_eq' breaks
# The encoder.
mutate "B9 pushBe shifts one byte too far" Rfc8949/Bytes.lean \
  '(UInt8.ofNat (n >>> (8 * k)))' \
  '(UInt8.ofNat (n >>> (8 * (k + 1))))' breaks
mutate "B10 encInto writes a map's value before its key" Rfc8949/Bytes.lean \
  '  | (k, v) :: kvs => pairsInto (encInto (encInto acc k) v) kvs' \
  '  | (k, v) :: kvs => pairsInto (encInto (encInto acc v) k) kvs' breaks
# The encoder's domain (2026-11-17): what `EncodableValue` admits
# is exactly what the deterministic encoder spells well-formed.
mutate "E1 encodable admits the reserved simple values 24–31 (f8 18 is emitted)" Rfc8949/Value.lean \
  '  | .simple v => decide (v < 24 ∨ (32 ≤ v ∧ v < 256))' \
  '  | .simple v => decide (v < 256)' breaks:toDet_shaped
mutate "E2 encodable admits 2^64 (1b 00…00, the encoding of 0, is emitted)" Rfc8949/Value.lean \
  '  | .uint n => decide (n < 2 ^ 64)' \
  '  | .uint n => decide (n ≤ 2 ^ 64)' breaks:toDet_shaped
# E3: the encoder of before 2026-11-17, reached the only way left — a
# conversion that lets every `Value` through. It has no proof to give.
mutate "E3 toEncodable? lets every Value through (the total encoder of before 2026-11-17)" Rfc8949/Value.lean \
  '  if h : v.encodable = true then some ⟨v, h⟩ else none' \
  '  some ⟨v, rfl⟩' unrepresentable
# The run-time item encoder's domain (2026-11-17): every run-time
# encoder takes a `ShapedItem`, and what `shaped` admits is exactly what the
# decoder gives back.
mutate "S1 shaped admits an argument wider than its width (.uint .w1 300, 18 2c = 44, is written)" Rfc8949/Item.lean \
  '  | .uint w n => w.fits n' \
  '  | .uint w n => true' breaks:encode_cons
mutate "S2 simpleShaped admits the two-byte simple values below 32 (f8 18 is written)" Rfc8949/Item.lean \
  '  | .w1 => decide (32 ≤ v ∧ v < 256)' \
  '  | .w1 => decide (v < 256)' breaks:leaf_complete
# S3: the run-time item encoder of before 2026-11-17, reached the only way
# left — a conversion that lets every `Item` through. It has no proof to give.
mutate "S3 toShaped? lets every Item through (the run-time encoder of before 2026-11-17)" Rfc8949/Item.lean \
  '  if h : shaped x = true then some ⟨x, h⟩ else none' \
  '  some ⟨x, rfl⟩' unrepresentable
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
