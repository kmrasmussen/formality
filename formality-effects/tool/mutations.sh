#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-effects' hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; `breaks` ones must BREAK
# the build of `Effects` or `EffectsExample`, where the theorems and the
# `Formality.Spec`s that rule them out are stated. Run under a memory cap. The
# driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and
# `retire` are the project's mutation driver
# (formality-core/tool/mutation-driver.sh); the gate runs `--check`.
#
# Started 2026-11-12 with the serial-execution theorem over `Effects.Step`
# (`Effects.Locus`, `Effects.Serializable`, `EffectsExample.Redeem`,
# `EffectsExample.Crossed`). The package's earlier hand-run mutations (`free`
# without the generation bump, `feed` swallowing a fault, and those of the first two
# slices of work) are not yet transcribed here.
MUT_LIBS=(Effects EffectsExample)
mutations() {
# --- the discipline (`Effects.Locus`) — the earlier experiment's M2 and M3, on `Step`
mutate "S1 Quiet admits a store step (a store operation commutes)" Effects/Locus.lean \
  '  | .ask o k, e :: es => ∃ h : cls o = .env, Quiet H (k (H.answer o h e)) es' \
  '  | .ask _ _, _ :: _ => True' breaks:runAt_quiet
mutate "S2 the discipline admits a second store operation after the first" Effects/Locus.lean \
  '      cls o = .store → (∀ r, StoreFree cls (k r)) → AtMostOne cls (.ask o k)' \
  '      cls o = .store → (∀ r, AtMostOne cls (k r)) → AtMostOne cls (.ask o k)' breaks:after_store
# --- the schedule (`Effects.Serializable`)
mutate "S3 a schedule feeds every request every input (the sequential run reads the others' answers)" \
  Effects/Serializable.lean \
  '  sch.filterMap fun x => if x.1 = i then some x.2 else none' \
  '  sch.filterMap fun x => some x.2' breaks:inputs_snoc_ne
# --- the projection corollary
mutate "S4 the trail records the store AFTER the event (an off-by-one in what the environment saw)" \
  Effects/Serializable.lean \
  '  | x :: sch, w => (x.1, (x.2, w.store)) :: trail sch (w.step x)' \
  '  | x :: sch, w => (x.1, (x.2, (w.step x).store)) :: trail sch (w.step x)' breaks:run_view
# S5 is the one the corollary cannot see: a projected store operation that
# ignores the projected part and runs on the recorded store. Every run still
# equals a sequential run (the recorded store IS the store), so
# `serializable_projected` survives — but the projected host then knows
# nothing, and the PoC's per-request obligation fails. The PoC is what gives
# the corollary teeth here.
mutate "S5 a projected store operation runs on the recorded store, not the part" Effects/Serializable.lean \
  '  txn o _ x a := ((H.step o x.1 (L.set x.2 a)).1, L.get (H.step o x.1 (L.set x.2 a)).2)' \
  '  txn o _ x _ := ((H.step o x.1 x.2).1, L.get (H.step o x.1 x.2).2)' breaks:codesHost_codes
# --- the classification, checked (`EffectsExample.Redeem`)
mutate "S6 the database classified as environment (a host cannot then run its transactions)" \
  EffectsExample/Redeem.lean \
  '  | .db => .store' '  | .db => .env' breaks:host
mutate "S7 the model's CSPRNG draw also writes the code table (an env kind that writes the store)" \
  EffectsExample/Redeem.lean \
  '    | .random, x => (x.2, (x.1, x.2 + 1))' \
  '    | .random, x => (x.2, ((x.1.1, fun _ => none), x.2 + 1))' breaks:located
mutate "S8 the classification Spec's counter is the real table" EffectsExample/Redeem.lean \
  '  counter := fun _ => .env' '  counter := locus' breaks:locusSpec
# --- the PoC: the earlier experiment's M1
mutate "S9 redeemTxn answers the token without marking the code spent" EffectsExample/Redeem.lean \
  '  if s c = some .unspent then (s.spend c, some tok) else (s, none)' \
  '  if s c = some .unspent then (s, some tok) else (s, none)' breaks:redeemTxn_success
mutate "S10 the redeem Spec's counter is the one-transaction redeemer" EffectsExample/Redeem.lean \
  '  counter := broken
  rejects h := absurd' \
  '  counter := redeem
  rejects h := absurd' breaks:redeemSpec
# --- the codec's encoder (2026-11-17)
mutate "C1 Codec.encode is the total encoder again (2^64 crosses as 0)" Effects/Codec.lean \
  '@[expose] def encode (c : Codec α) (a : α) : ByteArray := ((c.enc a).encodeDetBytes?).getD .empty' \
  '@[expose] def encode (c : Codec α) (a : α) : ByteArray := ⟨(Rfc8949.encode (c.enc a).toDet).toArray⟩' breaks:encode_of_not_fits
retire "C2 encodeSpec's counter is the impl (a Spec rejecting nothing)" \
  "encodeSpec (prop: the bytes decode to (Value.uint n).toDet, or are empty) stated major type 0 for every n; since 2026-11-17 Codec.nat sends 2^64 as a tag-2 bignum, and natSpec (C3) replaces it"
mutate "C3 natSpec's counter is the impl (a Spec rejecting nothing)" Effects/Codec.lean \
  '  counter n := ((Value.uint n).encodeDetBytes?).getD .empty' \
  '  counter := nat.encode' breaks:natSpec
# --- integers beyond 64 bits: RFC 8949 §3.4.3 bignums (2026-11-17)
mutate "B1 every integer is a bignum (major type 0/1 never used: not §3.4.3's preferred serialization)" \
  Effects/Codec.lean \
  '  if n < 2 ^ 64 then (if neg then .nint n else .uint n)' \
  '  if n < 0 then (if neg then .nint n else .uint n)' breaks:bigValue_of_lt
mutate "B2 the payload keeps a leading zero byte (one byte longer than the magnitude needs)" Effects/Codec.lean \
  '@[expose] def payload (n : Nat) : List UInt8 := be (byteLen n) n' \
  '@[expose] def payload (n : Nat) : List UInt8 := be (byteLen n + 1) n' breaks:length_payload
retire "B3 the decoder reads a payload with a leading zero (a second spelling)" \
  "turned around (accept leading zeros, RFC 8949 §3.4.3's MUST): reading them is now required; B6 and B7 pin it"
mutate "B4 the decoder reads a bignum for an integer that fits 64 bits (a second spelling)" Effects/Codec.lean \
  '      if t = (if neg then 3 else 2) ∧ 2 ^ 64 ≤ beNat b ∧ b.head? ≠ some 0 then some (beNat b) else none' \
  '      if t = (if neg then 3 else 2) ∧ b.head? ≠ some 0 then some (beNat b) else none' breaks:bigValue_of_bigOf
mutate "B5 a negative bignum is sent under tag 2 (the sign lost on the wire)" Effects/Codec.lean \
  '  else .tag (if neg then 3 else 2) (.bytes (payload n))' \
  '  else .tag 2 (.bytes (payload n))' breaks:bigOf_bigValue
# --- §3.4.3: a bignum's leading zero bytes are read (2026-11-18)
mutate "B6 decode hands a codec the item as spelled, not §3.4.3's reading (leading zeros refused again)" \
  Effects/Codec.lean \
  '  | .ok x => c.dec (normBig x.value)' \
  '  | .ok x => c.dec x.value' breaks:nat_decode_leading_zeros
mutate "B7 the normal form keeps a bignum's leading zeros (stripBig the identity)" Effects/Codec.lean \
  '  | .bytes b => .bytes (b.dropWhile (· == 0))' \
  '  | .bytes b => .bytes b' breaks:normBig_tag_bytes
# --- payloads that carry their bound (part 2, 2026-11-18)
mutate "T1 the entry point admits one byte past its bound" Effects/Bounded.lean \
  '  if h : b.size ≤ n then .ok ⟨b, h⟩ else .error ⟨n, b.size⟩' \
  '  if h : b.size ≤ n + 1 then .ok ⟨b, h⟩ else .error ⟨n, b.size⟩' unrepresentable
mutate "T2 append claims the larger bound, not the sum" Effects/Bounded.lean \
  'def Text.append {n m : Nat} (a : Text n) (b : Text m) : Text (n + m) :=' \
  'def Text.append {n m : Nat} (a : Text n) (b : Text m) : Text (max n m) :=' unrepresentable
mutate "T3 a log line bounded at 2^64 bytes (no head can carry its length)" EffectsExample/TotalWire.lean \
  '@[expose] def maxLine : Nat := 1024' \
  '@[expose] def maxLine : Nat := 2 ^ 64' breaks
# --- tool specifications (`Effects.Fragment`, `Effects.ToolSpec`, 2026-11-29)
mutate "F1 narrows? drops the budget sum (only coverage of atMost letters checked)" Effects/Fragment.lean \
  '      decide (((f.budgets.filter fun b => U.any (V.picks b.1)).map (·.2)).sum ≤ n)' \
  '      true' breaks:narrowsAtom_sound
mutate "F2 the containment check reads an empty history (each call judged alone)" Effects/ToolSpec.lean \
  '  let r := M.afterAll AV h' \
  '  let r := M.afterAll AV []' breaks:check_sound
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
