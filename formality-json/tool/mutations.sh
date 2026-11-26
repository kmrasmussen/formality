#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-json's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Json` library (roots `Json`, `Json.All`) or of `jsontest`, whose module
# holds the derived types, their kernel-checked wire forms, the handler's
# pinned refusals and `uniqueNamesSpec`. Run under a memory cap (a
# Lean build here can take many gigabytes). The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label)
# and `retire` are formality-core/tool/mutation-driver.sh's.
#
# Started 2026-11-11 with the package. Several entries are
# mistakes the ROUND TRIP CANNOT SEE — a decoder that also accepts `-1` as a
# `Nat` still round-trips — so each of those is pinned by a refusal theorem
# written for it (Json/Instances.lean, Json/Codec.lean, Json/Object.lean); the
# entry is what shows that theorem is load-bearing.
MUT_LIBS=(Json jsontest)
mutations() {
# json-unique-names: the default policy.
mutate "J1 the default object decoder reads first-wins instead of refusing a repeat" Json/Object.lean \
  '  decodeObjectWith .refuse r' \
  '  decodeObjectWith .firstWins r' breaks
mutate "J2 a repeated name is detected and then read anyway" Json/Object.lean \
  '      | some k => .error (.here (.duplicate k))' \
  '      | some _ => r ms' breaks
mutate "J3 the last-wins opt-in reads the first member (the opt-in lies about its policy)" Json/Object.lean \
  '    | .lastWins => r ms.reverse' \
  '    | .lastWins => r ms' breaks
mutate "J4 Decode JsonValue forwards a value with a repeated name" Json/Instances.lean \
  '    | some (p, k) => .error { path := p, reason := .duplicate k }
    | none => .ok v' \
  '    | some _ => .ok v
    | none => .ok v' breaks
# The killer is the Spec's own `satisfies`, inside the declaration the edit is
# in — named, so the driver counts it (an unnamed error in the
# mutated declaration is read as the mutant failing to elaborate).
mutate "J5 uniqueNamesSpec's implementation is the last-wins reader" test/JsonTest.lean \
  '  impl := decode' \
  '  impl := lastWins' breaks:uniqueNamesSpec
# Members: absent is absent, and a field is read by its own name.
mutate "J6 a none field is written as \"k\": null" Json/Object.lean \
  '  | none => []
  | some v => [(k, v)]' \
  '  | none => [(k, .null)]
  | some v => [(k, v)]' breaks
mutate "J7 a field is read from the last member of its name" Json/Object.lean \
  '  fun ms => (decodeField (member? ms k)).mapError (DecodeError.within (.member k))' \
  '  fun ms => (decodeField (member? ms.reverse k)).mapError (DecodeError.within (.member k))' breaks
mutate "J8 an Option member refuses an explicit null (the tolerance dropped)" Json/Codec.lean \
  '  ⟨fun | none => .ok none | some v => decode (α := Option α) v⟩' \
  '  ⟨fun | none => .ok none | some .null => .error (.here .missing) | some v => decode (α := Option α) v⟩' breaks
# Integers: what the round trip cannot see.
mutate "J9 Nat accepts a negative number (as 0)" Json/Instances.lean \
  'instance : Decode Nat := ⟨fun v => Int.toNat <$> decodeIntIn (some 0) none v⟩' \
  'instance : Decode Nat := ⟨fun v => Int.toNat <$> decodeIntIn none none v⟩' breaks
mutate "J10 an integer type truncates a fraction instead of refusing it" Json/Instances.lean \
  '  if d.mantissa % p = 0 then some (d.mantissa / p) else none' \
  '  some (d.mantissa / p)' breaks
mutate "J11 UInt64 written as a number (beyond 2^53 a double rounds it; RFC 7493 §2.2)" Json/Instances.lean \
  'instance : Encode UInt64 := ⟨fun n => encodeIntString n.toNat⟩' \
  'instance : Encode UInt64 := ⟨fun n => .num ⟨n.toNat, 0⟩⟩' breaks
# Tagged values: one constructor, one member.
mutate "J12 a tagged object with several members is read by its first" Json/Tagged.lean \
  '  | .obj [(t, p)] => .ok (t, some p)' \
  '  | .obj ((t, p) :: _) => .ok (t, some p)' breaks
# The handler.
mutate "J13 a constructor's tag is its full name (not Lean's ToJson wire form)" Json/Derive.lean \
  '  n.eraseMacroScopes.getString!' \
  '  n.eraseMacroScopes.toString' breaks
mutate "J14 the handler's Lean import made run-time (libLean in every executable with a derived codec)" Json/Derive.lean \
  'public meta import Lean.Elab.Deriving.Basic' \
  'public import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Basic' breaks
# Recursive types (Json/Recursive.lean). The bounded combinators
# must refuse exactly as the flat ones do; the round trip cannot see a refusal's
# location or a member written as null that reads back as none, so each of
# these is pinned by a coherence theorem (bounded = unbounded).
mutate "J15 a bounded array decoder locates a refusal at the next index" Json/Recursive.lean \
  '    | .error e => .error (e.within (.index i))' \
  '    | .error e => .error (e.within (.index (i + 1)))' breaks
mutate "J16 a bounded member lookup returns the first member whatever its name" Json/Recursive.lean \
  "    if k' = k then some" \
  '    if true then some' breaks
mutate "J17 a bounded object reader reads a repeated name anyway" Json/Recursive.lean \
  '    | some k => .error (.here (.duplicate k))' \
  '    | some _ => r ms (h _ (by simp only [JsonValue.obj.sizeOf_spec]; omega))' breaks
mutate "J18 a recursive type writes a none Option member as null (it reads back as none)" Json/Recursive.lean \
  '  | none, _ => none' \
  '  | none, _ => some .null' breaks
mutate "J19 a recursive type's Option member refuses an explicit null" Json/Recursive.lean \
  '  | some w => optionValue d w' \
  '  | some ⟨.null, _⟩ => .error (.here .missing)
  | some w => optionValue d w' breaks
mutate "J20 a bounded tagged object with several members is read by its first" Json/Recursive.lean \
  '  | .obj [(t, p)], h =>' \
  '  | .obj ((t, p) :: _), h =>' breaks
mutate "J21 a recursive list is written in reverse" Json/Recursive.lean \
  '  fun l h => .arr (l.attach.map fun ⟨c, hc⟩ => e c (h c hc))' \
  '  fun l h => .arr (l.attach.reverse.map fun ⟨c, hc⟩ => e c (h c hc))' breaks
mutate "J22 a payload refusal of a recursive constructor is not located under its tag" Json/Recursive.lean \
  '      | some _ => (alt.read p).mapError (DecodeError.within (.member t))' \
  '      | some _ => alt.read p' breaks
mutate "J23 the handler reads a recursive Option member as required" Json/Derive.lean \
  '  | .option s => do `(Json.Rec.Below.option $(← decTerm recs s))' \
  '  | .option s => do `(Json.Rec.Below.required (Json.Rec.Below.optionValue $(← decTerm recs s)))' breaks
# RFC 6901: a refusal's location is printed by formality-rfc6901's
# `Rfc6901.Pointer.print`; a printer of its own is what this replaced.
mutate "J24 DecodeError.pointer is a hand-rolled printer that does not escape (a name with / reads as two steps)" Json/Error.lean \
  'def pointer (e : DecodeError) : String := (Step.pointer e.path).print' \
  'def pointer (e : DecodeError) : String := String.join (e.path.map fun s => "/" ++ s.token)' breaks:pointer_parse
# Depth bounds in the type (2026-11-15). A bound that is too
# SMALL cannot be written (the instance owes a proof: unrepresentable, D2); one
# that is too LARGE is still true, so only the suite's tightness examples
# (`Json.depthOf (List (Option (Nat × String))) = 3` …) see it (D1). D3: the handler's stated bound and
# the lemma its proof uses must agree, so a handler-side slip is refused at
# the derived instance itself.
mutate "D1 an Option value is counted as a wrapper level (d + 1: loose, but true)" Json/Depth.lean \
  '    EncodeDepth (Option α) (max 1 d) :=' \
  '    EncodeDepth (Option α) (d + 1) :=' breaks
mutate "D3 the handler states a structure's bound as +2 while proving +1" Json/Derive.lean \
  'Json.EncodeDepth $ty ($bound + 1) :=' \
  'Json.EncodeDepth $ty ($bound + 2) :=' unrepresentable
mutate "D2 a list's bound forgets the array's own level" Json/Depth.lean \
  'instance {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] : EncodeDepth (List α) (d + 1) :=' \
  'instance {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] : EncodeDepth (List α) d :=' unrepresentable
# `Decode (Bounded d)` (2026-11-23): the two halves of
# `bounded_decode_ok`/`bounded_decode_of`, each a plausible wrong decoder. The
# loose one is refused by the theorem and not by the type: the instance owes a
# proof for the value it RETURNS, so a decoder that reads the value without
# `Decode JsonValue`'s repeat refusal still returns a within-bound value — only
# `bounded_decode_ok`'s third conjunct refuses it. The strict one is an
# off-by-one, refused by `bounded_decode_of`.
mutate "D4 Decode (Bounded d) skips Decode JsonValue (a repeated name read as a bounded value)" Json/Depth.lean \
  'instance {d : Nat} : Decode (Bounded d) := ⟨fun v => do
  let w ← decode (α := JsonValue) v
  match Bounded.check? d w with
  | some b => .ok b
  | none => .error (.here (.tooDeep d))⟩' \
  'instance {d : Nat} : Decode (Bounded d) := ⟨fun v => do
  match Bounded.check? d v with
  | some b => .ok b
  | none => .error (.here (.tooDeep d))⟩' breaks:bounded_decode_ok
mutate "D5 Decode (Bounded d) refuses a value at its own bound (checks d - 1)" Json/Depth.lean \
  'instance {d : Nat} : Decode (Bounded d) := ⟨fun v => do
  let w ← decode (α := JsonValue) v
  match Bounded.check? d w with
  | some b => .ok b
  | none => .error (.here (.tooDeep d))⟩' \
  'instance {d : Nat} : Decode (Bounded d) := ⟨fun v => do
  let w ← decode (α := JsonValue) v
  match Bounded.check? (d - 1) w with
  | some b => .ok (b.weaken (by omega))
  | none => .error (.here (.tooDeep d))⟩' breaks:bounded_decode_of
# `@[json_omit_default]` (2026-11-22). A field equal to its
# declared default is written by no member and read from absence; the tests
# that matter are the canonical form (`memberOfDefault_eq_nil_iff`, the wire
# `rfl`s) and the round trip, which cannot see the wire rule by itself.
mutate "O1 an omitted-default member is written even at its default" Json/Object.lean \
  '  if a = d then [] else [(k, encode a)]' \
  '  [(k, encode a)]' breaks:memberOfDefault_eq_nil_iff
mutate "O2 an absent omitted-default member is refused instead of read as its default" Json/Object.lean \
  '  | none => .ok d' \
  '  | none => .error (.here .missing)' breaks:Agree.fieldDefault
mutate "O3 a present omitted-default member is read as the default, whatever it holds" Json/Object.lean \
  '  | some v => decode v' \
  '  | some _ => .ok d' breaks:Agree.fieldDefault
mutate "O4 the canonical reader accepts a text that is not the value's encoding" Json/Text.lean \
  '    | .ok a => if encode a = v then .ok a else .error .notCanonical' \
  '    | .ok a => .ok a' breaks:readCanonical_canonical
mutate "O5 a recursive omitted-default member is written even at its default" Json/Recursive.lean \
  '  fun a h => if a = d then none else some (e a h)' \
  '  fun a h => some (e a h)' breaks:LawfulF.omitDefault
mutate "O6 a recursive omitted-default member refuses absence instead of its default" Json/Recursive.lean \
  '  | none => .ok dflt' \
  '  | none => .error (.here .missing)' breaks:LawfulF.omitDefault
mutate "O7 the handler ignores @[json_omit_default] (the attribute is applied but not read)" Json/Derive.lean \
  '    | some p => isOmitDefault p' \
  '    | some _ => pure false' breaks:config_wire
# `@[json_name]` (2026-11-23). The member's explicit name is read by the one
# function every handler uses; the rfl on each side (the codec's wire form and
# the schema's property list) is what sees the attribute go unread.
mutate "N1 the handler ignores @[json_name] (the attribute is applied but not read)" Json/Derive.lean \
  '    if let some wire ← Json.jsonNameOf? proj then return wire' \
  '    if let some wire ← (pure none : Option String) then return wire' breaks:versionAnnotations_wire
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
