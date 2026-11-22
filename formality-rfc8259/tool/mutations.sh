#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-rfc8259's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Rfc8259` library (roots `Rfc8259` and `Rfc8259.All`), where the theorems
# that rule it out are stated. Run under a memory cap: a mutant can send
# elaboration into unbounded memory use. The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire`
# are formality-core/tool/mutation-driver.sh's.
#
# Moved from formality-parse's table with the package (2026-11-14, when RFC
# 8259 became its own package): every entry about RFC 8259, unchanged but for
# the paths, which are now relative to this package. Started there on
# 2026-11-11 with the Lean-free JSON value.
MUT_LIBS=(Rfc8259)
mutations() {
# The printer: each of these writes a text that does not read back as the
# value it was given, so `JsonValue.parse_print` (Rfc8259/ValueRoundTrip.lean)
# must stop.
mutate "V1 member names are quoted without escaping" Rfc8259/Value.lean \
  '        some (printString kv.1 ++ ":" ++ v))' \
  '        some ("\"" ++ kv.1 ++ "\":" ++ v))' breaks
mutate "V2 members are printed in reverse (a map's iteration order, not the document's)" Rfc8259/Value.lean \
  '      let parts ← members.mapM (fun kv => do' \
  '      let parts ← members.reverse.mapM (fun kv => do' breaks
mutate "V3 a number prints its mantissa and drops the exponent" Rfc8259/Value.lean \
  '  | _ + 1, .num n => some (printNumber n)' \
  '  | _ + 1, .num n => some (toString n.mantissa)' breaks
mutate "V4 the printer ignores the depth budget (writes null when it runs out)" Rfc8259/Value.lean \
  '  | 0, _ => none' \
  '  | 0, _ => some "null"' breaks
mutate "V5 the printer's two literals are swapped" Rfc8259/Value.lean \
  '  | _ + 1, .bool true => some "true"' \
  '  | _ + 1, .bool true => some "false"' breaks
# The parser: its object case must keep the document's order, or neither the
# simulation with ListJson (parse_eq_listJson) nor the round trip holds.
mutate "V6 the parser builds an object's members in reverse" Rfc8259/Value.lean \
  '           Parser.pure (JsonValue.obj (first :: rest.toList)))' \
  '           Parser.pure (JsonValue.obj (first :: rest.toList).reverse))' breaks
# The Spec must not be satisfiable by its own counter. Its killer is its own
# `satisfies`, inside the edited declaration — so named.
mutate "V7 printerSpec's implementation is the printer that does not escape strings" Rfc8259/ValueGrammar.lean \
  '  impl := print' \
  '  impl := printNoEscape' breaks:printerSpec
# The proof hub (2026-11-11): the
# grammar theory is stated over JsonValue's group. A mutant of one group's
# combinators is stopped first by the simulation tying the groups together
# (ListJson.lean — measured: a `:`/`=` mutant of Value.lean hits sim_rest),
# and a whitespace mutant first by Number.lean's case-split proofs; so the
# hub's own teeth are tested at the exponent bound, which the printer never
# reaches (it writes no exponent): reading more than JSON-within must stop
# Sound.lean, reading less must stop Complete.lean.
mutate "P1 the exponent bound refuses 999, which the limited grammar admits" Rfc8259/Lexical.lean \
  '      if e ≥ maxExponent then' \
  '      if e ≥ maxExponent - 1 then' breaks
# P2 until 2026-11-17 was "a five-digit exponent is read": the grammar limited
# the digit count to four. That limit was the J1 defect (it
# refused `1e00001`, which §6 allows) and is gone; the mutant that brings it
# back must now stop Complete.lean (and KernelChecked's leading-zero vectors).
mutate "P2 the exponent's spelling is judged again: more than four digits refused (J1)" Rfc8259/Lexical.lean \
  '      if e ≥ maxExponent then' \
  '      if ds.size > 4 ∨ e ≥ maxExponent then' breaks
# The saturating fold must saturate AT the cap: one that stops early reads a
# large exponent as a small one, which Sound.lean must stop.
mutate "P3 the saturating exponent fold stops growing below the cap" Rfc8259/Lexical.lean \
  '  ds.foldl (fun acc b => if cap ≤ acc then acc else acc * 10 + digitVal b) 0' \
  '  ds.foldl (fun acc b => if cap ≤ acc * 10 then acc else acc * 10 + digitVal b) 0' breaks
# The Lean.Json view is derived, not proved again: a change to its group alone
# must stop the simulation that derives it (LeanBridge's sim_rest).
mutate "L1 the Lean.Json group's name-separator is also read as \`=\`" Rfc8259/LeanJson.lean \
  '        ws *>> Parser.bytes1 ":".toUTF8 *>> ws *>>' \
  '        ws *>> Parser.orElse (Parser.bytes1 ":".toUTF8) (Parser.bytes1 "=".toUTF8) *>> ws *>>' breaks
# The read-back of a printed number-free document (what makes a JOSE header's
# read-back a theorem) must not be satisfiable by a reader that collapses
# repeated names. Its killer is its own `satisfies`, in the edited
# declaration — so named.
mutate "R1 readsBackSpec's implementation is the collapsing reader" Rfc8259/ListJsonGrammar.lean \
  '  impl := fun s => parse s
  satisfies := fun _ _ h hj' \
  '  impl := collapsingParse
  satisfies := fun _ _ h hj' breaks:readsBackSpec
# The fast parser (2026-11-11):
# `JsonValue.Fast.parse` runs wherever `JsonValue.parse` is called, by the
# `@[csimp]` theorem `parse_eq_fast`. Each mutant is a fast path that diverges
# from the specification on one input class; the equality proof
# (Rfc8259/ValueFastEq.lean) must stop each — the value, or the error.
mutate "F1 the string scanner reads a raw control byte as a character (the §7 MUST)" Rfc8259/ValueFast.lean \
  '    else if isUnescaped c then strBody b acc run (i + 1)' \
  '    else if c != 0x22 then strBody b acc run (i + 1)' breaks
mutate "F2 the dispatch sends only a digit to the number branch (a leading minus refused)" Rfc8259/ValueFast.lean \
  '      else if c == 0x2D || isDigit c then' \
  '      else if isDigit c then' breaks
mutate "F3 an array's elements are built in reverse" Rfc8259/ValueFast.lean \
  '  else if byteIs b k'"'"' 0x5D then .ok (.arr (first :: acc.toList)) (k'"'"' + 1)' \
  '  else if byteIs b k'"'"' 0x5D then .ok (.arr (first :: acc.toList.reverse)) (k'"'"' + 1)' breaks
mutate "F4 a failed array element is reported where it failed, not at its comma (the specification's position)" Rfc8259/ValueFast.lean \
  '      if b.size - m < b.size - k then arrayRest b d first (acc.push v) m
      else .err k'"'"'
    | .err _ => .err k'"'"'' \
  '      if b.size - m < b.size - k then arrayRest b d first (acc.push v) m
      else .err k'"'"'
    | .err p => .err p' breaks
mutate "F5 whitespace includes form feed" Rfc8259/ValueFast.lean \
  '    if isWs b[i] then skipWs b (i + 1) else i' \
  '    if isWs b[i] || b[i] == 0x0C then skipWs b (i + 1) else i' breaks
mutate "F6 the top level grants one more level of nesting than asked for" Rfc8259/ValueFast.lean \
  '    match value b (d + 1) i with' \
  '    match value b (d + 2) i with' breaks
mutate "F7 an object's members are read without the name-separator check (\`{\"a\" 1}\` accepted)" Rfc8259/ValueFast.lean \
  '    if byteIs b j 0x3A then
      match value b d (skipWs b (j + 1)) with' \
  '    if true then
      match value b d (skipWs b (if byteIs b j 0x3A then j + 1 else j)) with' breaks
mutate "F8 a closed string's end offset is the quote, not past it" Rfc8259/ValueFast.lean \
  '      | some s => .ok s (i + 1)' \
  '      | some s => .ok s i' breaks
# The fast printer (the same change): `emit` threads one accumulator; `print?_eq_fast`
# proves `emit d j acc = (print? d j).map (acc ++ ·)` and is `@[csimp]`.
mutate "W1 the escape test forgets the quote (a \`\"\` pushed raw)" Rfc8259/ValueFast.lean \
  "@[inline, expose] def needsEscape (c : Char) : Bool := c == '\"' || c == '\\\\' || c.toNat < 0x20" \
  "@[inline, expose] def needsEscape (c : Char) : Bool := c == '\\\\' || c.toNat < 0x20" breaks
mutate "W2 a later member is written without its name-separator" Rfc8259/ValueFast.lean \
  "    match emit d v ((emitString (acc.push ',') k).push ':') with" \
  "    match emit d v (emitString (acc.push ',') k) with" breaks
mutate "W3 the printer ignores the depth budget (writes nothing when it runs out)" Rfc8259/ValueFast.lean \
  '  | 0, _, _ => none' \
  '  | 0, _, acc => some acc' breaks
mutate "W4 an array is closed with a brace" Rfc8259/ValueFast.lean \
  "  | [], acc => some (acc.push ']')" \
  "  | [], acc => some (acc.push '}')" breaks
# The depth bound (2026-11-11):
# `parse_depth_le` (Rfc8259/Depth.lean) — a parsed value is at most as deep as
# the budget — and `depthSpec` (Rfc8259/DepthSpec.lean), whose counter charges
# no level for an array in a member's value. `depth` is Value.lean's.
mutate "D1 depth counts a scalar as 0 (the convention one off from the parser's)" Rfc8259/Value.lean \
  '  | .null | .bool _ | .num _ | .str _ => 1' \
  '  | .null | .bool _ | .num _ | .str _ => 0' breaks
mutate "D2 depth overcounts an array by one level (the bound no longer holds of what the parser reads)" Rfc8259/Value.lean \
  '  | .arr items => depthItems items + 1' \
  '  | .arr items => depthItems items + 2' breaks
mutate "D3 depth does not count an object's own level (the counter's slip goes unseen)" Rfc8259/Value.lean \
  '  | .obj ms => depthMembers ms + 1' \
  '  | .obj ms => depthMembers ms' breaks
mutate "D4 depthSpec's implementation is the parser that does not charge for an array in a member" Rfc8259/DepthSpec.lean \
  '  impl := fun s d => parse s d' \
  '  impl := fun s d => Slip.parse s d' breaks
# The linear pretty printer (2026-11-12): `Fast.pretty` decides "does it fit?" by measuring only up to the
# remaining width (`fitV`), and writes into one accumulator. `fitV_eq`,
# `fits_eq` and `emitPretty_eq` (Rfc8259/Pretty.lean) prove it is the
# specification (`@[csimp] pretty_eq_fast`). Each mutant is a plausible slip in
# one of the new forms.
mutate "Y1 the fit test ignores the indentation and the member name already on the line" Rfc8259/Pretty.lean \
  '  col ≤ prettyWidth && (fitV (prettyWidth - col) v).isSome' \
  '  (fitV prettyWidth v).isSome' breaks:fits_eq
mutate "Y2 the string pre-check refuses a string that fits exactly (one column too strict)" Rfc8259/Pretty.lean \
  '  if s.length + 2 ≤ b then fit b (strWidth s) else none' \
  '  if s.length + 3 ≤ b then fit b (strWidth s) else none' breaks:fitStr_eq
mutate "Y3 an escaped character is measured as one column" Rfc8259/Pretty.lean \
  '@[inline] def escWidth (c : Char) : Nat := if needsEscape c then (escapeChar c).length else 1' \
  '@[inline] def escWidth (_c : Char) : Nat := 1' breaks:escWidth_eq
mutate "Y4 the measure forgets the space after an item's comma" Rfc8259/Pretty.lean \
  '  | b, v :: vs => ((fitV b v).bind (fit · 2)).bind (fitItems · vs)' \
  '  | b, v :: vs => ((fitV b v).bind (fit · 1)).bind (fitItems · vs)' breaks:fitItems_eq
mutate "Y5 a flat member is written without the space after its colon" Rfc8259/Pretty.lean \
  '  | [(k, v)], acc => emitFlat v (emitString acc k ++ ": ")' \
  '  | [(k, v)], acc => emitFlat v (emitString acc k ++ ":")' breaks:emitFlatMembers_eq
mutate "Y6 a broken array closes on its last item's line" Rfc8259/Pretty.lean \
  "    else ((emitPrettyItems (ind ++ \"  \") (x :: xs) (acc ++ \"[\\n\")).push '\\n' ++ ind).push ']'" \
  "    else ((emitPrettyItems (ind ++ \"  \") (x :: xs) (acc ++ \"[\\n\")) ++ ind).push ']'" breaks:emitPretty_eq
mutate "Y7 a member's value is fitted as if its name took no columns" Rfc8259/Pretty.lean \
  '  | [(k, v)], acc => emitPretty ind (strWidth k + 2) v (emitString (acc ++ ind) k ++ ": ")' \
  '  | [(k, v)], acc => emitPretty ind 0 v (emitString (acc ++ ind) k ++ ": ")' breaks:emitPrettyMembers_eq
# The read-back law (the same change): `parse_pretty` (Rfc8259/PrettyRoundTrip.lean)
# holds of any layout with whitespace only where RFC 8259 §2 allows it, so its
# teeth are the Spec's counter; the bytes are pinned by the kernel-checked
# examples (Rfc8259/PrettyGrammar.lean). Z2 changes the layout in both the
# specification and the fast printer at once (they share the width), which
# neither equality nor read-back can see.
mutate "Z1 prettyReadsBackSpec's implementation is the printer that writes a member name unescaped" Rfc8259/PrettyGrammar.lean \
  '  impl := pretty' \
  '  impl := prettyRawName' breaks:prettyReadsBackSpec
mutate "Z2 the line is 120 columns, not 80 (every committed document's layout moves)" Rfc8259/Pretty.lean \
  'def prettyWidth : Nat := 80' \
  'def prettyWidth : Nat := 120' breaks:pretty_broken_example
# --- 2026-11-12: the umbrella re-exports no Lean.Json view.
mutate "U1 the JSON umbrella re-exports the Lean.Json view again" Rfc8259.lean \
  'public import Rfc8259.ValueFastEq
' \
  'public import Rfc8259.ValueFastEq
public import Rfc8259.LeanJson
' breaks
# --- S5 moved here with JSON from formality-parse's table: RFC 8259's
# digit value; killed by `Number.lean`'s `digitVal_ofNat` and the JSON boundary
# theorems, so it names no killer.
mutate "S5 JSON's digit value is one off" Rfc8259/Lexical.lean \
  '@[inline, expose] def digitVal (b : UInt8) : Nat := (b - 0x30).toNat' \
  '@[inline, expose] def digitVal (b : UInt8) : Nat := (b - 0x31).toNat' breaks
# Line safety (2026-11-15): the printer writes no character
# below U+0020, so a line-framed transport (MCP stdio, an event-stream line)
# needs no re-check. N1 is the Spec's own counter, killed by its `satisfies`;
# N2 is the slip in the printer itself. Measured 2026-11-15: the first to
# refuse it is the older kernel vector `printString_escapes_newline`
# (Theory.lean, built before NoControl.lean), so that is the killer named;
# `escapeChar_noControl` refuses it too but is never reached. N1 is what
# shows the line-safety statement itself has teeth.
mutate "N1 lineSafeSpec's implementation is the printer that writes a line feed raw" Rfc8259/NoControlSpec.lean \
  '  impl := print?' \
  '  impl := Slip.print?' breaks:lineSafeSpec
mutate "N2 the printer writes a line feed in a string raw instead of as \\n" Rfc8259/Lexical.lean \
  "  else if c == '\\n' then \"\\\\n\"" \
  "  else if c == '\\n' then \"\\n\"" breaks:printString_escapes_newline
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
