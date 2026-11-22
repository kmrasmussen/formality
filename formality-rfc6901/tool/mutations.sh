#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-rfc6901's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Rfc6901` library (roots `Rfc6901` and `Rfc6901.All`), where the theorems
# that rule it out are stated. Run under a memory cap: a mutant can send
# elaboration into unbounded memory use. The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire`
# are formality-core/tool/mutation-driver.sh's.
#
# Moved from formality-parse's table with the package (2026-11-14, when RFC
# 6901 became its own package), unchanged but for the paths.
MUT_LIBS=(Rfc6901)
mutations() {
# RFC 6901 JSON Pointer: Rfc6901.lean
# and its kernel-checked tables, Rfc6901/Vectors.lean (a root of
# `Rfc6901.All`, so built here).
mutate "P6901-1 the token printer forgets to escape / (the json-schema emitter's bug)" Rfc6901.lean \
  "  if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]" \
  "  if c = '~' then ['~', '0'] else [c]" breaks:unescapeChars_escapeChars
mutate "P6901-2 ~0 replaced before ~1 (~01 read as /, the mistake RFC 6901 §4 warns of)" Rfc6901.lean \
  'def unescape (s : String) : Option String := String.ofList <$> unescapeChars s.toList' \
  'def unescape (s : String) : Option String := some ((s.replace "~0" "~").replace "~1" "/")' breaks:unescape_escape
mutate "P6901-3 a ~ escaping anything else is read as that character (~2 accepted)" Rfc6901.lean \
  "        else if d = '1' then ('/' :: ·) <\$> unescapeChars rest'
        else none" \
  "        else if d = '1' then ('/' :: ·) <\$> unescapeChars rest'
        else (d :: ·) <\$> unescapeChars rest'" breaks
mutate "P6901-4 a repeated referenced member: the first is taken (JsonValue.lookup's rule, not §4's)" Rfc6901.lean \
  '      | _ :: _ :: _ => fail (.duplicateMember t)' \
  '      | w :: _ :: _ => evalFrom (t :: done) w ts' breaks:evalFrom_duplicate
mutate "P6901-5 - resolves to the last element" Rfc6901.lean \
  '      if t = "-" then fail .pastTheEnd else' \
  '      if t = "-" then (match xs.getLast? with | some w => evalFrom (t :: done) w ts | none => fail .pastTheEnd) else' breaks:evalFrom_dash
mutate "P6901-6 an index may have leading zeros (01 is 1)" Rfc6901.lean \
  "    if '1' ≤ c ∧ c ≤ '9' ∧ cs.all (fun d => '0' ≤ d ∧ d ≤ '9') then" \
  "    if '0' ≤ c ∧ c ≤ '9' ∧ cs.all (fun d => '0' ≤ d ∧ d ≤ '9') then" breaks:arrayIndex?_leading_zero
mutate "P6901-7 the fragment form encodes only % (a space written raw: no URI fragment)" Rfc6901.lean \
  '  String.ofList (Percent.encode Percent.isFragmentChar p.print.toUTF8.data.toList)' \
  "  String.ofList (Percent.encode (fun c => c != '%') p.print.toUTF8.data.toList)" breaks:toFragment_lang
mutate "P6901-8 printSpec's implementation is the printer that forgets /" Rfc6901.lean \
  '  impl := Pointer.print' \
  '  impl := printForgetsSlash' breaks:printSpec
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
