#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-rfc9110's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Rfc9110` library, where the theorems that rule it out are stated. Run
# under a memory cap (CLAUDE.md, "Cap build memory"). The driver, its exit
# codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's.
#
# Moved from formality-parse's table with the package (slice S3 of the parse
# split, 2026-11-14), unchanged but for the paths: S1–S2, RFC
# 9110's byte rules (tchar, field-vchar), placed here by slice S0.
#
# S1 and S2 SURVIVED here from the split until 2026-11-15 (measured: "expected
# breaks, got builds"): their killers were in the packages that import this
# one (formality-rfc6265's `tokenChar_is_tchar`, formality-rfc9112's
# parsers), so this table — which builds only `Rfc9110` — could not see them.
# Each now has a killer stated beside its definition.
MUT_LIBS=(Rfc9110)
mutations() {
# --- 2026-11-12 (parse split, slice S0): the combinator theory,
# the decimal facts and RFC 9110's byte rules moved out of the JSON and HTTP/1.1
# modules into the core and `Rfc9110`. No earlier entry's file moved;
# these pin that the moved rules still have killers where they now live.
# Measured 2026-11-12: S3 is killed in Rfc9112.lean itself
# (`digitsToNat_gt_of_sigDigits`), before `Request.lean`'s
# `digitsToNat_toString'` elaborates; S5 by `Number.lean`'s `digitVal_ofNat`
# and 13 JSON boundary theorems — so neither names a killer.
mutate "S1 tchar admits SP (a method or field name runs on past a space)" Rfc9110.lean \
  '  b == 96 || b == 124 || b == 126' \
  '  b == 96 || b == 124 || b == 126 || b == 32' breaks:isTokenChar_eq_isTChar
mutate "S2 field-vchar admits CR (the bare-CR smuggling primitive)" Rfc9110.lean \
  '  (33 ≤ b && b ≤ 126) || b ≥ 128' \
  '  (33 ≤ b && b ≤ 126) || b ≥ 128 || b == 13' breaks:isFieldVChar_ctl


# --- 2026-11-15: the received media type (`Rfc9110/MediaType.lean`).
# Each is a reader someone would write: the prefix dispatch it replaces (M2),
# and the leniencies a hand-rolled Content-Type parser usually has.
mutate "M1 type/subtype not case-folded (Text/Event-Stream is refused)" Rfc9110/MediaType.lean \
  '      (lowerAscii c :: p.1, p.2)' \
  '      (c :: p.1, p.2)' breaks:prefix_refuses_uppercase
mutate "M2 dispatch by prefix (text/event-streamx is an event stream)" Rfc9110/MediaType.lean \
  '  r.essenceChars == m.essence.toList.map lowerAscii' \
  '  (m.essence.toList.map lowerAscii).isPrefixOf r.essenceChars' breaks:eventStreamSpec
mutate "M3 a quoted-pair is kept, not unescaped (\\\" reads as two characters)" Rfc9110/MediaType.lean \
  "    else if c = '\\\\' then params (.escape n v) r" \
  "    else if c = '\\\\' then params (.quoted n (v ++ [c])) r" breaks:params_quoted
mutate "M4 trailing OWS accepted (text/html<SP> is read)" Rfc9110/MediaType.lean \
  '    if isOws c then params .ows r' \
  '    if isOws c then params .gap r' breaks:trailing_ows_refused
mutate "M5 a repeated parameter accepted (first-wins vs last-wins charset)" Rfc9110/MediaType.lean \
  '  decide (params.map Prod.fst).Nodup' \
  '  true' breaks:duplicate_param_refused
mutate "M6 CR allowed inside a quoted-string" Rfc9110/MediaType.lean \
  "  c == '\\t' || (' ' ≤ c && c ≤ '~') || c.toNat ≥ 0x80" \
  "  c == '\\t' || c == '\\r' || (' ' ≤ c && c ≤ '~') || c.toNat ≥ 0x80" breaks:quoted_cr_refused
mutate "M7 parameter names keep their case (Charset and charset are two parameters)" Rfc9110/MediaType.lean \
  '    else if isTokenChar c then params (.name (n ++ [lowerAscii c])) r' \
  '    else if isTokenChar c then params (.name (n ++ [c])) r' breaks:params_map

# --- 2026-11-19: HTTP-date's two readings (`Rfc9110/Date.lean`).
mutate "D1 the default reads a wrong day-name (lenient by default, as Go/Python do)" Rfc9110/Date.lean \
  '  (parseUnrefined now s).bind Unrefined.consistent?' \
  '  (parseUnrefined now s).map (·.date)' breaks:parse_refines
mutate "D2 the RFC reading checks the day-name again (F1: the epoch is refused)" Rfc9110/Date.lean \
  '    (mk? (windowYear now yy mo.num day h mi s) mo day h mi s).map fun d => ⟨d, w⟩' \
  '    (mk? (windowYear now yy mo.num day h mi s) mo day h mi s).bind fun d => if d.weekday = w then some ⟨d, w⟩ else none' breaks:rfc850Unrefined_complete

}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
