#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-rfc9112's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Rfc9112` library, where the theorems that rule it out are stated. Run
# under a memory cap (CLAUDE.md, "Cap build memory"). The driver, its exit
# codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's.
#
# Moved from formality-parse's table with the package (slice S3 of the parse
# split, 2026-11-14), unchanged but for the paths: H1–H12 (RFC
# 9112's recipient MUSTs, 2026-11-11) and S3–S4 (S0's decimal facts).
MUT_LIBS=(Rfc9112)
mutations() {
# RFC 9112's recipient MUSTs (2026-11-11): a chunk size is `1*HEXDIG`, the last
# chunk any run of `0`s, a Content-Length `1*DIGIT` — leading zeros included —
# and a response's obs-folds are replaced with SP. Each mutant is the old
# refusal, or a bound or a replacement written one step wrong.
mutate "H1 the decoder refuses a chunk size with a leading zero (the canonical hex of before)" Rfc9112.lean \
  '      if maxChunkSizeDigits < sigDigits szBytes then .error (.chunkTooLarge c.pos szBytes)' \
  '      if maxChunkSizeDigits < sigDigits szBytes || (szBytes.size > 1 && szBytes[0]! == 48) then .error (.chunkTooLarge c.pos szBytes)' breaks
mutate "H2 the last chunk is \`0\` alone, not any run of \`0\`s" Rfc9112.lean \
  '          if n = 0 then
            -- last-chunk: trailers' \
  '          if n = 0 && szBytes.size == 1 then
            -- last-chunk: trailers' breaks
mutate "H3 the chunk-size digit bound is one short of maxChunkSize's digits (refuses 0x1000000)" Rfc9112.lean \
  'def maxChunkSizeDigits : Nat := 7' \
  'def maxChunkSizeDigits : Nat := 6' breaks
mutate "H4 framing refuses a Content-Length with a leading zero (the canonical decimal of before)" Rfc9112.lean \
  '      if !isDecimal v then .error (.malformedContentLength v)' \
  '      if !isCanonicalDecimal v then .error (.malformedContentLength v)' breaks
mutate "H5 the Content-Length digit bound is one short of maxContentLength's digits" Rfc9112.lean \
  'def maxContentLengthDigits : Nat := 13' \
  'def maxContentLengthDigits : Nat := 12' breaks
mutate "H6 the response reader reads the octets as received (obs-fold refused, as before)" Rfc9112.lean \
  '  parseResponseHeadAt (Cursor.ofByteArray (unfoldObsFold b))' \
  '  parseResponseHeadAt (Cursor.ofByteArray b)' breaks
mutate "H7 the unfolding starts at the status line's CRLF (whitespace after the start-line read as a fold)" Rfc9112.lean \
  '      else fields b (i + 2) (i + 2) false (b.extract 0 (i + 2))' \
  '      else fields b i i false (b.extract 0 i)' breaks
mutate "H8 an obs-fold's run is written as received (the CRLF kept)" Rfc9112.lean \
  '  if folded then pushSP out (i - ws) else out ++ b.extract ws i' \
  '  out ++ b.extract ws i' breaks
mutate "H9 the OWS before an obs-fold's CRLF is kept as received (only CRLF and RWS become SP)" Rfc9112.lean \
  '      if owsAt b (i + 2) then fields b (i + 2) ws true out' \
  '      if owsAt b (i + 2) then fields b (i + 2) i true (flush b ws i folded out)' breaks
# The Specs must not be satisfiable by their own counters. Each killer is the
# Spec's own `satisfies`, inside the edited declaration — so named
# sizesSpec and unfoldSpec moved to the plain
# `Rfc9112/KernelChecked.lean` on 2026-11-15: their `rejects`
# evaluate the counter in the kernel, which needs `Parse.Core`'s hidden bodies.
mutate "H10 sizesSpec's implementation is the canonical-hex decoder" Rfc9112/KernelChecked/Chunked.lean \
  '  impl := decodeChunked' \
  '  impl := decodeChunkedCanonical' breaks:sizesSpec
mutate "H11 unfoldSpec's implementation is the reader without the replacement" Rfc9112/KernelChecked/ResponseHead.lean \
  '  impl := parseResponseHead' \
  '  impl := fun b => parseResponseHeadAt (Cursor.ofByteArray b)' breaks:unfoldSpec
# lengthSpec moved to `Rfc9112/KernelChecked.lean` on 2026-11-18 with framingSpec
# its `rejects` runs `framing`, whose body is hidden.
mutate "H12 lengthSpec's implementation is the canonical-decimal framing" Rfc9112/KernelChecked/Framing.lean \
  '  impl := framing
  satisfies := framing_readsEveryLength' \
  '  impl := framingCanonical
  satisfies := framing_readsEveryLength' breaks:lengthSpec
# --- 2026-11-12 (parse split, slice S0): the combinator theory,
# the decimal facts and RFC 9110's byte rules moved out of the JSON and HTTP/1.1
# modules into the core and `Rfc9110`. No earlier entry's file moved;
# these pin that the moved rules still have killers where they now live.
# Measured 2026-11-12: S3 is killed in Rfc9112.lean itself
# (`digitsToNat_gt_of_sigDigits`), before `Request.lean`'s
# `digitsToNat_toString'` elaborates; S5 by `Number.lean`'s `digitVal_ofNat`
# and 13 JSON boundary theorems — so neither names a killer.
mutate "S3 Content-Length digits are read one off ('1' is zero)" Rfc9112.lean \
  '  bs.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0' \
  '  bs.foldl (fun acc b => acc * 10 + (b.toNat - 49)) 0' breaks
mutate "S4 HTTP's DIGIT forgets 9" Rfc9112.lean \
  '@[inline, expose] def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57' \
  '@[inline, expose] def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 56' breaks
# --- 2026-11-19, the differential farm's findings against llhttp
# (findings H1, H2, H3 and H5). Each mutant is the fix reverted,
# or written one step wrong.
mutate "M1 a CONNECT's content is framed by its fields (the reader of before: H1 reverted)" Rfc9112.lean \
  '        else if bytesEq rl.method methodConnect && !f.noContent then .error .connectContent' \
  '        else if false then .error .connectContent' breaks:parseRequestHead_connect_noContent
mutate "M2 connectSpec's implementation is the reader that frames a CONNECT by its fields" Rfc9112/KernelChecked/Request.lean \
  '  impl := parseRequestHead
  satisfies := parseRequestHead_connectNoContent' \
  '  impl := parseRequestHeadFramedByFields
  satisfies := parseRequestHead_connectNoContent' breaks:connectSpec
mutate "M3 a CONNECT with Content-Length: 0 is refused too (refusing a conforming peer for nothing)" Rfc9112.lean \
  '        else if bytesEq rl.method methodConnect && !f.noContent then .error .connectContent' \
  '        else if bytesEq rl.method methodConnect && f != .none then .error .connectContent' breaks:requestHeadAt_wire
mutate "M4 no empty line is skipped before the request-line (H2 reverted)" Rfc9112.lean \
  '  | .ok _ rest => rest
  | .err _ => c' \
  '  | .ok _ _ => c
  | .err _ => c' breaks:afterEmptyLine_crlf
mutate "M5 two empty lines are skipped (the declared bound of one, exceeded)" Rfc9112.lean \
  '  | .ok _ rest => rest
  | .err _ => c' \
  '  | .ok _ rest => (match crlf.run rest with | .ok _ r2 => r2 | .err _ => rest)
  | .err _ => c' breaks
mutate "M6 the request-target admits obs-text again (H5 reverted)" Rfc9112.lean \
  '@[inline, expose] def isTargetByte (b : UInt8) : Bool := 0x21 ≤ b && b ≤ 0x7E' \
  '@[inline, expose] def isTargetByte (b : UInt8) : Bool := (0x21 ≤ b && b ≤ 0x7E) || 0x80 ≤ b' breaks:parseRequestHead_target_vchar
# H3 is a type change; reverting the type is not a mutant (it does not
# elaborate: measured VACUOUS, 2026-11-19). The behaviour a String hid is the
# constructor: a mutant that keeps the type and loses the reason is what the
# suite's checkRejectedFor entries refuse.
mutate "M7 the feeder reports every head refusal as one reason (the constructor lost, as a String lost it)" Rfc9112.lean \
  '        | .error e => { phase := .failed (.head e), buf := rest }' \
  '        | .error _ => { phase := .failed .headTooLarge, buf := rest }' suite:rfc9112test
mutate "M8 a truncated body reports its declared length as outstanding (found while typing H3)" Rfc9112.lean \
  '  | .body _ n _ => .error (.closedInBody (n - s.buf.size))' \
  '  | .body _ n _ => .error (.closedInBody n)' suite:rfc9112test
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
