#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-rfc3986's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Rfc3986` library, where the theorem that rules it out is stated. Run
# under a memory cap: a mutant can send elaboration into unbounded memory use.
# The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and
# `retire`/`equivalent` are formality-core/tool/mutation-driver.sh's.
#
# Started 2026-11-15 from the survivors of a mechanical mutation scan of this
# package (2026-11-14): every entry below SURVIVED every theorem then (some
# were killed only by one test vector), and is here with the theorem that now
# refuses it.
MUT_LIBS=(Rfc3986)
mutations() {
# --- IPv6 words (`Rfc3986.IpValue`)
mutate "V1 h16 admits five hex digits (a 'word' ≥ 2^16, so two addresses collide)" Rfc3986/Grammar.lean \
  '@[expose] def h16 : Abnf := between 1 4 HEXDIG' \
  '@[expose] def h16 : Abnf := between 1 5 HEXDIG' breaks:h16_value
mutate "V2 the :: expands to one zero word too many" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ List.replicate (9 - (wl.length + wr.length)) 0 ++ wr' breaks:ipv6Words_double
mutate "V3 the :: count subtracts the right side's words" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ List.replicate (8 - (wl.length - wr.length)) 0 ++ wr' breaks:ipv6Words_double
mutate "V4 the :: count multiplies the sides' words" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ List.replicate (8 - (wl.length * wr.length)) 0 ++ wr' breaks:ipv6Words_double
mutate "V5 the :: count adds instead of subtracting" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ List.replicate (8 + (wl.length + wr.length)) 0 ++ wr' breaks:ipv6Words_double
mutate "V6 the :: count divides" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ List.replicate (8 / (wl.length + wr.length)) 0 ++ wr' breaks:ipv6Words_double
mutate "V7 replicate's arguments swapped (no zero words at all)" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ List.replicate 0 (8 - (wl.length + wr.length)) ++ wr' breaks:ipv6Words_double
mutate "V10 the :: zero words put after the right-hand groups — still eight 16-bit words and an injective value, so no quantified theorem sees it (the words' MEANING is unproved); the kernel EXAMPLE ipv6_loopback_spellings does" Rfc3986/Dereference.lean \
  '    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr' \
  '    wl ++ wr ++ List.replicate (8 - (wl.length + wr.length)) 0' breaks:ipv6_loopback_spellings
mutate "V8 cutDouble never finds the :: (it is then read as two empty groups)" Rfc3986/Dereference.lean \
  "  | ':' :: ':' :: rest => some ([], rest)" \
  "  | ':' :: ':' :: rest => none" breaks:cutDouble_join
mutate "V9 an IPv4 dec-octet up to 299 (an embedded quad then spills out of its two words)" Rfc3986/Grammar.lean \
  "  ⫽ str \"25\" ⊹ .range '0' '5'" \
  "  ⫽ str \"2\" ⊹ .range '0' '9' ⊹ DIGIT" breaks:decOctet_value
equivalent Rfc3986/Dereference.lean \
  '@[expose] def hexValue (cs : List Char) : Nat := cs.foldl (fun n c => 16 * n + (Percent.hexVal c).getD 0) 0' \
  '@[expose] def hexValue (cs : List Char) : Nat := cs.foldl (fun n c => 16 * n + (Percent.hexVal c).getD 1) 0' \
  "hexValue reads only h16 groups (ipv6Words), whose every character is a HEXDIG, for which hexVal is some; the default is never taken (a scan survivor, classified 2026-11-15)"
# --- each class IS its rule (completeness), not only inside it
mutate "K1 isUnreservedChar drops 'a'" Rfc3986/Classes.lean \
  "  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || \"-._~\".toList.contains c" \
  "  ('a' < c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || \"-._~\".toList.contains c" breaks:isUnreservedChar_iff
mutate "K2 isUnreservedChar drops '0'" Rfc3986/Classes.lean \
  "  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || \"-._~\".toList.contains c" \
  "  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' < c && c ≤ '9') || \"-._~\".toList.contains c" breaks:isUnreservedChar_iff
mutate "K3 isHexDigitChar drops 'a'" Rfc3986/Classes.lean \
  "  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')" \
  "  ('0' ≤ c && c ≤ '9') || ('a' < c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')" breaks:isHexDigitChar_iff
mutate "K4 isHexDigitChar is upper case only" Rfc3986/Classes.lean \
  "  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')" \
  "  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F')" breaks:isHexDigitChar_iff
mutate "K5 Percent.isUnreserved drops '~'" Rfc3986/Percent.lean \
  "    || c == '-' || c == '.' || c == '_' || c == '~'" \
  "    || c == '-' || c == '.' || c == '_'" breaks:isUnreserved_iff
mutate "K6 Percent.isSubDelim's alternatives joined by && (it admits almost nothing)" Rfc3986/Percent.lean \
  "    c == '+' || c == ',' || c == ';' || c == '='" \
  "    c == '+' || c == ',' || c == ';' && c == '='" breaks:isSubDelim_iff
mutate "K7 isFragmentChar admits nothing: encode isFragmentChar percent-encodes every byte" Rfc3986/Percent.lean \
  "  isUnreserved c || isSubDelim c || c == ':' || c == '@' || c == '/' || c == '?'" \
  "  false" breaks:isFragmentChar_iff
mutate "K8 isFragmentChar forgets '?'" Rfc3986/Percent.lean \
  "  isUnreserved c || isSubDelim c || c == ':' || c == '@' || c == '/' || c == '?'" \
  "  isUnreserved c || isSubDelim c || c == ':' || c == '@' || c == '/'" breaks:isFragmentChar_iff
# --- the accessors are the string's components
mutate "A1 UriReference.scheme answers a default" Rfc3986/Reference.lean \
  '@[expose] def scheme (u : UriReference) : Option String := u.toComponents.scheme' \
  '@[expose] def scheme (u : UriReference) : Option String := default' breaks:components_accessors
mutate "A2 UriReference.authority answers a default" Rfc3986/Reference.lean \
  '@[expose] def authority (u : UriReference) : Option Authority := u.toComponents.authority' \
  '@[expose] def authority (u : UriReference) : Option Authority := default' breaks:components_accessors
mutate "A3 UriReference.path answers a default" Rfc3986/Reference.lean \
  '@[expose] def path (u : UriReference) : String := u.toComponents.path' \
  '@[expose] def path (u : UriReference) : String := default' breaks:components_accessors
mutate "A4 UriReference.query answers a default" Rfc3986/Reference.lean \
  '@[expose] def query (u : UriReference) : Option String := u.toComponents.query' \
  '@[expose] def query (u : UriReference) : Option String := default' breaks:components_accessors
mutate "A5 UriReference.fragment answers the query" Rfc3986/Reference.lean \
  '@[expose] def fragment (u : UriReference) : Option String := u.toComponents.fragment' \
  '@[expose] def fragment (u : UriReference) : Option String := u.toComponents.query' breaks:components_accessors
mutate "A6 Uri.scheme answers a default" Rfc3986/Reference.lean \
  '@[expose] def scheme (u : Uri) : String := u.toComponents.scheme.get u.scheme_isSome' \
  '@[expose] def scheme (u : Uri) : String := default' breaks:scheme_eq
# --- The rest of the scan's survivors in these three areas (entries as the
# scan wrote them; its other survivors — `nullable`, `run`, `runRep`,
# `genDelims`, `reserved`, `Grammar.path`, `lowerSafe` — are not yet
# addressed, as README.md says).
mutate 'S1 isSubDelim: c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c ==... (mutation scan @539bebf8)' Rfc3986/Percent.lean $'  c == \'!\' || c == \'$\' || c == \'&\' || c == \'\\\'\' || c == \'(\' || c == \')\' || c == \'*\' ||\n    c == \'+\' || c == \',\' || c == \';\' || c == \'=\'' '  default' breaks:isSubDelim_iff
mutate 'S2 isSubDelim: c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c ==... (mutation scan @db4bd599)' Rfc3986/Percent.lean $'  c == \'!\' || c == \'$\' || c == \'&\' || c == \'\\\'\' || c == \'(\' || c == \')\' || c == \'*\' ||\n    c == \'+\' || c == \',\' || c == \';\' || c == \'=\'' '  false' breaks:isSubDelim_iff
mutate 'S3 isSubDelim: || -> && (mutation scan @3d1d9e1c)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' && c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' breaks:isSubDelim_iff
mutate 'S4 isSubDelim: || -> && (mutation scan @5f52f9e6)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' || c == '"'"'$'"'"' && c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' breaks:isSubDelim_iff
mutate 'S5 isSubDelim: || -> && (mutation scan @2ca18507)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' && c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' breaks:isSubDelim_iff
mutate 'S6 isSubDelim: || -> && (mutation scan @c9e06b07)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' && c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' breaks:isSubDelim_iff
mutate 'S7 isSubDelim: || -> && (mutation scan @e71db5d7)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' && c == '"'"')'"'"' || c == '"'"'*'"'"' ||' breaks:isSubDelim_iff
mutate 'S8 isSubDelim: || -> && (mutation scan @1c491d76)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' && c == '"'"'*'"'"' ||' breaks:isSubDelim_iff
mutate 'S9 isSubDelim: || -> && (mutation scan @6b328ffe)' Rfc3986/Percent.lean '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' ||' '  c == '"'"'!'"'"' || c == '"'"'$'"'"' || c == '"'"'&'"'"' || c == '"'"'\'"'"''"'"' || c == '"'"'('"'"' || c == '"'"')'"'"' || c == '"'"'*'"'"' &&' breaks:isSubDelim_iff
mutate 'S10 isSubDelim: || -> && (mutation scan @8d1c28c0)' Rfc3986/Percent.lean '    c == '"'"'+'"'"' || c == '"'"','"'"' || c == '"'"';'"'"' || c == '"'"'='"'"'' '    c == '"'"'+'"'"' && c == '"'"','"'"' || c == '"'"';'"'"' || c == '"'"'='"'"'' breaks:isSubDelim_iff
mutate 'S11 isSubDelim: || -> && (mutation scan @90ed0c49)' Rfc3986/Percent.lean '    c == '"'"'+'"'"' || c == '"'"','"'"' || c == '"'"';'"'"' || c == '"'"'='"'"'' '    c == '"'"'+'"'"' || c == '"'"','"'"' && c == '"'"';'"'"' || c == '"'"'='"'"'' breaks:isSubDelim_iff
mutate 'S12 isFragmentChar: isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c =... (mutation scan @39966fef)' Rfc3986/Percent.lean '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' '  default' breaks:isFragmentChar_iff
mutate 'S13 isFragmentChar: || -> && (mutation scan @c7981710)' Rfc3986/Percent.lean '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' '  isUnreserved c && isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' breaks:isFragmentChar_iff
mutate 'S14 isFragmentChar: || -> && (mutation scan @51f9292c)' Rfc3986/Percent.lean '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' '  isUnreserved c || isSubDelim c && c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' breaks:isFragmentChar_iff
mutate 'S15 isFragmentChar: || -> && (mutation scan @0a0c2b6f)' Rfc3986/Percent.lean '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' && c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' breaks:isFragmentChar_iff
mutate 'S16 isFragmentChar: || -> && (mutation scan @452a128a)' Rfc3986/Percent.lean '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' && c == '"'"'/'"'"' || c == '"'"'?'"'"'' breaks:isFragmentChar_iff
mutate 'S17 isFragmentChar: || -> && (mutation scan @5d0223a2)' Rfc3986/Percent.lean '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' || c == '"'"'?'"'"'' '  isUnreserved c || isSubDelim c || c == '"'"':'"'"' || c == '"'"'@'"'"' || c == '"'"'/'"'"' && c == '"'"'?'"'"'' breaks:isFragmentChar_iff
mutate 'S18 isHexDigitChar: ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c... (mutation scan @8e915594)' Rfc3986/Classes.lean '  ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c ≤ '"'"'F'"'"')' '  default' breaks:isHexDigitChar_iff
mutate 'S19 isHexDigitChar: ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c... (mutation scan @a7681400)' Rfc3986/Classes.lean '  ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c ≤ '"'"'F'"'"')' '  false' breaks:isHexDigitChar_iff
mutate 'S20 isHexDigitChar: ≤ -> < (mutation scan @1d8e2358)' Rfc3986/Classes.lean '  ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c ≤ '"'"'F'"'"')' '  ('"'"'0'"'"' < c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c ≤ '"'"'F'"'"')' breaks:isHexDigitChar_iff
mutate 'S21 isHexDigitChar: ≤ -> < (mutation scan @f1aa7105)' Rfc3986/Classes.lean '  ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' ≤ c && c ≤ '"'"'F'"'"')' '  ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || ('"'"'a'"'"' ≤ c && c ≤ '"'"'f'"'"') || ('"'"'A'"'"' < c && c ≤ '"'"'F'"'"')' breaks:isHexDigitChar_iff
mutate 'S22 isUnreservedChar: ≤ -> < (mutation scan @8d56c618)' Rfc3986/Classes.lean '  ('"'"'a'"'"' ≤ c && c ≤ '"'"'z'"'"') || ('"'"'A'"'"' ≤ c && c ≤ '"'"'Z'"'"') || ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || "-._~".toList.contains c' '  ('"'"'a'"'"' ≤ c && c ≤ '"'"'z'"'"') || ('"'"'A'"'"' < c && c ≤ '"'"'Z'"'"') || ('"'"'0'"'"' ≤ c && c ≤ '"'"'9'"'"') || "-._~".toList.contains c' breaks:isUnreservedChar_iff
mutate 'S23 fragment: u.toComponents.fragment -> default (mutation scan @a1d7b951)' Rfc3986/Reference.lean '@[expose] def fragment (u : UriReference) : Option String := u.toComponents.fragment' '@[expose] def fragment (u : UriReference) : Option String := default' breaks:components_accessors
mutate 'S24 cutDouble: | '"'"':'"'"' :: '"'"':'"'"' :: rest => some ([], rest)   | c :: rest => (cutDoubl... (mutation scan @44c67567)' Rfc3986/Dereference.lean $'  | \':\' :: \':\' :: rest => some ([], rest)\n  | c :: rest => (cutDouble rest).map fun (l, r) => (c :: l, r)\n  | [] => none' '  := default' breaks:cutDouble_join
# --- The `/.` guard (U2, 2026-11-17): a declared choice where
# RFC 3986 is silent. Each mutant is a plausible way to lose it. G1 and G3 are
# killed first by `dotGuardPath_cases`, the guard's characterization (fires
# exactly without an authority on a //-initial path), and would next be killed
# by the kernel vectors in Examples (`resolve_dot_guard_c`,
# `resolve_authority_unguarded`); G2 by the normal form's statement.
mutate "G1 the guard is dropped: an authority-less //-path is written as is (reads back with an authority)" Rfc3986/Resolve.lean \
  "  if a.isNone && p.take 2 == ['/', '/'] then '/' :: '.' :: p else p" \
  "  p" breaks:dotGuardPath_cases
mutate "G2 normalization skips the guard (a:/..// has no normal form again)" Rfc3986/Normalize.lean \
  '  (UriReference.ofComponents? u.toComponents.normalize.dotGuard).bind Uri.ofReference?' \
  '  (UriReference.ofComponents? u.toComponents.normalize).bind Uri.ofReference?' breaks:normalize?_components
mutate "G3 the guard also fires under an authority (s://h//c becomes s://h/.//c)" Rfc3986/Resolve.lean \
  "  if a.isNone && p.take 2 == ['/', '/'] then '/' :: '.' :: p else p" \
  "  if p.take 2 == ['/', '/'] then '/' :: '.' :: p else p" breaks:dotGuardPath_cases
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
