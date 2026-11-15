-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Abnf
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Rfc3986.Abnf

/-!
# `Rfc3986.Grammar` — Appendix A, "Collected ABNF for URI", as data

Every rule of RFC 3986's Appendix A, in the order and the words the
appendix uses, plus the three core rules of RFC 5234 Appendix B.1 it relies
on (`ALPHA`, `DIGIT`, `HEXDIG`). This is **the single source** of "what is
a URI": the typed values of `Rfc3986.Reference` are valid when their
components are in these languages, the parser is proved to accept exactly
this language, and the requirement catalogue's definition rows are proved by
pointing here.

Reading guide: `a ⊹ b` is concatenation, `a ⫽ b` alternatives, `ch c` a
one-character literal, `str "…"` a literal string, `opt a` is `[ a ]`,
`star a` is `*a`, `atLeast n a` is `n*a`, `upTo n a` is `*n a`, `times n a`
is `n a`, and `between m n a` is `m*n a`.

Each rule's `Abnf.WF` (repetition bodies are not nullable) is decided by the
kernel below, so `Abnf.accepts` decides every rule's language
(`Abnf.accepts_iff`).
-/

public section

namespace Rfc3986.Grammar

open Abnf

/-! Every rule below is `@[expose]`d, one by one (FP-cgdv0as7): this file is
RFC 3986 Appendix A (and RFC 5234 B.1) written down as DATA. A rule's body is
the RFC's text, the interface itself, not an implementation of it; dependents
and this package decide `WF` and `accepts` over it in the kernel. The eight
combinators (`ch` … `between`) are ABNF's own operators (RFC 5234 §3.6–§3.8)
under a name, alias combinators: a rule that uses them unfolds to the same
`Abnf` value, which is what a client deciding over the rule reduces. -/

/-! ## Notation -/

/-- Concatenation, `a b`. -/
scoped infixr:65 " ⊹ " => Abnf.seq
/-- Alternatives, `a / b`. -/
scoped infixr:60 " ⫽ " => Abnf.alt

/-- A one-character literal: `"/"`. -/
@[expose] def ch (c : Char) : Abnf := .lit [c]
/-- A literal: `"::"`. -/
@[expose] def str (s : String) : Abnf := .lit s.toList
/-- `[ a ]` (RFC 5234 §3.8). -/
@[expose] def opt (a : Abnf) : Abnf := .rep 0 (some 1) a
/-- `*a` (RFC 5234 §3.6). -/
@[expose] def star (a : Abnf) : Abnf := .rep 0 none a
/-- `n*a`. -/
@[expose] def atLeast (n : Nat) (a : Abnf) : Abnf := .rep n none a
/-- `*n a`. -/
@[expose] def upTo (n : Nat) (a : Abnf) : Abnf := .rep 0 (some n) a
/-- `n a` (RFC 5234 §3.7). -/
@[expose] def times (n : Nat) (a : Abnf) : Abnf := .rep n (some n) a
/-- `m*n a`. -/
@[expose] def between (m n : Nat) (a : Abnf) : Abnf := .rep m (some n) a

/-! ## RFC 5234 Appendix B.1, the core rules RFC 3986 uses -/

/-- `ALPHA = %x41-5A / %x61-7A ; A-Z / a-z` -/
@[expose] def ALPHA : Abnf := .range 'A' 'Z' ⫽ .range 'a' 'z'
/-- `DIGIT = %x30-39 ; 0-9` -/
@[expose] def DIGIT : Abnf := .range '0' '9'
/-- `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"` — literals, so
either case (RFC 5234 §2.3; RFC 3986 §2.1: *"The uppercase hexadecimal
digits 'A' through 'F' are equivalent to the lowercase digits 'a' through
'f', respectively."*) -/
@[expose] def HEXDIG : Abnf := DIGIT ⫽ ch 'A' ⫽ ch 'B' ⫽ ch 'C' ⫽ ch 'D' ⫽ ch 'E' ⫽ ch 'F'

/-! ## Appendix A -/

/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="` -/
@[expose] def subDelims : Abnf :=
  ch '!' ⫽ ch '$' ⫽ ch '&' ⫽ ch '\'' ⫽ ch '(' ⫽ ch ')' ⫽ ch '*' ⫽ ch '+' ⫽ ch ',' ⫽ ch ';' ⫽ ch '='
/-- `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"` -/
@[expose] def genDelims : Abnf := ch ':' ⫽ ch '/' ⫽ ch '?' ⫽ ch '#' ⫽ ch '[' ⫽ ch ']' ⫽ ch '@'
/-- `reserved = gen-delims / sub-delims` -/
@[expose] def reserved : Abnf := genDelims ⫽ subDelims
/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` -/
@[expose] def unreserved : Abnf := ALPHA ⫽ DIGIT ⫽ ch '-' ⫽ ch '.' ⫽ ch '_' ⫽ ch '~'
/-- `pct-encoded = "%" HEXDIG HEXDIG` -/
@[expose] def pctEncoded : Abnf := ch '%' ⊹ HEXDIG ⊹ HEXDIG

/-- `pchar = unreserved / pct-encoded / sub-delims / ":" / "@"` -/
@[expose] def pchar : Abnf := unreserved ⫽ pctEncoded ⫽ subDelims ⫽ ch ':' ⫽ ch '@'
/-- `query = *( pchar / "/" / "?" )` -/
@[expose] def query : Abnf := star (pchar ⫽ ch '/' ⫽ ch '?')
/-- `fragment = *( pchar / "/" / "?" )` -/
@[expose] def fragment : Abnf := star (pchar ⫽ ch '/' ⫽ ch '?')

/-- `segment = *pchar` -/
@[expose] def segment : Abnf := star pchar
/-- `segment-nz = 1*pchar` -/
@[expose] def segmentNz : Abnf := atLeast 1 pchar
/-- `segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )`
— *"non-zero-length segment without any colon ":""* -/
@[expose] def segmentNzNc : Abnf := atLeast 1 (unreserved ⫽ pctEncoded ⫽ subDelims ⫽ ch '@')

/-- `path-abempty = *( "/" segment )` — *"begins with "/" or is empty"* -/
@[expose] def pathAbempty : Abnf := star (ch '/' ⊹ segment)
/-- `path-absolute = "/" [ segment-nz *( "/" segment ) ]` — *"begins with "/"
but not "//""* -/
@[expose] def pathAbsolute : Abnf := ch '/' ⊹ opt (segmentNz ⊹ star (ch '/' ⊹ segment))
/-- `path-noscheme = segment-nz-nc *( "/" segment )` — *"begins with a
non-colon segment"* -/
@[expose] def pathNoscheme : Abnf := segmentNzNc ⊹ star (ch '/' ⊹ segment)
/-- `path-rootless = segment-nz *( "/" segment )` — *"begins with a segment"* -/
@[expose] def pathRootless : Abnf := segmentNz ⊹ star (ch '/' ⊹ segment)
/-- `path-empty = 0<pchar>` — *"zero characters"* -/
@[expose] def pathEmpty : Abnf := times 0 pchar
/-- `path = path-abempty / path-absolute / path-noscheme / path-rootless / path-empty` -/
@[expose] def path : Abnf := pathAbempty ⫽ pathAbsolute ⫽ pathNoscheme ⫽ pathRootless ⫽ pathEmpty

/-- `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35` -/
@[expose] def decOctet : Abnf :=
  DIGIT
  ⫽ .range '1' '9' ⊹ DIGIT
  ⫽ ch '1' ⊹ times 2 DIGIT
  ⫽ ch '2' ⊹ .range '0' '4' ⊹ DIGIT
  ⫽ str "25" ⊹ .range '0' '5'
/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
@[expose] def IPv4address : Abnf := decOctet ⊹ ch '.' ⊹ decOctet ⊹ ch '.' ⊹ decOctet ⊹ ch '.' ⊹ decOctet
/-- `h16 = 1*4HEXDIG` -/
@[expose] def h16 : Abnf := between 1 4 HEXDIG
/-- `ls32 = ( h16 ":" h16 ) / IPv4address` -/
@[expose] def ls32 : Abnf := (h16 ⊹ ch ':' ⊹ h16) ⫽ IPv4address
/-- `h16 ":"`, the unit IPv6address repeats. -/
@[expose] def h16c : Abnf := h16 ⊹ ch ':'
/-- The nine alternatives of `IPv6address`, as the appendix lays them out. -/
@[expose] def IPv6address : Abnf :=
                                                 times 6 h16c ⊹ ls32
  ⫽                                  str "::" ⊹ times 5 h16c ⊹ ls32
  ⫽ opt h16                        ⊹ str "::" ⊹ times 4 h16c ⊹ ls32
  ⫽ opt (upTo 1 h16c ⊹ h16)        ⊹ str "::" ⊹ times 3 h16c ⊹ ls32
  ⫽ opt (upTo 2 h16c ⊹ h16)        ⊹ str "::" ⊹ times 2 h16c ⊹ ls32
  ⫽ opt (upTo 3 h16c ⊹ h16)        ⊹ str "::" ⊹ h16c ⊹ ls32
  ⫽ opt (upTo 4 h16c ⊹ h16)        ⊹ str "::" ⊹ ls32
  ⫽ opt (upTo 5 h16c ⊹ h16)        ⊹ str "::" ⊹ h16
  ⫽ opt (upTo 6 h16c ⊹ h16)        ⊹ str "::"
/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
@[expose] def IPvFuture : Abnf := ch 'v' ⊹ atLeast 1 HEXDIG ⊹ ch '.' ⊹ atLeast 1 (unreserved ⫽ subDelims ⫽ ch ':')
/-- `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
@[expose] def IPliteral : Abnf := ch '[' ⊹ (IPv6address ⫽ IPvFuture) ⊹ ch ']'
/-- `reg-name = *( unreserved / pct-encoded / sub-delims )` -/
@[expose] def regName : Abnf := star (unreserved ⫽ pctEncoded ⫽ subDelims)
/-- `host = IP-literal / IPv4address / reg-name` -/
@[expose] def host : Abnf := IPliteral ⫽ IPv4address ⫽ regName
/-- `port = *DIGIT` -/
@[expose] def port : Abnf := star DIGIT
/-- `userinfo = *( unreserved / pct-encoded / sub-delims / ":" )` -/
@[expose] def userinfo : Abnf := star (unreserved ⫽ pctEncoded ⫽ subDelims ⫽ ch ':')
/-- `authority = [ userinfo "@" ] host [ ":" port ]` -/
@[expose] def authority : Abnf := opt (userinfo ⊹ ch '@') ⊹ host ⊹ opt (ch ':' ⊹ port)

/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
@[expose] def scheme : Abnf := ALPHA ⊹ star (ALPHA ⫽ DIGIT ⫽ ch '+' ⫽ ch '-' ⫽ ch '.')

/-- `hier-part = "//" authority path-abempty / path-absolute / path-rootless / path-empty` -/
@[expose] def hierPart : Abnf := (str "//" ⊹ authority ⊹ pathAbempty) ⫽ pathAbsolute ⫽ pathRootless ⫽ pathEmpty
/-- `relative-part = "//" authority path-abempty / path-absolute / path-noscheme / path-empty` -/
@[expose] def relativePart : Abnf := (str "//" ⊹ authority ⊹ pathAbempty) ⫽ pathAbsolute ⫽ pathNoscheme ⫽ pathEmpty

/-- `URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ]` -/
@[expose] def URI : Abnf := scheme ⊹ ch ':' ⊹ hierPart ⊹ opt (ch '?' ⊹ query) ⊹ opt (ch '#' ⊹ fragment)
/-- `relative-ref = relative-part [ "?" query ] [ "#" fragment ]` -/
@[expose] def relativeRef : Abnf := relativePart ⊹ opt (ch '?' ⊹ query) ⊹ opt (ch '#' ⊹ fragment)
/-- `URI-reference = URI / relative-ref` -/
@[expose] def URIreference : Abnf := URI ⫽ relativeRef
/-- `absolute-URI = scheme ":" hier-part [ "?" query ]` -/
@[expose] def absoluteURI : Abnf := scheme ⊹ ch ':' ⊹ hierPart ⊹ opt (ch '?' ⊹ query)

/-! ## Every rule is decidable by the recognizer -/

theorem URIreference_wf : URIreference.WF = true := by decide
theorem absoluteURI_wf : absoluteURI.WF = true := by decide
theorem scheme_wf : scheme.WF = true := by decide
theorem userinfo_wf : userinfo.WF = true := by decide
theorem host_wf : host.WF = true := by decide
theorem port_wf : port.WF = true := by decide
theorem authority_wf : authority.WF = true := by decide
theorem path_wf : path.WF = true := by decide
theorem pathAbempty_wf : pathAbempty.WF = true := by decide
theorem pathAbsolute_wf : pathAbsolute.WF = true := by decide
theorem pathNoscheme_wf : pathNoscheme.WF = true := by decide
theorem pathRootless_wf : pathRootless.WF = true := by decide
theorem pathEmpty_wf : pathEmpty.WF = true := by decide
theorem query_wf : query.WF = true := by decide
theorem fragment_wf : fragment.WF = true := by decide
theorem segment_wf : segment.WF = true := by decide
theorem IPv4address_wf : IPv4address.WF = true := by decide
theorem IPliteral_wf : IPliteral.WF = true := by decide
theorem regName_wf : regName.WF = true := by decide

end Rfc3986.Grammar
