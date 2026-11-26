-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
public import Rfc3986.Grammar
import KernelDecide

public section
@[expose] section

/-!
# `Tls.ServerIdentity` — the name a client asks for, and why a certificate was refused

Two decisions `c/tls.c` used to make on its own, from a C string, now made
here in Lean where they can be stated.

## 1. What the host *is*: the name SNI carries and the certificate is checked for

RFC 6066 §3, Server Name Indication: *"`HostName` contains the fully qualified
DNS hostname of the server … represented as a byte string using ASCII encoding
without a trailing dot. … Literal IPv4 and IPv6 addresses are not permitted in
`HostName`."*

Until 2026-11-10 the binding called `SSL_set_tlsext_host_name(ssl, host)` on
every host, IP literals included, under a comment claiming OpenSSL refuses an
IP literal there. It does not: OpenSSL 3.6.2's `SSL_set_tlsext_host_name`
checks only the length (found reading its source on `agent-rfc9110-missing`),
so `https://127.0.0.1/` sent `127.0.0.1` as SNI — a protocol element RFC 6066
forbids. The verification side was right by accident: `SSL_set1_host` parses
the same string as an IP address when it can and checks an iPAddress SAN.

So the host is now classified **once, here**, into a `ServerName`:

* `ipv4` / `ipv6` — RFC 3986 §3.2.2's `IPv4address`, or its `IPv6address`
  bare or inside `[ ]` (the `IP-literal` form). **No SNI**; the certificate is
  checked for an iPAddress SAN (RFC 5280 §4.2.1.6; RFC 6125 §1.7.2: an IP
  address is not a DNS-ID).
* `dns` — an RFC 1123 §2.1 host name: LDH labels of 1–63 characters, at most
  253 in all, **the last not all digits** (RFC 1123 §2.1: *"a valid host name
  can never have the dotted-decimal form #.#.#.#, since at least the
  highest-level component label will be alphabetic"*). One trailing dot is
  removed, because RFC 6066 wants none. **SNI carries it**, and the
  certificate is checked for it as a DNS-ID.
* anything else — **no `ServerName`**: `Tls.connect` refuses it before dialling
  (`TlsError.refused`). That is a host which is neither a DNS name a
  certificate can bind nor an IP literal: `0177.0.0.1` (glibc reads octal),
  `2130706433`, `under_score.example`, a non-ASCII U-label. Each of these would
  have been sent as SNI and checked as a DNS-ID that no CA issues.

The precedence — an IP literal before a name — is RFC 3986 §3.2.2's own:
*"If host matches the rule for IPv4address, then it should be considered an
IPv4 address literal and not a reg-name."*

The C side receives the decision as a byte (`ServerName.kindByte`) and the
reference identity as a string, and branches on the byte only: SNI and
`X509_VERIFY_PARAM_set1_host` for `0`, `X509_VERIFY_PARAM_set1_ip_asc` and no
SNI for `1`. It no longer calls `SSL_set1_host`, whose own IP-or-name guess
(`ossl_a2i_ipadd`) is a second classifier that could disagree with this one.

## 2. Why a certificate was refused

`CertFailure` is what the binding reports when the peer's identity could not be
established: no trust anchor at all (ours to fix), or OpenSSL's
`SSL_get_verify_result` code. `CertFailure.problem` classifies the code by
what an operator does about it; a caller's *action* is the same for all of
them — never retry, never "retry without verification", record it — which is
why they share one `TlsError` constructor and one `HttpClient` failure class.

TheoDD-comment-required: regression theorem added — `sniSpec` (counter:
`legacySni`, the host verbatim, which sends `127.0.0.1`) and
`ofHost?_ipLiteral_noSni`; mutation-checked by making `sni` return the
identity for an IPv4 name (`sniSpec.satisfies` fails).
-/

namespace Tls

open Rfc3986 Rfc3986.Grammar

/-! ## The DNS host name grammar (RFC 1123 §2.1, RFC 1035 §2.3.4) -/

/-- RFC 952's `let-dig-hyp`, which RFC 1123 §2.1 keeps: an ASCII letter, a
digit, or `-`. -/
def isLdh (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '-'

/-- An ASCII digit. -/
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- A label: 1 to 63 LDH characters (RFC 1035 §2.3.4), not beginning or
ending with a hyphen (RFC 952; RFC 1123 §2.1 allows a leading digit). -/
def isLabel (l : List Char) : Bool :=
  !l.isEmpty && decide (l.length ≤ 63) && l.all isLdh &&
    l.head? != some '-' && l.getLast? != some '-'

/-- The dot-separated labels of a name (structural, so the kernel evaluates
it; `List.splitOn` is not). -/
def labels : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match labels cs with
    | [] => [[c]]
    | l :: ls => if c = '.' then [] :: l :: ls else (c :: l) :: ls

/-- **A DNS host name**, written without a trailing dot: at most 253
characters, every label `isLabel`, and the last label not all digits. -/
def isDnsName (cs : List Char) : Bool :=
  decide (cs.length ≤ 253) && (labels cs).all isLabel &&
    match (labels cs).getLast? with
    | some l => !l.all isDigitChar
    | none => false

/-- A host name as SNI carries it and as a DNS-ID is checked. -/
structure DnsName where
  value : String
  valid : isDnsName value.toList = true := by kernel_decide
  deriving Repr

/-- `"[" inner "]"`: the inside of an IP-literal's brackets. -/
def bracketed : List Char → Option (List Char)
  | '[' :: rest => if rest.getLast? = some ']' then some rest.dropLast else none
  | _ => none

theorem bracketed_wrap (inner : List Char) : bracketed ('[' :: (inner ++ [']'])) = some inner := by
  simp [bracketed]

/-- A trailing dot removed (RFC 6066 §3: "without a trailing dot"). -/
def stripDot (cs : List Char) : List Char :=
  if cs.getLast? = some '.' then cs.dropLast else cs

/-! ## `ServerName` -/

/-- **What a TLS client names its peer by.** -/
inductive ServerName where
  /-- A DNS host name: sent as SNI, checked as a DNS-ID. -/
  | dns (name : DnsName)
  /-- An RFC 3986 `IPv4address`: no SNI, checked as an iPAddress SAN. -/
  | ipv4 (literal : String) (valid : IPv4address.accepts literal.toList = true)
  /-- An RFC 3986 `IPv6address`, without brackets: no SNI, checked as an
  iPAddress SAN. -/
  | ipv6 (literal : String) (valid : IPv6address.accepts literal.toList = true)

namespace ServerName

/-- **The classifier.** An IP literal first (RFC 3986 §3.2.2's precedence),
then a DNS host name with one trailing dot removed, otherwise nothing. -/
def ofHost? (host : String) : Option ServerName :=
  if h4 : IPv4address.accepts host.toList = true then some (.ipv4 host h4)
  else if h6 : IPv6address.accepts host.toList = true then some (.ipv6 host h6)
  else match bracketed host.toList with
    | some inner =>
      if hb : IPv6address.accepts (String.ofList inner).toList = true then
        some (.ipv6 (String.ofList inner) hb)
      else none
    | none =>
      let n := String.ofList (stripDot host.toList)
      if hd : isDnsName n.toList = true then some (.dns ⟨n, hd⟩) else none

/-- **The SNI `HostName`** (RFC 6066 §3): the name for a DNS name, nothing for
an address. -/
def sni : ServerName → Option String
  | .dns n => some n.value
  | .ipv4 .. | .ipv6 .. => none

/-- The reference identity the certificate is checked against: the DNS-ID, or
the address an iPAddress SAN must hold. -/
def identity : ServerName → String
  | .dns n => n.value
  | .ipv4 l _ | .ipv6 l _ => l

/-- **The one place a `ServerName` becomes a C argument**: `0` — SNI and a
DNS-ID; `1` — an IP-ID and no SNI. `c/tls.c` branches on this byte and on
nothing else. -/
def kindByte : ServerName → UInt8
  | .dns _ => 0
  | .ipv4 .. | .ipv6 .. => 1

/-- The byte the C branches on and the SNI decision cannot drift apart. -/
theorem kindByte_eq_zero_iff (n : ServerName) : n.kindByte = 0 ↔ n.sni.isSome := by
  cases n <;> simp [kindByte, sni]

/-- SNI, when sent, is the reference identity: the server is asked for the
same name the certificate is checked for. -/
theorem sni_eq_identity (n : ServerName) (s : String) (h : n.sni = some s) : s = n.identity := by
  cases n <;> simp_all [sni, identity]

end ServerName

/-! ## What is proved -/

/-- **An IP literal**, as RFC 3986 §3.2.2 writes one: an `IPv4address`, an
`IPv6address`, or an `IPv6address` in brackets. -/
def IsIpLiteral (host : String) : Prop :=
  IPv4address.Lang host.toList ∨ IPv6address.Lang host.toList ∨
    ∃ inner, host.toList = '[' :: (inner ++ [']']) ∧ IPv6address.Lang inner

/-- **No IP literal is sent as SNI** (RFC 6066 §3: "Literal IPv4 and IPv6
addresses are not permitted in HostName"). Whatever `ofHost?` makes of an IP
literal carries no SNI. -/
theorem ofHost?_ipLiteral_noSni (host : String) (h : IsIpLiteral host) :
    ∀ n, ServerName.ofHost? host = some n → n.sni = none := by
  intro n hn
  unfold ServerName.ofHost? at hn
  split at hn
  · cases hn; rfl
  · split at hn
    · cases hn; rfl
    · rename_i h4 h6
      rcases h with h | h | ⟨inner, hi, h⟩
      · exact absurd ((Abnf.accepts_iff IPv4address_wf).mpr h) h4
      · exact absurd ((Abnf.accepts_iff IPv6address_wf).mpr h) h6
      · rw [hi, bracketed_wrap] at hn
        simp only at hn
        split at hn
        · cases hn; rfl
        · cases hn

/-- **A DNS name is sent as SNI, exactly**: a host that is not an IP literal
and whose trailing-dot-free form is a DNS host name has the SNI that form.
With `ofHost?_ipLiteral_noSni`: SNI is present iff the host is a DNS name. -/
theorem ofHost?_dns_sni (host : String) (h4 : IPv4address.accepts host.toList = false)
    (h6 : IPv6address.accepts host.toList = false) (hb : bracketed host.toList = none)
    (hd : isDnsName (stripDot host.toList) = true) :
    (ServerName.ofHost? host).bind ServerName.sni = some (String.ofList (stripDot host.toList)) := by
  unfold ServerName.ofHost?
  simp only [h4, h6, hb, Bool.false_eq_true, ↓reduceDIte, String.toList_ofList, hd,
    Option.bind_some, ServerName.sni]

/-- **SNI is present iff the host classified as a DNS name**, for every host:
the two `ServerName` arms that carry an address carry no SNI. -/
theorem ofHost?_sni_isSome_iff (host : String) :
    ((ServerName.ofHost? host).bind ServerName.sni).isSome ↔
      ∃ d, ServerName.ofHost? host = some (.dns d) := by
  cases h : ServerName.ofHost? host with
  | none => simp
  | some n => cases n <;> simp [ServerName.sni]

/-! ## The rule has teeth -/

/-- An SNI chooser: the `HostName` a client sends for a host, if any. -/
abbrev SniChooser := String → Option String

/-- **The SNI rule**: never for an IP literal; for a DNS name, exactly the
name. -/
def SniRule (f : SniChooser) : Prop :=
  (∀ host, IsIpLiteral host → f host = none) ∧
    ∀ host d, ServerName.ofHost? host = some (.dns d) → f host = some d.value

/-- What `Tls.connect` sends. -/
def chooseSni : SniChooser := fun host => (ServerName.ofHost? host).bind ServerName.sni

theorem chooseSni_rule : SniRule chooseSni := by
  refine ⟨fun host h => ?_, fun host d h => by simp [chooseSni, h, ServerName.sni]⟩
  cases hn : ServerName.ofHost? host with
  | none => simp [chooseSni, hn]
  | some n => simp [chooseSni, hn, ofHost?_ipLiteral_noSni host h n hn]

/-- **Before 2026-11-10**: the host, verbatim, whatever it is —
`SSL_set_tlsext_host_name(ssl, host)` on every connection. -/
def legacySni : SniChooser := some

/-- `127.0.0.1` is an `IPv4address`, by the kernel. -/
theorem loopback_ipv4 : IPv4address.accepts "127.0.0.1".toList = true := by kernel_decide

/-- **`Formality.Spec`: an IP literal is never sent as SNI.** The counter is
the binding as it was, which sends `127.0.0.1`. -/
def sniSpec : Formality.Spec SniChooser where
  prop := SniRule
  impl := chooseSni
  satisfies := chooseSni_rule
  counter := legacySni
  rejects := fun h => by
    have := h.1 "127.0.0.1" (.inl ((Abnf.accepts_iff IPv4address_wf).mp loopback_ipv4))
    cases this

/-! ## Kernel-checked classifications -/

theorem sni_dns : chooseSni "accounts.google.com" = some "accounts.google.com" := by kernel_decide
theorem sni_trailingDot : chooseSni "example.com." = some "example.com" := by kernel_decide
theorem sni_localhost : chooseSni "localhost" = some "localhost" := by kernel_decide
theorem sni_ipv4 : chooseSni "192.0.2.1" = none ∧ (ServerName.ofHost? "192.0.2.1").isSome = true := by
  kernel_decide
theorem sni_ipv6 : chooseSni "::1" = none ∧ (ServerName.ofHost? "[::1]").map ServerName.identity = some "::1" := by
  kernel_decide
/-- glibc reads `0177.0.0.1` as octal, `127.0.0.1`; RFC 3986 does not read it
as an `IPv4address`, and it is not a host name (its last label is all
digits). Neither, so refused. -/
theorem refused_octal : (ServerName.ofHost? "0177.0.0.1").isNone = true := by kernel_decide
theorem refused_integer : (ServerName.ofHost? "2130706433").isNone = true := by kernel_decide
theorem refused_underscore : (ServerName.ofHost? "under_score.example").isNone = true := by kernel_decide
theorem refused_empty : (ServerName.ofHost? "").isNone = true := by kernel_decide

/-! ## Why a certificate was refused -/

/-- **What the binding reports when the peer's identity was not
established.** Raw: the classification is `problem`, a pure function of it. -/
inductive CertFailure where
  /-- No trust anchor could be loaded, so nothing could be verified: a
  deployment defect, ours. -/
  | noTrustStore (detail : String)
  /-- X.509 verification refused the peer: `code` is
  `SSL_get_verify_result`, `detail` OpenSSL's text for it. **Never `0`**
  (`failed`): `0` is `X509_V_OK`, the verdict that the chain and the name
  verified, so a refusal carrying it would be a failure that says the peer
  passed. `c/tls.c` builds this constructor only for a non-zero result, and
  `mk_cert_error` refuses `0` (an `internal` error instead); the type is the
  statement, the C's check is the FFI keeping it. A proof, so erased: the
  constructor still has the two object fields `c/tls.c` fills. -/
  | rejected (code : Nat) (detail : String) (failed : code ≠ 0 := by decide)
  deriving Repr, DecidableEq, Inhabited

/-- **Why**, in the terms an operator acts on. Every one means the same thing
to a caller: the peer is not who the URL names, as far as we can tell; do not
send, do not retry, record it. -/
inductive CertProblem where
  /-- No trust store: fix the deployment (`SSL_CERT_FILE`). -/
  | noTrustAnchor
  /-- The chain does not end at a trusted anchor: self-signed, unknown or
  untrusted issuer. -/
  | untrusted
  /-- The certificate does not name the host (DNS-ID) or address (IP-ID). -/
  | nameMismatch
  /-- Past `notAfter`. -/
  | expired
  /-- Before `notBefore`. -/
  | notYetValid
  /-- Revoked (only when a CRL was consulted; this binding loads none). -/
  | revoked
  /-- Any other refusal, with OpenSSL's code: a bad signature, a CA without
  `CA:TRUE`, a chain too long, a wrong purpose. -/
  | invalid (code : Nat)
  deriving Repr, DecidableEq

/-- OpenSSL's `X509_V_ERR_*` codes (`openssl/x509_vfy.h`, 3.6.2) as the
problem they report. -/
def CertProblem.ofVerifyCode : Nat → CertProblem
  | 2 | 18 | 19 | 20 | 21 | 27 => .untrusted
    -- UNABLE_TO_GET_ISSUER_CERT, DEPTH_ZERO_SELF_SIGNED_CERT,
    -- SELF_SIGNED_CERT_IN_CHAIN, UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
    -- UNABLE_TO_VERIFY_LEAF_SIGNATURE, CERT_UNTRUSTED
  | 62 | 64 => .nameMismatch      -- HOSTNAME_MISMATCH, IP_ADDRESS_MISMATCH
  | 10 => .expired                -- CERT_HAS_EXPIRED
  | 9 => .notYetValid             -- CERT_NOT_YET_VALID
  | 23 => .revoked                -- CERT_REVOKED
  | c => .invalid c

def CertFailure.problem : CertFailure → CertProblem
  | .noTrustStore _ => .noTrustAnchor
  | .rejected code _ _ => CertProblem.ofVerifyCode code

def CertProblem.toString : CertProblem → String
  | .noTrustAnchor => "no CA trust store"
  | .untrusted => "not issued by a trusted CA"
  | .nameMismatch => "does not name the host"
  | .expired => "expired"
  | .notYetValid => "not yet valid"
  | .revoked => "revoked"
  | .invalid c => s!"invalid (X509 verify code {c})"

instance : ToString CertProblem := ⟨CertProblem.toString⟩

def CertFailure.toString (f : CertFailure) : String :=
  match f with
  | .noTrustStore d => s!"{f.problem}: {d}"
  | .rejected c d _ => s!"{f.problem} (X509 verify code {c}): {d}"

instance : ToString CertFailure := ⟨CertFailure.toString⟩

/-- **Every refusal carries a failing verify code**: `X509_V_OK` is never a
`CertFailure`. By type (`rejected`'s `failed`). -/
theorem CertFailure.code_ne_zero {c : Nat} {d : String} {h : c ≠ 0} :
    (CertFailure.rejected c d h).problem ≠ .invalid 0 := by
  simp only [CertFailure.problem, CertProblem.ofVerifyCode]
  split <;> simp_all

/-- **No `CertFailure` is classified as the success code**: `problem` never
answers `invalid 0`, for every failure the type admits. Until 2026-11-10
`rejected 0 ""` was a value, and `problem` said "invalid (X509 verify code
0)" of a verdict that meant *verified*. -/
theorem CertFailure.problem_ne_ok (f : CertFailure) : f.problem ≠ .invalid 0 := by
  cases f with
  | noTrustStore => simp [CertFailure.problem]
  | rejected c d h => exact CertFailure.code_ne_zero

end Tls
