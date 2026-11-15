-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Normalize
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Rfc3986.Normalize

/-!
# `Rfc3986.Dereference` — what a dereferencer checks before it acts (§3.2.2, §7.2, §7.4, §7.5)

The rest of the library is the generic syntax: what a URI *is*. This module
is the part of RFC 3986 that binds an application that *uses* one — that
connects to its host, on its port, and sends its path:

* **Host values (§7.4).** *"If this filtering is performed, literals should
  be converted to numeric form and filtered based on the numeric value, and
  not on a prefix or suffix of the string form."* `Authority.hostValue` is
  the host as a value: an IPv4 address as its 32-bit number, an IPv6 address
  as its 128-bit number (every spelling `::` and leading zeros allow — and
  the embedded dotted quad — gives the same number), a registered name case-
  and percent-normalized (§6.2.2.1, §6.2.2.2), an IPvFuture literal as
  written. A filter written over `HostValue` cannot look at a spelling.
  That the numbers are 32- and 128-bit, an `IPv6address` is exactly eight
  16-bit words whichever of its nine forms spells it, and equal values mean
  equal words, is `Rfc3986.IpValue`'s (`ipv6Words_spec`, `ipv6Value_inj`).
* **`Uri.dereference`.** One function a client runs before it connects; it
  refuses
  - an IPvFuture host: §3.2.2, *"the application should return an
    appropriate error for 'address mechanism not supported'"* — no version
    flag is known here, so every one is that error
    (`Uri.dereference_ipvFuture`);
  - a password in the userinfo: §7.5, *"should be considered an error"*
    (`Uri.dereference_password`);
  - a well-known port (0–1023) other than the scheme's own, unless the
    caller's `PortPolicy` lists it: §7.2, *"Applications should prevent
    dereference of a URI that specifies a TCP port number within the
    'well-known port' range … applications should make such restrictions
    user-configurable"* (`PortPolicy.permits_wellKnown`,
    `PortPolicy.permits_allowed`, `Uri.dereference_wellKnown`).
  What it hands back carries the path and query **as written**: §7.2,
  *"these percent-encodings must not be decoded before transmission"* —
  `Uri.pathAndQuery` is a contiguous piece of the URI's own characters
  (`Uri.pathAndQuery_infix`), not a decoding of them.

The scheme's default port is the caller's argument: this package names no
scheme (a scheme-specific parser on top — formality-mcp's
`McpHttpClient.Endpoint` — supplies 80 for `"http"` and 443 for `"https"`).
-/

public section

namespace Rfc3986

open Grammar

/-! ## Numeric host values (§7.4)

**Exposed: the decision procedure for a literal** (FP-3xbcfa5m). `splitAll`,
`decValue`, `hexValue`, `ipv4Value`, `h16Words`, `groups`, `cutDouble`,
`ipv6Words`, `ipv6Value` and `Authority.hostValue` compute a host's value,
which `formality-oauth`'s `Oauth.classify` (behind
`Oauth.RedirectUri.ofLiteral`) and `formality-url`'s `Url.LoopbackHost` read
to recognise a loopback host; a literal is admitted by kernel evaluation of
them (`Abnf`'s recognizer has the account). Measured by hiding them and
rebuilding the dependents. -/

/-- Split at every `d`: `n` delimiters give `n + 1` pieces. -/
@[expose] def splitAll (d : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = d then [] :: splitAll d cs
    else match splitAll d cs with
      | g :: gs => (c :: g) :: gs
      | [] => [[c]]

/-- A run of decimal digits as its number. -/
@[expose] def decValue (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- A run of hexadecimal digits (either case) as its number. -/
@[expose] def hexValue (cs : List Char) : Nat := cs.foldl (fun n c => 16 * n + (Percent.hexVal c).getD 0) 0

/-- `dec-octet "." dec-octet "." dec-octet "." dec-octet` as its 32-bit value. -/
@[expose] def ipv4Value (cs : List Char) : Nat := (splitAll '.' cs).foldl (fun n g => 256 * n + decValue g) 0

/-- The 16-bit words of `h16` groups; a trailing dotted quad (`ls32`) is two. -/
@[expose] def h16Words (gs : List (List Char)) : List Nat :=
  gs.flatMap fun g => if '.' ∈ g then [ipv4Value g / 65536, ipv4Value g % 65536] else [hexValue g]

/-- The `:`-separated groups of a run (none for an empty run). -/
@[expose] def groups : List Char → List (List Char)
  | [] => []
  | cs => splitAll ':' cs

/-- Everything before the first `::` and everything after it. -/
@[expose] def cutDouble : List Char → Option (List Char × List Char)
  | ':' :: ':' :: rest => some ([], rest)
  | c :: rest => (cutDouble rest).map fun (l, r) => (c :: l, r)
  | [] => none

/-- An `IPv6address`'s eight 16-bit words: the `::` stands for as many zero
words as the groups around it leave out. -/
@[expose] def ipv6Words (cs : List Char) : List Nat :=
  match cutDouble cs with
  | none => h16Words (groups cs)
  | some (l, r) =>
    let wl := h16Words (groups l)
    let wr := h16Words (groups r)
    wl ++ List.replicate (8 - (wl.length + wr.length)) 0 ++ wr

/-- An `IPv6address` as its 128-bit value. -/
@[expose] def ipv6Value (cs : List Char) : Nat := (ipv6Words cs).foldl (fun n w => 65536 * n + w) 0

/-- A host as a value (§3.2.2, §7.4). -/
inductive HostValue where
  /-- An IPv4 address: its 32-bit number. -/
  | ipv4 (value : Nat)
  /-- An IPv6 address: its 128-bit number. -/
  | ipv6 (value : Nat)
  /-- An IPvFuture literal (`[v…]`), as written: no version is known here. -/
  | ipvFuture (literal : String)
  /-- A registered name, case- and percent-normalized (§6.2.2.1, §6.2.2.2). -/
  | regName (name : String)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation (`by kernel_decide`, `decide`) unfolds it.

/-- The host of an authority as a value. -/
@[expose] def Authority.hostValue (a : Authority) : HostValue :=
  match a.hostKind with
  | .ipv4 => .ipv4 (ipv4Value a.host.toList)
  | .ipLiteral =>
    let inner := (a.host.toList.drop 1).dropLast
    if IPv6address.accepts inner then .ipv6 (ipv6Value inner) else .ipvFuture a.host
  | .regName => .regName (Normalize.normString true a.host)

/-! ## The userinfo's password (§3.2.1, §7.5) -/

/-! **Exposed below: §7's dereference checks** (FP-3xbcfa5m) —
`Authority.password?`, `PortPolicy.permits`, `Uri.pathAndQuery`,
`Uri.dereference`. Clients evaluate a dereference on a closed URI in the
kernel: `formality-tls/PeerCore.lean` (`example_*`, `Tls.Peer.prefixPlan_evil`,
`by kernel_decide`) and `formality-mcp`'s `McpHttpClient.Endpoint`
(`shape_*`, by `decide`). Measured by hiding them and rebuilding the
dependents. These are leaf examples, facts nothing else consumes; under
formality-rfc4648's rule (FP-npwac33f (b)) they could move to non-module
files and these four bodies be hidden — not done here, as both clients are
outside this change. -/

/-- The data after the first `:` of the userinfo, when it is not empty —
§3.2.1: *"unless the data after the colon is the empty string (indicating no
password)"*. -/
@[expose] def Authority.password? (a : Authority) : Option String :=
  a.userinfo.bind fun u =>
    match cut ':' u.toList with
    | (_, some (c :: cs)) => some (String.ofList (c :: cs))
    | _ => none

/-! ## Well-known ports (§7.2) -/

/-- §7.2's guard, configurable: the well-known ports (below 1024), beyond the
scheme's own, that the operator declares compatible with the protocol. -/
structure PortPolicy where
  allowed : List Nat := []
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation (`by kernel_decide`, `decide`) unfolds it.

/-- May a URI naming port `n` be dereferenced by a protocol whose own port is
`schemeDefault`? -/
@[expose] def PortPolicy.permits (p : PortPolicy) (schemeDefault n : Nat) : Bool :=
  1024 ≤ n || n == schemeDefault || p.allowed.contains n

/-- **§7.2: a well-known port other than the protocol's own is refused** —
unless configured. -/
theorem PortPolicy.permits_wellKnown (p : PortPolicy) {d n : Nat} (hlt : n < 1024) (hd : n ≠ d)
    (ha : n ∉ p.allowed) : p.permits d n = false := by
  simp [PortPolicy.permits, hd, ha, Nat.not_le.mpr hlt]

/-- **§7.2: the restriction is user-configurable** — a listed port passes. -/
theorem PortPolicy.permits_allowed (p : PortPolicy) {d n : Nat} (ha : n ∈ p.allowed) :
    p.permits d n = true := by
  simp [PortPolicy.permits, ha]

/-- The protocol's own port always passes, and so does any port from 1024 up. -/
theorem PortPolicy.permits_default (p : PortPolicy) (d : Nat) : p.permits d d = true := by
  simp [PortPolicy.permits]

/-! ## Dereference -/

/-- §5.3's path and query, as written: what a protocol sends as its request
target. -/
@[expose] def Uri.pathAndQuery (u : Uri) : String :=
  String.ofList (u.toComponents.path.toList ++ delimited '?' u.toComponents.query)

/-- **§7.2: the path and query are sent as written** — a contiguous piece of
the URI's own characters, so no percent-encoding in them has been decoded. -/
theorem Uri.pathAndQuery_infix (u : Uri) : u.pathAndQuery.toList <:+: u.toString.toList := by
  refine ⟨schemePart u.toComponents.scheme ++ authorityPart u.toComponents.authority,
    delimited '#' u.toComponents.fragment, ?_⟩
  simp [Uri.pathAndQuery, Uri.toString, UriReference.toString, Components.recompose,
    Components.toChars, List.append_assoc]

/-- …and so a piece of the string it was parsed from. -/
theorem Uri.pathAndQuery_infix_of_parse {s : String} {u : Uri} (h : Uri.parse? s = some u) :
    u.pathAndQuery.toList <:+: s.toList := by
  have := u.pathAndQuery_infix
  rwa [Uri.toString_parse? h] at this

/-- Why a dereferencer refuses a URI. -/
inductive Refusal where
  /-- No authority: nothing to connect to. -/
  | noAuthority
  /-- §3.2.2: an IPvFuture host — *"address mechanism not supported"*. -/
  | addressMechanismNotSupported (host : String)
  /-- §7.5: a password in the userinfo. -/
  | password
  /-- §7.2: a well-known port the protocol is not compatible with. -/
  | wellKnownPort (port : Nat)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation (`by kernel_decide`, `decide`) unfolds it.

/-- What a dereferencer acts on. -/
structure Target where
  authority : Authority
  host : HostValue
  port : Nat
  pathAndQuery : String
  deriving Repr

/-- The checks of §3.2.2, §7.2 and §7.5, for a protocol whose own port is
`schemeDefault`. -/
@[expose] def Uri.dereference (policy : PortPolicy) (schemeDefault : Nat) (u : Uri) : Except Refusal Target :=
  match u.toComponents.authority with
  | none => .error .noAuthority
  | some a =>
    match a.hostValue with
    | .ipvFuture h => .error (.addressMechanismNotSupported h)
    | hv =>
      if a.password?.isSome then .error .password
      else
        let port := a.port?.getD schemeDefault
        if policy.permits schemeDefault port then
          .ok { authority := a, host := hv, port, pathAndQuery := u.pathAndQuery }
        else .error (.wellKnownPort port)

theorem Uri.dereference_ok {p : PortPolicy} {d : Nat} {u : Uri} {t : Target}
    (h : u.dereference p d = .ok t) :
    u.toComponents.authority = some t.authority ∧ t.host = t.authority.hostValue
      ∧ (∀ s, t.authority.hostValue ≠ .ipvFuture s) ∧ t.authority.password? = none
      ∧ t.port = t.authority.port?.getD d ∧ p.permits d t.port = true
      ∧ t.pathAndQuery = u.pathAndQuery := by
  unfold Uri.dereference at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rename_i hv hnf
      split at h
      · cases h
      · rename_i hpw
        simp only at h
        split at h
        · rename_i hport
          cases h
          refine ⟨ha, rfl, ?_, ?_, rfl, hport, rfl⟩
          · intro s hs; exact hnf s hs
          · simpa using hpw
        · cases h

/-- **§3.2.2: an IPvFuture host is "address mechanism not supported".** -/
theorem Uri.dereference_ipvFuture {p : PortPolicy} {d : Nat} {u : Uri} {a : Authority} {h : String}
    (ha : u.toComponents.authority = some a) (hv : a.hostValue = .ipvFuture h) :
    u.dereference p d = .error (.addressMechanismNotSupported h) := by
  simp [Uri.dereference, ha, hv]

/-- **§7.5: a URI whose userinfo carries a password is not dereferenced.** -/
theorem Uri.dereference_password {p : PortPolicy} {d : Nat} {u : Uri} {a : Authority}
    (ha : u.toComponents.authority = some a) (hp : a.password?.isSome) :
    ∀ t, u.dereference p d ≠ .ok t := by
  intro t h
  have := (Uri.dereference_ok h).2.2.2.1
  rw [Option.some.inj (ha.symm.trans (Uri.dereference_ok h).1)] at hp
  simp [this] at hp

/-- **§7.2: a well-known port other than the protocol's own, unlisted, is not
dereferenced.** -/
theorem Uri.dereference_wellKnown {p : PortPolicy} {d : Nat} {u : Uri} {t : Target}
    (h : u.dereference p d = .ok t) (hlt : t.port < 1024) (hd : t.port ≠ d) : t.port ∈ p.allowed := by
  have hp := (Uri.dereference_ok h).2.2.2.2.2.1
  refine Classical.byContradiction fun hn => ?_
  rw [PortPolicy.permits_wellKnown p hlt hd hn] at hp
  cases hp

/-! ## Examples, evaluated by the kernel -/

namespace Dereference

set_option maxRecDepth 100000

/-- The host value of a URI's authority. -/
def hostValueOf (s : String) : Option HostValue :=
  (Uri.parse? s).bind fun u => u.toComponents.authority.map Authority.hostValue

/-- What `Uri.dereference` makes of a URI string (`none`: not a URI). -/
def derefOf (policy : PortPolicy) (d : Nat) (s : String) : Option (Refusal ⊕ (Nat × String)) :=
  (Uri.parse? s).map fun u => match u.dereference policy d with
    | .ok t => .inr (t.port, t.pathAndQuery)
    | .error r => .inl r

/-- §7.4: three spellings of `::1`, one value. -/
theorem ipv6_loopback_spellings :
    hostValueOf "http://[::1]/" = some (.ipv6 1)
      ∧ hostValueOf "http://[0:0:0:0:0:0:0:1]/" = some (.ipv6 1)
      ∧ hostValueOf "http://[0000::0001]:8080/" = some (.ipv6 1) := by decide +kernel

/-- §7.4: an IPv4 address and an IPv4-mapped IPv6 address, as numbers. -/
theorem ip_values :
    hostValueOf "http://127.0.0.1/" = some (.ipv4 2130706433)
      ∧ hostValueOf "http://[::ffff:127.0.0.1]/" = some (.ipv6 (0xffff * 2 ^ 32 + 2130706433)) := by
  decide +kernel

/-- §3.2.2, §6.2.2.1: a registered name is compared in lower case. -/
theorem regName_case : hostValueOf "http://LocalHost/" = some (.regName "localhost") := by decide +kernel

/-- §3.2.2: an IPvFuture host is "address mechanism not supported". -/
theorem ipvFuture_refused :
    derefOf {} 80 "http://[v1.fe]/" = some (.inl (.addressMechanismNotSupported "[v1.fe]")) := by
  decide +kernel

/-- §7.5: a password is refused; a user name alone, or an empty password, is not a password. -/
theorem password_refused :
    derefOf {} 80 "http://u:pw@h/" = some (.inl .password)
      ∧ derefOf {} 80 "http://u:@h/" = some (.inr (80, "/"))
      ∧ derefOf {} 80 "http://u@h/" = some (.inr (80, "/")) := by decide +kernel

/-- §7.2: SMTP's port is refused for `"http"`, unless configured; the scheme's own
port and an unprivileged one pass. -/
theorem ports :
    derefOf {} 80 "http://h:25/" = some (.inl (.wellKnownPort 25))
      ∧ derefOf { allowed := [25] } 80 "http://h:25/" = some (.inr (25, "/"))
      ∧ derefOf {} 443 "https://h:443/" = some (.inr (443, "/"))
      ∧ derefOf {} 80 "http://h:8080/" = some (.inr (8080, "/")) := by decide +kernel

/-- §7.2: `%0D%0A` and `%2F` reach the request target encoded; the fragment does not reach it. -/
theorem target_as_written :
    derefOf {} 80 "http://h/a%2Fb?x=%0D%0A#f" = some (.inr (80, "/a%2Fb?x=%0D%0A")) := by decide +kernel

end Dereference

end Rfc3986
