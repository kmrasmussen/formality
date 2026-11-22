-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc3986
import Spec
import Check
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Dereference

/-!
# `lake exe rfc3986test` — the suite, and the properties' teeth

The library's guarantees are theorems (`Rfc3986.Reference`, `Rfc3986.Resolve`,
`Rfc3986.Normalize`, `Rfc3986.Examples`). This suite adds what a theorem
cannot: the entry points run as compiled code (the theorems are about the
same definitions, but the compiler is not the kernel), long inputs, and two
`Formality.Spec`s — which live here because the library imports nothing but
Lean core.

* `validatesSpec` — "whatever the parser accepts is in the language of
  `URI-reference`". Counter: Appendix B's split without the component rules
  (what a regular-expression URI parser does), which accepts `a b`.
* `strictSpec` — "a reference with a scheme keeps its scheme and authority"
  (§5.2.2, strict). Counter: the non-strict resolver the RFC permits and we
  decline, which turns `http:g` into `http://a/b/c/g`.
* `unreservedSpec` — "an encoder round-trips **and** leaves unreserved
  characters alone" (§2.3). Counter: the encoder that encodes every octet,
  which round-trips perfectly — so `Percent.decode_encode` alone cannot tell
  it apart — and writes exactly the URIs §2.3 says producers should not
  create.
-/

open Rfc3986 Check

namespace Rfc3986Test

set_option maxRecDepth 100000

/-- Parsing accepts exactly `URI-reference`. Counter: split without the
component rules. -/
def validatesSpec : Formality.Spec (String → Option Components) where
  prop p := ∀ s r, p s = some r → Grammar.URIreference.Lang s.toList
  impl s := (UriReference.parse? s).map (·.toComponents)
  satisfies := fun s r h => by
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp h
    exact UriReference.parse?_isSome_iff.mp (by simp [hu])
  counter s := Components.split s.toList
  rejects := by
    intro h
    have hl := h "a b" _ rfl
    rw [← Abnf.accepts_iff Grammar.URIreference_wf] at hl
    revert hl
    decide +kernel

/-- §5.2.2, strict: a reference's own scheme is kept, and its authority with
it. Counter: the non-strict resolver (*"may ignore a scheme in the reference
if it is identical to the base URI's scheme"*). -/
def strictSpec : Formality.Spec (Components → Components → Components) where
  prop f := ∀ B R : Components, R.scheme.isSome → (f B R).scheme = R.scheme ∧ (f B R).authority = R.authority
  impl := Components.resolve
  satisfies := fun B R h => by unfold Components.resolve; simp [h]
  counter B R := Components.resolve B (if R.scheme = B.scheme then { R with scheme := none } else R)
  rejects := by
    intro h
    have := (h ⟨some "http", some ⟨none, "a", none⟩, "/b", none, none⟩ ⟨some "http", none, "g", none, none⟩ rfl).2
    revert this
    decide +kernel

/-- §2.3: *"URIs that differ in the replacement of an unreserved character
with its corresponding percent-encoded US-ASCII octet are equivalent … should
not be created by URI producers"*. Counter: encode every octet. -/
def unreservedSpec : Formality.Spec (List UInt8 → List Char) where
  prop enc := (∀ bs, Percent.decode (enc bs) = some bs) ∧
    ∀ cs : List Char, (∀ c ∈ cs, Grammar.unreserved.Lang [c]) → enc (cs.map fun c => c.toNat.toUInt8) = cs
  impl := Percent.encode Percent.isUnreserved
  satisfies := ⟨Percent.decode_encode _, fun _ h => Percent.encode_unreserved h⟩
  counter := Percent.encode fun _ => false
  rejects := by
    intro h
    have := h.2 ['a'] (by
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact (Percent.isUnreserved_iff 'a').mp (by decide))
    revert this
    decide

def base : String := "http://a/b/c/d;p?q"

/-- §5.4, through the compiled entry points. -/
def examples : CheckM Unit := do
  let table : List (String × String) :=
    [ ("g:h","g:h"), ("g","http://a/b/c/g"), ("./g","http://a/b/c/g"), ("g/","http://a/b/c/g/")
    , ("/g","http://a/g"), ("//g","http://g"), ("?y","http://a/b/c/d;p?y"), ("g?y","http://a/b/c/g?y")
    , ("#s","http://a/b/c/d;p?q#s"), ("g#s","http://a/b/c/g#s"), ("g?y#s","http://a/b/c/g?y#s")
    , (";x","http://a/b/c/;x"), ("g;x","http://a/b/c/g;x"), ("g;x?y#s","http://a/b/c/g;x?y#s")
    , ("","http://a/b/c/d;p?q"), (".","http://a/b/c/"), ("./","http://a/b/c/"), ("..","http://a/b/")
    , ("../","http://a/b/"), ("../g","http://a/b/g"), ("../..","http://a/"), ("../../","http://a/")
    , ("../../g","http://a/g"), ("../../../g","http://a/g"), ("../../../../g","http://a/g")
    , ("/./g","http://a/g"), ("/../g","http://a/g"), ("g.","http://a/b/c/g."), (".g","http://a/b/c/.g")
    , ("g..","http://a/b/c/g.."), ("..g","http://a/b/c/..g"), ("./../g","http://a/b/g")
    , ("./g/.","http://a/b/c/g/"), ("g/./h","http://a/b/c/g/h"), ("g/../h","http://a/b/c/h")
    , ("g;x=1/./y","http://a/b/c/g;x=1/y"), ("g;x=1/../y","http://a/b/c/y")
    , ("g?y/./x","http://a/b/c/g?y/./x"), ("g?y/../x","http://a/b/c/g?y/../x")
    , ("g#s/./x","http://a/b/c/g#s/./x"), ("g#s/../x","http://a/b/c/g#s/../x"), ("http:g","http:g") ]
  checkEq "§5.4 has 42 examples" table.length 42
  for (r, t) in table do
    checkEq s!"§5.4 \"{r}\"" (resolveString? base r) (some t)

/-- What parses, and what does not. -/
def parsing : CheckM Unit := do
  let accepted : List String :=
    [ "http://a/b/c/d;p?q", "ftp://ftp.is.co.za/rfc/rfc1808.txt", "http://www.ietf.org/rfc/rfc2396.txt"
    , "ldap://[2001:db8::7]/c=GB?objectClass?one", "mailto:John.Doe@example.com"
    , "news:comp.infosystems.www.servers.unix", "tel:+1-816-555-1212", "telnet://192.0.2.16:80/"
    , "urn:oasis:names:specification:docbook:dtd:xml:4.1.2", "foo://example.com:8042/over/there?name=ferret#nose"
    , "urn:example:animal:ferret:nose", "http://[::1]:8080/", "http://[v7.a:b]/", "http://u:p@h:/", "//h"
    , "", "#", "?", "a/b:c", "/", "//", "///", "http://[::ffff:192.0.2.1]/", "http://%41/" ]
  for s in accepted do
    check s!"accepts {repr s}" (UriReference.parse? s).isSome
    checkEq s!"round-trips {repr s}" ((UriReference.parse? s).map (·.toString)) (some s)
  let refused : List (String × String) :=
    [ ("a b", "a space"), ("http://a b/", "a space in the host"), ("1a:b", "a scheme starting with a digit")
    , (":b", "an empty scheme"), ("a:b:c d", "a space in the path"), ("http://[::1/", "an unterminated IP-literal")
    , ("http://[::1]x/", "junk after an IP-literal"), ("http://h:8a/", "a non-digit port")
    , ("http://u@v@h/", "two @"), ("%zz", "a bad percent-encoding"), ("a%4", "a truncated percent-encoding")
    , ("http://é/", "a non-ASCII host"), ("http://h/é", "a non-ASCII path"), ("http://h/#a#b", "a second #")
    , ("http://[1:2:3:4:5:6:7:8:9]/", "nine IPv6 groups"), ("http://[::1::2]/", "two ::")
    , ("http://[v.x]/", "IPvFuture without a version"), ("a\\b", "a backslash") ]
  for (s, why) in refused do
    check s!"refuses {repr s}: {why}" (UriReference.parse? s).isNone
  -- the four types
  check "Uri needs a scheme" ((Uri.parse? "//h/p").isNone && (Uri.parse? "s:p").isSome)
  check "AbsoluteUri refuses a fragment" ((AbsoluteUri.parse? "http://h/#f").isNone
    && (AbsoluteUri.parse? "http://h/?q").isSome)
  check "RelativeRef refuses a scheme" ((RelativeRef.parse? "s:p").isNone && (RelativeRef.parse? "p").isSome)
  -- host kinds and ports
  let hk (s : String) : Option HostKind := (UriReference.parse? s).bind (·.authority) |>.map (·.hostKind)
  check "IPv4 host" (hk "http://192.0.2.16/" == some .ipv4)
  check "256.0.2.16 is a reg-name, not an IPv4 address" (hk "http://256.0.2.16/" == some .regName)
  check "IPv6 host" (hk "http://[::1]/" == some .ipLiteral)
  let port (s : String) : Option Nat := (UriReference.parse? s).bind (·.authority) |>.bind (·.port?)
  checkEq "port 8042" (port "foo://example.com:8042/") (some 8042)
  checkEq "empty port is no port" (port "http://h:/") none

/-- §5.2's non-URI target, and normalization. -/
def resolutionEdges : CheckM Unit := do
  checkEq "s:/a/b + ..//c is guarded with /. (U2)" (resolveString? "s:/a/b" "..//c") (some "s:/.//c")
  checkEq "p: + .///, the farm's repro (U2)" (resolveString? "p:" ".///") (some "p:/.//")
  checkEq "a base must be absolute (no fragment)" (resolveString? "http://a/b#f" "g") none
  checkEq "normalize §6.2.2 example" (normalizeString? "eXAMPLE://a/./b/../b/%63/%7bfoo%7d")
    (some "example://a/b/c/%7Bfoo%7D")
  checkEq "normalize keeps reserved encodings" (normalizeString? "http://h/%2F%3a") (some "http://h/%2F%3A")
  checkEq "normalize lowers the host, decoding %41 first" (normalizeString? "HTTP://%41b.EXAMPLE/")
    (some "http://ab.example/")
  checkEq "s:/.//c is its own normal form (U2)" (normalizeString? "s:/.//c") (some "s:/.//c")
  checkEq "a:/..//, the farm's repro (U2)" (normalizeString? "a:/..//") (some "a:/.//")
  for s in ["a:/.//", "a:/..//", "s:/.//c", "s:/a/..//c/./d"] do
    match normalizeString? s with
    | none => check s!"{repr s} normalizes (U2)" false
    | some n =>
      checkEq s!"{repr s}'s normal form parses back as itself, authority-less"
        ((Uri.parse? n).map fun u => (u.toString, u.authority.isNone)) (some (n, true))
  let twice (s : String) := (normalizeString? s).bind normalizeString?
  for s in ["HTTP://www.EXAMPLE.com/a/./b/../%7e", "foo:%7a/../x", "http://u%41@H/%2e%2E/x?%61#%62",
      "a:/..//", "s:/.//c"] do
    checkEq s!"normalization is idempotent on {repr s}" (twice s) (normalizeString? s)

/-- Percent-encoding. -/
def percent : CheckM Unit := do
  checkEq "§2.5: UTF-8, then the triplets" (Percent.encodeText "a b/é~") "a%20b%2F%C3%A9~"
  check "decode either case" (Percent.decode "%c3%A9".toList == some [0xc3, 0xa9])
  check "decode refuses a bare %" (Percent.decode "%4".toList).isNone
  let all := (List.range 256).map (·.toUInt8)
  check "every octet round-trips" (Percent.decode (Percent.encode (fun _ => true) all) == some all)
  -- §7.3: text never carries octet 0
  checkEq "decodeText: UTF-8 text" (Percent.decodeText "a%20b%C3%A9") (some "a bé")
  checkEq "decodeText refuses %00" (Percent.decodeText "a%00b") none
  checkEq "decodeText refuses non-UTF-8 octets" (Percent.decodeText "%C3") none
  checkEq "decodeText inverts encodeText" (Percent.decodeText (Percent.encodeText "a/b?c é")) (some "a/b?c é")

instance : ToString HostValue := ⟨reprStr⟩
instance : ToString Refusal := ⟨reprStr⟩

/-- Dereference (§3.2.2, §7.2, §7.4, §7.5), compiled. -/
def dereference : CheckM Unit := do
  let hv := Dereference.hostValueOf
  checkEq "§7.4: [::1] is 1" (hv "http://[::1]/") (some (.ipv6 1))
  checkEq "§7.4: [0:0:0:0:0:0:0:1] is 1" (hv "http://[0:0:0:0:0:0:0:1]/") (some (.ipv6 1))
  checkEq "§7.4: [2001:db8::7] by value" (hv "http://[2001:DB8::7]/") (hv "http://[2001:0db8:0:0:0:0:0:0007]/")
  check "§7.4: [::2] is not [::1]" (hv "http://[::2]/" != hv "http://[::1]/")
  checkEq "§7.4: 192.0.2.16" (hv "http://192.0.2.16/") (some (.ipv4 3221226000))
  checkEq "§6.2.2: reg-name case and %41" (hv "http://%41.EXAMPLE/") (some (.regName "a.example"))
  checkEq "§3.2.2: IPvFuture" (Dereference.derefOf {} 80 "http://[v7.a:b]/")
    (some (.inl (.addressMechanismNotSupported "[v7.a:b]")))
  checkEq "§7.5: password" (Dereference.derefOf {} 80 "http://u:p@h/") (some (.inl .password))
  checkEq "§7.2: port 22" (Dereference.derefOf {} 443 "https://h:22/") (some (.inl (.wellKnownPort 22)))
  checkEq "§7.2: port 22, configured" (Dereference.derefOf { allowed := [22] } 443 "https://h:22/x")
    (some (.inr (22, "/x")))
  checkEq "§7.2: the target as written" (Dereference.derefOf {} 80 "http://h/%0D%0A?%00#f")
    (some (.inr (80, "/%0D%0A?%00")))

/-- Dot-segments, plain or percent-encoded (`Normalize.hasDotSegment`), compiled.
The theorems say what the predicate means (`Normalize.hasDotSegment_iff`); these are the
spellings a request can carry, and the near-misses it must not refuse. -/
def dotSegments : CheckM Unit := do
  let has (s : String) := Normalize.hasDotSegment s.toList
  for s in ["/a/../b", "/a/./b", "/..", "/.", "..", ".", "/a/..", "/a/.", "/a/%2E%2E/b",
      "/a/%2e%2e/b", "/a/.%2E/b", "/a/%2e./b", "/a/%2E/b", "/public/%2E%2E/admin"] do
    check s!"{s}: a dot-segment" (has s)
  for s in ["/", "", "/a/b", "/a/.b/c", "/a/b./c", "/a/.../c", "/a/..%2F/c", "/a/%2E%2Fb",
      "/a/%252E%252E/b", "/a/..;/b", "/.well-known/x", "//", "/a//b"] do
    check s!"{s}: no dot-segment" (!has s)
  let seg (s : String) := ((Normalize.normPath s.toList).splitOn '/').length
  checkEq "/a/%2e%2E/b: normalisation removes two segments (4 raw, 2 normal)" (seg "/a/%2e%2E/b") 2
  checkEq "/a/%41/b: normalisation keeps every segment" (seg "/a/%41/b") 4

/-- Encoded unreserved characters (`Normalize.hasEncodedUnreserved`) and the
normal form up to hex case (`Normalize.normalUpToCase`, `Normalize.pctCase`), compiled.
`Normalize.normalUpToCase_iff` says what the predicate means; these are spellings. -/
def encodedUnreserved : CheckM Unit := do
  let eu (s : String) := Normalize.hasEncodedUnreserved s.toList
  let nf (s : String) := Normalize.normalUpToCase s.toList
  for s in ["/%6Dcp", "/%6dcp", "/%7E", "/%7euser", "/a%2Db", "/%5F", "/%30", "/%41", "/%7a",
      "/%2E", "/a/%2e%2e/b", "/x%2F%61"] do
    check s!"{s}: an encoded unreserved character" (eu s)
    check s!"{s}: not normal up to case" (!nf s)
  for s in ["/", "", "/mcp", "/~user", "/a%2Fb", "/a%2fb", "/%20", "/%25", "/%C3%A9", "/%c3%a9",
      "/%3F", "/%40", "/%2B", "/%00", "/%7F", "/a%2F..%2Fb", "/%252E"] do
    check s!"{s}: no encoded unreserved character" (!eu s)
    check s!"{s}: normal up to case" (nf s)
  for s in ["/a/../b", "/./x"] do
    check s!"{s}: no encoded unreserved character, but a dot-segment" (!eu s && !nf s)
  checkEq "pctCase /a%2fb%c3%a9: hex upper case, nothing else"
    (String.ofList (Normalize.pctCase "/a%2fb%c3%a9".toList)) "/a%2Fb%C3%A9"
  checkEq "pctCase /%6dcp: hex upper case, not decoded"
    (String.ofList (Normalize.pctCase "/%6dcp".toList)) "/%6Dcp"

/-- Long inputs: the parser handles real URL lengths. -/
def long : CheckM Unit := do
  let seg := String.ofList (List.replicate 50 'a')
  let path := String.join ((List.range 160).map fun _ => "/" ++ seg)
  let q := String.join ((List.range 100).map fun i => s!"k{i}=v%20{i}&")
  let s := "https://example.com" ++ path ++ "?" ++ q
  check s!"an {s.length}-character URL parses" (UriReference.parse? s).isSome
  checkEq "and round-trips" ((UriReference.parse? s).map (·.toString)) (some s)

end Rfc3986Test

open Rfc3986Test in
public def main : IO UInt32 := do
  match ← selfCheck with
  | .error e => IO.eprintln e; return 2
  | .ok () => pure ()
  let mut st : State := {}
  st := st.add (← suite "§5.4 examples (compiled)" examples)
  st := st.add (← suite "parsing" parsing)
  st := st.add (← suite "resolution edges, normalization" resolutionEdges)
  st := st.add (← suite "percent-encoding" percent)
  st := st.add (← suite "dereference" dereference)
  st := st.add (← suite "dot-segments" dotSegments)
  st := st.add (← suite "encoded unreserved characters" encodedUnreserved)
  st := st.add (← suite "long inputs" long)
  report "rfc3986test" st
