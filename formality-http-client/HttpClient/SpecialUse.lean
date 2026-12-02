-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Net.Addr
import all Std.Net.Addr
public import Spec

public section
@[expose] section

/-!
# `HttpClient.SpecialUse` — which addresses a server may dial for a URL someone else chose

formality-tls's `Fetch.SpecialUse` until 2026-11-19; the
declarations keep their namespace, `Fetch`.

A server that fetches a URL taken from a request — a client's metadata
document (draft-ietf-oauth-client-id-metadata-document-02 §8.6), a `jwks_uri`
inside one, a webhook — is a request-forgery primitive (SSRF) unless it
refuses to reach the addresses that are not the public Internet: its own
loopback, the private network it sits on, and the cloud metadata service
inside the link-local block. The draft's sentence is:

> "the authorization server MUST NOT fetch a Client ID Metadata Document URL
> or any URLs contained within a Client ID Metadata Document that resolve to
> special-use IP addresses as defined in [RFC6890]"
> — with "MAY relax this restriction to allow fetching from loopback
> addresses" for development, which "MUST NOT" be applied in production.

## What is stated here, and what is not

* `specialUse` is the table: every block of the IANA IPv4 and IPv6
  Special-Purpose Address Registries (RFC 6890, as updated by RFC 8190), plus
  multicast (RFC 5771 / RFC 4291 §2.7), which RFC 6890 does not list but no
  document fetch has any business reaching. **Formality strengthening:** the
  registries mark a few special blocks "globally reachable" (the 6to4 relay
  anycast block, parts of `2001::/23`); this table refuses them all. A metadata
  document on a
  6to4 relay anycast address is not a case worth admitting.
* `vet` is the decision over **every** address a name resolved to. It refuses
  the whole name if any one address is special — a name that resolves to a
  documentation address and a loopback address is refused, not filtered —
  because the draft's
  sentence is about URLs that *resolve to* such an address, and because a
  filter makes the outcome depend on resolver ordering an attacker controls.
  `vetSpec` pins it: the counter is the classic "check the first address".
* **Not stated here, and not provable in Lean:** that the connection really
  goes to a vetted address. That is `Tls.connectPinned`'s job — the C side
  dials the literal with `AI_NUMERICHOST`, so no second DNS lookup exists for
  a rebinding attack to win — and it is FFI, outside the logic, like every
  other `Tls` behaviour (`Tls.opensslVerifiesPeer`).

The table is data, checked by the `#guard`s and theorems below against the
registries' own example addresses; a typo in a prefix shows up as one of them
failing, not as a silent hole.
-/

namespace Fetch

open Std.Net

/-- An IPv4 address as a 32-bit number. -/
def v4Nat (a : IPv4Addr) : Nat :=
  ((a.octets[0].toNat * 256 + a.octets[1].toNat) * 256 + a.octets[2].toNat) * 256 + a.octets[3].toNat

/-- An IPv6 address as a 128-bit number. -/
def v6Nat (a : IPv6Addr) : Nat :=
  (List.range 8).foldl (fun acc i => acc * 65536 + (a.segments[i]?.map UInt16.toNat).getD 0) 0

/-- A CIDR block: prefix (as a number of `bits` bits) and its length. -/
structure Block where
  prefixNat : Nat
  len : Nat
  /-- Where the block is defined, for the error message and the reader. -/
  source : String

/-- Is the `bits`-bit number `x` inside `b`? -/
def Block.contains (bits : Nat) (b : Block) (x : Nat) : Bool :=
  x / 2 ^ (bits - b.len) == b.prefixNat / 2 ^ (bits - b.len)

def v4 (a b c d len : Nat) (source : String) : Block :=
  ⟨((a * 256 + b) * 256 + c) * 256 + d, len, source⟩

def v6 (segs : List Nat) (len : Nat) (source : String) : Block :=
  ⟨(segs ++ List.replicate (8 - segs.length) 0).foldl (fun acc s => acc * 65536 + s) 0, len, source⟩

/-- **IANA IPv4 Special-Purpose Address Registry** (RFC 6890 §2.2.2, RFC 8190),
plus multicast and the limited broadcast address. -/
def v4Blocks : List Block :=
  [ v4 0 0 0 0 8         "\"this network\" (RFC 791, RFC 6890)"
  , v4 10 0 0 0 8        "private-use (RFC 1918)"
  , v4 100 64 0 0 10     "shared address space (RFC 6598)"
  , v4 127 0 0 0 8       "loopback (RFC 1122)"
  , v4 169 254 0 0 16    "link-local (RFC 3927) — cloud metadata services live here"
  , v4 172 16 0 0 12     "private-use (RFC 1918)"
  , v4 192 0 0 0 24      "IETF protocol assignments (RFC 6890)"
  , v4 192 0 2 0 24      "documentation TEST-NET-1 (RFC 5737)"
  , v4 192 88 99 0 24    "6to4 relay anycast (RFC 3068, deprecated by RFC 7526)"
  , v4 192 168 0 0 16    "private-use (RFC 1918)"
  , v4 198 18 0 0 15     "benchmarking (RFC 2544)"
  , v4 198 51 100 0 24   "documentation TEST-NET-2 (RFC 5737)"
  , v4 203 0 113 0 24    "documentation TEST-NET-3 (RFC 5737)"
  , v4 224 0 0 0 4       "multicast (RFC 5771)"
  , v4 240 0 0 0 4       "reserved (RFC 1112), including the limited broadcast address" ]

/-- **IANA IPv6 Special-Purpose Address Registry** (RFC 6890 §2.2.3, RFC 8190),
plus multicast and the deprecated site-local block. IPv4-mapped and NAT64
addresses are refused as whole blocks rather than by classifying the embedded
IPv4 address: a document server has no reason to be reached through either. -/
def v6Blocks : List Block :=
  [ v6 [] 128                    "::/128 unspecified (RFC 4291)"
  , v6 [0,0,0,0,0,0,0,1] 128     "::1/128 loopback (RFC 4291)"
  , v6 [0,0,0,0,0,0xffff] 96     "::ffff:0:0/96 IPv4-mapped (RFC 4291)"
  , v6 [0x64,0xff9b] 96          "64:ff9b::/96 IPv4/IPv6 translation (RFC 6052)"
  , v6 [0x64,0xff9b,1] 48        "64:ff9b:1::/48 local-use translation (RFC 8215)"
  , v6 [0x100] 64                "100::/64 discard-only (RFC 6666)"
  , v6 [0x2001] 23               "2001::/23 IETF protocol assignments, incl. Teredo (RFC 2928, RFC 4380)"
  , v6 [0x2001,0xdb8] 32         "2001:db8::/32 documentation (RFC 3849)"
  , v6 [0x2002] 16               "2002::/16 6to4 (RFC 3056)"
  , v6 [0xfc00] 7                "fc00::/7 unique-local (RFC 4193)"
  , v6 [0xfe80] 10               "fe80::/10 link-local (RFC 4291)"
  , v6 [0xfec0] 10               "fec0::/10 site-local, deprecated (RFC 3879)"
  , v6 [0xff00] 8                "ff00::/8 multicast (RFC 4291)" ]

/-- The special-purpose block `a` falls in, if any. -/
def specialUse : IPAddr → Option String
  | .v4 a => (v4Blocks.find? (·.contains 32 (v4Nat a))).map (·.source)
  | .v6 a => (v6Blocks.find? (·.contains 128 (v6Nat a))).map (·.source)

/-- Loopback: `127.0.0.0/8` and `::1` — the only relaxation the draft allows
(§8.6), and only outside production. -/
def isLoopback : IPAddr → Bool
  | .v4 a => a.octets[0] == 127
  | .v6 a => v6Nat a == 1

/-! ## The policy -/

/-- Which addresses a fetch may dial. There is no constructor that admits
private networks or link-local: the only relaxation is the draft's own, and it
cannot be chosen without writing down why — the shape of `Tls.Policy.insecure`. -/
inductive AddressPolicy where
  /-- Production: no special-use address at all. -/
  | publicOnly
  /-- Development (§8.6: "MAY relax this restriction to allow fetching from
  loopback addresses … MUST NOT apply this exception in production
  deployments"). Loopback is admitted; every other special block still is not. -/
  | allowLoopback (reason : String)
  deriving Repr, DecidableEq

def AddressPolicy.default : AddressPolicy := .publicOnly

/-- May `p` dial `a`? -/
def AddressPolicy.permits (p : AddressPolicy) (a : IPAddr) : Bool :=
  match specialUse a with
  | none => true
  | some _ => match p with
    | .publicOnly => false
    | .allowLoopback _ => isLoopback a

/-- Why a name was refused. -/
structure AddressRefusal where
  address : String
  block : String
  deriving Repr, DecidableEq

/-- **The decision.** Every address the name resolved to must be permitted,
and then all of them are returned, in the resolver's order, for the dialler
to try. An empty resolution is refused (there is nothing to vet). `render` is
the address's printed form, a parameter so the decision stays pure. -/
def vet (p : AddressPolicy) (render : IPAddr → String) (addrs : List IPAddr) :
    Except AddressRefusal (List IPAddr) :=
  match addrs.find? (fun a => !p.permits a) with
  | some a => .error ⟨render a, (specialUse a).getD "special-use"⟩
  | none => if addrs.isEmpty then .error ⟨"", "the name resolved to no address"⟩ else .ok addrs

/-- **Everything `vet` hands to the dialler is permitted.** -/
theorem vet_permitted {p : AddressPolicy} {render : IPAddr → String} {addrs xs : List IPAddr}
    (h : vet p render addrs = .ok xs) : ∀ a ∈ xs, p.permits a = true := by
  unfold vet at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · cases h
      intro a ha
      have := List.find?_eq_none.mp hn a ha
      simpa using this

/-- **Production dials no special-use address**: under the default policy,
every address handed to the dialler is outside every registry block. -/
theorem vet_publicOnly {render : IPAddr → String} {addrs xs : List IPAddr}
    (h : vet .publicOnly render addrs = .ok xs) : ∀ a ∈ xs, specialUse a = none := by
  intro a ha
  have := vet_permitted h a ha
  unfold AddressPolicy.permits at this
  split at this
  · assumption
  · cases this

/-- **The development relaxation admits loopback and nothing else special.** -/
theorem vet_allowLoopback {r : String} {render : IPAddr → String} {addrs xs : List IPAddr}
    (h : vet (.allowLoopback r) render addrs = .ok xs) :
    ∀ a ∈ xs, specialUse a = none ∨ isLoopback a = true := by
  intro a ha
  have := vet_permitted h a ha
  unfold AddressPolicy.permits at this
  split at this
  · exact .inl (by assumption)
  · exact .inr this

/-- The vetting everyone writes first: look at the first address the resolver
returned. A name with records `[public, 127.0.0.1]` passes, and the dialler —
which tries every address when the first refuses — reaches loopback. -/
def vetFirstOnly (p : AddressPolicy) (render : IPAddr → String) (addrs : List IPAddr) :
    Except AddressRefusal (List IPAddr) :=
  match addrs with
  | [] => .error ⟨"", "the name resolved to no address"⟩
  | a :: _ => if p.permits a then .ok addrs else .error ⟨render a, "special-use"⟩

/-- **Every resolved address is vetted, with teeth.** -/
def vetSpec : Formality.Spec (AddressPolicy → (IPAddr → String) → List IPAddr →
    Except AddressRefusal (List IPAddr)) where
  prop v := ∀ p render addrs xs, v p render addrs = .ok xs → ∀ a ∈ xs, p.permits a = true
  impl := vet
  satisfies := fun _ _ _ _ h => vet_permitted h
  counter := vetFirstOnly
  rejects := by
    intro h
    have hpub : AddressPolicy.publicOnly.permits (.v4 (.ofParts 8 8 8 8)) = true := by decide
    have hlo : AddressPolicy.publicOnly.permits (.v4 (.ofParts 127 0 0 1)) = false := by decide
    have := h .publicOnly (fun _ => "") [.v4 (.ofParts 8 8 8 8), .v4 (.ofParts 127 0 0 1)]
      [.v4 (.ofParts 8 8 8 8), .v4 (.ofParts 127 0 0 1)]
      (by simp only [vetFirstOnly, hpub, ite_true])
      (.v4 (.ofParts 127 0 0 1)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hlo] at this
    cases this

/-! ## The table against the registries' own examples -/

theorem metadata_service_refused :
    specialUse (.v4 (.ofParts 169 254 169 254)) = some
      "link-local (RFC 3927) — cloud metadata services live here" := by decide
theorem loopback_v4_refused : (specialUse (.v4 (.ofParts 127 0 0 1))).isSome = true := by decide
theorem loopback_v6_refused : (specialUse (.v6 (.ofParts 0 0 0 0 0 0 0 1))).isSome = true := by decide
theorem rfc1918_refused :
    [IPv4Addr.ofParts 10 1 2 3, .ofParts 172 31 255 255, .ofParts 192 168 0 1].all
      (fun a => (specialUse (.v4 a)).isSome) = true := by decide
/-- The two edges of the RFC 1918 private-use block that starts at 172.16/12:
the first address past it is public, and the last address inside it is not. A
`/12` mistyped as `/11` would refuse the former; as `/13`, admit the latter.
Both edges are pinned. -/
theorem rfc1918_edges :
    (specialUse (.v4 (.ofParts 172 32 0 0))).isNone = true ∧
    (specialUse (.v4 (.ofParts 172 24 0 0))).isSome = true ∧
    (specialUse (.v4 (.ofParts 172 15 255 255))).isNone = true := by decide
theorem public_v4_admitted :
    (specialUse (.v4 (.ofParts 8 8 8 8))).isNone = true ∧
    (specialUse (.v4 (.ofParts 1 1 1 1))).isNone = true := by decide
theorem ula_and_link_local_v6_refused :
    (specialUse (.v6 (.ofParts 0xfd12 0 0 0 0 0 0 1))).isSome = true ∧
    (specialUse (.v6 (.ofParts 0xfe80 0 0 0 0 0 0 1))).isSome = true ∧
    (specialUse (.v6 (.ofParts 0 0 0 0 0 0xffff 0x7f00 1))).isSome = true := by decide
theorem public_v6_admitted :
    (specialUse (.v6 (.ofParts 0x2606 0x4700 0 0 0 0 0 0x1111))).isNone = true := by decide

/-- The relaxation is loopback only: a private-use address stays refused under
it. -/
theorem allowLoopback_not_private :
    (AddressPolicy.allowLoopback "dev").permits (.v4 (.ofParts 10 0 0 1)) = false ∧
    (AddressPolicy.allowLoopback "dev").permits (.v4 (.ofParts 127 0 0 1)) = true ∧
    AddressPolicy.publicOnly.permits (.v4 (.ofParts 127 0 0 1)) = false := by decide

end Fetch
