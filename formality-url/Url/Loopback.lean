-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Dereference
import KernelDecide
meta import KernelDecide

public section

/-!
# `Url.LoopbackHost` — which URI hosts name this machine, as values

Several layers ask the same question of a URI's host — *is it this machine?*:

* an `Origin` filter (the DNS-rebinding defence): an `Origin` header naming a
  loopback host is admitted by a `loopback` policy;
* an OAuth redirect URI check (RFC 9700 §2.6, RFC 8252 §7.3, MCP
  authorization's "localhost or HTTPS"): an `http` redirect URI is admitted
  only to a loopback host.

This module is the one definition both read. It is over
`Rfc3986.HostValue`, never a spelling — RFC 3986 §7.4: *"literals should be
converted to numeric form and filtered based on the numeric value, and not on
a prefix or suffix of the string form"* — so `127.0.0.1`, `127.1.2.3`,
`[::1]`, `[0:0:0:0:0:0:0:1]` and `LOCALHOST` are classified by what they
denote, and `127.0.0.1.evil.example` (a registered name) is not loopback.

## The three loopback hosts

| Constructor | Hosts | Source |
|---|---|---|
| `ipv4 n` | `127.0.0.0/8`, as the 32-bit value | RFC 1122 §3.2.1.3 ("Internal host loopback address"), RFC 6890 §2.2.2 |
| `ipv6` | `::1`, every spelling | RFC 4291 §2.5.3 |
| `localhost` | the registered name `localhost`, in any case (`HostValue` lower-cases a reg-name, RFC 3986 §6.2.2.1) | RFC 6761 §6.3 |

`localhost` is a **name**, not an address: RFC 6761 §6.3 says name
resolution APIs SHOULD resolve it to loopback, and RFC 8252 §8.3 calls
relying on that "NOT RECOMMENDED" for a redirect URI because a resolver may
not. So the constructor is kept apart from the two addresses (`isAddress`),
and a caller that wants only the IP literals RFC 8252 §7.3 prefers can say so
by type. Whether a caller admits `localhost` is that caller's decision, and
each records it where it binds.

## What is not here

Address-level loopback — a *resolved* `Std.Net.IPAddr`, which is what a
socket dials — is a different value and is classified where sockets are, over
`Std.Net` addresses. Such classifiers agree with this module on the address ranges
(`127.0.0.0/8`, `::1`) but are not yet derived from it: a `HostValue` is a
`Nat`, an `IPAddr` is octets, and the bridge between the two is not written.
That duplication is named, not resolved.
-/

namespace Url

/-- **A host that names this machine**, as a value (RFC 3986 §7.4). -/
inductive LoopbackHost where
  /-- An IPv4 address in `127.0.0.0/8` (RFC 1122 §3.2.1.3), as its 32-bit
  value. Only `ofHostValue?` builds one, and only for that block
  (`ofHostValue?_ipv4`). -/
  | ipv4 (value : Nat)
  /-- The IPv6 loopback address `::1` (RFC 4291 §2.5.3). -/
  | ipv6
  /-- The name `localhost` (RFC 6761 §6.3) — a name a resolver is expected,
  not guaranteed, to map to loopback (RFC 8252 §8.3). -/
  | localhost
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: decidable equality is a function of
  -- the type, so exposing it hides nothing; clients decide equations of these
  -- values (a classified host, a literal path) by evaluation.

namespace LoopbackHost

/-- `127.0.0.0/8`: the address's top octet is 127.
`@[expose]`d: part of `ofHostValue?`'s table (RFC 1122 §3.2.1.3's block),
evaluated with it. -/
@[expose] def inLoopbackBlock (n : Nat) : Bool := n / 16777216 == 127

/-- **The one classifier.** A host value names this machine, or it does not.
An IPvFuture literal never does: no version is known (RFC 3986 §3.2.2).
`@[expose]`d: the classifier is interface. Which hosts name this machine is
what clients decide of literal hosts — in vectors, and in values whose proof
field evaluates it (a loopback name written in code is checked at its
definition) — and this table, citing RFC 3986 §7.4, is the answer's
meaning. -/
@[expose] def ofHostValue? : Rfc3986.HostValue → Option LoopbackHost
  | .ipv4 n => if inLoopbackBlock n then some (.ipv4 n) else none
  | .ipv6 n => if n == 1 then some .ipv6 else none
  | .regName n => if n == "localhost" then some .localhost else none
  | .ipvFuture _ => none

/-- The host value a loopback host is. -/
def toHostValue : LoopbackHost → Rfc3986.HostValue
  | .ipv4 n => .ipv4 n
  | .ipv6 => .ipv6 1
  | .localhost => .regName "localhost"

/-- An IP literal — RFC 8252 §8.3's recommended form — rather than the name. -/
def isAddress : LoopbackHost → Bool
  | .localhost => false
  | _ => true

/-- Is this host this machine?
`@[expose]`d: the classifier's Boolean form, evaluated on literal hosts as
`ofHostValue?` is. -/
@[expose] def isLoopback (h : Rfc3986.HostValue) : Bool := (ofHostValue? h).isSome

/-- **The classifier only names what it was given**: a loopback host is the
host value it was classified from. -/
theorem ofHostValue?_toHostValue {h : Rfc3986.HostValue} {l : LoopbackHost}
    (e : ofHostValue? h = some l) : l.toHostValue = h := by
  cases h with
  | ipv4 n =>
    simp only [ofHostValue?] at e
    split at e <;> cases e; rfl
  | ipv6 n =>
    simp only [ofHostValue?] at e
    split at e
    · cases e; rename_i hn; simp at hn; subst hn; rfl
    · cases e
  | regName n =>
    simp only [ofHostValue?] at e
    split at e
    · cases e; rename_i hn; simp at hn; subst hn; rfl
    · cases e
  | ipvFuture _ => cases e

/-- **An IPv4 loopback host is in `127.0.0.0/8`** — not any address. -/
theorem ofHostValue?_ipv4 {h : Rfc3986.HostValue} {n : Nat}
    (e : ofHostValue? h = some (.ipv4 n)) : inLoopbackBlock n = true ∧ h = .ipv4 n := by
  cases h with
  | ipv4 m =>
    simp only [ofHostValue?] at e
    split at e
    · cases e; rename_i hm; exact ⟨hm, rfl⟩
    · cases e
  | ipv6 m => simp only [ofHostValue?] at e; split at e <;> cases e
  | regName m => simp only [ofHostValue?] at e; split at e <;> cases e
  | ipvFuture _ => cases e

/-- An IPvFuture literal is never loopback. -/
theorem ofHostValue?_ipvFuture (s : String) : ofHostValue? (.ipvFuture s) = none := rfl

end LoopbackHost

namespace LoopbackHost.Examples

set_option maxRecDepth 100000

/-- The loopback classification of a URI's host (`none`: not a URI, or no
authority). -/
def ofUri? (s : String) : Option (Option LoopbackHost) :=
  (Rfc3986.Uri.parse? s).bind fun u => u.toComponents.authority.map (ofHostValue? ·.hostValue)

/-- Spellings of one value get one verdict; a name that merely begins with a
loopback spelling is not loopback; `::2` and `128.0.0.1` are not. -/
theorem classify_examples :
    ofUri? "http://127.0.0.1:8080/cb" = some (some (.ipv4 2130706433))
      ∧ ofUri? "http://127.1.2.3/" = some (some (.ipv4 2130772483))
      ∧ ofUri? "http://[::1]/" = some (some .ipv6)
      ∧ ofUri? "http://[0:0:0:0:0:0:0:1]/" = some (some .ipv6)
      ∧ ofUri? "http://LocalHost:29871/callback" = some (some .localhost)
      ∧ ofUri? "http://127.0.0.1.evil.example/" = some none
      ∧ ofUri? "http://localhost.evil.example/" = some none
      ∧ ofUri? "http://[::2]/" = some none
      ∧ ofUri? "http://128.0.0.1/" = some none
      ∧ ofUri? "http://[v1.fe]/" = some none := by
  kernel_decide

end LoopbackHost.Examples

end Url
