-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.ServerIdentity

public section
@[expose] section

/-!
# `Tls.Core` — what a TLS client decides, with no TLS in it

The half of `Tls` (and of `Policy`) that names no foreign symbol: the error a
connection reports (`TlsError`), the refusal for a host with no name to
handshake for (`unnamable`, `named`), the capability to skip verification
(`Waiver`) and the policy that carries it (`Policy`, its default and its
theorems). `Tls` imports this module and adds the binding — the opaque
`TlsConn`, the `@[extern]`s of `c/tls.c`, the handshake mints of
`Connection`, the read decision over `lean_tls_read`'s raw report — and
`Policy` adds the stated assumption about OpenSSL. Every name is where it
was: it is declared in namespace `Tls`, and `Tls` re-exports this module.

**Why it is its own module.** A program that only *named* a policy, a
transport or a credential's peer — an HTTP client's endpoint types, which a
Cloudflare Worker links — reached the binding and through it OpenSSL's
externs, and linked into WebAssembly only because no live code called them.
The crypto package's `Crypto.RsaKey` beside `Crypto.Rsa` is the pattern: the
pure half is its own module, so a layering pin that forbids the binding
(`Tls.Native`) keeps meaning "no OpenSSL TLS", and a closure that must stay
linkable imports this instead.

**What stayed in `Tls`, and why.** `RawRead` and `interpretRead`: the record
is the C's constructor layout (`mk_raw_read` in `c/tls.c`), so it belongs
beside the one extern that builds it; the decision it is read by is pure
already (`ReadModel.classify`). And `TlsConn`: the handle of a socket this
module has no way to open. `named` is generic in what its continuation
returns, so it states the refusal without naming the handle.
-/

namespace Tls


/--
  What can go wrong. Split by **what a caller would do differently**:

  * `resolve`     -- DNS said no. The host may be misspelled; not worth retrying fast.
  * `connect`     -- TCP never came up (refused, no route, timeout at the OS level).
                     Safe to retry; nothing was sent.
  * `handshake`   -- TCP came up but TLS did not, for a reason that is NOT the
                     certificate (protocol mismatch, no shared cipher, peer reset).
  * `certificate` -- the peer's chain or name was rejected, or there was no
                     trust store to check it against (`CertFailure`, typed:
                     `CertFailure.problem` says which). **Never retry this, and
                     never by disabling verification.** It means the identity
                     of the server could not be established.
  * `io`          -- a read or write failed mid-stream.
  * `closed`      -- the operation was attempted on an already-closed connection,
                     or the peer hung up during it.
  * `internal`    -- our own defect (allocation failure, OpenSSL misuse).
-/
inductive TlsError where
  | resolve     (message : String)
  | connect     (message : String)
  | handshake   (message : String)
  | certificate (failure : CertFailure)
  | io          (message : String)
  | closed      (message : String)
  | internal    (message : String)
  /-- Refused before any byte was sent, by a transport rule of this package —
  the plaintext loopback transport finding an address that is not loopback
  (`Tls.connectLoopback`), or a host that is neither a DNS name nor an IP
  literal (`ServerName.ofHost?`, so nothing to send as SNI or to check the
  certificate for). Not a network failure: retrying cannot help. -/
  | refused     (message : String)
deriving Repr, Inhabited

def TlsError.toString : TlsError -> String
  | .resolve m     => s!"DNS resolution failed: {m}"
  | .connect m     => s!"TCP connect failed: {m}"
  | .handshake m   => s!"TLS handshake failed: {m}"
  | .certificate f => s!"certificate rejected: {f}"
  | .io m          => s!"TLS I/O error: {m}"
  | .closed m      => s!"connection closed: {m}"
  | .internal m    => s!"internal TLS error: {m}"
  | .refused m     => s!"refused before connecting: {m}"

instance : ToString TlsError where
  toString := TlsError.toString


/-- The refusal for a host `ServerName.ofHost?` cannot name. -/
def unnamable (host : String) : TlsError :=
  .refused s!"{host.quote} is neither a DNS host name (RFC 1123 §2.1) nor an IP literal \
    (RFC 3986 §3.2.2): there is no name to send as SNI or to check a certificate for"

/-- **Every handshake starts here**: the host is classified once
(`ServerName.ofHost?`) and the handshake is run for that `ServerName`, or
refused before anything is dialled. `connect`, `connectInsecure`,
`connectPinned` and `connectPinnedInsecure` are each this, applied to its raw
call (`connect_eq`, `connectPinned_eq`), so `sniSpec` and
`ofHost?_ipLiteral_noSni` are about what every one of them asks the FFI for.

A caller that classified its host already — an HTTP endpoint carries the
`ServerName` — dials with `connectNamed`/`connectPinnedNamed`, which is the
handshake after this step (`connect_named`), so the refusal is not in its
path at all.

Generic in what `k` returns (it was `TlsConn` until the split): the rule is
about the host, not the handle, and a module that names no socket can state
it. -/
def named {α : Type} (host : String) (k : ServerName → IO (Except TlsError α)) :
    IO (Except TlsError α) :=
  match ServerName.ofHost? host with
  | none => pure (.error (unnamable host))
  | some n => k n

/-- **A host that has a `ServerName` is never refused by `named`**: the
handshake is run for exactly that name. So for a caller that classified its
host before (`HttpClient.Host`), the dial-time refusal is unreachable. -/
theorem named_some {α : Type} {host : String} {n : ServerName} (h : ServerName.ofHost? host = some n)
    (k : ServerName → IO (Except TlsError α)) : named host k = k n := by
  simp only [named, h]

/-- The refusal, and only for a host with no `ServerName`. -/
theorem named_none {α : Type} {host : String} (h : ServerName.ofHost? host = none)
    (k : ServerName → IO (Except TlsError α)) : named host k = pure (.error (unnamable host)) := by
  simp only [named, h]

/-! ### The waiver: the capability to skip verification

RFC 9110 §4.3.4: "Automated clients MAY provide a configuration setting that
disables this check, but MUST provide a setting which enables it." Kasper,
2026-11-09: keep the setting, and make it **test-only by type** — the insecure
path must be unreachable from a production build.

`Waiver` is that capability. Its constructor is `private`, so no module can
write one; the one public function returning a `Waiver` is
`Tls.Testing.waive`, in the `Tls.Testing` library (`Tls/Testing.lean`, which
reaches the constructor through `import all Tls.Core`). A test, a loopback mock or
the conformance harness imports `Tls.Testing`; a production package does not,
and the packages with an audit root pin that with `#forbid_imports
Tls.Testing`. Every unverified connection — `connectInsecure`,
`connectPinnedInsecure`, `Policy.insecure` — takes a `Waiver`, so a module
whose import closure lacks `Tls.Testing` cannot open one.

What this does not stop, stated: a `module` that writes `import all Tls.Core`
reaches the private constructor, as `Tls.Testing` does. That is visible in
the import line (`grep -rn "import all Tls.Core"` lists every one), not refused by
a check; `PolicyAudit` pins `#mints Tls.Waiver` to the one mint this package
holds, and it cannot see other packages. -/

/-- The capability to open a TLS connection **without verifying the peer**,
and the reason it was granted. Mintable only by `Tls.Testing.waive`. -/
structure Waiver where
  private mk ::
  /-- Why trust is waived: the specific situation, never "testing". -/
  reason : String

/-- Two waivers are equal when their reasons are. -/
theorem Waiver.ext_reason : ∀ {a b : Waiver}, a.reason = b.reason → a = b
  | ⟨_⟩, ⟨_⟩, rfl => rfl

-- Written out: `deriving` is refused for a type with a private constructor in
-- an `@[expose]` section, and neither instance needs the constructor.
instance : DecidableEq Waiver := fun a b =>
  if h : a.reason = b.reason then isTrue (Waiver.ext_reason h)
  else isFalse (fun e => h (e ▸ rfl))

instance : Repr Waiver := ⟨fun w _ => .text s!"Tls.Waiver {repr w.reason}"⟩

/-! ### The policy: whether a handshake verifies its peer

Declared here with its theorems; the stated assumption about OpenSSL is in
`Tls/Policy.lean`, and the FFI whose `verify` byte the policy decides is
`Tls/Native.lean`. It lives here because a module that only names a policy
must link no OpenSSL: a type and its laws, with no handshake in them. -/

/-- Whether a connection authenticates its peer.

The insecure constructor carries a `Waiver`: the reason trust is waived,
behind the capability only `Tls.Testing` mints. It exists because it is
genuinely needed — a conformance suite serving a self-signed certificate is a
legitimate case — but it cannot be reached without writing down why, nor from a
module whose import closure lacks `Tls.Testing`. -/
inductive Policy where
  /-- Verify the chain *and* the hostname. The only policy fit for a peer
  holding secrets. -/
  | verifying
  /-- Accept any certificate, or none. The waiver's `reason` names the specific
  situation, not "testing". -/
  | insecure (w : Waiver)
deriving Repr, DecidableEq, Inhabited

namespace Policy

/-- Does this policy authenticate the peer? -/
def verifies : Policy → Bool
  | .verifying => true
  | .insecure _ => false

/-- The `verify` byte the FFI takes. Applied in exactly one place,
`requestHandshake`, so there is one place to audit rather than one per
connector. -/
def verifyFlag : Policy → UInt8
  | .verifying => 1
  | .insecure _ => 0

/-- The policy a caller gets by not choosing: the safe one. -/
def default : Policy := .verifying

/-- **The default policy verifies.** A caller who does not ask for insecurity
does not silently get it. -/
theorem verifying_default : Policy.default.verifies = true := rfl

/-- `verifies` and `verifyFlag` agree — the Bool a caller reasons about and the
byte the FFI receives cannot drift apart. -/
theorem verifyFlag_iff : ∀ p : Policy, p.verifyFlag = 1 ↔ p.verifies = true
  | .verifying => by simp [verifyFlag, verifies]
  | .insecure _ => by simp [verifyFlag, verifies]

/-- Only an explicitly-reasoned policy waives verification: if a policy does not
verify, it *is* an `insecure` carrying a reason. There is no third state and no
way to reach the unverified path without naming a reason. -/
theorem not_verifies_imp_insecure : ∀ p : Policy, p.verifies = false →
    ∃ w, p = .insecure w
  | .verifying => by simp [verifies]
  | .insecure w => fun _ => ⟨w, rfl⟩

/-- **A policy that does not verify holds a `Waiver`** — the capability only
`Tls.Testing` mints. So a value of `Policy` built in a module whose import
closure lacks `Tls.Testing` (and that does not `import all Tls.Core`) verifies:
there is no other way to write the second constructor's argument. -/
def waiverOf : (p : Policy) → p.verifies = false → Waiver
  | .verifying, h => absurd h (by simp [verifies])
  | .insecure w, _ => w

/-- Verification is decided by the policy alone — not by the host, the port, or
anything else in scope. Two connections under the same policy make the same
trust decision, which is what stops "it verifies except for this one host"
creeping in. -/
theorem verifies_determined (p q : Policy) (h : p = q) : p.verifies = q.verifies := by
  rw [h]

/-- A policy that verifies is `verifying`: there is one. -/
theorem eq_verifying_of_verifies : ∀ {p : Policy}, p.verifies = true → p = .verifying
  | .verifying, _ => rfl
  | .insecure _, h => by simp [verifies] at h

end Policy

end Tls
