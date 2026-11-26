-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls
public import Spec.Yields

public section
@[expose] section

/-!
# TLS policy — what we decide, as against what OpenSSL does

## The boundary this module draws

TLS 1.3 is RFC 8446, and **none of it is proved here.** The handshake, the
record layer, the key schedule and the cryptography are OpenSSL's, reached
through `@[extern]`, and their behaviour is outside Lean's logic. Writing a
theorem named for RFC 8446 would be a claim about code the kernel never saw.
Reimplementing TLS to make it provable would be worse: hand-rolled cryptography
is a defect, not an achievement.

What *is* ours is the **policy** — the five decisions `c/tls.c` makes before and
after the handshake, each of which is a place a binding can look secure and not
be:

1. a minimum protocol version (TLS 1.2);
2. a trust store must actually load;
3. `SSL_VERIFY_PEER`, so a bad chain fails the handshake;
4. `SSL_set1_host` with `X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS`, so the name is
   checked — the step most hand-rolled bindings omit, and whose absence is
   invisible in testing because a valid certificate for *any* host still passes
   steps 2 and 3;
5. a re-check of `SSL_get_verify_result` after the handshake.

Those are decisions taken in our code, so they are the ones worth stating.

## The defect this module closes

Before this, insecurity was a `Bool`. A relying party carried
`insecureTls : Bool` and branched on it at **four** separate call sites:

```lean
if cfg.insecureTls then getInsecure .. else get ..
```

Nothing makes a fifth call site remember. Forgetting the branch does not fail to
compile, does not fail a test, and does not fail at run time — it silently
accepts any certificate from anyone, which on the OAuth path means handing a
client secret to whoever answered the connection.

`Policy` replaces the `Bool` with a type whose insecure constructor **carries a
`Tls.Waiver`** — a reason, behind a capability. That does not make the insecure
path impossible — it is genuinely needed, since the OpenID conformance suite
serves a self-signed certificate for `localhost.emobix.co.uk` and refusing it
is correct behaviour. Until 2026-11-09 the constructor carried a bare `String`,
which made the path *nameable, greppable and attributable* but reachable from
any module. The decision (2026-11-09, RFC 9110 §4.3.4.7): keep the setting,
test-only by type. A `Waiver` is minted only by `Tls.Testing.waive` in the `Tls.Testing`
library, which production packages do not import (`#forbid_imports
Tls.Testing` in their audit roots); `Tls/Native.lean`'s "The waiver" section says what
that does and does not stop.

## What the theorems below are worth

They are about the policy and about the connections it opens, not about TLS.
`verifying_default` says a caller who does not ask for insecurity does not get
it — a statement about our code, fully kernel-checked, with no axiom. It and
the policy's other laws (`verifyFlag_iff`, `not_verifies_imp_insecure`,
`waiverOf`, `eq_verifying_of_verifies`) are declared beside the type in
`Tls.Core`, so a module that only names a policy links no OpenSSL; this module
keeps what is about connections. What a
verifying connection *is* — a socket whose peer proved a certificate valid
for the requested host — is OpenSSL's, stated as the axiom
`opensslVerifiesPeer` below rather than as a comment in a C file, and
consumed: `connect_authenticates`, `connectNamed_authenticated` and their
kin (and, in `Transport` and `Confidential`, the connectors every request and
every bearer token travels over) depend on it, and `PolicyAudit` pins that
their `#print axioms` lists it.

That is the method of a modelled operating system applied in the small: it
does not buy soundness against real hardware, but it turns *"we trust the
FFI"* into *"here is the specification we assume the FFI implements"*, stated
where a reader can
disagree with it — and used where a reader can see that it is.

TheoDD-comment-required: regression theorem added + axiom audit pin — the
axiom was a vacuous trust claim (stated over a hand-buildable `Connection`
with no host, consumed by nothing). Now `connect_authenticates` and kin
consume it; `PolicyAudit`'s `#guard_msgs` pins list it in their `#print
axioms` and pin the mint set of `Connection` to the two connectors;
`handshakeSpec` (counter: a handshake that never asks for verification)
pins what those mints ask the FFI for.
-/

namespace Tls

open Formality (Yields)

/-! ## `Yields`: what an `IO` action's results satisfy

`Formality.Yields` (formality-core, `Spec.Yields`): "every success of the
action satisfies `P`", by how the action is built. It lived here until
2026-11-11, when its second use (`Http.exchange_authenticated`, a response
read over an authenticated connection) needed it to follow a bind through the
connector's own successes (`bindOk`). What makes it non-vacuous here is that
the `P` of interest, `PeerAuthenticated`, is `opaque`: nothing introduces it
but the axiom below, and the axiom only for a `Connection .verifying n`, which
only the two verifying-capable connectors of `Tls.lean` mint. So
`Yields (PeerAuthenticated · n) act` says the action's connections came from a
verifying handshake for `n`, and its `#print axioms` says it rests on
`opensslVerifiesPeer`. -/

/-! ## Connecting under a policy, to a host

`connectWith` classifies the host once (`ServerName.ofHost?`) and runs the one
handshake (`connectNamedWith`, a mint of `Connection`) for that name under `p`. What
it returns says so in its type: a `ConnectionTo p host` holds the name, the
proof that `host` classifies to it, and a `Connection p name`. -/

/-- A connection opened under `p` to `host`: the server name `host` classified
to, the proof that it did, and the handshake's `Connection` for that name. -/
structure ConnectionTo (p : Policy) (host : String) where
  name : ServerName
  classified : ServerName.ofHost? host = some name
  connection : Connection p name

/-- The socket. -/
def ConnectionTo.raw {p : Policy} {host : String} (c : ConnectionTo p host) : TlsConn :=
  c.connection.raw

/-- **Connect to `host` under an explicit policy.** The host is classified once;
a host that is neither a DNS name nor an IP literal is refused before
dialling. -/
def connectWith (p : Policy) (host : String) (port : UInt16) :
    IO (Except TlsError (ConnectionTo p host)) :=
  match h : ServerName.ofHost? host with
  | none => pure (.error (unnamable host))
  | some n => (·.map (ConnectionTo.mk n h)) <$> connectNamedWith p n host port

/-- Connect to a vetted numeric address under an explicit policy, verifying the
peer as `host` (see `Tls.connectPinned`). -/
def connectPinnedWith (p : Policy) (addr host : String) (port : UInt16) :
    IO (Except TlsError (ConnectionTo p host)) :=
  match h : ServerName.ofHost? host with
  | none => pure (.error (unnamable host))
  | some n => (·.map (ConnectionTo.mk n h)) <$> connectPinnedNamedWith p n addr port

/-- **`connectWith` of a classified host is the handshake for its name.** -/
theorem connectWith_named {p : Policy} {host : String} {n : ServerName}
    (h : ServerName.ofHost? host = some n) (port : UInt16) :
    connectWith p host port = (·.map (ConnectionTo.mk n h)) <$> connectNamedWith p n host port := by
  unfold connectWith
  split
  · rename_i h' ; rw [h] at h'; cases h'
  · rename_i n' h'
    rw [h] at h'
    cases h'
    rfl

theorem connectPinnedWith_named {p : Policy} {addr host : String} {n : ServerName}
    (h : ServerName.ofHost? host = some n) (port : UInt16) :
    connectPinnedWith p addr host port =
      (·.map (ConnectionTo.mk n h)) <$> connectPinnedNamedWith p n addr port := by
  unfold connectPinnedWith
  split
  · rename_i h' ; rw [h] at h'; cases h'
  · rename_i n' h'
    rw [h] at h'
    cases h'
    rfl

/-- A host with no `ServerName` is refused, under every policy. -/
theorem connectWith_unnamed {p : Policy} {host : String} (h : ServerName.ofHost? host = none)
    (port : UInt16) : connectWith p host port = pure (.error (unnamable host)) := by
  unfold connectWith
  split
  · rfl
  · rename_i n' h'; rw [h] at h'; cases h'

theorem connectPinnedWith_unnamed {p : Policy} {addr host : String}
    (h : ServerName.ofHost? host = none) (port : UInt16) :
    connectPinnedWith p addr host port = pure (.error (unnamable host)) := by
  unfold connectPinnedWith
  split
  · rfl
  · rename_i n' h'; rw [h] at h'; cases h'

/-- **`connectWith` under the default policy runs `connect`'s handshake**: for
a classified host, both are `connectNamedWith .verifying` of its name — the one
mint, verifying — and differ only in whether the evidence is kept. The safe
path is the one you get for free. -/
theorem connectWith_default {host : String} {n : ServerName}
    (h : ServerName.ofHost? host = some n) (port : UInt16) :
    connectWith Policy.default host port =
        (·.map (ConnectionTo.mk n h)) <$> connectNamedWith .verifying n host port ∧
      connect host port = (·.map Connection.raw) <$> connectNamedWith .verifying n host port :=
  ⟨connectWith_named h port, (connect_named h port).trans (connectNamed_eq n host port)⟩

/-! ## The trust boundary, stated

Everything above is about our own code and is kernel-checked. What follows is
the assumption the whole thing rests on, written down as an axiom so that it can
be read, cited, and argued with — rather than living in a C comment where no
proof mentions it.

An axiom is not a proof. Stating it does not make it true, and it does not make
the FFI safe. What it buys is that every theorem depending on the FFI's
behaviour now *says so* in `#print axioms`, instead of quietly assuming it.

**Until 2026-11-11 no theorem did.** The axiom was stated over a `Connection`
with a public constructor and no host, concluding `PeerAuthenticated c host`
for every `host`; nothing returned a `Connection`, nothing consumed the axiom,
and it appeared in no `#print axioms`. Rows graded "proved relative to
OpenSSL" cited it beside theorems that did not use it — a gate that could not
fail. Now it is stated over the handshake's own result type, and the theorems
below (`connect_authenticates` and kin) are what the rows cite; `PolicyAudit`
pins that their `#print axioms` lists it. -/

/-- **The peer of this socket proved it holds a certificate valid for this
reference identity** (RFC 5280 path validation to a trusted anchor, RFC 6125
identity matching). Opaque on purpose: it has no introduction rule other than
the axiom, so it cannot be manufactured by ordinary reasoning — which is what
makes a theorem concluding it say something. -/
opaque PeerAuthenticated : TlsConn → ServerName → Prop

/-- **The assumption about OpenSSL.**

A `Connection .verifying n` is minted only by `connectNamedWith` and
`connectPinnedNamedWith` (`Tls.lean`; `PolicyAudit` pins `#mints
Tls.Connection`), and only around what the FFI returned for a call with
`verify` = `Policy.verifying.verifyFlag` = 1 and the reference identity `n`
(`n.kindByte`, `n.identity`; `requestHandshake`, `handshakeSpec`). `c/tls.c`,
when its `verify` argument is 1 and only then, performs:

* `SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION)`;
* a trust store that actually loaded (`SSL_CTX_set_default_verify_paths`, plus
  an explicit CA file or directory, because on NixOS the compiled-in default
  directory is usually empty);
* `SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL)` with depth 16;
* the reference identity on the verify parameters —
  `X509_VERIFY_PARAM_set1_host` for a DNS-ID, `X509_VERIFY_PARAM_set1_ip_asc`
  for an IP-ID — under `FORMALITY_HOSTFLAGS` (no partial wildcards, never the
  subject CN);
* `SSL_get_verify_result(ssl) == X509_V_OK`, re-checked after the handshake.

We assume that a connection returned successfully under those settings is one
whose peer presented a certificate chain valid for `n`, in the sense of RFC
5280 path validation and RFC 6125 identity matching.

This is an assumption about OpenSSL, the platform trust store, and the FFI
binding all at once. It is exactly as strong as those three, and no theorem in
this package makes it stronger. Note also what it does *not* say: nothing about
the cryptography, nothing about RFC 8446, nothing about revocation (no CRL or
OCSP is checked: RFC6750-MATRIX `5.2/client-validates-chain-crl`), nothing
about side channels, and nothing about a peer that is honestly authenticated
and nonetheless hostile.

**Which OpenSSL.** The flake's: nixpkgs' `openssl` as the root `flake.nix` pins
it (`FORMALITY_OPENSSL_OUT`; 3.6.2 on 2026-11-10), loaded dynamically from its
store path with the trust store it was built to find. Not the static copy
bundled with the Lean toolchain (3.6.0, no trust store), which every executable
of a dependent package carried until 2026-11-10. The workspace's build checks
this of every executable it builds; a binary built elsewhere is outside that
check, and this axiom says nothing about it. -/
axiom opensslVerifiesPeer {n : ServerName} (c : Connection .verifying n) :
    PeerAuthenticated c.raw n

/-- **The socket's peer is authenticated for `host`**: `host` classifies to a
reference identity, and the peer proved a certificate valid for it. -/
def Authenticates (k : TlsConn) (host : String) : Prop :=
  ∃ n, ServerName.ofHost? host = some n ∧ PeerAuthenticated k n

/-- **A connection opened under a policy that verifies is authenticated for the
name it was opened for.** The axiom, for every policy whose `verifies` is
true. -/
theorem Connection.authenticated {p : Policy} {n : ServerName} (c : Connection p n)
    (h : p.verifies = true) : PeerAuthenticated c.raw n := by
  cases Policy.eq_verifying_of_verifies h
  exact opensslVerifiesPeer c

/-- **A connection `connectWith .verifying host` returns authenticates `host`.**
The host-level statement: whatever the handshake dialled, the certificate was
checked against the name `host` classifies to. -/
theorem ConnectionTo.authenticates {host : String} (c : ConnectionTo .verifying host) :
    Authenticates c.raw host :=
  ⟨c.name, c.classified, opensslVerifiesPeer c.connection⟩

/-- **Every connection `connectNamed n` returns is authenticated for `n`.** -/
theorem connectNamed_authenticated (n : ServerName) (dial : String) (port : UInt16) :
    Yields (PeerAuthenticated · n) (connectNamed n dial port) := by
  rw [connectNamed_eq]
  exact .map _ _ fun c => opensslVerifiesPeer c

/-- **Every connection `connectPinnedNamed n` returns is authenticated for
`n`**, whatever address it dialled. -/
theorem connectPinnedNamed_authenticated (n : ServerName) (addr : String) (port : UInt16) :
    Yields (PeerAuthenticated · n) (connectPinnedNamed n addr port) := by
  rw [connectPinnedNamed_eq]
  exact .map _ _ fun c => opensslVerifiesPeer c

/-- **Every connection `connectWith .verifying host` returns authenticates
`host`.** -/
theorem connectWith_authenticates (host : String) (port : UInt16) :
    Yields (fun c : ConnectionTo .verifying host => Authenticates c.raw host)
      (connectWith .verifying host port) := by
  cases h : ServerName.ofHost? host with
  | none => rw [connectWith_unnamed h]; exact .error _
  | some n => rw [connectWith_named h]; exact .map _ _ fun c => ConnectionTo.authenticates _

/-- **Every connection `connect host` returns is authenticated for `host`** —
RFC 9110 §4.3.4's "verify that the service's identity is an acceptable match
for the URI's origin server", relative to `opensslVerifiesPeer`. -/
theorem connect_authenticates (host : String) (port : UInt16) :
    Yields (Authenticates · host) (connect host port) := by
  rw [connect_eq_named]
  cases h : ServerName.ofHost? host with
  | none => rw [named_none h]; exact .error _
  | some n =>
    rw [named_some h, connectNamed_eq]
    exact .map _ _ fun c => ⟨n, h, opensslVerifiesPeer c⟩

/-- **Every connection `connectPinned addr host` returns is authenticated for
`host`**, whatever `addr` it dialled. -/
theorem connectPinned_authenticates (addr host : String) (port : UInt16) :
    Yields (Authenticates · host) (connectPinned addr host port) := by
  rw [connectPinned_eq_named]
  cases h : ServerName.ofHost? host with
  | none => rw [named_none h]; exact .error _
  | some n =>
    rw [named_some h, connectPinnedNamed_eq]
    exact .map _ _ fun c => ⟨n, h, opensslVerifiesPeer c⟩

end Tls
