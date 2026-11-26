-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Tls
import Tls.Policy
import Tls.Transport
import Tls.Testing
import ImportGuard
import Mints
import Check

/-!
# `policyaudit` — who can mint a `Tls.Waiver`, a `Tls.Connection` or a response's evidence, and which results rest on OpenSSL

RFC 9110 §4.3.4.7 (2026-11-09): the insecure TLS setting is kept, and is
test-only by type. `Tls.Waiver` (the capability every unverified connection
takes) has a `private` constructor, and the pin below lists every declaration
of this package that applies it: exactly `Tls.Testing.waive`, in the
`Tls.Testing` library. A new mint anywhere in the package — a convenience
`insecureDefault`, a `Waiver` built inside `Transport` — changes the listing
and fails this build, naming it.

Plain on purpose: `#mints` refuses inside a `module`. It sees this package
(every library imported above); a mint in a downstream package is outside it,
which is what `#forbid_imports Tls.Testing` in the downstream audit roots, and
the `private` constructor, are for.
-/

/--
info: mints of Tls.Waiver (constructor private to Tls.Core):
  Tls.Testing.waive  -- CROSS-MODULE, from Tls.Testing
-/
#guard_msgs in
#mints Tls.Waiver

/-! ## The trust boundary: who can mint a `Connection`, and who consumes the axiom

`Tls.opensslVerifiesPeer` concludes `PeerAuthenticated c.raw n` for every
`c : Connection .verifying n`. That is only the assumption it claims to be if a
`Connection .verifying n` exists only around what the FFI returned for a call
that asked it to verify `n`. So the mint set is pinned: exactly the two
connectors, each `requestHandshake` over the raw FFI (`handshakeSpec`). A new
mint — a convenience constructor, a "wrap an existing socket", a generic
connector taking its dialer as an argument — changes this listing and fails
the build.

Until 2026-11-11 no theorem in the tree used the axiom, and the matrix rows
that cited it were graded on a reading of the code. The pins below list it in
the `#print axioms` of each theorem those rows now cite: a refactor that stops
consuming it (the gate that cannot fail, again) changes a message here. And
`handshakeSpec`, which is about our code, must *not* depend on it. -/

/--
info: mints of Tls.Connection (constructor private to Tls.Native):
  Tls.connectNamedWith
  Tls.connectPinnedNamedWith
-/
#guard_msgs in
#mints Tls.Connection

/-- info: 'Tls.handshakeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tls.handshakeSpec

/-- info: 'Tls.Connection.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Tls.Connection.authenticated

/-- info: 'Tls.ConnectionTo.authenticates' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Tls.ConnectionTo.authenticates

/-- info: 'Tls.connect_authenticates' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Tls.connect_authenticates

/-- info: 'Tls.connectPinned_authenticates' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Tls.connectPinned_authenticates

/-- info: 'Tls.connectNamed_authenticated' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Tls.connectNamed_authenticated

/--
info: 'Tls.connectPinnedNamed_authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tls.opensslVerifiesPeer]
-/
#guard_msgs in
#print axioms Tls.connectPinnedNamed_authenticated

/-- info: 'Tls.connectWith_authenticates' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Tls.connectWith_authenticates

/--
info: 'Tls.connectVia_verifying_authenticates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tls.opensslVerifiesPeer]
-/
#guard_msgs in
#print axioms Tls.connectVia_verifying_authenticates

/-! ## The evidence a connection carries (2026-11-11)

A `Tls.Conn host` over `.tls .verifying` holds the handshake's
`ConnectionTo .verifying host`, so it is authenticated for `host`, relative to
the axiom. What carries that evidence into a response is HTTP, and is pinned
above this package, in the HTTP client's own audit. -/

/--
info: 'Tls.Conn.tls_verifying_authenticates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tls.opensslVerifiesPeer]
-/
#guard_msgs in
#print axioms Tls.Conn.tls_verifying_authenticates

/-! ## The pure halves link no OpenSSL and no socket

Each module of this package that a program can name without dialling —
`Tls.Core`, `Tls.TransportCore` (and `Tls.ServerIdentity`, `Tls.ReadModel`,
which they import) — reaches, at run time, no module of the binding
(`Tls.Native`, whose C names `lean_tls_*` and through them OpenSSL), none of
libuv's sockets (`Tls.Plain`, `Std.Async`, `Std.Internal.UV`), none of the
native modules that import them, and no `Lean`. The HTTP halves' pins went
with the HTTP client when it moved out of this package.

The forbidden root is the binding's **module**, `Tls.Native`, and not `Tls`:
every module root of this package is under `Tls`, so forbidding `Tls` would
forbid the pure modules too, and a pin that cannot name the one native module
names nothing.

Seen failing, each: a native import added to the core, e.g.
`public import Tls.Plain` in `Tls.TransportCore`. -/

/--
info: run-time import closure of Tls.Core clear of [Tls.Native, Tls.Plain, Tls.Policy,
Tls.Transport, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from Tls.Core : Tls.Native Tls.Plain Tls.Policy Tls.Transport Std.Async Std.Internal.UV Lean

/--
info: run-time import closure of Tls.TransportCore clear of [Tls.Native, Tls.Plain,
Tls.Policy, Tls.Transport, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from Tls.TransportCore : Tls.Native Tls.Plain Tls.Policy Tls.Transport Std.Async Std.Internal.UV Lean

/-! The walker sees the native path, and this is it: `Tls.Transport` is where
the socket and the binding enter (`connectVia`). A control, so the two pins
above are known to be walking the graph that dials, not an empty one. -/

/--
error: layering violation: the run-time import closure of Tls.Transport contains
[Tls.Native], under forbidden root(s) [Tls.Native]; the first is reached as
Tls.Transport → Tls.Plain → Tls → Tls.Native
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from Tls.Transport : Tls.Native

/-! ## Transport only: no HTTP in this package

TLS is below HTTP. This file imports
every library of the package (`Tls`, `Tls.Policy`, `Tls.Transport`,
`Tls.Testing`, and through them `Tls.Core`, `Tls.TransportCore`,
`Tls.ReadModel`, `Tls.ServerIdentity`, `Tls.Plain`), and their import closure
holds no module of an HTTP package: not
the RFC 9110 semantics (`Rfc9110`), the HTTP/1.1 grammar (`Rfc9112`), the
`Authorization` field (`AuthHeaders`), the URL rules (`Url`), nor the client
above this package (`HttpClient`). The module-level fence; the package-level
one is the package's own manifest row, which REFUSES formality-rfc9110,
-rfc9112, -auth-headers and -url against the requires the lakefile declares.
Seen failing: `Tls.Transport` importing `Rfc9110`. -/

/-- info: import closure clear of [Rfc9110, Rfc9112, AuthHeaders, Url, HttpClient] -/
#guard_msgs in
#forbid_imports Rfc9110 Rfc9112 AuthHeaders Url HttpClient

/-- The pin above is the check; it ran when this file was built. At run time,
what the policy values themselves say: the default verifies, a waived policy
does not and carries its reason, and `waiverOf` hands that reason back. -/
def main : IO UInt32 := do
  let w := Tls.Testing.insecure "policyaudit: a waiver made on purpose"
  let checks : List (String × Bool) :=
    [ ("the default policy verifies", Tls.Policy.default.verifies)
    , ("a waived policy does not verify", !w.verifies)
    , ("a waived policy carries its reason",
        match w with
        | .insecure v => v.reason == "policyaudit: a waiver made on purpose"
        | .verifying => false)
    , ("a waived policy's verify byte is 0 (what requestHandshake hands the FFI)", w.verifyFlag == 0) ]
  for (n, ok) in checks do
    IO.println s!"  {if ok then "ok  " else "FAIL"} {n}"
  let failed := checks.filter (!·.2)
  IO.println "policyaudit: Tls.Waiver has one mint, Tls.Testing.waive, pinned at build time"
  IO.println "policyaudit: Tls.Connection has two mints (connectNamedWith, connectPinnedNamedWith); the connectors' authentication theorems list Tls.opensslVerifiesPeer, pinned at build time"
  IO.println "policyaudit: Tls.Core and Tls.TransportCore reach no Tls.Native, Tls.Plain, libuv socket or Lean module at run time, pinned at build time"
  IO.println "policyaudit: no module of the package reaches an HTTP package (Rfc9110, Rfc9112, AuthHeaders, Url, HttpClient), pinned at build time"
  Check.reportCounts "tls policyaudit" (checks.length - failed.length) failed.length
    (failed.map (·.1)).toArray
