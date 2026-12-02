-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import NdugueoNative.Server
public import Spec
import KernelDecide
import all NdugueoNative.Server

public section
@[expose] section

/-!
# `NdugueoNative.Listen` — where an app may listen, as a type

**"Unauthenticated ⇒ loopback bind" is a type here, not a habit.**
`Ndugueo.run app port "0.0.0.0"` composes with any app, including one with no
door at all (found building the smallest MCP server, 2026-11-28). A string host, even a parsed
`Bind`, says nothing about the app it is given to. The two types below make the
pairing the thing a caller has to state:

| app | how it may be served | what that takes |
|---|---|---|
| **`Doorless Env`** — declared to have no authentication | `Doorless.serve`, with a `LoopbackBind` only | a port; no host, no choice |
| **an `App` with a declared door** | `ReachableBind.serve`, at any `Bind` | `Guarded app exempt`, a proof |

**Why a guardrail.** An MCP server with no authentication on `0.0.0.0` hands
every tool to the network; a browser on the same machine can reach a loopback
one only through DNS rebinding, which the endpoint's `Origin` policy answers
(MCP Streamable HTTP, "Security Warning"). The spec's own advice is to bind
loopback when running locally. This is that advice at the type.

**What this does not do — the honest wall.** `Doorless.declare` is public, so a
caller can wrap an app that *has* a door and lose the ability to expose it: the
wrapper only narrows. What is not prevented is calling `Ndugueo.run` on the
`App` itself, which stays public (API-only apps with their own network
boundary). The type protects the route that *returns* a `Doorless` — the
unauthenticated MCP route, which returns no `App` — not every program that can
write `run`.

`Guarded` is **declared-shape** evidence, not a proof of verification: every
route outside the declared-public list reads a *required* credential
(`Read.need? = some (.required _)` on a credential read). That a route's
`provide` then verifies it is `anyRouteGuarded`'s discipline (a guarded route's
`Deps` is a type only a verification produces); a route can declare a
credential read and ignore it. Stated, not proved.
-/

open Std Std.Net

namespace Ndugueo

/-! ## 1. The loopback bind -/

/-- **A listen address that is loopback, whatever else is true.** The one field
is the port (every `UInt16` is a legal port); the host is not a field because it
is not a choice. -/
structure LoopbackBind where
  port : UInt16

/-- The `Bind` a `LoopbackBind` is: `Bind.loopback`, `127.0.0.1`. -/
def LoopbackBind.toBind (b : LoopbackBind) : Bind := Bind.loopback b.port

/-- **A loopback bind binds `127.0.0.1`** — for every port. The function
`Doorless.serve` binds through, so this is a fact about what it listens on. -/
theorem LoopbackBind.toBind_addr (b : LoopbackBind) :
    b.toBind.addr = IPv4Addr.ofParts 127 0 0 1 :=
  Bind.loopback_addr b.port

/-- …and on the port it was given. -/
theorem LoopbackBind.toBind_port (b : LoopbackBind) : b.toBind.port = b.port :=
  Bind.loopback_port b.port

/-! ## 2. A door-less app -/

/-- **An app declared to have no authentication.** Constructor private; the one
mint is `Doorless.declare`; the only eliminator is `Doorless.serve`, which takes
a `LoopbackBind`. There is no accessor for the `App` inside, so a `Doorless`
cannot be handed to `Ndugueo.run` with a host. -/
structure Doorless (Env : Type) where
  private mk ::
  private app : App Env

/-- Declare an app door-less. Narrows only: a `Doorless` can be served at
loopback and nowhere else. -/
@[no_expose] def Doorless.declare {Env : Type} (app : App Env) : Doorless Env := ⟨app⟩

/-- **The bind a door-less app is served at**, as a function of the port and
nothing else. `Doorless.serve` listens at exactly this. -/
def Doorless.bindOf {Env : Type} (_ : Doorless Env) (b : LoopbackBind) : Bind := b.toBind

/-- Serve a door-less app, at loopback. The sink's `listening` line names
`http://127.0.0.1:<port>`, the address bound. -/
@[no_expose] def Doorless.serve {Env : Type} (d : Doorless Env) (b : LoopbackBind) : IO Unit :=
  serveOn (d.bindOf b).socketAddress (d.bindOf b).origin d.app

/-- **`unauthenticated_binds_loopback`** — a door-less app is bound at
`127.0.0.1`, for every app and every port (the F2 regression theorem). -/
theorem Doorless.bindOf_addr {Env : Type} (d : Doorless Env) (b : LoopbackBind) :
    (d.bindOf b).addr = IPv4Addr.ofParts 127 0 0 1 := b.toBind_addr

/-- **The property, with teeth**: the address a door-less app is bound at is
`127.0.0.1`, for every port. Its counter is the plausible mistake — "the operator
asked for `0.0.0.0`, so bind it" (`run`'s shape: a host beside an app that
declared no door). Stated over the address the bind chooses, as a function of the
`LoopbackBind`, which is all `Doorless.bindOf` consults.

(Over the address, not the whole `Bind`: a counter `Bind` with another host needs
a public theorem about what `Bind.parse?` mints, which `Ndugueo.Ready` states only
privately — recorded as a finding in the branch report.) -/
def bindsLoopbackSpec : Formality.Spec (LoopbackBind → IPv4Addr) where
  prop := fun f => ∀ b, f b = IPv4Addr.ofParts 127 0 0 1
  impl := fun b => b.toBind.addr
  satisfies := LoopbackBind.toBind_addr
  counter := fun _ => IPv4Addr.ofParts 0 0 0 0
  rejects := fun h => by
    have hne : (IPv4Addr.ofParts 0 0 0 0 = IPv4Addr.ofParts 127 0 0 1) → False := by kernel_decide
    exact hne (h ⟨0⟩)

/-! ## 3. An app with a door, and the bind that may expose it -/

/-- A route that reads a credential and refuses its absence. -/
def requiresCredential {Env : Type} (r : AnyRoute Env) : Bool :=
  r.reads.any fun x =>
    x.credentialKind?.isSome && (match x.need? with | some (.required _) => true | _ => false)

/-- **An app has a door**: every route outside `exempt` (the routes a protocol
requires to be public — RFC 9728's metadata document) reads a required
credential. Declared shape; see the module docstring for what it is not. -/
def Guarded {Env : Type} (app : App Env) (exempt : List (Method × String)) : Prop :=
  ∀ r ∈ app.routes, r.key ∈ exempt ∨ requiresCredential r = true

/-- **A bind that may leave the machine.** Private constructor; the one public
mint takes a `Guarded` proof. -/
structure ReachableBind {Env : Type} (app : App Env) where
  private mk ::
  bind : Bind

/-- Mint a reachable bind: any address, for an app with a door. -/
@[no_expose] def ReachableBind.of {Env : Type} {app : App Env} {exempt : List (Method × String)}
    (_ : Guarded app exempt) (b : Bind) : ReachableBind app := ⟨b⟩

/-- Serve an app with a door at the bind its proof licensed. -/
@[no_expose] def ReachableBind.serve {Env : Type} (app : App Env) (b : ReachableBind app) : IO Unit :=
  serveOn b.bind.socketAddress b.bind.origin app

end Ndugueo
