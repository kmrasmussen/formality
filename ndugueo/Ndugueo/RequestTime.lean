-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section
@[expose] section

/-!
# `Ndugueo.RequestTime` — the dispatcher's reading of the clocks, for one request

## Why (found 2026-11-10, on a relay's bearer rows)

An application that needs "now" in a pure check — a bearer token's `exp`, a
session's expiry — kept it as a field of its environment, refreshed per
request:

```lean
structure Env where
  …
  now : Nat := 0            -- the wall clock, refreshed per request
…
refresh := fun e => do return { e with now := ← Ndugueo.Effect.now }
```

The field needs a default to build the boot-time environment, and the default
is `0`. If the app forgets the `refresh` line — or a refactor drops it — every
`now < notAfter` check compares against the Unix epoch and **accepts every
token forever**: silent, and failing open. Three applications,
the development tooling's MCP remote and a demo authorization server use the
pattern, and
the libraries that consume it take the time as `nowOf : Env → Nat`
(the resource server's `Oauth.ResourceServer.verified`, the MCP host's
protected routes), so
they cannot tell a reading from a default. Each app is one forgotten line from
the defect. `Ndugueo.envFor`'s note records the earlier instance (2026-09-08:
the same field, frozen at boot).

## What it is now

A `RequestTime` is a reading of the two clocks of `Ndugueo.Effect` — `now` (the
world's, `Effect.now`) and `appNow` (the application's, `Effect.appNow`) —
**taken by the dispatcher once per request**. Its constructor is private and
the type has no `Inhabited` instance, so there is no `0` to default to and no
way to make one at boot: an environment cannot hold one, and a handler gets one
only from the request it is serving (`RequestContext.time?`, `Ndugueo.Reads`).

The live reading (`RequestTime.readMs`) is private to this module; the dispatcher
reaches it through `import all` (`Ndugueo.handleAdmitted`, ndugueo-native), and nothing
else constructs one: there is no model mint either (the gate's private-
constructor audit refused the first one, `World.requestTime`, as a forge). The model's time is `World.clock`, which `Caps.at` makes the
live interpreter agree with.
-/

universe v

namespace Ndugueo

/-- **A Unix time in milliseconds, from its second and the millisecond within
it.** The one way a millisecond reading is composed here, so the second it lies
in is the second it was composed from (`unixMs_div`). -/
def unixMs (secs : Nat) (sub : Fin 1000) : Nat := secs * 1000 + sub.val

/-- The second a composed millisecond reading lies in is the second it was
composed from. -/
theorem unixMs_div (secs : Nat) (sub : Fin 1000) : unixMs secs sub / 1000 = secs := by
  unfold unixMs; have := sub.isLt; omega

/-- …and the millisecond within that second is the one it was composed from. -/
theorem unixMs_mod (secs : Nat) (sub : Fin 1000) : unixMs secs sub % 1000 = sub.val := by
  unfold unixMs; have := sub.isLt; omega

/-- Every millisecond reading is composed of its second and its millisecond. -/
theorem unixMs_split (ms : Nat) : unixMs (ms / 1000) ⟨ms % 1000, Nat.mod_lt _ (by decide)⟩ = ms := by
  show ms / 1000 * 1000 + ms % 1000 = ms; omega

/-- **The clocks, read once for one request, by the dispatcher.**

`now` is the world's clock (`Effect.now`, `Caps.clockMs`): Unix seconds, what a
security deadline — a token's `exp`, a session's expiry — is compared with.
`nowSub` is the millisecond within that second, from the SAME reading
(`Effect.nowMs` answers `nowMs`, their composition). The world's clock is
stored once, as a second and a millisecond within it, rather than as two
numbers: a seconds field and a milliseconds field could come from two
readings and disagree — a request whose `nowMs` lies in a different second
from its `now`, at every second boundary — and in this shape that disagreement
has no inhabitant (`nowMs_div`).
`appNow` is the application's (`Effect.appNow`, `Caps.appClock`): the wall
clock unless the deployment skews it for a test.

The constructor is private: no handler, environment or library can make one,
only receive the one the dispatcher read for the request it is serving. -/
structure RequestTime where
  private mk ::
  /-- The world's clock, Unix seconds (`Effect.now`). -/
  now : Nat
  /-- The application's clock, Unix seconds (`Effect.appNow`). -/
  appNow : Nat
  /-- The millisecond within the second `now`, of the same reading. A host
  whose clock reads whole seconds (the Worker's `now` crossing) has `0` here:
  its `nowMs` is a whole second, as precise as its reading and no more. -/
  nowSub : Fin 1000

namespace RequestTime

/-- **The world's clock, Unix milliseconds** (`Effect.nowMs`): the second
`now` and the millisecond `nowSub` of the one reading. -/
def nowMs (t : RequestTime) : Nat := unixMs t.now t.nowSub

/-- **`nowMs` and `now` are one reading**: the second the millisecond clock
lies in is the seconds clock. By construction — the structure stores the
reading once — so no host, test or refactor can make a request whose two
clocks straddle a second boundary. -/
theorem nowMs_div (t : RequestTime) : t.nowMs / 1000 = t.now := unixMs_div _ _

/-- **The live reading**: the world's clock read ONCE, in milliseconds, and the
application's clock once. `now` and `nowSub` are that one millisecond reading's
second and millisecond (`readMs_nowMs`). Private: a host's dispatcher
reaches it by `import all` — the native one (`Ndugueo.Server`) and the Worker
(the Worker host's `Host`) — and nothing else should. A public
reader would let an application read the clock at boot and keep the value in
its environment — the frozen clock of 2026-09-08, again.

**In any monad** (2026-11-12): a host whose clock is an operation
— a Worker's, whose reading crosses the wasm boundary as a program's request
and comes back as its answer — reads through this same function, at its own
monad, rather than minting a second way to build one. Being generic does not
widen who can mint: the function was and is private.

**Milliseconds, and renamed** (2026-11-29): it was `read`, of a seconds clock.
The argument's unit changed, so its name did too: a caller still passing
seconds does not compile, rather than reading as a time in January 1970. -/
private def readMs {m : Type → Type v} [Monad m] (clockMs appClock : m Nat) : m RequestTime := do
  let ms ← clockMs
  return ⟨ms / 1000, ← appClock, ⟨ms % 1000, Nat.mod_lt _ (by decide)⟩⟩

/-- **The reading's `nowMs` is the millisecond clock's one answer**, and its
`now` is that answer's second: read at the identity monad, whatever the
clocks answer. Private, as the reader is: a public statement cannot name a
private declaration. -/
private theorem readMs_nowMs (ms a : Nat) : (readMs (m := Id) (pure ms) (pure a)).nowMs = ms :=
  unixMs_split ms

private theorem readMs_now (ms a : Nat) : (readMs (m := Id) (pure ms) (pure a)).now = ms / 1000 := rfl

/-- **Is the request strictly before `deadline`** (Unix seconds, on the
world's clock)? The comparison an expiry check makes — `exp` in RFC 7519
§4.1.4 is "on or after which the JWT MUST NOT be accepted". -/
def isBefore (t : RequestTime) (deadline : Nat) : Bool := decide (t.now < deadline)

end RequestTime

end Ndugueo
