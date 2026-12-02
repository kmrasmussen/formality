-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Origin
import Ndugueo.Route

public section
-- Not `@[expose]`: `Bind`, `BaseUrl` and `Ready` have private constructors (they
-- are mints), whose bodies and derived instances cannot be exposed. Proofs about
-- them `import all Ndugueo.Ready`.

/-!
# `Ndugueo.Ready` — a server that starts is a server whose preconditions held

## The pattern, and the three sites that hand-rolled it

Three applications on this framework independently grew the same shape, and each
one grew it *after* being bitten:

| site | precondition | how it was discovered |
|---|---|---|
| a mock authorization server | a key **and** an `openssl` that can use it | a human clicked "Sign in"; `/token` returned a bare `500` |
| a blog app | the SQLite schema matches the declared one | the tree compiled and the schema had drifted — found by **nobody** |
| a blog app | the OpenID back-channel answers | a human clicked "Sign in"; the TLS terminator had exited three days earlier |

And a fourth, inside the framework itself: `run` took `host : String` and
`throw`ed on a malformed one *after* its type had already accepted it.

Four instances is not a coincidence, it is a missing type. This module supplies
it.

## The two defects, which are NOT the same

It matters to separate them, because the existing capabilities in this tree
close the first and leave the second wide open.

**1. Evidence that can be forged.** A gate hands back a `String` path, or a
`Bool`, and a later caller cannot tell a checked value from an unchecked one.
`Mock.Signer`, `Os.Precondition.Loaded` and `Os.Process.Runnable` all close this
the same way: a `private mk ::` and exactly one minting function that performs
the real check. That technique is settled, it works, and this module does not
try to improve on it.

**2. Evidence that is optional.** The gate exists, it is unforgeable, and
**nothing obliges anyone to run it.** A blog app's schema check sat in the
tree, correct and called from no startup path, for as long as it took a human to
notice. `Mock.Theory` states the residue precisely: *"A type can force the
caller to hold evidence. It cannot force `main` to stop when the evidence is
missing."*

Defect 2 is the one a framework can close and an application cannot, because the
only party who can insist is the party the application must call to serve:
`run`. That is the whole content of this module.

## Where the boundary is drawn, and why

A database, a signing key and a reachable OpenID Provider are **not framework
concepts**, and a `Ready` with fields for them would be a framework that knows
about SQLite. So the split is:

* **The framework supplies the mechanism.** An unforgeable `Ready`, a way to
  compose checks, and a `runReady` that will not serve without one. Plus the one
  precondition that genuinely *is* the framework's: the listen address.
* **The application supplies its preconditions**, as a type of its own choosing.
  `Ready` is indexed by it and stores it opaquely. Ndugueo never looks inside.

The test for the boundary: `Ndugueo.Ready` must not name SQLite, PEM, OpenID or
HTTP-to-anywhere-else. It names a socket address and an `α`. It passes.

## What this does NOT do, stated before what it does

`Ready` is evidence about a **moment** — the instant each check ran, before the
port was bound. It is not a live guarantee and no type in this tree could be.
The `Reachability` section below is the honest treatment of the case where that
distinction is the whole story, and it is deliberately the longest comment in
this file, because the back-channel outage is the incident that people will
reach for this module to prevent and it is the one it prevents *least*.

TheoDD-comment-required: made unrepresentable — `runReady` takes a
  `Ready cfg α`, whose `private mk ::` admits only `Ready.check`, which
  sequences the application's precondition *before* producing the value. So
  "the server bound a port without its checks having run" has no inhabitant,
  rather than being ruled out by a review comment. The residue — that a check
  may *test the wrong thing*, and that a passing check goes stale the moment it
  returns — is **not provable** and is treated under `Reachability` below.
-/

namespace Ndugueo

open Std Std.Net

/-! ## 1. The framework's own precondition: where to listen

`run` accepted `host : String` and parsed it *inside*, throwing on failure. That
is the same defect one layer down: the type says "any string will do" and the
implementation knows better. A parsed address is a value, so it can be one. -/

/--
A listen address whose host has **already parsed**.

`private mk ::` with `parse?`/`require` as the only mints, following
`Os.Process.Runnable`. A caller holding a `Bind` is holding a dotted quad that
`parseIPv4` accepted, not a string someone hopes is one.

The `host` field is retained as written, for log lines: an operator who typed
`0.0.0.0` wants to see `0.0.0.0`, and reconstructing it from the `IPv4Addr`
would be a second formatting fact that could drift from the first.
-/
structure Bind where
  private mk ::
  /-- The host as the operator wrote it. Diagnostics only — never re-parsed. -/
  host : String
  /-- The parsed address. This is what the listener binds. -/
  addr : IPv4Addr
  /-- The port. Unvalidated on purpose: every `UInt16` is a legal port, so
  there is nothing here for a check to establish. Naming a field whose values
  are all acceptable would be ceremony, and this comment is cheaper than a
  gate that cannot fail. -/
  port : UInt16

/-- The only mint. `none` for anything `parseIPv4` refuses. -/
def Bind.parse? (host : String) (port : UInt16) : Option Bind :=
  (parseIPv4 host).map (Bind.mk host · port)

/-- `127.0.0.1`, the default a service gets when it does not choose.

Binding every interface is a decision with security consequences and should be
typed out rather than inherited — the reasoning `run` already carried, now
attached to a value instead of to a default argument. -/
def Bind.loopback (port : UInt16) : Bind :=
  Bind.mk "127.0.0.1" (IPv4Addr.ofParts 127 0 0 1) port

private theorem private_loopback_addr (port : UInt16) :
    (Bind.loopback port).addr = IPv4Addr.ofParts 127 0 0 1 := rfl
private theorem private_loopback_port (port : UInt16) : (Bind.loopback port).port = port := rfl

/-- **`Bind.loopback` binds `127.0.0.1`**, whatever the port. Stated so that
a downstream listener type built on it (a front-desk site's `Loopback`) can
prove it never binds anything else without seeing this module's definitions. -/
theorem Bind.loopback_addr (port : UInt16) : (Bind.loopback port).addr = IPv4Addr.ofParts 127 0 0 1 :=
  private_loopback_addr port

theorem Bind.loopback_port (port : UInt16) : (Bind.loopback port).port = port := private_loopback_port port

/-- The socket address to hand the listener. -/
def Bind.socketAddress (b : Bind) : SocketAddress :=
  .v4 { addr := b.addr, port := b.port }

/-- For diagnostics: the origin this server will be reachable at.

**Diagnostics only, and the name is a trap worth flagging.** This is the address
the *socket* is at. It is emphatically NOT the address the world reaches this
server at — see `BaseUrl` below, and do not reach for this function to build a
`redirect_uri`. A reverse proxy, a TLS terminator or a published DNS name all
make these differ, and the process cannot tell. -/
def Bind.origin (b : Bind) : String := s!"http://{b.host}:{b.port}"

/-! ### 1a. `BaseUrl` — the address a server is REACHED at, which it cannot guess

## The incident

2026-09-16. A user completed a login and landed on:

```
http://localhost:19821/callback?code=…&state=…
{"detail":"state: no pending login for this state","status":"rejected"}
```

The pending login lives in a **cookie** (`Auth.pendingFromCookie`), so "no
pending login" means the browser did not send it back. It did not, because two
names for one address were in play: the process bound `127.0.0.1` while the
`redirect_uri` it advertised said `localhost`. Browsers scope cookies by origin
and treat those as **different origins**, so a cookie set on one is not returned
to the other. `pendingFromCookie` was right; every layer beneath it was right;
the missing fact was never supplied and was **invented instead**.

## The defect is the DEFAULT, not the disagreement

The first diagnosis was "two hosts that disagree, so reconcile them." The
better question was: *why is there a default base URL at all?*

That is the defect, and the reframing matters because it changes the fix. Both
sites read:

```lean
let baseUrl ← getEnvOr "RL_BASE_URL" s!"http://localhost:{port}"
```

**A process cannot know its own public address.** It might be reached at
`localhost`, at `127.0.0.1`, or through a proxy at
`https://app.example.com` with no port at all. The socket it bound
tells it *nothing* about that — which is why deriving the answer from `Bind`,
the obvious repair, is only a better-informed invention and still wrong behind a
proxy. The fact lives with the operator and nowhere else.

So the line invents an answer to a question only the operator can answer, and
the invented answer is plausible enough to survive startup and fail three
redirects later, in a different package, as a message about pending logins.

> **A default that is wrong fails loudly. A default that is plausible-but-wrong
> is the defect** — it makes a missing fact look like a present one.

This is the **third** instance of that shape in this tree, which is what makes
it a rule rather than an accident:

| invented fact | how it surfaced |
|---|---|
| `pathExists` on a mock server's key defaulted to "the key is fine" | a bare `500` at the first `/token`, under a comment promising to fail at startup |
| `MB_MOCK_BACKCHANNEL` defaulted to a container dead for three days | a rejected login, found by clicking |
| `RL_BASE_URL` defaults to a host the process does not know it has | **this incident** |

## The move: delete the default, do not reconcile the values

`BaseUrl` is `private mk ::` with **no fallback-shaped mint**. There is no
`BaseUrl.loopback`, no `BaseUrl.ofBind`, and no `getEnvOr`-shaped function
anywhere on it: the *only* way to obtain one is `BaseUrl.parse?` applied to a
value the operator supplied. Deliberately unlike `Bind`, which DOES have
`Bind.loopback` — and the asymmetry is the whole design. `127.0.0.1` is a
genuine default because binding loopback is a real, safe choice a process is
entitled to make. There is no corresponding choice here: every possible value is
a claim about the outside world, so no value is defensible as a default.

`BaseUrl.require` turns its absence into a `StartupError`, so a missing base URL
is discharged **before the port is bound** — the same discipline the schema gate
already applies, and the same shape as `Ready`: a precondition, not a guess
papered over at runtime.

TheoDD-comment-required: made unrepresentable — `BaseUrl` is `private mk ::`
  and its only mint is `parse?` over an operator-supplied string, so
  "the server invented its own public address" has no inhabitant rather than
  being ruled out by a theorem. The residue — that an operator may supply a
  base URL that is *wrong* — is **not provable**, since no term can observe
  what a browser will type; it is covered by `Compose.Wire` deriving the value
  from the bound port, and by the e2e login journey.
-/

/--
**The absolute base URL at which this server is reached by the outside world.**

Carries the parsed pieces so a caller builds URLs with `url` rather than by
concatenation, and so the parse happens once.

There is deliberately **no default value of this type.** See the module section
above: every possible value is a claim about the world outside the process. -/
structure BaseUrl where
  private mk ::
  /-- The parsed origin. Equality of these **is** same-origin (`Ndugueo.Origin`),
  so this is what every comparison uses. -/
  origin : Origin
  /-- The value exactly as the operator wrote it, e.g. `http://127.0.0.1:19821`.

  Kept rather than re-rendered from `origin` for the reason `Bind.host` is kept:
  this string goes into a `redirect_uri` that a provider compares **byte for
  byte** with what the operator registered (RFC 6749 §3.1.2). Re-rendering would
  be a second formatting fact, which could drift from the first. `parse?`
  guarantees it is `origin` written out in one of its legal spellings. -/
  written : String
  deriving Repr, DecidableEq, Inhabited

/-- **The only mint.** Parses an absolute `http`/`https` origin.

Refuses a trailing slash rather than trimming it, because trimming would make
`…:8200` and `…:8200/` two spellings of one value, and the difference would
resurface in a `redirect_uri` that a provider compares **byte for byte** (RFC
6749 §3.1.2). One spelling, refused loudly, beats two that are quietly merged.

Refuses a path component for the same reason. A base URL with a path is a
deployment shape (a site mounted under `/app`) that nothing else in this
framework supports today, and accepting it here would produce `redirect_uri`s
that silently drop the prefix.

Since 2026-10-11 the authority is parsed by `Origin.parse?`, which is Std's
`Host`-header parser. Before that it was an unparsed string, and the cookie-scope
diagnostic below read the host with `splitOn ":"`. -/
def BaseUrl.parse? (s : String) : Option BaseUrl :=
  (Origin.parse? s).map (BaseUrl.mk · s)

/-- The base URL as written, e.g. `http://127.0.0.1:19821`. -/
def BaseUrl.render (b : BaseUrl) : String := b.written

/-- An absolute URL at this base, e.g. `b.url "/callback"`.

The one place a site's absolute URLs are built. That makes the `redirect_uri`
sent to a provider, the canonical-origin `Location` (`Ndugueo.Deployment`) and
the address the browser is at one fact rather than three. -/
def BaseUrl.url (b : BaseUrl) (path : String) : String := b.render ++ path

/-! ### The cookie-scope rule, stated where it can be checked

`BaseUrl` removes the *invented* answer. It cannot tell whether the answer the
operator gave is the one the browser will use, because no term can observe
that. But one half of it IS decidable and is worth naming, because it is the
precise mechanism of the 2026-09-16 incident: `localhost` and `127.0.0.1` are
**different cookie origins**, while looking interchangeable to a human.

So a server whose base URL names one loopback spelling while binding another is
almost certainly misconfigured, and `mismatchWarning?` says so at startup
rather than three redirects later.

**This stays a diagnostic.** Since 2026-10-11 the canonical-origin gate
(`Ndugueo.Deployment`) redirects a browser that arrives under the wrong
spelling, so the incident no longer *breaks* a login. The warning remains
because the gate cannot fix a hand-started server whose `Bind` itself is the
browser-reachable spelling. That case is the one this message describes. -/

/-- The bound address and the advertised host, when both are loopback under
**different spellings**. This is the exact 2026-09-16 configuration.

`none` means nothing suspicious was detected, which is NOT the same as "these
agree".

Compared as `OriginHost` values, not strings. The previous version read the
advertised host with `authority.splitOn ":"`, which yields `"["` for
`[::1]:8200`, so the diagnostic was silently mute for every IPv6 base URL. -/
def BaseUrl.mismatchWarning? (b : BaseUrl) (cfg : Bind) : Option String :=
  let advertised := b.origin.host
  let bound := OriginHost.ipv4 cfg.addr
  if advertised = bound then none
  else if advertised.isLoopback && bound.isLoopback then
    some s!"base URL names '{advertised.render}' but this server binds \
      '{cfg.host}'. Browsers treat these as DIFFERENT ORIGINS and scope \
      cookies accordingly, so a login started at one will not send its state \
      cookie back to the other: the 2026-09-16 'no pending login for this \
      state' incident. Use the same spelling in both."
  else none

/-! ## 2. What a failed precondition is

A `String` message would have been enough to start the server or not. It is not
enough to tell an operator what to *do*, and that is the difference between the
two failures `Os.Precondition` separates: "no such file" and "present but
corrupt" call for different fixes and the original gate could say only the
first.

So a `StartupError` names the precondition, says what went wrong, and — the
field that exists because of the back-channel outage — says what the operator
should check. That last one is not decoration: the error message the app
produced on 2026-09-14 was a correct, precise, and completely unactionable
`Connection refused`, and the person reading it had to know that a Docker
container fronted that port before it meant anything. -/

/-- A precondition that did not hold. -/
structure StartupError where
  /-- Which precondition. `"database schema"`, `"signing key"`. -/
  precondition : String
  /-- What was observed. The raw finding, not a paraphrase. -/
  detail : String
  /-- What an operator should look at. Empty when there is nothing useful to
  add — an empty remedy is better than an invented one. -/
  remedy : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- The line a refusing server writes. One function so every app's refusal reads
the same, and so the shape is a value a theorem can inspect. -/
def StartupError.message (e : StartupError) : String :=
  let base := s!"precondition failed: {e.precondition}: {e.detail}"
  if e.remedy.isEmpty then base else base ++ s!"\n  try: {e.remedy}"


/-- **The precondition: a base URL the operator supplied, or a refusal.**

`opt` is what the environment yielded — `none` when the variable is unset. There
is no third branch in which this function makes something up, which is the
entire point.

The `remedy` names the variable, because the 2026-09-14 lesson was that a
correct and precise error an operator cannot act on is not much better than no
error at all. -/
def BaseUrl.require (varName : String) (opt : Option String)
    : Except StartupError BaseUrl :=
  match opt with
  | none =>
      .error { precondition := "public base URL"
             , detail := s!"{varName} is not set, and a server cannot know the \
                 address the world reaches it at — the socket it binds says \
                 nothing about a proxy, a TLS terminator or a published name"
             , remedy := s!"set {varName} to this site's absolute base URL \
                 (e.g. {varName}=http://127.0.0.1:8200), with no trailing \
                 slash. Under `compose`, this is supplied automatically from \
                 the port the node bound." }
  | some raw =>
      match BaseUrl.parse? raw with
      | some b => .ok b
      | none =>
          .error { precondition := "public base URL"
                 , detail := s!"{varName}={raw} is not an absolute http(s) URL \
                     with no path and no trailing slash"
                 , remedy := "expected exactly the form \
                     http://HOST:PORT or https://HOST — a trailing slash is \
                     refused rather than trimmed, because a provider compares \
                     redirect_uri byte for byte (RFC 6749 §3.1.2)" }

/-! ## 3. `Ready` — the evidence `run` demands

### Why it is indexed by the application's own type

The alternative considered and rejected was a `Ready` holding
`List (String × Bool)` — "these named checks passed". It is wrong for the
reason the project's first rule gives: the name is a string, nothing
notices when it is renamed, and — worse — the *result* of a check would be a
`Bool`, which is precisely the forgeable evidence defect 1 exists to refuse. A
check that produced a database connection would have to hand it back through
some other channel, and then the connection and the `true` are two facts that
merely happen to match.

Indexing by `α` means the check's **product** is the evidence. The app's
check does not return "the schema was fine"; it returns the verified `Conn`. The
connection a handler uses is the one the gate blessed, by construction rather
than by a matching pair of names.

### Why the fields are private and there is one mint

`Ready.check` is the only way in, and it runs the check. There is deliberately
no `Ready.trustMe` escape hatch: `Os.Process.requireResolvedPath` exists as one
because the model genuinely cannot see the real filesystem, and that seam is
documented as the honest one. No such seam exists here — an application that
wants a `Ready` can always write a check that returns `.ok`, and if it does so
the honesty cost is visible at *its* call site rather than hidden behind a
framework function whose name invites it.
-/

/--
**Evidence that this server's preconditions held.**

Holding a `Ready cfg α` means: `Ready.check` ran the application's precondition,
it returned `.ok`, and `evidence` is what it produced. `runReady` demands one,
so a server that binds a port without its checks having run is not a program
that can be written.

Indexed by `cfg : Bind` rather than storing it, so the type of a `Ready` names
*which* listener it was established for. A `Ready` checked for one deployment
cannot be silently handed to a `runReady` for another — a `Ready (Bind.loopback
8100)` and a `Ready (Bind.loopback 9099)` are different types. That is worth the
index on its own: the "we verified staging and deployed production" mistake
becomes a type error.
-/
structure Ready (cfg : Bind) (α : Type) where
  private mk ::
  /-- What the application's precondition produced. A verified connection, a
  probed signer, a tuple of them. -/
  evidence : α

/--
**The only mint.** Run the application's precondition; on success produce the
evidence, on failure produce the error.

The signature is the design. `check` is an `IO (Except StartupError α)`, so the
precondition may do arbitrary I/O — read a file, open a database, speak to a
peer — and its *failure* is a value rather than an exception, because an
exception is a thing a caller can catch and continue past and the whole point
is that continuing past it should be impossible.

Note what the caller cannot do with the result: there is no `Ready` to be had
from the `.error` branch. `Mock.Theory.startAnyway` — "log it and start anyway"
— does not typecheck here, because it would need a `Ready` to return and cannot
construct one. That is the improvement over `Signer`: `Mock.Theory` had to write
a `Formality.Spec` to rule out lenient startup precisely because its type could
not, and the spec covers the decision function rather than the server.
-/
def Ready.check {α : Type} (cfg : Bind) (check : IO (Except StartupError α))
    : IO (Except StartupError (Ready cfg α)) := do
  match ← check with
  | .ok a => return .ok (Ready.mk a)
  | .error e => return .error e

/-- A server with nothing to check. Honest, and useful: a static-file server or
a pure-compute API genuinely has no preconditions beyond its address, and making
such an app invent one would teach it that `Ready` is a formality.

It is `Ready cfg Unit` and it goes through `check`, so it is not a back door —
`noPreconditions` is a check that cannot fail, written out, rather than a way
around checks that can. -/
def Ready.trivial (cfg : Bind) : IO (Except StartupError (Ready cfg Unit)) :=
  Ready.check cfg (pure (.ok ()))

/-! ### Composing checks

An application usually has several preconditions, and the question is what
happens after the first one fails.

**It stops.** `andThen` is sequential and short-circuits, which is not the
obvious choice — collecting every failure and reporting them together is
friendlier, and is what a linter does. It is wrong here for a specific reason:
preconditions are frequently *ordered by dependency*. An app cannot check
its schema before it has opened the database, and a run that reported "schema
drift" alongside "could not open database file" would be reporting a
consequence as if it were a cause. Ordering is real, so the composition respects
it, and the first failure is the one to fix. -/

/-- Sequence a second precondition after the first, passing the first's evidence
in. Short-circuits: `g` is not run if `f` failed. -/
def Precondition.andThen {α β : Type}
    (f : IO (Except StartupError α)) (g : α → IO (Except StartupError β))
    : IO (Except StartupError β) := do
  match ← f with
  | .ok a => g a
  | .error e => return .error e

/-- Sequence two independent preconditions, keeping both results. The common
case: a database *and* a signing key, where neither needs the other. -/
def Precondition.both {α β : Type}
    (f : IO (Except StartupError α)) (g : IO (Except StartupError β))
    : IO (Except StartupError (α × β)) :=
  Precondition.andThen f (fun a => do
    match ← g with
    | .ok b => return .ok (a, b)
    | .error e => return .error e)

/-- Lift a plain `Except String` into a precondition by naming it. The adapter
for the many existing gates in this tree that already return a string error —
`Orm.migrateAndVerify`, `Signer.probe` — so migrating one does not require
rewriting its error type. -/
def Precondition.named {α : Type} (precondition : String) (remedy : String := "")
    (f : IO (Except String α)) : IO (Except StartupError α) := do
  match ← f with
  | .ok a => return .ok a
  | .error d => return .error { precondition, detail := d, remedy }

/-! ## 4. Reachability — the case this module handles WORST

The back-channel outage is the incident that will make people reach for this
module, and it is the one where the guarantee is thinnest. Being precise about
that is more valuable than the code.

### What a reachability check can establish

At the instant it returned, a TCP connection to that host and port was accepted
and — if the check went further — a peer spoke the protocol that was expected.
That is a genuine fact and it is not nothing: it distinguishes

* a URL that does not parse (caught with no I/O at all),
* a host that does not resolve,
* a port nothing is listening on — **the 2026-09-14 failure**,
* a peer that answers but is not the service you meant.

All four of those were live possibilities that startup said nothing about. A
server that refuses to start on any of them is strictly better than one that
starts and reports `Connection refused` to a user four days later.

### What it does NOT establish, and cannot

**That the endpoint is up now.** The container that caused the outage could have
exited one second after the probe, and a `Ready` would still be held. Evidence
of a past successful connection is strictly weaker than a live guarantee, and
there is no arrangement of types that closes the gap, because the fact is not
about this process at all — it is about another process on another machine, and
between the check and the use there is a network.

This is the cross-process wall. `Ready` can carry *"our key parsed"*, because
that is a fact about bytes in this address space that nothing else can change.
It cannot carry *"the mock server will still be running in ten seconds"*, because that
is not a fact about anything we hold.

**So `Reachability` below deliberately does not exist as a capability type.**
Adding a `Reachable` newtype alongside `Loaded` and `Runnable` was the obvious
move and it is the wrong one: the two of those carry a *value* that makes the
second lookup unnecessary — the parsed key, the resolved path — and that is
exactly what defuses TOCTOU for them. A reachability probe has no such value to
carry. The connection it opened is closed; the next request opens a new one. A
type that looked like `Loaded` but bought none of what `Loaded` buys would be
the most expensive kind of mistake this project can make, which is a guarantee
that is really a decoration.

What is offered instead is `Precondition.reachable`: an ordinary precondition
returning `Unit`, whose *name says it is a probe*, whose docstring says what it
established, and whose failure is loud at boot. The honesty is in the type being
`Unit` — there is no evidence to carry, and the type says so.

TheoDD-comment-required: not provable — "this endpoint will answer when we call
  it" is a fact about another process across a network, and no property of any
  term in this program can distinguish a peer that is up from one that exited
  after the probe. Covered by a boot-time probe that turns the *common* case
  (nothing listening at all, which is what happened) from a user-visible 500
  into a refusal to start, plus this comment stating that the uncommon case
  remains open. The runtime answer to the uncommon case is a health check and a
  restart policy, which are operational tools and not type-system ones.
-/

/-- A boot-time reachability probe, as an ordinary precondition.

`connect` is supplied by the caller — the framework will not reach for a TLS
stack, and an application already knows how it talks to its peers. It returns
`Except String Unit`: whatever it did, the only thing carried forward is that it
worked, because — see above — there is nothing else honest to carry.

**Read the `Reachability` section before using this.** What you get is: the
server refuses to start when the peer is not there *at boot*. What you do not
get is any statement about the peer at request time. -/
def Precondition.reachable (what : String) (endpoint : String)
    (connect : IO (Except String Unit)) : IO (Except StartupError Unit) := do
  match ← connect with
  | .ok () => return .ok ()
  | .error d =>
      let e : StartupError :=
        { precondition := s!"{what} reachable"
        , detail := s!"{endpoint}: {d}"
        , remedy := s!"is the service behind {endpoint} running?" }
      return .error e

end Ndugueo
