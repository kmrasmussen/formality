-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.SpecialUse
public import HttpClient.Live.Http1
public import Std.Async.DNS

public section
@[expose] section

/-!
# `HttpClient.Live.Fetch` — GET a URL somebody else chose, without becoming their proxy

formality-tls's `Fetch` until 2026-11-19; its registries
(`Fetch.SpecialUse` below) are `HttpClient.SpecialUse`. Declarations keep the
namespace `Fetch`.

A server that dereferences a URL from a request — an OAuth client's metadata
document (draft-ietf-oauth-client-id-metadata-document-02, the first user), a
`jwks_uri`, a logo — must not let the requester decide *where the server
connects*, *how much it reads*, *how long it waits*, or *where it is
redirected to*. Each is one field of `Policy`, and `get` is the one function
that applies all of them, in one place, so no caller assembles them itself.

| the rule (draft §) | how it is enforced | proved or runtime |
|---|---|---|
| https only (§3, §8.6 "known and supported URI schemes") | `get` has no plaintext path: it dials `Tls.connectPinnedWith` and nothing else | **by construction** — there is no argument that selects plaintext |
| no special-use address (§8.6, RFC 6890) | resolve once (`Std.Async.DNS`), `SpecialUse.vet` over **every** address, dial only those, as numeric literals | `vet_permitted`, `vet_publicOnly`, `vetSpec` — **proved**; that the C side dials exactly the literal (`AI_NUMERICHOST`) is **FFI**, stated in `Tls.connectPinned` |
| no redirects (§5 "MUST NOT automatically follow HTTP redirects") | a 3xx is `FetchError.redirect`, carrying the `Location` for the log only | **by construction** — `get` makes one request; there is no loop to follow with |
| 200 only (§4 "MUST be served with a 200 OK"; §5 "all other HTTP status codes as an error") | `FetchError.status` | runtime check, one `if` |
| size bound (§8.7, "recommended maximum size to read is 5 kilobytes", an error "if that limit is reached before the document has been fully read") | `readBounded` stops reading at `maxHeadBytes + maxBodyBytes` and refuses; the parsed body is then checked against `maxBodyBytes` | runtime; `readBounded` never holds more than the bound plus one read |
| the body came over a connection authenticated for the URL's host (CIMD §4: "the URL that the authorization server used to fetch the document"; RFC 9110 §4.3.4) | a `Fetched p.tls host` holds the `Tls.ConnectionTo p.tls host` it was read over; minted only by `exchange` (`#mints`, `PolicyAudit`), from what `Http.session` returned | `Fetched.authenticated` — **proved relative to `Tls.opensslVerifiesPeer`** under the default (verifying) policy; that the reported connection is the one read over is `Http.sessionSpec` |
| time bound (the draft states none; a fetch on the request path needs one) | the whole fetch runs on a dedicated task raced against a timer (`withDeadline`); the caller waits at most `deadlineMs` | runtime. **Not** a bound on the abandoned worker, which ends at the socket timeout (`FORMALITY_TLS_TIMEOUT_SECS`, 30 s) or the kernel's `connect()` timeout — stated, not hidden |

## What is NOT covered

* **Certificate trust** is `Tls.Policy`'s, unchanged: the default verifies.
* **Response content type** is not checked: §4 allows "more specific content
  types as long as the response is JSON", so the JSON parser downstream is the
  real check.
* **HTTP caching headers** are returned (`Fetched.cacheControl`) for the
  caller's cache policy; this module keeps no state.
-/

namespace Fetch

open Std.Async Std.Net

/-- Where to fetch from: an `https` origin and path. Built by the caller from
its own validated URL type (an OAuth client's client-id URL, for the client-id
metadata document); this module does not parse URLs. -/
structure Target where
  host : String
  port : UInt16 := 443
  /-- Path and query, beginning with `/`. -/
  path : String
  deriving Repr, DecidableEq

/-- The fetch policy. Every field has the production value as its default. -/
structure Policy where
  addresses : AddressPolicy := .publicOnly
  tls : Tls.Policy := .default
  /-- Body bound. 5 KiB is the draft's recommendation (§8.7). -/
  maxBodyBytes : Nat := 5120
  /-- Status line and headers. -/
  maxHeadBytes : Nat := 8192
  /-- How long the caller waits, in milliseconds. -/
  deadlineMs : Nat := 5000
  /-- The `Accept` header sent. -/
  accept : String := "application/json"

/-- **The production fetch policy verifies**, so a `get` under it returns
`Fetched .verifying host`. -/
theorem default_verifies : ({} : Policy).tls = .verifying := rfl

/-- Why a fetch failed. Every one is final: nothing here retries. -/
inductive FetchError where
  | resolve (why : String)
  | address (r : AddressRefusal)
  | connect (why : String)
  /-- §5: a redirect is an error, never followed. -/
  | redirect (status : Nat) (location : Option String)
  | status (status : Nat)
  | tooLarge (limit : Nat)
  | timeout (ms : Nat)
  | malformed (why : String)
  deriving Repr

def FetchError.describe : FetchError → String
  | .resolve w => s!"could not resolve: {w}"
  | .address r => s!"refused to connect to {r.address}: {r.block}"
  | .connect w => s!"could not connect: {w}"
  | .redirect s l => s!"answered HTTP {s} (a redirect, not followed){(l.map (" to " ++ ·)).getD ""}"
  | .status s => s!"answered HTTP {s}, not 200"
  | .tooLarge n => s!"response exceeded {n} bytes"
  | .timeout ms => s!"no complete response within {ms} ms"
  | .malformed w => s!"malformed response: {w}"

/-- **A fetched document, and the connection it was read over**: a TLS
connection opened under `tls` to `host`, whose handshake checked `host`'s
reference identity. Minted only by `exchange` (`#mints`, pinned in
`PolicyAudit`), around what `Http.session` returned — the connection it read
the body over (`Http.sessionSpec`).

Until 2026-11-11 it held the body and the address alone, and that the body came
over TLS verified for the URL's host was `exchange`'s code, by reading: no
theorem stated it, so CIMD `4/client-id-match` could not cite one. -/
structure Fetched (tls : Tls.Policy) (host : String) where
  private mk ::
  /-- The connection the document was read over — closed by now; held as
  evidence. -/
  over : Tls.ConnectionTo tls host
  body : String
  /-- The `Cache-Control` header, for the caller's cache policy (RFC 9111). -/
  cacheControl : Option String
  /-- The address actually dialled — for the log, so an operator can see
  where a document came from. -/
  address : String

/-- **A document fetched under a verifying policy came over a connection whose
peer is authenticated for `host`** — the URL's host, whatever address was
dialled (the pinned dial checks the certificate against the *name*). Relative
to `Tls.opensslVerifiesPeer`. `Policy.default` verifies, so every production
`get` returns such documents (`default_verifies`). -/
theorem Fetched.authenticated {host : String} (f : Fetched .verifying host) :
    Tls.Authenticates f.over.raw host :=
  f.over.authenticates

/-- The request: one `GET`, `Connection: close`, no body and therefore no
`Content-Length` (RFC 9110 §8.6). Rendered by `Http.Request.render`, the one
request builder (`Http.Request.render_reads_back` says what it guarantees), so
a target, `Host` or `Accept` that could split the request is refused there,
by type, rather than by a check of this module's own. The target must also be
origin-form (start with `/`). -/
def request (p : Policy) (t : Target) : Except Http.Refusal ByteArray := do
  if !t.path.startsWith "/" then throw (.target t.path)
  let a ← Http.authorityFor (.tls p.tls) t.host t.port
  let r ← Http.Request.ofStrings .get t.path [("accept", p.accept)] none
    { product := "formality-fetch", version := "1" }
  r.render a

/-- Read until end of stream, refusing once more than `limit` bytes arrived.
At most `limit` plus one read is ever held. -/
def readBounded (c : Tls.TlsConn) (limit : Nat) : IO (Except FetchError ByteArray) :=
  go (limit + 2) ByteArray.empty
where
  -- Fuel: every non-final read returns at least one byte, so after `limit + 1`
  -- of them the bound is already exceeded; fuel never runs out first.
  go : Nat → ByteArray → IO (Except FetchError ByteArray)
  | 0, _ => pure (.error (.tooLarge limit))
  | n + 1, acc => do
    match ← Tls.read c 4096 with
    | .error e => pure (.error (.connect (toString e)))
    | .ok chunk =>
      if chunk.size == 0 then pure (.ok acc)
      else
        let acc := acc ++ chunk
        if acc.size > limit then pure (.error (.tooLarge limit)) else go n acc

/-- Resolve `host` once, through the same resolver `Plain` uses. -/
def resolve (t : Target) : IO (Except FetchError (List IPAddr)) := do
  let go : Async (Array IPAddr) := DNS.getAddrInfo t.host (toString t.port)
  match ← go.block.toBaseIO with
  | .ok addrs => pure (.ok addrs.toList)
  | .error e => pure (.error (.resolve s!"{t.host}: {e}"))

def showAddr : IPAddr → String
  | .v4 a => toString a
  | .v6 a => toString a

/-- The wire of a pinned fetch connection: TLS write and close, and the
bounded read. A write or read failure is `connect` — the next address is
tried (`get`). -/
def wire (p : Policy) (host : String) : Http.Wire IO FetchError (Tls.ConnectionTo p.tls host) where
  write k b := (·.mapError (FetchError.connect ∘ toString)) <$> Tls.write k.raw b
  readAll k := readBounded k.raw (p.maxHeadBytes + p.maxBodyBytes)
  close k := Tls.close k.raw

/-- What a fetch keeps of a response. -/
structure Document where
  body : String
  cacheControl : Option String

/-- **What a response must be to be a document**: parsed, not a redirect
(§5, never followed), 200 (§4, §5), the body within its bound (§8.7). -/
def accept (p : Policy) (raw : ByteArray) : Except FetchError Document :=
  match Http.parseResponse .get raw with
  | .error e => .error (.malformed (toString e))
  | .ok resp =>
    if 300 ≤ resp.status && resp.status < 400 then
      .error (.redirect resp.status (resp.header? "location"))
    else if resp.status != 200 then .error (.status resp.status)
    else if resp.body.utf8ByteSize > p.maxBodyBytes then .error (.tooLarge p.maxBodyBytes)
    else .ok { body := resp.body, cacheControl := resp.header? "cache-control" }

/-- **One exchange with one vetted address**: `Http.session` over the pinned
connection, which checks the certificate against `t.host` under `p.tls`. The
one mint of `Fetched`. -/
@[no_expose] def exchange (p : Policy) (t : Target) (addr : IPAddr) :
    IO (Except FetchError (Fetched p.tls t.host)) :=
  match request p t with
  | .error e => pure (.error (.malformed s!"request refused before sending: {e}"))
  | .ok req =>
    (·.map fun kd => Fetched.mk kd.1 kd.2.body kd.2.cacheControl (showAddr addr)) <$>
      Http.session (wire p t.host)
        ((·.mapError (FetchError.connect ∘ toString)) <$>
          Tls.connectPinnedWith p.tls (showAddr addr) t.host t.port)
        req (accept p)

/-- Race `act` against a timer: the caller waits at most `ms`. The action runs
on a dedicated thread, so a blocking FFI call cannot hold an event-loop thread;
if the timer wins, the worker is abandoned and ends at its socket timeout. -/
def withDeadline {α : Type} (ms : Nat) (act : IO (Except FetchError α)) : IO (Except FetchError α) := do
  let work ← IO.asTask act (prio := .dedicated)
  let timer ← IO.asTask (do IO.sleep ms.toUInt32; pure (.error (.timeout ms))) (prio := .dedicated)
  match ← IO.waitAny [work, timer] with
  | .ok r => pure r
  | .error e => pure (.error (.connect s!"{e}"))

/-- **GET `t` under `p`.** Resolve once; vet every address; dial the vetted
addresses in order (the first that connects is used — as `c/tls.c`'s own
loop does); one request; no redirect followed; bounded in bytes and in the
caller's waiting time. -/
def get (p : Policy) (t : Target) : IO (Except FetchError (Fetched p.tls t.host)) :=
  withDeadline p.deadlineMs do
    let addrs ← match ← resolve t with
      | .ok a => pure a | .error e => return .error e
    let vetted ← match vet p.addresses showAddr addrs with
      | .ok a => pure a | .error r => return .error (.address r)
    let mut last : FetchError := .connect "no address"
    for a in vetted do
      match ← exchange p t a with
      | .ok f => return .ok f
      -- Only a failure to CONNECT moves on to the next address; a server that
      -- answered (a redirect, a 404, a document too large) has answered.
      | .error (.connect w) => last := .connect w
      | .error e => return .error e
    return .error last

end Fetch
