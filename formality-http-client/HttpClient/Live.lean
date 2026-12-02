-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Transport
public import HttpClient.Live.Fetch
public import HttpClient.Live.Confidential

public section
@[expose] section

/-!
# `HttpClient.Live` — the connector over formality-tls

The live transport is `Transport.ofDialer` with `liveDialer`: the same render,
the same exchange program and the same classification as the scripted
transport (`live_eq`). What is live is only

* **the dial**, by the endpoint's `DialPlan`, each arm an existing
  formality-tls function:
  * `tlsAnyAddress` → `Tls.connectNamedWith .verifying` (an operator's host): the verifying
    handshake `Tls.connect` runs, for the server name the
    endpoint already carries (`dial_verifying`) — so with no dial-time
    refusal in it (`Endpoint.named_eq`);
  * `tlsVetted` → resolve once (`Tls.Plain.resolve`), `Fetch.vet` every address
    under the client's `AddressPolicy`, dial exactly the admitted addresses
    pinned (`Tls.connectPinnedNamedWith .verifying`, `AI_NUMERICHOST`; `dialPinned_verifying`)
    — the pipeline `Fetch.get` runs for CIMD, for every URL a peer chose;
  * `loopbackOnly` → `Tls.connectLoopback` (resolve once, every address
    loopback or nothing, `Tls.Plain.connectAddrs` to exactly those);
* **the connection operations**, answered by `handler`: `Conn.write`, a
  bounded and deadlined read (`readBounded`, which decides by
  `ReadStep.step` between reads), `Conn.close`.

There is no `Tls.Policy` argument anywhere in this module: every TLS dial is
`.verifying`.

## What is assumed, not proved

That OpenSSL verifies the peer (`Tls.opensslVerifiesPeer`, formality-tls's
stated axiom; what it buys for the two handshakes this module runs is
`Tls.connectNamed_authenticated` and `Tls.connectPinnedNamed_authenticated`,
in formality-tls — no theorem *here* uses it, which `HttpClient.Audit` pins); that `Tls.connectPinned` dials the
literal it is given; that `Std.Async.TCP` connects to the address it is given;
that `Conn.write` writes the bytes and `Tls.read`/`Tls.Plain.read` return what
the peer sent. The differential harness checks the last against the scripted
model (`test/HttpClientTest.lean`).

## Time, honestly

`readBounded` checks a monotonic clock between reads, so a peer trickling
bytes is cut off at the first read after the deadline. A read that *blocks*
is bounded by the socket's own timeout: `SO_RCVTIMEO` for TLS
(`FORMALITY_TLS_TIMEOUT_SECS`, 30 s), and **nothing at all for plaintext** —
`Tls.Plain.read` is `recv?` on a libuv socket with no timeout. So the
caller's wait is bounded by `withDeadline` (a race against a timer, as
`Fetch.withDeadline`), and the abandoned worker by the deadline plus one TLS
read timeout — or, on plaintext, until the peer closes.
-/

namespace HttpClient.Live

open Std.Net

/-- A transport error, as a connection error. -/
def ioError (e : Tls.TlsError) : ConnError := .io (toString e)

/-- One read of at most 4 KiB, over either transport. Empty: end of stream. -/
def readChunk {host : String} : Tls.Conn host → IO (Except Tls.TlsError ByteArray)
  | .tls c => Tls.read c.raw 4096
  | .plain c => Tls.Plain.read c 4096

/-- **The bounded, deadlined read.** Each step is `ReadStep.step`'s decision
on what was held, the chunk read and the milliseconds since `start`; so the
theorems about `step` (`step_more_le`, `step_late`) are about this loop.
Fuel: every non-final read returns a byte, so after `wireBytes + 1` of them
the bound is crossed; fuel never runs out first. -/
def readBounded {host : String} (c : Tls.Conn host) (l : Limits) (start : Nat) : IO (Except ConnError ByteArray) :=
  go (l.wireBytes + 2) .empty
where
  go : Nat → ByteArray → IO (Except ConnError ByteArray)
  | 0, _ => pure (.error (.tooLarge l.wireBytes))
  | n + 1, acc => do
    match ← readChunk c with
    | .error e => pure (.error (ioError e))
    | .ok chunk =>
      let now ← IO.monoMsNow
      match ReadStep.step l (now - start) acc chunk with
      | .done bytes => pure (.ok bytes)
      | .over limit => pure (.error (.tooLarge limit))
      | .late ms => pure (.error (.late ms))
      | .more acc' => go n acc'

/-- **The live answers to the connection operations.** -/
def handler {host : String} (c : Tls.Conn host) (start : Nat) : (o : connSig.Op) → IO (connSig.Ret o)
  | .write b => do
    match ← c.write b with
    | .ok () => pure (.ok ())
    | .error e => pure (.error (ioError e))
  | .readAll l => readBounded c l start
  | .close => c.close

/-- Try each admitted address, pinned, the first that connects — but **stop at
a certificate failure**: the next address is the same host, and trying it is
the retry `DialFailure.retryable` refuses. -/
def connectPinnedAny (host : Host) (port : UInt16) :
    List IPAddr → DialFailure → IO (Except DialFailure (Tls.Conn host.value))
  | [], last => pure (.error last)
  | a :: rest, _ => do
    match ← Tls.connectPinnedNamedWith .verifying host.serverName (Tls.showAddr a) port with
    | .ok c => pure (.ok (.tls ⟨host.serverName, host.ofHost?_value, c⟩))
    | .error e =>
      let f := DialFailure.ofTls e
      if f.retryable then connectPinnedAny host port rest f else pure (.error f)

/-- The host a plan's connection is opened to, as written: what its
`Tls.Conn` is indexed by. -/
def planHost : Endpoint.DialPlan → String
  | .tlsAnyAddress h _ | .tlsVetted _ h _ => h.value
  | .loopbackOnly l _ => l.host

/-- **The dial**, by plan. A TLS dial keeps the handshake's evidence — a
`Tls.ConnectionTo .verifying h.value`, from `Tls.connectNamedWith` /
`Tls.connectPinnedNamedWith` (of which `Tls.connectNamed`/`connectPinnedNamed`
are the evidence-forgetting forms, `Tls.connectNamed_eq`) and the endpoint's
own classification (`Host.ofHost?_value`). -/
def dial : (plan : Endpoint.DialPlan) → IO (Except DialFailure (Tls.Conn (planHost plan)))
  | .tlsAnyAddress h port => do
    match ← Tls.connectNamedWith .verifying h.serverName h.value port with
    | .ok c => pure (.ok (.tls ⟨h.serverName, h.ofHost?_value, c⟩))
    | .error e => pure (.error (DialFailure.ofTls e))
  | .tlsVetted pa h port => do
    match ← Tls.Plain.resolve h.value port with
    | .error e => pure (.error (.resolve (toString e)))
    | .ok addrs =>
      match Fetch.vet pa Tls.showAddr addrs.toList with
      | .error r => pure (.error (.address r))
      | .ok admitted => connectPinnedAny h port admitted (.connect "no address")
  | .loopbackOnly l port => do
    match ← Tls.connectLoopback l.host port with
    | .ok c => pure (.ok c)
    | .error e => pure (.error (.connect (toString e)))

/-- **The dial is the verifying handshake, with nothing refused at it**:
`Tls.connect` of a `Host` is `Tls.connectNamed` of its server name — what
`tlsAnyAddress` runs. -/
theorem dial_verifying (h : Host) (port : UInt16) :
    Tls.connect h.value port = Tls.connectNamed h.serverName h.value port :=
  Tls.connect_named h.ofHost?_value port

/-- The pinned twin: what `tlsVetted` runs for each admitted address. -/
theorem dialPinned_verifying (h : Host) (addr : String) (port : UInt16) :
    Tls.connectPinned addr h.value port = Tls.connectPinnedNamed h.serverName addr port :=
  Tls.connectPinned_named h.ofHost?_value addr port

/-- Race `act` against a timer: the caller waits at most `ms`, then gets
`late` — after the dial began, so not "never sent". The worker runs on a
dedicated thread and is abandoned, ending at its next deadline check or
socket timeout (module note). -/
def withDeadline (ms : Nat) (act : IO Dialed) : IO Dialed := do
  let work ← IO.asTask act (prio := .dedicated)
  let timer ← IO.asTask (do IO.sleep ms.toUInt32; pure (.ok (.error (.late ms)))) (prio := .dedicated)
  match ← IO.waitAny [work, timer] with
  | .ok r => pure r
  | .error e => pure (.ok (.error (.io s!"{e}")))

/-- **The live dialer**: dial by plan; on a connection, run the program with
`Effects.Program.interp` at `IO` over `handler`; the whole bounded by the
request's deadline. -/
def liveDialer : Dialer IO := fun plan l prog =>
  withDeadline l.deadlineMs do
    match ← dial plan with
    | .error f => pure (.error f)
    | .ok c =>
      let start ← IO.monoMsNow
      let r ← prog.interp (handler c start)
      pure (.ok r)

/-- **The live transport**, under the client's policy for peer addresses
(production: `.publicOnly`). -/
def live (pa : Fetch.AddressPolicy) : Transport IO := Transport.ofDialer pa liveDialer

/-- The live transport is `ofDialer`: the same render, program and
classification as every other transport (`ofDialer_program`). -/
theorem live_eq (pa : Fetch.AddressPolicy) : live pa = Transport.ofDialer pa liveDialer := rfl

/-- **Send**, live. -/
def send (pa : Fetch.AddressPolicy) (w : Wire) : IO (Except Failure Reply) :=
  HttpClient.send (live pa) w

end HttpClient.Live
