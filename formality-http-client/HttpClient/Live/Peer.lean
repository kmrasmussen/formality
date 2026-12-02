-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Peer
public import HttpClient.Live.Bearer

public section
@[expose] section

/-!
# `HttpClient.Live.Peer` — a credential's peer, checked at startup and dialled

formality-tls's `Peer` until 2026-11-19; its pure half
(`PeerCore` below) is `HttpClient.Peer`.

`Tls.Peer`, its parser and `plaintextLoopbackSpec` are `PeerCore`, which this
module re-exports. Here are the two things that touch the
network: the startup check (`Peer.vet`, the same `vetLoopback` every dial
runs) and the requests over the peer's confidential transport.
-/

namespace Tls

namespace Peer

/-! ## At startup, and on the wire -/

/-- **The startup check**: for a loopback peer, resolve its host and refuse
unless every address is loopback — the same `vetLoopback` every dial runs
(`Tls.connectLoopback`), run once at boot so a `localhost` that resolves
elsewhere refuses the start with a message rather than the first request. A
TLS peer needs nothing here: its check is the handshake's. -/
def vet (p : Peer) : IO (Except String Unit) := do
  match p with
  | .tls .. => pure (.ok ())
  | .loopback l port =>
    match ← Tls.Plain.resolve l.host port with
    | .error e => pure (.error s!"{l.host}: could not resolve: {repr e}")
    | .ok addrs =>
      match vetLoopback showAddr addrs.toList with
      | .ok _ => pure (.ok ())
      | .error r => pure (.error s!"{l.host}: {r}")

/-- `GET target` from the peer, over its confidential transport
(`Http.Bearer.getVia`: verifying TLS, or the vetted loopback dial). -/
def get (p : Peer) (target : String) : IO (Except Http.HttpError Http.Response) :=
  Http.Bearer.getVia p.confidential p.host target p.port

/-- `POST target` to the peer, over its confidential transport. -/
def post (p : Peer) (target body : String) (contentType : String)
    (extraHeaders : Array (String × String) := #[]) : IO (Except Http.HttpError Http.Response) :=
  Http.Bearer.postVia p.confidential p.host target body contentType extraHeaders p.port

end Peer

end Tls
