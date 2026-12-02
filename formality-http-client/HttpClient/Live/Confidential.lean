-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Confidential
public import Tls.Transport

public section
@[expose] section

/-!
# `HttpClient.Live.Confidential` — dialling a transport fit to carry a credential

formality-tls's `Confidential` until 2026-11-19; its pure half
(`ConfidentialCore` below) is `HttpClient.Confidential`.

`Tls.Confidential`, the loopback and peer decisions and the plan a connection
runs are `ConfidentialCore` (the RFC 6750 §5.2/§5.3 story is there, with the
type), which this module re-exports. What is here dials them:
the loopback dial, the plan runner, the vetted dial for a peer's URL, and what
a verifying dial buys under `Tls.opensslVerifiesPeer`.
-/

namespace Tls

open Std.Net
open Formality (Yields)

/-- **Plaintext to loopback only.** Resolve once, refuse unless every address
is loopback (`vetLoopback`), and dial exactly those addresses. -/
def connectLoopback (host : String) (port : UInt16) : IO (Except TlsError (Conn host)) := do
  match ← Tls.Plain.resolve host port with
  | .error e => pure (.error e)
  | .ok addrs =>
    match vetLoopback showAddr addrs.toList with
    | .error r => pure (.error (.refused s!"{host}:{port}: {r}"))
    | .ok xs =>
      match ← Tls.Plain.connectAddrs host port xs.toArray with
      | .ok c => pure (.ok (.plain c))
      | .error e => pure (.error e)

namespace Attempt

/-- Run one attempt. -/
def connect : Attempt → (host : String) → UInt16 → IO (Except TlsError (Conn host))
  | .via t, host, port => connectVia t host port
  | .loopbackOnly, host, port => connectLoopback host port

end Attempt

/-- Run a plan: the first attempt that connects, else the last error. -/
def connectFirst : List Attempt → (host : String) → UInt16 → IO (Except TlsError (Conn host))
  | [], host, port => pure (.error (.internal s!"{host}:{port}: no connection attempt"))
  | [a], host, port => a.connect host port
  | a :: rest, host, port => do
    match ← a.connect host port with
    | .ok c => pure (.ok c)
    | .error _ => connectFirst rest host port

/-- **A connection a credential may travel over.** The plan `c.attempts`, run;
nothing else (`connectConfidential_eq`). -/
def connectConfidential (c : Confidential) (host : String) (port : UInt16) :
    IO (Except TlsError (Conn host)) :=
  connectFirst c.attempts host port

/-- The connector runs the plan, and only the plan: the property `fallbackSpec`
states about `Confidential.attempts` is a property of what `connectConfidential`
dials. A connector that dialled anything else changes this equation. -/
theorem connectConfidential_eq (c : Confidential) (host : String) (port : UInt16) :
    connectConfidential c host port = connectFirst c.attempts host port := rfl

/-- Verifying TLS is exactly `connectWith .verifying`; loopback is exactly
`connectLoopback`. -/
theorem connectConfidential_verifiedTls (host : String) (port : UInt16) :
    connectConfidential .verifiedTls host port = connectVia (.tls .verifying) host port := rfl

theorem connectConfidential_loopback (host : String) (port : UInt16) :
    connectConfidential .loopback host port = connectLoopback host port := rfl

/-- Dial exactly `xs` for `c`: pinned, verifying TLS to the first that
connects (the certificate checked against `host`), or the loopback dial. -/
def dialVetted (c : Confidential) (host : String) (port : UInt16) (xs : List IPAddr) :
    IO (Except TlsError (Conn host)) :=
  match c with
  | .verifiedTls => go xs (.connect s!"{host}:{port}: no address")
  | .loopback => do
    match ← Tls.Plain.connectAddrs host port xs.toArray with
    | .ok k => pure (.ok (.plain k))
    | .error e => pure (.error e)
where
  go : List IPAddr → TlsError → IO (Except TlsError (Conn host))
  | [], last => pure (.error last)
  | a :: rest, _ => do
    match ← connectPinnedWith .verifying (showAddr a) host port with
    | .ok k => pure (.ok (.tls k))
    | .error e => go rest e

/-- **A connection to a URL chosen by `p`.** The operator's: `connectConfidential`.
A peer's: resolve once, `vetPlan`, dial exactly the vetted addresses. -/
def connectVetted (p : Provenance) (c : Confidential) (host : String) (port : UInt16) :
    IO (Except TlsError (Conn host)) :=
  match p with
  | .operator => connectConfidential c host port
  | .peer addresses => do
    match ← Tls.Plain.resolve host port with
    | .error e => pure (.error e)
    | .ok addrs =>
      match vetPlan addresses c addrs.toList with
      | .error r => pure (.error (.refused s!"{host}:{port}: {r}"))
      | .ok xs => dialVetted c host port xs

/-- The operator's dial is unchanged. -/
theorem connectVetted_operator (c : Confidential) (host : String) (port : UInt16) :
    connectVetted .operator c host port = connectConfidential c host port := rfl

/-- **A peer's dial runs `vetPlan` and dials only what it admits** — stated, so a
connector that skipped the vet changes this equation (the property
`vettedSpec` states about `vetPlan` is a property of what is dialled). -/
theorem connectVetted_peer (a : Fetch.AddressPolicy) (c : Confidential) (host : String) (port : UInt16) :
    connectVetted (.peer a) c host port = (do
      match ← Tls.Plain.resolve host port with
      | .error e => pure (.error e)
      | .ok addrs =>
        match vetPlan a c addrs.toList with
        | .error r => pure (.error (.refused s!"{host}:{port}: {r}"))
        | .ok xs => dialVetted c host port xs) := rfl

/-! ## What a credential's TLS connection is: authenticated for its host

Everything above decides *which* connector runs. What the verifying one buys is
`opensslVerifiesPeer`'s, and these theorems are where a row graded "proved,
relative to OpenSSL's chain and host-name checks" gets it from: each is about
the connector a bearer request is sent over (`Http.Bearer.send` is
`exchangeOn (connectConfidential c …)`, `Http.Bearer.send_eq`;
`Http.Bearer.requestFrom` is `exchangeOn (connectVetted p c …)`), and each
lists `Tls.opensslVerifiesPeer` in `#print axioms` (pinned in `PolicyAudit`).
The loopback transport has no certificate and gets no such theorem: what it
has is `vetLoopback_ok`. -/

/-- **Every connection a credential is sent over by verifying TLS is TLS
authenticated for `host`** (RFC 6750 §5.2: "the client MUST verify the
identity of that resource server"; "MUST validate the TLS certificate
chain"), relative to `opensslVerifiesPeer`. -/
theorem connectConfidential_verifiedTls_authenticates (host : String) (port : UInt16) :
    Yields Conn.Authenticates (connectConfidential .verifiedTls host port) := by
  rw [connectConfidential_verifiedTls]
  exact connectVia_verifying_authenticates host port

/-- The pinned dial over a peer's vetted addresses: every connection it
returns is authenticated for `host`, whichever address answered. -/
theorem dialVetted_go_authenticates (host : String) (port : UInt16) :
    ∀ (xs : List IPAddr) (last : TlsError),
      Yields Conn.Authenticates (dialVetted.go host port xs last)
  | [], last => by rw [dialVetted.go]; exact .error last
  | a :: rest, last => by
    rw [dialVetted.go]
    refine .bind _ _ fun r => ?_
    cases r with
    | ok k => exact .ok _ (Conn.tls_verifying_authenticates k)
    | error e => exact dialVetted_go_authenticates host port rest e

/-- **Every verifying-TLS connection to a URL of either provenance is
authenticated for `host`** — the operator's (`connectConfidential`) and a
peer's (resolved, vetted, dialled pinned with the certificate checked against
the *name*). -/
theorem connectVetted_verifiedTls_authenticates (p : Provenance) (host : String) (port : UInt16) :
    Yields Conn.Authenticates (connectVetted p .verifiedTls host port) := by
  cases p with
  | operator => exact connectConfidential_verifiedTls_authenticates host port
  | peer a =>
    rw [connectVetted_peer]
    refine .bind _ _ fun r => ?_
    cases r with
    | error e => exact .error _
    | ok addrs =>
      simp only
      split
      · exact .error _
      · exact dialVetted_go_authenticates host port _ _

end Tls
