-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.RsaKey
public import Crypto.Es256Key

public section

/-!
# `Crypto.Prim.Ticket` — a verdict or a digest a host computed asynchronously, read synchronously

Kasper's decision #136. A verification's answer is a
`Verdict` — a `Bool` with the proof that it is the specification's
(`Crypto.Prim.Op.Ret`) — and a proof cannot cross a byte boundary: a decoder
cannot check `b = Rs256.verifySpec k m s`, because the specification is
uninterpreted. On a Cloudflare Worker the verification is
`crypto.subtle.verify`, which is asynchronous, so it cannot be a synchronous
call either. The decision: **an asynchronous crossing, then a synchronous
`@[extern]` keyed by a one-time ticket that returns the verdict**, trusted by
a named axiom about that extern (`webcrypto_rs256`, `webcrypto_es256`,
declared by the Worker host). So the verdict's trust is an axiom about a Lean
function, named in `#print axioms`, exactly as natively
(`rs256Verify_standard`) — and never an `implemented_by`, which would hide it.

This module declares the externs and nothing else. It is not a host: it
holds no table and performs no verification.

**The digest.** Since SHA-256 answers a `Digest m` — the bytes
with the proof that they are `sha256Spec m` (`Crypto.Prim.Core`, "Why these
three") — the Worker reads a digest the way it reads a verdict: the crossing
`sha256Await m` answers a ticket after `await crypto.subtle.digest(…)`, and
`ticketSha256 t m` reads the 32 bytes stored under it, trusted by the
`webcrypto_sha256` axiom. The reason is WebAuthn: an assertion's
certificate states its signature covers `SHA-256(clientDataJSON)`, so the
digest is inside the certificate's proposition.

The digest's specification is now a definition (`Crypto.Fips180_4.sha256`), so
a Worker has a second way to answer: the pure backend
(`Crypto.Sha256.Backend.pure`, `Prim.Answers.backend`) — synchronous, no
crossing, no axiom. Measured in wasm32, the pure function is faster than an
awaited WebCrypto digest below about a kilobyte; the ticket remains the path
for large messages.

| symbol | on a Worker (the Worker host's `host/glue.c`) | natively (`c/crypto.c`) |
|---|---|---|
| `lean_prim_ticket_rs256` | the verdict the driver stored under the ticket when it answered the crossing (WebCrypto's `verify`), taken once; a ticket with none traps | OpenSSL's RS256 verification of the arguments (`lean_rs256_verify`); the ticket is unused |
| `lean_prim_ticket_es256` | the same, for ES256 | OpenSSL's ES256 verification (`lean_es256_verify`) |
| `lean_prim_ticket_sha256` | the 32 bytes the driver stored under the ticket (WebCrypto's `digest("SHA-256")`), taken once; a ticket with none traps | OpenSSL's SHA-256 of the message (`lean_sha256`) |

**Why the arguments travel although the Worker's implementation reads only the
ticket.** The axiom quantifies over them — `∀ t k m s, ticketRs256 t k m s =
Rs256.verifySpec k m s` — so the verdict a program receives is stated about the
very key, message and signature it asked about; and the native implementation,
which answers the native reference host's runs of the same program, needs them.
The ticket is also the data dependency that keeps the compiler from evaluating
the (pure) call before the crossing that stores the verdict.

What it rests on is the HOST's discipline, stated where the host is (the
Worker host's axioms module): the driver issues each ticket once, for the
operation the module asked, and the module reads it with the same arguments
it asked about, by the host's construction.
-/

namespace Crypto
namespace Prim

/-- **The RS256 verdict stored under `ticket`**, for the key `(n, e)`, message
and signature. See the module docstring for both implementations. -/
@[extern "lean_prim_ticket_rs256"]
opaque ticketRs256Raw (ticket : UInt64) (n e : @& ByteArray) (msg sig : @& ByteArray) : Bool

/-- **The ES256 verdict stored under `ticket`**, at the point `(x, y)`, for the
message and the signature as `R ‖ S`. -/
@[extern "lean_prim_ticket_es256"]
opaque ticketEs256Raw (ticket : UInt64) (x y : @& ByteArray) (msg rs : @& ByteArray) : Bool

/-- **The SHA-256 digest stored under `ticket`**, for the message. See the
module docstring for both implementations; the message travels for the same
reason the verifiers' arguments do — the axiom (`webcrypto_sha256`) is stated
about it, and the native implementation hashes it. -/
@[extern "lean_prim_ticket_sha256"]
opaque ticketSha256 (ticket : UInt64) (msg : @& ByteArray) : ByteArray

/-- The RS256 ticket read, at a key. -/
def ticketRs256 (ticket : UInt64) (k : Rs256.PublicKey) (msg sig : ByteArray) : Bool :=
  ticketRs256Raw ticket k.n k.e msg sig

/-- The ES256 ticket read, at coordinates and a signature value. -/
def ticketEs256 (ticket : UInt64) (x y : P256.Coord) (msg : ByteArray) (sig : Es256.Signature) : Bool :=
  ticketEs256Raw ticket x.bytes y.bytes msg ⟨(Es256.rawList sig).toArray⟩

end Prim
end Crypto
