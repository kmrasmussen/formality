-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.TransportCore
public import Tls.Plain
public import Tls.Policy

public section
@[expose] section

/-!
# `Transport` — connecting over a transport

`Tls.Transport`, its predicates and its laws are in `Tls.TransportCore` (the
whole story of FRAMEWORK GAP 6 is there, with the type). This module is the
part that dials: `Conn`, `connectVia` — the single point at which a
`Transport` chooses a handshake or the absence of one — and the facts about
what it dials.

## What is deliberately NOT here

`Tls.Plain.readAll` duplicates `Tls.readAll` rather than sharing it. A `Conn`
abstraction over both would remove the duplication, and this module stops short
of one on purpose: `Http` needs only connect/write/readAll/close, so the
duplication is four functions, while a premature capability record would have to
guess which of the two transports' asymmetries (peer subject, negotiated
version, `close_notify`) belong in a common interface. Stated here rather than
left for a reader to notice.
-/

namespace Tls

open Formality (Yields)

/-! ## Connecting over a transport

`connectVia` is the one place a `Transport` becomes a connection, exactly as
`connectWith` turns a `Policy` into a handshake (through `requestHandshake`, the
one place a policy becomes a C argument). -/

/-- A connection to `host`, over either transport.

Deliberately NOT a common interface: the two carry different capabilities (a TLS
connection has a peer subject and a negotiated version; a plaintext one has
neither, and saying it has an empty one would be a lie the type tells). `Http`
matches on this, so adding a transport is a compile error at every use rather
than a silently-unhandled case.

**Indexed by the host it was opened to** (since 2026-11-11). The TLS case
holds the handshake's own evidence, a `ConnectionTo p host` — the name `host`
classified to, the proof, and the `Connection p name` only the two handshake
mints build — so a `Conn host` that is TLS was opened to `host`, under `p`, by
a handshake that checked `host`'s reference identity. Until then it held a
bare `TlsConn`, and the evidence `connectWith` returned stopped at
`connectVia`: `Http.exchange` dialled `host` by its own code and nothing said
so (`Http.exchange_authenticated` now does). The plaintext case holds no
evidence and claims none: a plaintext connection has no authenticated peer,
and `Conn.Authenticates` is `False` of it. -/
inductive Conn (host : String) where
  | tls {p : Policy} (c : ConnectionTo p host)
  | plain (c : Tls.Plain.PlainConn)

/-- Connect over `t`. The single point at which a `Transport` chooses a
handshake or the absence of one. -/
def connectVia (t : Transport) (host : String) (port : UInt16) :
    IO (Except TlsError (Conn host)) :=
  match t with
  | .tls p => (·.map Conn.tls) <$> connectWith p host port
  | .plaintext _ => (·.map Conn.plain) <$> Tls.Plain.connect host port

/-- Write the whole buffer, over whichever transport this is. -/
def Conn.write {host : String} : Conn host → ByteArray → IO (Except TlsError Unit)
  | .tls c, b => _root_.Tls.write c.raw b
  | .plain c, b => Tls.Plain.write c b

/-- Read to end-of-stream. Both transports report EOF as an empty read, so this
terminates the same way on each. -/
def Conn.readAll {host : String} : Conn host → IO (Except TlsError ByteArray)
  | .tls c => _root_.Tls.readAll c.raw
  | .plain c => Tls.Plain.readAll c

/-- Release the socket. Idempotent on both transports. -/
def Conn.close {host : String} : Conn host → IO Unit
  | .tls c => _root_.Tls.close c.raw
  | .plain c => Tls.Plain.close c

/-- **`connectVia` under the default transport is `connectWith .verifying`.**
The safe path is the one the default reaches, and it reaches the *verifying*
handshake — not merely a value that claims to verify
(`connectVia_verifying_authenticates`). -/
theorem connectVia_default (host : String) (port : UInt16) :
    connectVia Transport.default host port
      = (·.map Conn.tls) <$> connectWith .verifying host port := rfl

/-- **The nested policy is the one that is dialled.**

`connectVia` on a `.tls` transport is `connectWith` *under that transport's own
policy* — not under a policy computed here, and not under the default.

Written after a mutation survived: a `connectVia` whose `.tls` branch ignored
`p` and always called `connectWith Policy.default` passed every other theorem in
this file. That is the "you cannot prove a function is called" trap from
CLAUDE.md in miniature — the other theorems constrain `Transport`'s *predicates*,
and an implementation is free to consult none of them. This one constrains
`connectVia`'s own output for an arbitrary `p`, so an implementation that drops
`p` produces a different value and the proof fails.

It matters beyond tidiness: the surviving mutation UPGRADES security (everything
becomes verifying), which is the direction nobody notices — until the one caller
that legitimately needs `.insecure` for a self-signed test provider starts
failing with a certificate error that its configuration says should not happen. -/
theorem connectVia_tls_uses_its_policy (p : Policy) (host : String) (port : UInt16) :
    connectVia (.tls p) host port
      = (·.map Conn.tls) <$> connectWith p host port := rfl

/-- **No silent plaintext.** `connectVia` reaches `Tls.Plain.connect` only for a
`plaintext` transport — and that constructor cannot be written without a reason.
Together with `plaintext_needs_a_reason`, this is the statement that encryption
cannot be dropped anonymously.

A disjunction: either the call is the plaintext one, or the transport was
encrypted. -/
theorem no_silent_plaintext (t : Transport) (host : String) (port : UInt16) :
    (connectVia t host port = (·.map Conn.plain) <$> Tls.Plain.connect host port)
    ∨ t.encrypted = true := by
  cases t with
  | tls p => exact Or.inr rfl
  | plaintext r => exact Or.inl rfl

/-! ## What a verifying transport's connection is -/

/-- **This connection is TLS, and its peer is authenticated for `host`**
(`Tls.Authenticates`, which rests on `opensslVerifiesPeer`). A plaintext
connection never is. -/
def Conn.Authenticates {host : String} : Conn host → Prop
  | .tls c => _root_.Tls.Authenticates c.raw host
  | .plain _ => False

/-- **A verifying handshake's connection authenticates its host**: the axiom,
through `ConnectionTo.authenticates`. -/
theorem Conn.tls_verifying_authenticates {host : String} (c : ConnectionTo .verifying host) :
    (Conn.tls c).Authenticates :=
  ConnectionTo.authenticates c

/-- **Every connection `connectVia (.tls .verifying)` returns is TLS
authenticated for `host`** — so every `Http.exchange` over
`Transport.default` reads its response over a peer that proved it is `host`,
relative to `opensslVerifiesPeer` (`Http.exchange_authenticated`). -/
theorem connectVia_verifying_authenticates (host : String) (port : UInt16) :
    Yields Conn.Authenticates (connectVia (.tls .verifying) host port) := by
  rw [connectVia_tls_uses_its_policy]
  exact .map _ _ fun c => Conn.tls_verifying_authenticates c

end Tls
