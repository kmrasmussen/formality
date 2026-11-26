-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.Core
public import Tls.ReadModel

public section
@[expose] section

/-
  Tls -- a minimal TLS client for Lean 4, bound to OpenSSL via FFI.

  House rules this package keeps:
    1. Errors are VALUES (`TlsError`), never thrown. Every fallible operation
       returns `IO (Except TlsError a)`; the `IO` layer only ever carries `ok`.
    2. The capability record (`Tls`) is the interface; callers depend on it,
       not on OpenSSL.

  SECURITY: `connect` verifies the server certificate chain AND the hostname.
  `connectInsecure` does neither, is named so you cannot reach for it by
  accident, and takes a `Waiver` only `Tls.Testing` mints. There is no flag, no default parameter, and no config field that
  can silently turn verification off -- the two are separate functions.

  BLOCKING: every operation blocks the calling OS thread, so a server must run
  it on a pool thread, never on its event loop.

  WHAT IS NOT HERE: `TlsError`, `Waiver`, `Policy`, `unnamable`
  and `named` are declared in `Tls.Core`, which this module re-exports — the
  decisions, with no FFI in them, so a module that only names a policy need
  not link OpenSSL. This module is the binding: everything below names, or
  is built on, a foreign symbol of `c/tls.c`.
-/

namespace Tls

/--
  An open TLS connection.

  Lifetime is managed by Lean's reference counter: the underlying `SSL*`,
  `SSL_CTX*` and socket are released by a finalizer registered on the
  external class when the last reference dies. `close` is therefore an
  optimisation (free the fd early), never a correctness requirement --
  forgetting it leaks nothing.
-/
opaque TlsConnPointed : NonemptyType
def TlsConn : Type := TlsConnPointed.type
instance : Nonempty TlsConn := TlsConnPointed.property

/-! ### Raw FFI entry points

    These mirror the C functions in `c/tls.c` one-for-one. They are `private`
    because the safe surface below is the intended API: in particular the
    `verify` flag must not be reachable as data. -/

/-- Dial `dial` (resolved), and run the handshake for the reference identity
`identity` of kind `kind` (`ServerName.kindByte`: `0` SNI and a DNS-ID, `1`
an IP-ID and no SNI). -/
@[extern "lean_tls_connect"]
private opaque connectRaw
  (dial : @& String) (kind : UInt8) (identity : @& String) (port : @& String) (verify : UInt8) :
  IO (Except TlsError TlsConn)

/-- Dial the numeric address `addr` (never resolved), handshake as
`connectRaw`. -/
@[extern "lean_tls_connect_pinned"]
private opaque connectPinnedRaw
  (addr : @& String) (kind : UInt8) (identity : @& String) (port : @& String) (verify : UInt8) :
  IO (Except TlsError TlsConn)

@[extern "lean_tls_write"]
private opaque writeRaw (c : @& TlsConn) (bytes : @& ByteArray) : IO (Except TlsError Unit)

/-- What one `SSL_read` reported, **uninterpreted**. `lean_tls_read` fills
this and decides nothing; `interpretRead` decides, through
`ReadModel.classify`.

Field order is the C's constructor layout (`mk_raw_read` in `c/tls.c`): the
five object fields in declaration order, then the one scalar. Reordering them
here without changing the C is a memory-safety bug the compiler cannot see —
the general hazard of every hand-built Lean object in an FFI. -/
structure RawRead where
  /-- The bytes read: exactly `n` of them when `n > 0`, otherwise empty. -/
  bytes : ByteArray
  /-- `SSL_read`'s return value. -/
  n : Int
  /-- `SSL_get_error(ssl, n)`, decoded by `ReadModel.SslError.ofCode`. -/
  sslError : Int
  /-- `errno` as `SSL_read` left it, cleared beforehand; `0` if nothing set it. -/
  errno : Int
  /-- OpenSSL's error queue, drained, for messages. Never consulted by the
  classification. -/
  detail : String
  /-- `errno == EAGAIN || errno == EWOULDBLOCK`, computed in C because only
  the platform headers know those numbers. -/
  wouldBlock : Bool

/-- The observation `classify` decides on. -/
def RawRead.outcome (r : RawRead) : ReadModel.Outcome :=
  { n := r.n
    err := ReadModel.SslError.ofCode r.sslError
    errno := ReadModel.Errno.ofRaw r.errno r.wouldBlock }

@[extern "lean_tls_read"]
private opaque readRaw (c : @& TlsConn) (max : USize) : IO (Except TlsError RawRead)

@[extern "lean_tls_close"]
private opaque closeRaw (c : @& TlsConn) : IO Unit

@[extern "lean_tls_peer_subject"]
private opaque peerSubjectRaw (c : @& TlsConn) : IO String

@[extern "lean_tls_version"]
private opaque versionRaw (c : @& TlsConn) : IO String

/-- Whether the PEM certificate names `host` under the host-name check the
handshake makes (`FORMALITY_HOSTFLAGS` in `c/tls.c`: no partial wildcards, and
never the subject's CN — RFC 9110 §4.3.4). `1` yes, `0` no, `2` not a
certificate. The name check only, offline: what `hostcheck` tests the flags
with. -/
@[extern "lean_tls_check_host"]
opaque checkHostRaw (pem : @& String) (host : @& String) : IO UInt8

/-! ### `Connection`: what a handshake returns, and what it was asked to check

Until 2026-11-11 every connector returned a bare `TlsConn`, and the stated
assumption about OpenSSL (`Tls.opensslVerifiesPeer`, `Policy.lean`) was stated
over a `Connection` that anyone could build — with a public constructor, no
host, and nothing returning one. So the axiom concluded nothing about any
connection the code actually opened, no theorem used it, and every "proved
relative to OpenSSL" claim on a chain-verification row was a reading of the
code that `#print axioms` could not confirm (audit 2026-11-07; finding of
agent-client-token-rows, 2026-11-11).

A `Connection p n` is a handshake's result **with its type naming what the
handshake was asked to check**: the policy `p` whose `verify` byte the FFI
received, and the reference identity `n` (`ServerName`) the certificate was
checked against. Its constructor is private and applied in two places,
`connectNamedWith` and `connectPinnedNamedWith`, each of which mints exactly
what `requestHandshake` got from the FFI after handing it `p.verifyFlag` and
`n`'s kind and identity — so the indices are facts about the call, not labels
a caller chose. `PolicyAudit` pins the mint set (`#mints Tls.Connection`);
`handshakeSpec` pins that `requestHandshake` asks for its policy's byte. That is what
lets the axiom be stated over `Connection .verifying n` and mean something. -/

/-- A TLS connection opened by a handshake under policy `p` that checked the
peer against the reference identity `n`. Minted only by `connectNamedWith`
and `connectPinnedNamedWith`. -/
structure Connection (p : Policy) (n : ServerName) where
  private mk ::
  /-- The socket, for reading and writing. -/
  raw : TlsConn

/-- The handshake FFI's shape: the address to dial, the reference identity's
kind byte and text, the port, and the `verify` byte. `connectRaw` and
`connectPinnedRaw` are the two in production; `handshakeSpec` runs
`requestHandshake` against one that records what it was asked. -/
abbrev Dialer (m : Type → Type) : Type :=
  String → UInt8 → String → String → UInt8 → m (Except TlsError TlsConn)

/-- **The one place a `Policy` becomes the FFI's `verify` byte**: one call to
`dialer`, for `n`'s kind and identity, verifying exactly as `p` says
(`p.verifyFlag`).

Written against an arbitrary `dialer` and monad so that what it asks for is
observable (`handshakeSpec`). Public, and harmless: it returns a bare
`TlsConn`, not a `Connection`. The two connectors below are the only mints of
`Connection`, and each is this, over the real FFI, with `p` and `n` recorded
(`connectNamedWith_eq`, `connectPinnedNamedWith_eq`). A generic *minting*
function would be a forgery primitive: handed a dialer that returns a
connection verified for another host, or opened under a waiver, it would label
it `Connection .verifying n`. -/
def requestHandshake {m : Type → Type} (dialer : Dialer m) (p : Policy) (n : ServerName)
    (dial : String) (port : UInt16) : m (Except TlsError TlsConn) :=
  dialer dial n.kindByte n.identity (toString port) p.verifyFlag

/-- **The handshake under a policy, for a name already classified**: dial
`dial` (resolved), verify the peer as `n` exactly as `p` says. The result's
type names both. One of the two mints of `Connection`. -/
@[no_expose] def connectNamedWith (p : Policy) (n : ServerName) (dial : String) (port : UInt16) :
    IO (Except TlsError (Connection p n)) :=
  (·.map Connection.mk) <$> requestHandshake connectRaw p n dial port

/-- The pinned twin of `connectNamedWith`: dial the numeric address `addr`
(never resolved, `AI_NUMERICHOST`), verify the peer as `n` under `p`. The
other mint of `Connection`. -/
@[no_expose] def connectPinnedNamedWith (p : Policy) (n : ServerName) (addr : String) (port : UInt16) :
    IO (Except TlsError (Connection p n)) :=
  (·.map Connection.mk) <$> requestHandshake connectPinnedRaw p n addr port

/-- `connectNamedWith` mints what `requestHandshake` asked the real FFI for,
and nothing else. -/
private theorem connectNamedWith_eq (p : Policy) (n : ServerName) (dial : String) (port : UInt16) :
    connectNamedWith p n dial port = (·.map Connection.mk) <$> requestHandshake connectRaw p n dial port :=
  rfl

private theorem connectPinnedNamedWith_eq (p : Policy) (n : ServerName) (addr : String) (port : UInt16) :
    connectPinnedNamedWith p n addr port =
      (·.map Connection.mk) <$> requestHandshake connectPinnedRaw p n addr port :=
  rfl

/-! #### `handshakeSpec`: the mint asks for what its type claims

The axiom says a `Connection .verifying n` is authenticated for `n`. That is
only sound if a mint hands the FFI `verify = 1` whenever it mints at
`.verifying` — the property no `rfl` about `verifyFlag` states, because a mint
that ignored `verifyFlag` would leave every such `rfl` standing. So it is a
`Formality.Spec` over request functions, observed through a dialer that
records the byte it receives. -/

/-- What a handshake asks the FFI for, written against the FFI it is handed. -/
abbrev Requester : Type 1 :=
  ∀ {m : Type → Type}, Dialer m → Policy → ServerName → String → UInt16 → m (Except TlsError TlsConn)

/-- A dialer that answers with `k` and records the `verify` byte it was handed. -/
def recordingDialer (k : TlsConn) : Dialer (StateM (List UInt8)) :=
  fun _ _ _ _ verify => modifyGet fun s => (.ok k, s ++ [verify])

/-- **The property**: under every policy, exactly one handshake, asking the FFI
to verify exactly as the policy says. -/
def AsksItsPolicy (r : Requester) : Prop :=
  ∀ (k : TlsConn) (p : Policy) (n : ServerName) (dial : String) (port : UInt16),
    ((r (recordingDialer k) p n dial port).run []).2 = [p.verifyFlag]

/-- **The counter: a handshake that never asks for verification** — the
binding with its `verify` byte hard-wired to 0 (the edit made while debugging a
self-signed certificate, and left in). Minted as the connectors mint
`requestHandshake`'s answer, it is a `Connection .verifying n` that was never
verified. Not called anywhere. -/
def unverifiedRequest : Requester := fun dialer _ n dial port =>
  dialer dial n.kindByte n.identity (toString port) 0

theorem requestHandshake_asksItsPolicy : AsksItsPolicy requestHandshake := by
  intro k p n dial port
  rfl

/-- **The mint verifies when its type says so, with teeth.** The impl is
`requestHandshake`, which both mints of `Connection` mint
(`connectNamedWith_eq`, `connectPinnedNamedWith_eq`); the counter asks for no
verification under `.verifying`, and is rejected. -/
def handshakeSpec : Formality.Spec Requester where
  prop := AsksItsPolicy
  impl := requestHandshake
  satisfies := requestHandshake_asksItsPolicy
  counter := unverifiedRequest
  rejects := by
    intro h
    obtain ⟨k⟩ := (inferInstance : Nonempty TlsConn)
    have := h k .verifying (.ipv4 "127.0.0.1" loopback_ipv4) "127.0.0.1" 443
    cases this

/-! ### The connectors that return a bare `TlsConn`

Each is a `Connection`-returning connector with the evidence forgotten
(`Connection.raw`), so there is still one handshake per policy: the verifying
ones are `connectNamedWith .verifying`/`connectPinnedNamedWith .verifying`,
and `Policy.lean`'s `connectNamed_authenticated` and kin state what that buys
under the axiom. -/

/--
  **The verified handshake for a host already classified**: dial `dial`,
  verify the peer as `n` (SNI and a DNS-ID for a name, an IP-ID and no SNI for
  an address). What `connect` runs after `named` has classified its host
  (`connect_named`), for a caller that holds the `ServerName` already and so
  has no refusal to make — `HttpClient.Live` dials its endpoints with this, so
  the classification happens once, at `Endpoint.parse`.

  `dial` is resolved as `connect` resolves it; the identity checked is `n`'s,
  whatever `dial` is, so a `dial` that does not name `n`'s host is a
  connection that fails verification, never one verified for the wrong name.
-/
@[no_expose] def connectNamed (n : ServerName) (dial : String) (port : UInt16) :
    IO (Except TlsError TlsConn) :=
  (·.map Connection.raw) <$> connectNamedWith .verifying n dial port

/--
  Connect to `host:port` over TLS **with full verification**: the certificate
  chain is checked against the system trust store, and the certificate must
  name the host — a DNS-ID for a host name, an iPAddress SAN for an IP
  literal (`ServerName`). SNI is sent for a host name and never for an IP
  literal (RFC 6066 §3). TLS < 1.2 is refused. A host that is neither is
  refused before dialling (`unnamable`).

  If no CA trust store can be found, this returns `TlsError.certificate
  (.noTrustStore _)` rather than connecting unverified.
-/
@[no_expose] def connect (host : String) (port : UInt16) : IO (Except TlsError TlsConn) :=
  named host fun n => connectNamed n host port

/-- **`connect` of a classified host is `connectNamed` of its name**: the
same handshake, with no refusal in it. -/
theorem connect_named {host : String} {n : ServerName} (h : ServerName.ofHost? host = some n)
    (port : UInt16) : connect host port = connectNamed n host port :=
  named_some h _

/-- **`connect` asks the FFI for exactly the classified name**, through the
one mint, verifying. -/
private theorem connect_eq (host : String) (port : UInt16) :
    connect host port =
      named host fun n => (·.map Connection.raw) <$> connectNamedWith .verifying n host port :=
  rfl

/--
  Connect with **NO certificate verification whatsoever**. Any certificate
  from any host is accepted, including a self-signed one an attacker made
  five seconds ago.

  This exists only for talking to a host whose cert you are deliberately
  ignoring (a local test server). It provides encryption against a passive
  eavesdropper and **no protection at all** against an active
  machine-in-the-middle. It takes a `Waiver`, which only `Tls.Testing` mints,
  so production code cannot call it.
-/
@[no_expose] def connectInsecure (w : Waiver) (host : String) (port : UInt16) :
    IO (Except TlsError TlsConn) :=
  named host fun n => (·.map Connection.raw) <$> connectNamedWith (.insecure w) n host port

/-- The pinned twin of `connectNamed`: dial the numeric address `addr`
(never resolved, `AI_NUMERICHOST`), verify the peer as `n`. -/
@[no_expose] def connectPinnedNamed (n : ServerName) (addr : String) (port : UInt16) :
    IO (Except TlsError TlsConn) :=
  (·.map Connection.raw) <$> connectPinnedNamedWith .verifying n addr port

/--
  Connect to the numeric address `addr` (an IPv4 or IPv6 literal; **never
  resolved** — the C side passes `AI_NUMERICHOST`), and verify the peer as
  `host`: SNI, chain and SAN/CN exactly as `connect`. Used by `Fetch`, which
  resolves `host` once, vets every address (`Fetch.SpecialUse`), and dials only
  a vetted one, so no second DNS lookup sits between the check and the
  connection.
-/
@[no_expose] def connectPinned (addr host : String) (port : UInt16) : IO (Except TlsError TlsConn) :=
  named host fun n => connectPinnedNamed n addr port

/-- `connectPinned` of a classified host is `connectPinnedNamed` of its name. -/
theorem connectPinned_named {host : String} {n : ServerName} (h : ServerName.ofHost? host = some n)
    (addr : String) (port : UInt16) : connectPinned addr host port = connectPinnedNamed n addr port :=
  named_some h _

private theorem connectPinned_eq (addr host : String) (port : UInt16) :
    connectPinned addr host port =
      named host fun n => (·.map Connection.raw) <$> connectPinnedNamedWith .verifying n addr port :=
  rfl

/-- `connectPinned` with **no certificate verification** — the pinned twin of
`connectInsecure`, and like it gated by a `Waiver`. -/
@[no_expose] def connectPinnedInsecure (w : Waiver) (addr host : String) (port : UInt16) :
    IO (Except TlsError TlsConn) :=
  named host fun n => (·.map Connection.raw) <$> connectPinnedNamedWith (.insecure w) n addr port

/-! #### What each bare connector is, for modules that cannot see their bodies

The connectors above are `@[no_expose]`, so another module (`Policy.lean`,
which states what they buy under the axiom) cannot unfold them. These are
their definitions, as public equations. Proved `by rfl` rather than `:= rfl`: a term-mode `rfl`
theorem is checked as a definitional lemma at the *exported* level, where the
bodies are hidden, and refused. -/

theorem connectNamed_eq (n : ServerName) (dial : String) (port : UInt16) :
    connectNamed n dial port = (·.map Connection.raw) <$> connectNamedWith .verifying n dial port := by rfl

theorem connectPinnedNamed_eq (n : ServerName) (addr : String) (port : UInt16) :
    connectPinnedNamed n addr port =
      (·.map Connection.raw) <$> connectPinnedNamedWith .verifying n addr port := by rfl

theorem connect_eq_named (host : String) (port : UInt16) :
    connect host port = named host fun n => connectNamed n host port := by rfl

theorem connectPinned_eq_named (addr host : String) (port : UInt16) :
    connectPinned addr host port = named host fun n => connectPinnedNamed n addr port := by rfl

theorem connectInsecure_eq (w : Waiver) (host : String) (port : UInt16) :
    connectInsecure w host port =
      named host fun n => (·.map Connection.raw) <$> connectNamedWith (.insecure w) n host port := by rfl

theorem connectPinnedInsecure_eq (w : Waiver) (addr host : String) (port : UInt16) :
    connectPinnedInsecure w addr host port =
      named host fun n => (·.map Connection.raw) <$> connectPinnedNamedWith (.insecure w) n addr port := by rfl

/-- Write the whole buffer. Partial writes are looped over internally. -/
@[no_expose] def write (c : TlsConn) (bytes : ByteArray) : IO (Except TlsError Unit) :=
  writeRaw c bytes

/-- **The read decision.** Turn what `lean_tls_read` reported into what the
caller gets, by `ReadModel.classify` — so every theorem about `classify`
(`timeout_never_eof`, `peer_gone_is_eof`, `google_close_is_eof`, …) is a
theorem about this function, and through `read_eq` about `read`.

* `data k` — the bytes, after checking the C returned exactly `k` of them. A
  mismatch is a binding defect, so it is `internal`, not data.
* `eof` — the empty array, which is how end of stream has always been spelled
  to callers.
* `timeout` — an `io` error. Never the empty array: that is the whole point.
* `fail` — an `io` error carrying the reason and OpenSSL's error queue. -/
def interpretRead (r : RawRead) : Except TlsError ByteArray :=
  match ReadModel.classify r.outcome with
  | .data k =>
    if r.bytes.size = k then .ok r.bytes
    else .error (.internal
      s!"lean_tls_read reported n = {r.n} but returned {r.bytes.size} bytes")
  | .eof => .ok ByteArray.empty
  | .timeout => .error (.io
      "read timed out: no data within the socket receive timeout (FORMALITY_TLS_TIMEOUT_SECS)")
  | .fail reason => .error (.io (withDetail reason))
where
  withDetail (reason : String) : String :=
    if r.detail.isEmpty then reason else s!"{reason}: {r.detail}"

/--
  Read up to `max` bytes. Performs ONE read: it returns as soon as any data
  is available, so a short result does NOT mean end of stream.

  **An empty ByteArray means clean end-of-stream.** That is the normal way a
  response body ends, which is why it is an `ok` value rather than an error.
  A **timeout is an error**, never an empty array (`read_timeout_is_error`).

  `max = 0` returns the empty array without touching the connection — the
  behaviour this has always had, now stated in Lean rather than in C. Note that
  callers read it as end of stream; no caller in the tree passes 0.
-/
@[no_expose] def read (c : TlsConn) (max : USize := 65536) : IO (Except TlsError ByteArray) :=
  if max = 0 then pure (.ok ByteArray.empty)
  else (fun r => r.bind interpretRead) <$> readRaw c max

/-- **`read` decides by `interpretRead`, and nothing else.** Whatever
`lean_tls_read` returns is passed through `interpretRead` unchanged, so the
theorems below constrain the value every caller of `Tls.read` receives — the
step whose absence left `Tls.ReadModel`'s theorems constraining nothing. If
`read` stops routing through `interpretRead`, this stops compiling. -/
private theorem read_eq (c : TlsConn) (max : USize) (h : max ≠ 0) :
    read c max = (fun r => r.bind interpretRead) <$> readRaw c max := by
  simp [read, h]

/-- The raw reports that are a receive timeout: no data, a timeout-capable
code, and an `errno` that is `EAGAIN`/`EWOULDBLOCK`. -/
def RawRead.IsTimeout (r : RawRead) : Prop :=
  r.n ≤ 0 ∧ ReadModel.TimeoutCode (ReadModel.SslError.ofCode r.sslError) ∧
    r.errno ≠ 0 ∧ r.wouldBlock = true

/-- The property over read interpreters: a timeout is an error value. In
particular it is never `.ok` of anything — not the empty array that callers
read as end of stream, which is the silent truncation. -/
def TimeoutIsError (f : RawRead → Except TlsError ByteArray) : Prop :=
  ∀ r, r.IsTimeout → ∃ e, f r = .error e

/-- **Regression (2026-10-20), on the running code.** A receive timeout
reported by `lean_tls_read` is an error from `Tls.read`, never end of stream.
Before this date the C made this decision correctly and the Lean model made it
wrongly, and no theorem could tell which one ran. -/
theorem read_timeout_is_error : TimeoutIsError interpretRead := by
  intro r ⟨hn, he, hc, hwb⟩
  have h : ReadModel.classify r.outcome = .timeout := by
    simp only [RawRead.outcome, ReadModel.Errno.ofRaw, ite_eq_right hc, hwb, ite_true]
    exact ReadModel.timeout_is_timeout _ hn _ he _
  simp only [interpretRead, h]
  exact ⟨_, rfl⟩

/-- `interpretRead` with the classifier swapped for the pre-2026-10-20 model.
**Not called anywhere**; it is the plausible regression `readTimeoutSpec`
rejects — what `Tls.read` would do if the old model were wired in, or if the
timeout rows were "simplified" away. -/
def legacyInterpretRead (r : RawRead) : Except TlsError ByteArray :=
  match ReadModel.legacyClassify r.outcome with
  | .data k => if r.bytes.size = k then .ok r.bytes else .error (.internal "")
  | .eof => .ok ByteArray.empty
  | .timeout => .error (.io "")
  | .fail reason => .error (.io reason)

/-- The timeout regression with teeth: `interpretRead` — the function `read`
runs, by `read_eq` — satisfies `TimeoutIsError`; the same interpreter over the
old model hands the caller an empty array, i.e. a silently truncated body. -/
def readTimeoutSpec : Formality.Spec (RawRead → Except TlsError ByteArray) where
  prop := TimeoutIsError
  impl := interpretRead
  satisfies := read_timeout_is_error
  counter := legacyInterpretRead
  rejects := fun h => by
    let r : RawRead :=
      { bytes := .empty, n := -1, sslError := 2, errno := 11, detail := "", wouldBlock := true }
    obtain ⟨e, he⟩ := h r ⟨by decide, Or.inl rfl, by decide, rfl⟩
    have : legacyInterpretRead r = .ok ByteArray.empty := by
      simp [legacyInterpretRead, ReadModel.legacyClassify, RawRead.outcome,
        ReadModel.SslError.ofCode, ReadModel.Errno.ofRaw, r]
    rw [this] at he
    cases he

/-- Release the socket now. Idempotent; safe to call more than once, and safe
    to skip entirely (the finalizer does the same work). -/
@[no_expose] def close (c : TlsConn) : IO Unit :=
  closeRaw c

/-- The peer certificate's subject line, or `""` if there is none. -/
@[no_expose] def peerSubject (c : TlsConn) : IO String := peerSubjectRaw c

/-- The negotiated protocol, e.g. `"TLSv1.3"`. -/
@[no_expose] def version (c : TlsConn) : IO String := versionRaw c

/--
  Read until end-of-stream, concatenating.

  `fuel` bounds the number of reads so this is structurally terminating and
  needs no `partial` -- a peer that trickles bytes forever cannot hang the
  caller indefinitely. Running out of fuel is reported as an error rather
  than silently returning a truncated body, which would be the dangerous
  failure mode.
-/
def readAll (c : TlsConn) (fuel : Nat := 100000) : IO (Except TlsError ByteArray) :=
  go fuel ByteArray.empty
where
  go : Nat -> ByteArray -> IO (Except TlsError ByteArray)
  | 0, _ => pure (.error (.io "readAll: exceeded read budget before end of stream"))
  | Nat.succ n, acc => do
    let r <- read c
    match r with
    | .error e => pure (.error e)
    | .ok chunk =>
      match chunk.size with
      | 0 => pure (.ok acc)                 -- clean EOF
      | _ => go n (acc ++ chunk)

/--
  The capability record: the transport as an interface.

  A handler depends on this structure rather than on `Tls.connect` directly,
  so a test can substitute an in-memory transport. `connect` here is always
  the VERIFYING one -- `connectInsecure` is deliberately not part of the
  capability, so no code holding a `Tls` can drop verification.
-/
structure Tls where
  connect : String -> UInt16 -> IO (Except TlsError TlsConn)
  write   : TlsConn -> ByteArray -> IO (Except TlsError Unit)
  read    : TlsConn -> IO (Except TlsError ByteArray)
  close   : TlsConn -> IO Unit

/-- The real, verifying OpenSSL-backed implementation. -/
def openssl : Tls where
  connect host port := connect host port
  write c bytes     := write c bytes
  read c            := read c
  close c           := close c

end Tls
