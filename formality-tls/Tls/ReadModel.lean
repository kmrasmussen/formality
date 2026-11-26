-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section
@[expose] section

/-!
# What a TLS read can return — the decision, not a model of it

## The failure this exists to make impossible

On 2026-09-09 every Google sign-in hung. One branch was missing from
`c/tls.c`: OpenSSL 3.x reports a peer that closed without `close_notify` as
`SSL_ERROR_SSL` (`n = 0`, `errno = 0`), not `SSL_ERROR_SYSCALL`. Our C handled
`ZERO_RETURN` and `SYSCALL`, fell through on `SSL_ERROR_SSL`, and the read never
terminated — blocking a libuv thread, taking the server with it, and reaching
the browser as `ERR_CONNECTION_REFUSED`. It was misdiagnosed as an OOM for a day.

**Whose fault was it?** Not Google's: RFC 8446 §6.1 makes `close_notify` a
SHOULD and says outright that the receiver does not need it, because the
application layer already framed the message. Not the protocol's. Ours — but
not for being too strict or too lenient. The code had no *case*. Reality had
three ways for a peer to go away and we had enumerated two.

That is the general shape, and it is worth separating from the usual
robustness argument:

* Being lenient about what a message **means** — accepting `Content-Length: 042`
  or two conflicting lengths — is dangerous, and `Rfc9112` is right to
  refuse. Ambiguity is the attack surface.
* Being complete about what the **world can do to you** — every way a socket can
  die, every code an API can return — is not leniency. It is coverage. An
  unenumerated case does not become impossible by going unhandled; it becomes a
  hang.

## Why a model and not a comment

The old C carried the knowledge as prose: *"Peer vanished without close_notify.
Common with real servers…"*. That is a belief about OpenSSL's behaviour. When
OpenSSL 3.x changed which code it reports, the belief went stale and **nothing
complained** — the compiler cannot check a comment.

Here the error space is a closed inductive and `classify` is total over it, so a
new variant nobody handles is a compile error. The belief becomes a constraint.

## It was a model; since 2026-10-20 it is the code

Until 2026-10-20 this file was a *model*: `classify` and its theorems were
kernel-checked, and **nothing called `classify`**. The real decision was six
branches in `lean_tls_read` (`c/tls.c`), and this file's own docstring claimed
"the C reports this and decides nothing" — which was false. The two had already
drifted, in the dangerous direction: when the socket timeout landed, the C
learned that `SSL_ERROR_WANT_READ` with `errno = EAGAIN` is a **timeout**, and
the model kept mapping every `wantRead` to `.eof`. Under the model, a peer that
went quiet mid-body produced a *silently truncated response treated as
complete* — and the theorems, being about the model, were green throughout.

A theorem about a function nobody calls constrains nothing anybody runs. So the
direction was reversed (Kasper: *the theorem must be about the code that runs,
not a model*):

* `lean_tls_read` now reports raw facts — `n`, `SSL_get_error`, `errno`, whether
  `errno` is `EAGAIN`/`EWOULDBLOCK`, the error-queue text — as a `Tls.RawRead`,
  and decides nothing.
* `Tls.read` decides, by `Tls.interpretRead`, which calls `classify` below.
  `Tls.read_eq` is `rfl`, so the path from the FFI result to the caller's value
  is a definitional fact, not a convention.
* Where the model and the C disagreed, the C's behaviour was kept and the model
  changed, case by case. Two cases changed: `timeout` is new, and `SSL_ERROR_NONE`
  with `n ≤ 0` now fails closed (the C already did).

## The boundary that remains

What is still assumed, and cannot be proved here: **that the `RawRead` is
faithful** — that `sslError` is what `SSL_get_error` returned for this
`SSL_read`, that `errno` is what the read left behind, and that OpenSSL's codes
mean what its documentation says. That is the FFI, and it is stated rather than
axiomatised: an axiom would need an opaque predicate over an `IO` action's
result, which no theorem here could consume, so it would add a line to
`#print axioms` and no content. The two things that *can* be mechanised are:

* the numbers `SslError.ofCode` decodes are checked against OpenSSL's headers by
  `_Static_assert`s in `c/tls.c` — change one side and the C stops compiling;
* `errno` is cleared before `SSL_read` and captured immediately after, so the
  value reported is this read's and not a stale one from an earlier call on the
  same OS thread.

## What this does and does not model

It models exactly one thing: the outcomes of a single `SSL_read`, and what a
caller must do with each. That is the layer the bug lived in and the layer a
proof can reach.

It does **not** model TLS. The handshake, record layer, key schedule and
cryptography stay OpenSSL's, reached through FFI and outside Lean's logic —
`Tls.Policy` draws that boundary and `opensslVerifiesPeer` names the assumption.
A model that claimed more would be the same mistake in a new place.

## What we owe when we are the server

Kasper, on reading the above: *"when formality starts implementing https servers
ourselves we will follow the protocol."* Recorded here because this is where the
temptation will arise.

Google omits `close_notify` and gets away with it because every client tolerates
it — and "everyone does this" is precisely the reasoning that produced a day of
misdiagnosis. When this project writes the server side, it sends `close_notify`.

The asymmetry is deliberate and is not inconsistency:

* **As a client, be complete** about what a peer may do. The world contains
  software we do not control, and an unenumerated case is a hang.
* **As a server, be correct** about what we do. Every SHOULD we skip becomes
  someone else's unenumerated case.

Being liberal in what you accept is a claim about your own robustness. Being
liberal in what you *send* is a cost you impose on everyone downstream.
-/

namespace Tls.ReadModel

/-- The codes `SSL_get_error` can return (OpenSSL 3.x).

Closed on purpose. `other` is not an escape hatch for convenience — it is the
"we have met something we do not model" case, and it fails closed. An unknown
state is not evidence of a benign one.

The numbers in `ofCode` are checked against `<openssl/ssl.h>` by
`_Static_assert`s in `c/tls.c`, so the decoding cannot drift from the header. -/
inductive SslError where
  /-- `SSL_ERROR_NONE` (0). With `n ≤ 0` this is a contradiction in OpenSSL's
  report, and it fails closed. -/
  | none
  /-- `SSL_ERROR_SSL` (1) — nominally "a protocol error occurred".

  **Also how OpenSSL 3.x reports a peer closing without `close_notify`**, which
  is the routine end of nearly every HTTP response. The name says one thing and
  the reality covers two, and `errno` is the only way to tell them apart. That
  conflation is the whole bug. -/
  | ssl
  /-- `SSL_ERROR_WANT_READ` (2). On a **blocking** socket this cannot mean "not
  ready yet" — a blocking read waits. Without a receive timeout it means the
  peer is gone; **with** `SO_RCVTIMEO` (which `c/tls.c` sets) it is also how a
  timeout arrives, distinguished only by `errno = EAGAIN`. -/
  | wantRead
  /-- `SSL_ERROR_WANT_WRITE` (3). Same reasoning. -/
  | wantWrite
  /-- `SSL_ERROR_SYSCALL` (5) — I/O error, or (with `errno = 0`) EOF without
  `close_notify`. -/
  | syscall
  /-- `SSL_ERROR_ZERO_RETURN` (6) — a clean TLS shutdown. The tidy EOF, and
  notably *not* the one most real servers send. -/
  | zeroReturn
  /-- Anything else (`WANT_X509_LOOKUP`, `WANT_ASYNC`, …). -/
  | other (code : Int)
  deriving Repr, DecidableEq, Inhabited

/-- Decode the integer the C actually reports. -/
def SslError.ofCode : Int → SslError
  | 0 => .none
  | 1 => .ssl
  | 2 => .wantRead
  | 3 => .wantWrite
  | 5 => .syscall
  | 6 => .zeroReturn
  | c => .other c

/-- What `errno` said after the read.

An inductive rather than an `Int` because the one distinction classification
needs — *is this `EAGAIN`/`EWOULDBLOCK`?* — is platform-specific in its numbers
(11 on Linux, 35 on macOS) and only the C headers know them. The C reports the
name; Lean never guesses a number. And the meaningless combination "errno is 0
and would block" has no inhabitant. -/
inductive Errno where
  /-- `errno = 0`: nothing failed at the socket. The peer-gone signature. -/
  | none
  /-- `EAGAIN` or `EWOULDBLOCK`: on our blocking socket, the `SO_RCVTIMEO`
  receive timeout expired. -/
  | wouldBlock (code : Int)
  /-- Any other nonzero `errno` — a real socket error (`ECONNRESET`, …). -/
  | other (code : Int)
  deriving Repr, DecidableEq, Inhabited

/-- Decode what the C reports: the raw `errno`, and whether it equals the
platform's `EAGAIN` or `EWOULDBLOCK`. -/
def Errno.ofRaw (code : Int) (wouldBlock : Bool) : Errno :=
  if code = 0 then .none else if wouldBlock then .wouldBlock code else .other code

instance : ToString Errno where
  toString
    | .none => "errno 0"
    | .wouldBlock c => s!"errno {c} (EAGAIN)"
    | .other c => s!"errno {c}"

/-- One `SSL_read`, as observed: return value, error code, `errno`. Built by
`Tls.RawRead.outcome` from what `lean_tls_read` reports — the C reports this and
decides nothing. -/
structure Outcome where
  n : Int
  err : SslError
  errno : Errno
  deriving Repr, DecidableEq, Inhabited

/-- What the caller must do. -/
inductive Action where
  | data (bytes : Nat)
  /-- End of stream. Whether a body cut short is an *error* belongs to the HTTP
  layer, which can see the framing; a read primitive cannot. -/
  | eof
  /-- No data arrived within the socket's receive timeout. **An error, never
  end of stream**: see `classify`. -/
  | timeout
  | fail (reason : String)
  deriving Repr, DecidableEq, Inhabited

/-- **The classification** — called by `Tls.read` on every read.

Total over `SslError × Errno` by construction: add a variant and this stops
compiling until someone says what it means.

## A timeout must not look like EOF

`SO_RCVTIMEO` makes `read(2)` return `-1`/`EAGAIN` when nothing arrived in time,
and OpenSSL reports that as `WANT_READ` (measured: `SSL_connect` against a
silent peer returns `r = -1`, `SSL_ERROR_WANT_READ`, `errno = EAGAIN`) — the
same code as "the peer is gone", which is end of stream. Mapping both to `.eof`
converts every hang into a **silently truncated body**: strictly worse than the
hang, because a hang is visible and a truncated response that parses is not.
`errno` separates them, so the timeout rows come first and match on it. This is
the row the model used to get wrong (`timeout_never_eof`, `timeoutSpec`). -/
def classify (o : Outcome) : Action :=
  if o.n > 0 then .data o.n.toNat
  else match o.err, o.errno with
    -- The receive timeout. Before every peer-gone row, because it shares
    -- their error codes and differs only in errno.
    | .wantRead,  .wouldBlock _ => .timeout
    | .wantWrite, .wouldBlock _ => .timeout
    | .syscall,   .wouldBlock _ => .timeout
    -- OpenSSL says "no error" and returned no data. Contradictory, so it fails
    -- closed: an unexplained state is not evidence of a benign one.
    | .none, _ => .fail "SSL_read returned no data but SSL_get_error reported SSL_ERROR_NONE"
    | .zeroReturn, _ => .eof
    -- The three faces of "the peer went away". Treating any of them as
    -- retryable is what hung every Google login.
    | .syscall, .none => .eof
    | .syscall, e => .fail s!"read failed ({e})"
    | .ssl, .none => .eof
    | .ssl, e => .fail s!"TLS protocol error ({e})"
    | .wantRead, _ => .eof
    | .wantWrite, _ => .eof
    | .other c, _ => .fail s!"unmodelled SSL error {c}"

end Tls.ReadModel

namespace Tls.ReadModel

/-! ## What the classification rules out

The first is the regression theorem for the bug that cost a day; the
timeout pair is the regression for the model-vs-C drift found on 2026-10-20;
the rest are the reason the decision is worth having in Lean at all. -/

/-- **Regression.** The exact outcome Google produces — `n = 0`, `SSL_ERROR_SSL`,
`errno = 0` — classifies as end of stream.

This is the observation that was traced live (`[tls] read n=0 err=1 errno=0`),
turned into a fact the build checks. Reverting the fix deletes this theorem. -/
theorem google_close_is_eof :
    classify { n := 0, err := .ssl, errno := .none } = .eof := rfl

/-- **The general rule the bug violated: every way a peer can vanish is EOF.**

Stated over every code rather than the one Google happens to send, because the
next provider will pick a different one and the point is not to be surprised
again. "Vanish" is `n ≤ 0` with `errno = 0`. -/
theorem peer_gone_is_eof (n : Int) (hn : n ≤ 0) (e : SslError)
    (h : e = .ssl ∨ e = .syscall ∨ e = .wantRead ∨ e = .wantWrite ∨ e = .zeroReturn) :
    classify { n, err := e, errno := .none } = .eof := by
  have : ¬ n > 0 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [classify, this]

/-- The codes on which a receive timeout can arrive: the ones the C's timeout
test matched (`WANT_READ`, `WANT_WRITE`, `SYSCALL`). -/
def TimeoutCode (e : SslError) : Prop :=
  e = .wantRead ∨ e = .wantWrite ∨ e = .syscall

/-- **Regression (2026-10-20).** A receive timeout — no data, a timeout-capable
code, `errno` `EAGAIN`/`EWOULDBLOCK` — is classified as `.timeout`, whatever the
platform's number for `EAGAIN` is. The model before this date said `.eof` for
two of the three codes. -/
theorem timeout_is_timeout (n : Int) (hn : n ≤ 0) (e : SslError) (he : TimeoutCode e)
    (code : Int) : classify { n, err := e, errno := .wouldBlock code } = .timeout := by
  have : ¬ n > 0 := by omega
  rcases he with rfl | rfl | rfl <;> simp [classify, this]

/-- **The property in the form that matters: a timeout is never end of stream.**
Stated over the raw report (`Errno.ofRaw`), which is what `Tls.read` decodes, so
it covers the C's `errno` and `wouldBlock` exactly as they arrive. -/
theorem timeout_never_eof (n : Int) (hn : n ≤ 0) (e : SslError) (he : TimeoutCode e)
    (code : Int) (hc : code ≠ 0) :
    classify { n, err := e, errno := .ofRaw code true } ≠ .eof := by
  simp only [Errno.ofRaw, ite_eq_right hc, ite_true]
  rw [timeout_is_timeout n hn e he code]
  decide

/-- **Nothing retries.** `Action` has no `retry` constructor, so "loop until the
peer answers" is not something a caller can be told to do — the infinite loop is
unrepresentable rather than merely absent. The content is in the type; this
theorem only says so. -/
theorem classify_terminates (o : Outcome) :
    (∃ k, classify o = .data k) ∨ classify o = .eof ∨ classify o = .timeout ∨
      (∃ r, classify o = .fail r) := by
  cases classify o with
  | data k => exact Or.inl ⟨k, rfl⟩
  | eof => exact Or.inr (Or.inl rfl)
  | timeout => exact Or.inr (Or.inr (Or.inl rfl))
  | fail r => exact Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))

/-- A real error is still an error: a nonzero `errno` on `SSL_ERROR_SSL` or
`SSL_ERROR_SYSCALL` is never swallowed as EOF — it is a failure, or (for
`SYSCALL` with `EAGAIN`) a timeout. The dual of `peer_gone_is_eof`, and what
stops "treat everything as EOF" from being an easier and wronger fix. -/
theorem real_error_not_eof (n : Int) (hn : n ≤ 0) (e : SslError) (code : Int)
    (hc : code ≠ 0) (wb : Bool) (he : e = .ssl ∨ e = .syscall) :
    classify { n, err := e, errno := .ofRaw code wb } ≠ .eof := by
  have : ¬ n > 0 := by omega
  rcases he with rfl | rfl <;> cases wb <;> simp [classify, Errno.ofRaw, hc, this]

/-- Data is reported only when `SSL_read` returned bytes, and the count is the
one it returned. `Tls.interpretRead` relies on this to check the C's buffer
against `n`. -/
theorem classify_data (o : Outcome) (k : Nat) (h : classify o = .data k) :
    0 < o.n ∧ (k : Int) = o.n := by
  unfold classify at h
  split at h
  · cases h; omega
  · split at h <;> first | cases h | (split at h <;> cases h)

/-! ## The regression, with teeth

`timeout_never_eof` is true of `classify`. A theorem can be true and constrain
nothing, so the property is also stated over *implementations*, with the
implementation it must reject exhibited: `legacyClassify` is this file's
`classify` exactly as it stood before 2026-10-20 (with `errno = 0` read as
`.none`). It is not a strawman — it is the code that was here, and it is also
what anyone gets by "simplifying" the timeout rows away, since they look like
duplicates of the peer-gone rows below them. -/

/-- The model before 2026-10-20, verbatim modulo the `Errno` type: `wantRead`
and `wantWrite` are EOF whatever `errno` says. **Not called anywhere**; it
exists to be rejected by `timeoutSpec`. -/
def legacyClassify (o : Outcome) : Action :=
  if o.n > 0 then .data o.n.toNat
  else match o.err with
    | .none => .eof
    | .zeroReturn => .eof
    | .syscall => if o.errno = .none then .eof else .fail s!"read failed ({o.errno})"
    | .ssl => if o.errno = .none then .eof else .fail s!"TLS protocol error ({o.errno})"
    | .wantRead => .eof
    | .wantWrite => .eof
    | .other c => .fail s!"unmodelled SSL error {c}"

/-- The property over classifiers: no timeout-shaped outcome is end of stream. -/
def TimeoutNeverEof (f : Outcome → Action) : Prop :=
  ∀ o : Outcome, o.n ≤ 0 → TimeoutCode o.err → (∃ c, o.errno = .wouldBlock c) →
    f o ≠ .eof

/-- `classify` satisfies it; the pre-2026-10-20 model does not — the outcome
`n = -1`, `WANT_READ`, `errno = 11`, which is exactly what `SO_RCVTIMEO`
produces on Linux, is end of stream under it. -/
def timeoutSpec : Formality.Spec (Outcome → Action) where
  prop := TimeoutNeverEof
  impl := classify
  satisfies := by
    rintro ⟨n, e, errno⟩ hn he ⟨c, rfl⟩
    rw [timeout_is_timeout n hn e he c]
    decide
  counter := legacyClassify
  rejects := fun h =>
    h { n := -1, err := .wantRead, errno := .wouldBlock 11 } (by decide)
      (Or.inl rfl) ⟨11, rfl⟩ rfl

end Tls.ReadModel
