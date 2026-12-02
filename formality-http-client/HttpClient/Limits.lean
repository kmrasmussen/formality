-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section
@[expose] section

/-!
# `HttpClient.Limits` — every request is bounded, in bytes and in time

`Tls.readAll` and `Plain.readAll` stop only at end of stream or after 100 000
reads, and `SO_RCVTIMEO` restarts per read. A peer — on the MCP path, a peer
a third party chose — can make the process buffer gigabytes, or hold a call
open indefinitely by trickling a byte per read timeout.

So `Limits` is a **required** field of every request (`HttpClient.Request`
has no default for it): a defaulted bound is the one a caller forgets, and the
failure is silent until it is not. The presets carry the choices and their
sources; a caller with another need writes its own, visibly.

## What the bound is, exactly

* **bytes**: the response as read from the wire — head and framed body —
  is at most `maxHeadBytes + maxBodyBytes`; reading stops, and the exchange
  fails, the moment more has arrived (`step_more_le`: never more than the
  bound is accumulated, and the read that crosses it is the last). The parsed
  body is then held to `maxBodyBytes` on its own (`HttpClient.Transport`).
* **time**: checked between reads against a monotonic clock
  (`step_late`). That bounds the worker by `deadlineMs` plus one read timeout,
  the best a blocking socket allows; the caller's own wait is bounded by
  `deadlineMs` exactly (`HttpClient.Live.withDeadline`). True cancellation of
  a blocked read needs non-blocking sockets, which the transport does not
  offer; that wall is formality-tls's, stated there and not hidden here.

TheoDD-comment-required: made unrepresentable — an unbounded read has no
constructor: the connection signature's read takes a `Limits`
(`HttpClient.Exchange.ConnOp.readAll`), and `Request.limits` has no default.
`step_more_le` is the regression theorem for the bound, and fails under the
mutation "accumulate first, compare after the next read".
-/

namespace HttpClient

/-- The bounds on one exchange. No field has a default. -/
structure Limits where
  /-- Status line and header fields, in bytes. -/
  maxHeadBytes : Nat
  /-- The framed body, in bytes. -/
  maxBodyBytes : Nat
  /-- The whole exchange, in milliseconds of a monotonic clock. -/
  deadlineMs : Nat
  deriving DecidableEq, Repr

namespace Limits

/-- The wire bound: head and body together. -/
def wireBytes (l : Limits) : Nat := l.maxHeadBytes + l.maxBodyBytes

/-- **A client ID metadata document** (draft-ietf-oauth-client-id-metadata-document
§8.7: "recommended maximum size … 5 kilobytes"); `Fetch.Policy`'s values. -/
def cimd : Limits := { maxHeadBytes := 8192, maxBodyBytes := 5120, deadlineMs := 5000 }

/-- **A metadata document** — RFC 8414, RFC 9728, OIDC Discovery, a JWKS. No
RFC states a bound; Google's JWKS is ~2 KiB and its discovery document ~4
KiB. A proposal, not a measured value. -/
def metadata : Limits := { maxHeadBytes := 8192, maxBodyBytes := 65536, deadlineMs := 5000 }

/-- **A token endpoint response** (RFC 6749 §5.1). A proposal. -/
def tokenEndpoint : Limits := { maxHeadBytes := 8192, maxBodyBytes := 65536, deadlineMs := 10000 }

end Limits

/-! ## The read decision -/

/-- What to do with the next chunk a connection returned. -/
inductive ReadStep where
  /-- End of stream: the response is what was accumulated. -/
  | done (bytes : ByteArray)
  /-- Keep reading, holding this much. -/
  | more (acc : ByteArray)
  /-- More than the bound arrived: stop, and fail. -/
  | over (limit : Nat)
  /-- The deadline passed: stop, and fail. -/
  | late (deadlineMs : Nat)

/-- **The read decision**, as a pure function of what has been read, the
next chunk (empty: end of stream) and the milliseconds elapsed. The live
reader (`HttpClient.Live.readBounded`) calls exactly this between reads. -/
def ReadStep.step (l : Limits) (elapsedMs : Nat) (acc chunk : ByteArray) : ReadStep :=
  if chunk.size = 0 then .done acc
  else if l.wireBytes < acc.size + chunk.size then .over l.wireBytes
  else if l.deadlineMs ≤ elapsedMs then .late l.deadlineMs
  else .more (acc ++ chunk)

/-- **Never more than the bound is held**: whatever the reader keeps after a
step is within `wireBytes`. -/
theorem step_more_le (l : Limits) (t : Nat) (acc chunk out : ByteArray)
    (h : ReadStep.step l t acc chunk = .more out) : out.size ≤ l.wireBytes := by
  unfold ReadStep.step at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        rename_i hle _
        simp only [ByteArray.size_append]
        omega

/-- **A completed response is within the bound**, if what was held before the
end of stream was (which `step_more_le` gives for every step). -/
theorem step_done_le (l : Limits) (t : Nat) (acc chunk out : ByteArray) (hacc : acc.size ≤ l.wireBytes)
    (h : ReadStep.step l t acc chunk = .done out) : out.size ≤ l.wireBytes := by
  unfold ReadStep.step at h
  split at h
  · cases h; exact hacc
  · split at h
    · cases h
    · split at h <;> cases h

/-- **The deadline is a stop**: past it, a non-empty chunk that fits is never
kept. -/
theorem step_late (l : Limits) (t : Nat) (acc chunk : ByteArray) (ht : l.deadlineMs ≤ t)
    (hne : chunk.size ≠ 0) (hfit : acc.size + chunk.size ≤ l.wireBytes) :
    ReadStep.step l t acc chunk = .late l.deadlineMs := by
  unfold ReadStep.step
  simp [hne, ht, Nat.not_lt.mpr hfit]

/-! ## The bound has teeth -/

/-- A reader decision. -/
abbrev Decider := Limits → Nat → ByteArray → ByteArray → ReadStep

/-- The property: no decider keeps more than the bound. -/
def Bounded (d : Decider) : Prop :=
  ∀ l t acc chunk out, d l t acc chunk = .more out → out.size ≤ l.wireBytes

/-- **The plausible wrong reader**: keep reading to end of stream and check
the size afterwards — `Tls.readAll` followed by a length test. It holds
everything the peer sends before refusing. -/
def readToEof : Decider := fun _ _ acc chunk =>
  if chunk.size = 0 then .done acc else .more (acc ++ chunk)

/-- **`Formality.Spec`: the read is bounded while it reads.** The counter
reads to end of stream; one byte past a zero bound is kept, and rejected. -/
def limitsSpec : Formality.Spec Decider where
  prop := Bounded
  impl := ReadStep.step
  satisfies := step_more_le
  counter := readToEof
  rejects := by
    intro h
    have := h ⟨0, 0, 0⟩ 0 .empty (ByteArray.mk #[0]) (.empty ++ ByteArray.mk #[0]) rfl
    revert this
    decide

end HttpClient
