-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Reach
public import HttpClient.Live
public import HttpClient.Declared

public section
@[expose] section

/-!
# `HttpClient.Registration` — outbound HTTP, registered

The one call of `Effects.Registration.register` in this package: the
primitive of `HttpClient.Reach` with the live transport as its interpreter.
Pinned by `#uses Effects.Registration.register` in `HttpClient.Audit`, and by
the same command in the audit root of every application that imports it, so
a second registration — anywhere — is a reviewed diff.

## The address policy is the caller's, and only that

`registration pa` is a FAMILY: one mint, parameterised by the policy peer
addresses are vetted under (`Fetch.AddressPolicy`; production `.publicOnly`,
a loopback test `.allowLoopback`). The parameter is data, not an action: a
caller chooses which addresses a `.peer` endpoint may resolve to, never what
the interpreter does. A transport-valued parameter (`Transport IO`) was
rejected for that reason: it would let whoever builds the registration run
any `IO` under a `net-observe` kind.

## What is assumed

That `Live.send pa c.wire` sends exactly `c.wire` and returns what the peer
answered — the live connector's faithfulness, covered by the differential
harness (`test/HttpClientTest.lean`), as for every live use of this client.
-/

namespace HttpClient

/-- **Outbound HTTP, registered**: `primitive`, performed by the live
transport under the address policy `pa`. -/
def registration (pa : Fetch.AddressPolicy) : Effects.Registration primitive :=
  Effects.Registration.register primitive fun o => Live.send pa o.2.wire

/-- **What the native host reports for a declared `http.fetch`**: this
client's transport, under its retry rule (`sendOnce`), its outcome as an
answer (`Declared.Answer.ofOutcome`) — which `Declared.Answer.reply` turns
into the reply `Live.send` would have given (`Declared.reply_ofOutcome`). -/
def Live.answer (pa : Fetch.AddressPolicy) (w : Wire) : IO Declared.Answer := do
  return Declared.Answer.ofOutcome w (← sendOnce (Live.live pa) w)

/-- **`http.fetch`, bound natively**: the
declared primitive's native half — `Live.answer` under the address policy
`pa`. A host binds it in its `Effects.Bound` under the declaration's name. -/
def declaredRegistration (pa : Fetch.AddressPolicy) : Effects.Registration Declared.fetchPrimitive :=
  Effects.Registration.register Declared.fetchPrimitive fun o => Live.answer pa o.2.wire

end HttpClient
