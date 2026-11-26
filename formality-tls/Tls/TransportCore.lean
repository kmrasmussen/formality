-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.Core

public section
@[expose] section

/-!
# `Tls.TransportCore` — whether there is a handshake at all

## FRAMEWORK GAP 6, and why the obvious knob was not one

`Tls.Policy` reads like it chooses a transport. It does not: it chooses whether
the peer is **verified**, and `Tls.connectWith` handshakes on *both* of its
branches. A caller wanting `http://` had nothing to ask with, and the nearest
thing to asking — `.insecure "…"` — still sent a ClientHello.

That is the same shape of defect `Policy` itself was built to fix, one level up.
`Policy` replaced an `insecureTls : Bool` whose branch four call sites had to
remember; `Transport` replaces a choice that **could not be expressed at all**,
and whose absence was worked around outside the type system entirely — by
standing an nginx TLS terminator in front of a plaintext server so that the
only transport the code could name would reach it.

The terminator is the tell. A workaround built out of a container, a
certificate and a hostname is what a missing constructor looks like from the
operations side, and it failed the way such things do: the container had been
stopped for three days, and a site's login broke until a human clicked "Sign
in" and found it.

## The shape, and why `Policy` is nested

`Policy` is a **field of `.tls`**, not a parallel argument:

```lean
inductive Transport where
  | tls (policy : Policy)
  | plaintext (reason : String)
```

The alternative — a transport flag beside a policy — makes "plaintext with a
verifying policy" a value someone can write and nothing can mean. Nesting gives
that combination **no inhabitant**, which is the difference between a rule
enforced by a theorem and a rule enforced by there being nothing to check. It is
the `Policy` lesson applied again: the best outcome is the one where there is
nothing left to forget.

`plaintext` carries a **required reason**, exactly as `Policy.insecure` does and
for the same reason: `grep -rn "plaintext"` enumerates every place encryption
was given up, and each one says why in a `String` a reviewer reads. A `Bool`
would have enumerated nothing.

## The failure direction — the question that makes this gap matter

A wrong transport choice is not symmetric, and the asymmetry decides the API.
**Measured on this machine, not assumed:**

| choice | against | result |
|---|---|---|
| plaintext → a TLS server | nginx `:9443` | `400 Bad Request` in **0.00 s** |
| TLS → a plaintext server that answers | a mock provider `:9099` | `wrong version number` in **3 ms** |
| TLS → a server awaiting a request line | silent `:9098` | **hung until the socket timeout** (30 s default), and with `FORMALITY_TLS_TIMEOUT_SECS=0` it **never returned** |

So the dangerous direction is *getting TLS when plaintext was meant*, and it is
dangerous exactly where it is quietest: a server that says nothing produces no
error to read, only a stall that reads as "the backend is down". The socket
timeout added earlier converted the infinite hang into a bounded one, which is a
real improvement and still the wrong diagnosis on a login path.

**Therefore `Transport` has no default anywhere it is taken.** The `*Via`
functions below require it positionally. A defaulted parameter would be the one
thing that reintroduces the failure: a caller who forgets it gets TLS, and a
caller who *wanted* plaintext and forgot gets the 30-second stall rather than a
compile error. `Transport.default` exists for a caller that genuinely has no
opinion and is verifying TLS, and `default_is_verifying_tls` pins that — but no
function signature takes it implicitly.

That is the honest trade: this change makes the wrong choice **loud at compile
time** (you cannot call `getVia` without writing a transport) rather than trying
to make the wrong *runtime* choice loud, which no type can do — a ClientHello
meeting a silent peer is indistinguishable from a slow server until it times
out.

## Where the connecting is

This module is the type and its laws; it names no socket. `Transport.lean`
turns a `Transport` into a connection (`connectVia`, the one place one is
chosen) and holds the behavioural facts about that (`connectVia_default`,
`connectVia_tls_uses_its_policy`, `no_silent_plaintext`). The split is the
reason the type is here: a module that only *names* a transport — a request's
`Host` field, a credential's peer — need not link OpenSSL or libuv's TCP.

TheoDD-comment-required: made unrepresentable — `Transport` nests `Policy` inside
its `.tls` constructor, so "plaintext, verified" has no inhabitant, and a
plaintext call is a constructor a caller must write rather than a handshake that
happens by default. `default_is_verifying_tls`, `plaintext_needs_a_reason` and
`no_silent_plaintext` pin the remaining behavioural facts; each was checked by
mutation (see `TransportCheck.lean`).
-/

namespace Tls

/-- Whether a connection is encrypted at all, and if so under what policy.

Two constructors, both of which must be written by name. There is no `Bool`, no
default parameter and no config field that can turn the handshake off — the same
discipline `connect`/`connectInsecure` follow, applied to the choice one level
above them. -/
inductive Transport where
  /-- TLS, under `policy`. `Policy.verifying` is the only one fit for a peer
  holding secrets; `Policy.insecure` still requires its own reason. -/
  | tls (policy : Policy)
  /-- **No encryption.** `reason` is required and is expected to name the
  specific situation — "mock provider on loopback", not "testing". Anyone on
  the path reads and rewrites this traffic. -/
  | plaintext (reason : String)
deriving Repr, DecidableEq, Inhabited

namespace Transport

/-- The transport a caller gets by not choosing: verifying TLS.

Note that "not choosing" here means *writing `Transport.default`*, not omitting
an argument. No function in this package takes a `Transport` with a default
value; see the failure-direction table above for why. -/
def default : Transport := .tls Policy.default

/-- Is this transport encrypted? -/
def encrypted : Transport → Bool
  | .tls _ => true
  | .plaintext _ => false

/-- Does this transport authenticate its peer?

`false` for plaintext — there is no peer identity without a certificate — and
otherwise the policy's own answer. The two questions are kept separate because
they are separate: TLS under `.insecure` is encrypted and unauthenticated. -/
def verifies : Transport → Bool
  | .tls p => p.verifies
  | .plaintext _ => false

/-- The policy in force, if any. `none` for plaintext, which is the statement
that a plaintext transport has no verification policy to disagree with. -/
def policy? : Transport → Option Policy
  | .tls p => some p
  | .plaintext _ => none

/-- The reason encryption was waived, if it was. -/
def plaintextReason? : Transport → Option String
  | .tls _ => none
  | .plaintext r => some r

/-! ## Theorems

Each states a fact the defect got wrong, and each was mutation-checked by
editing the definition above and watching the proof break — a check nobody has
seen fail is not yet a check. `TransportCheck.lean` records what each mutation
produced. -/

/-- **The default transport is verifying TLS.**

The `Transport`-level analogue of `Policy.verifying_default`, and the property
the whole change must not weaken: a caller who does not ask for plaintext does
not silently get it. -/
theorem default_is_verifying_tls : Transport.default = .tls .verifying := rfl

/-- The default is encrypted *and* verifies. Stated over the derived predicates
rather than the constructor, so a redefinition of either that broke this fact
breaks the proof — `default_is_verifying_tls` alone would still hold if
`verifies` were changed to return `false` for `.verifying`. -/
theorem default_encrypted_and_verifies :
    Transport.default.encrypted = true ∧ Transport.default.verifies = true :=
  ⟨rfl, rfl⟩

/-- **Unencrypted implies a written reason.** If a transport is not encrypted
then it *is* a `plaintext` carrying a reason: there is no third state, and no
way to reach the unencrypted path without naming why.

The `Transport` counterpart of `Policy.not_verifies_imp_insecure`. -/
theorem plaintext_needs_a_reason : ∀ t : Transport, t.encrypted = false →
    ∃ r, t = .plaintext r
  | .tls _ => by simp [encrypted]
  | .plaintext r => fun _ => ⟨r, rfl⟩

/-- **Plaintext never claims verification.** Unencrypted traffic has no
authenticated peer, so no `Transport` can report both. This is what makes
"plaintext with a verifying policy" not merely discouraged but absent: there is
no value of the type for which `encrypted = false` and `verifies = true`. -/
theorem no_unverified_encryption_confusion :
    ∀ t : Transport, ¬(t.encrypted = false ∧ t.verifies = true)
  | .tls _ => by simp [encrypted]
  | .plaintext _ => by simp [verifies]

/-- **A policy exists exactly when there is a handshake.** `policy?` is `none`
precisely for plaintext, which is the nesting stated as a proposition: a
verification policy cannot travel with a connection that has nothing to
verify. -/
theorem policy_iff_encrypted : ∀ t : Transport, (t.policy?).isSome = t.encrypted
  | .tls _ => rfl
  | .plaintext _ => rfl

/-- Verification, when there is any, is the nested policy's decision — not a
second opinion computed here. The two cannot drift apart, in the way
`Policy.verifyFlag_iff` keeps the Bool and the FFI byte together. -/
theorem verifies_is_the_policy (p : Policy) :
    (Transport.tls p).verifies = p.verifies := rfl

end Transport

end Tls
