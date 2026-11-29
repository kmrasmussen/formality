-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.State

public section
@[expose] section

/-!
# What a restart costs

A claim was made in review that a login in flight cannot survive a process
restart, and that the fix is to move `PendingLogin` into a signed cookie the way
Authlib does. The claim was reached by analogy with other frameworks. This
module is what happened when it was stated as a theorem instead.

## What is proved

`restart_loses_every_login`: after a restart the store is `StateStore.empty`,
and `consume` on an empty store returns `.unknownState` for **every** state
token and **every** clock. So no callback issued before a restart can be
completed after one — not "usually fails", not "fails unless it was recent":
never, for any input.

That settles the first half of the claim. It is a real defect and it is not
speculative: it fires on every deploy, not only on a crash.

## What is not proved, and cannot be here

The contrast — *"the same callback would have succeeded before the restart"* —
is what makes the theorem above interesting rather than trivially true of any
lookup. It needs `Crypto.constantTimeEq p.state p.state = true`, i.e.
reflexivity of the comparison.

That is **not provable in this package**. `constantTimeEqRaw` is declared
`private opaque` over OpenSSL's `CRYPTO_memcmp`: there is no definition to
unfold, so nothing about its behaviour is available to the kernel. Note it does
not show up in `#print axioms` either, because `opaque` is not an axiom — it is
a declaration with no body. The absence of an axiom is therefore *not* evidence
that a function is transparent, which is worth knowing before trusting an
`#print axioms` output.

So the honest position: the loss is proved; the "would have worked otherwise"
half rests on the same FFI assumption as every other use of that comparison.
Stated rather than papered over, and it does not weaken the defect — a lookup
that always fails is bad whether or not the success case is provable.
-/

namespace Oauth

/-- **A restart loses every login in flight.**

After a restart the store is `empty`, and `consume` on `empty` yields
`unknownState` for any state token at any time. The user is holding a valid
authorization code and gets an error indistinguishable from a forged request.

Proved for all inputs rather than demonstrated on one, which is the difference
between this and a test. -/
theorem restart_loses_every_login [Crypto.TimingSafeEq] (st : StateToken) (now : Nat) :
    (StateStore.empty.consume st now).2 = .error .unknownState := by
  simp [StateStore.consume, StateStore.empty]

/-- The store after a restart is empty by construction — the fact the theorem
above depends on, stated so the dependency is visible rather than implied. -/
theorem restart_store_is_empty : StateStore.empty.pending = [] := rfl

end Oauth
