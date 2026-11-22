-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section

/-!
# `Crypto.TimingSafeEq` — "a timing-safe equality", one interface over backends

The third of the family `Crypto.Sha256` and `Crypto.HmacSha256` began: what
protocol code depends on when it compares two byte strings that must not be
compared with `==` is not OpenSSL's `CRYPTO_memcmp` but a `TimingSafeEq` — a
function **together with the proof that it decides byte equality**.

| backend | where | runs on | rests on |
|---|---|---|---|
| `Backend.pure` | here | anywhere — natively, and in a Worker's wasm module | nothing: `decide (a = b)`, the definition of equality |
| `Backend.openssl` | `CryptoOpenssl.TimingSafeEq` | natively (OpenSSL's `CRYPTO_memcmp`) | `Crypto.Prim.Openssl.constantTimeEq_standard` + `standard_lawful` |
| a Worker's own comparison | the Worker host | a Worker | the same law |

## What the law says, and what it does not

`equal_iff : ∀ a b, equal a b = true ↔ a = b` is the *functional* statement:
the answer is equality's. **The timing is not a functional property and is not
stated** — a `Backend` that implemented `equal` as `decide (a = b)` satisfies
this class and leaks the first differing byte. The constant-time claim is
prose, about a named implementation: `Crypto.constantTimeEq`'s docstring says
exactly what `CRYPTO_memcmp` guarantees (equal-length inputs compared in time
independent of their contents; lengths leak whether they match).

That is why the class is not called "constant-time equality": the type cannot
carry the property, and naming it after the property would claim more than the
kernel checks. `TimingSafeEq` names the *use* — a comparison whose result must
not depend on the bytes — and the backend a host chooses is where the timing
claim lives.

## How protocol code uses it

```lean
def verifyChallenge [TimingSafeEq] (a b : String) : Bool :=
  Crypto.TimingSafeEq.eq a.toUTF8 b.toUTF8
```

No global instance, as with the other two: a function that compares a secret
says so in its signature, and the host's composition root chooses. The
`Formality.Spec` that a wrong comparison is refused belongs with the callers
(RFC 7636's `verifyChallenge`, the OIDC nonce) — the class only removes the
choice of *where* the OpenSSL import enters.

Why this module exists: until 2026-11-19 the OAuth and OpenID Connect
modules imported the OpenSSL binding solely for `Crypto.constantTimeEq`,
which kept them (and every Worker built on them) from being C-free.
-/

namespace Crypto

/-- **A timing-safe equality backend**: a `Bool`-valued comparison, and the
proof that it is equality's. The law is functional only; the implementation's
timing is its own stated claim (`Crypto.constantTimeEq`). -/
class TimingSafeEq where
  /-- Whether the two byte strings are equal, as this backend decides it. -/
  equal : ByteArray → ByteArray → Bool
  /-- It is equality: `equal a b = true` exactly when `a = b`. -/
  equal_iff : ∀ a b, equal a b = true ↔ a = b

/-- **The pure backend: equality itself**, compiled. Runs wherever Lean does
and rests on no axiom. Not claimed constant-time. -/
@[instance_reducible] def TimingSafeEq.pure : TimingSafeEq :=
  ⟨fun a b => decide (a = b), by intro a b; simp⟩

/-- **Any two backends are the same backend**: each decides equality, so their
answers agree on every pair. Which one a host chose is visible to the run time
and invisible to the logic. -/
instance TimingSafeEq.subsingleton : Subsingleton TimingSafeEq where
  allEq a b := by
    cases a with | mk fa ea => cases b with | mk fb eb =>
    have h : fa = fb := by
      funext x y
      exact Bool.eq_iff_iff.mpr ((ea x y).trans (eb x y).symm)
    subst h; rfl

/-- Every backend is the pure one. -/
theorem TimingSafeEq.eq_pure (b : TimingSafeEq) : b = .pure := Subsingleton.elim _ _

/-- **The comparison, by the host's backend.** -/
def TimingSafeEq.eq [b : TimingSafeEq] (a c : ByteArray) : Bool := b.equal a c

/-- **What every theorem rewrites with**: whatever the backend, the answer is
equality's. -/
theorem TimingSafeEq.eq_true [b : TimingSafeEq] (a c : ByteArray) :
    TimingSafeEq.eq a c = true ↔ a = c :=
  b.equal_iff a c

end Crypto
