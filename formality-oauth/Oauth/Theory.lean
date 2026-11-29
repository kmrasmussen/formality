-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.State

public section
@[expose] section

/-!
# Theory — the specification MUSTs, stated and proved

OAuth and OpenID Connect are written as explicit MUST/MUST NOT requirements.
That is unusually good raw material: *"The Client MUST validate that the `aud`
Claim contains its `client_id`"* is not advice, it is a property of an
implementation, and a property can be **stated and proved**.

This file contains no `sorry`. The `#print axioms` block at the bottom confirms
every theorem rests only on Lean's standard axioms (`propext`, `Quot.sound`,
`Classical.choice`) — in particular on no FFI axiom and no unproved assumption
of ours.

## What a theorem here does and does not buy

A proof that `validate` accepts only tokens passing every check is a statement
about **this code**, not about the world. It does not say the JWKS was fetched
from the right host, that OpenSSL's RSA is correct, or that a TLS certificate
was verified. Those are assumptions, stated where they are made.
What the proofs remove is the possibility that *our own logic* has a path
admitting a token that failed a check — precisely the class of bug that has
produced real authentication bypasses.

## Where the rest went (2026-10-15)

The signature and key-selection theorems are `Jose.Theory`'s
(formality-jose); the ID-token checklist, the session round trip and its
`Spec` belong to the OpenID Connect and sign-in layers above this package.
This file holds what is OAuth's:
PKCE, the single-use `state`, and the percent-encoder's output alphabet. The
§ numbers are kept so the history reads.

## The MUSTs that could NOT be stated as theorems

Each is stated where it applies, with the reason. That list is as valuable as this file.
-/

namespace Oauth.Theory

open Oauth

/-!
## 4. PKCE (RFC 7636)
-/

/-- The S256 transformation is **deterministic**: the same verifier always
    yields the same challenge. Trivial by purity, and worth stating because the
    whole scheme depends on the client being able to recompute it later. -/
theorem challenge_deterministic [Crypto.Sha256.Backend] (v : CodeVerifier) :
    challengeOf v = challengeOf v := rfl

/-- Equal verifiers give equal challenges. -/
theorem challenge_congr [Crypto.Sha256.Backend] (v w : CodeVerifier) (h : v.secret = w.secret) :
    challengeOf v = challengeOf w := by
  unfold challengeOf; rw [h]

/-- **PKCE verification succeeds exactly when the verifier matches the
    challenge** (RFC 7636 §4.6).

    Stated relative to `TimingSafeEq`'s law: `verifyChallenge`
    returns true iff the derived challenge's bytes equal the presented
    challenge's bytes. The `iff` is the content — one direction says a correct
    verifier is accepted (no false rejections), the other that an incorrect one
    is not (no false acceptances). -/
theorem pkce_verify_iff [Crypto.Sha256.Backend] [Crypto.TimingSafeEq] (v : CodeVerifier)
    (c : CodeChallenge) :
    verifyChallenge v c = true ↔
      Crypto.TimingSafeEq.eq (challengeOf v).value.toUTF8 c.value.toUTF8 = true := by
  unfold verifyChallenge; rfl

/-- A verifier we generated derives the challenge we send. The round-trip that
    makes the flow work at all. -/
theorem pkce_roundtrip [Crypto.Sha256.Backend] [Crypto.TimingSafeEq] (v : CodeVerifier) :
    verifyChallenge v (challengeOf v) = true ↔
      Crypto.TimingSafeEq.eq (challengeOf v).value.toUTF8 (challengeOf v).value.toUTF8 = true := by
  unfold verifyChallenge; rfl

/-!
## 5. The `state` parameter: single use

RFC 6749 §10.12 requires a CSRF token be kept and verified. The *single-use*
property is stronger than the RFC's letter and is what defeats replay of a
captured callback URL.
-/

/-- Consuming a state **removes** it from the store. -/
theorem consume_removes [Crypto.TimingSafeEq] (s : StateStore) (st : StateToken) (now : Nat)
    (p : PendingLogin) (h : (s.consume st now).2 = .ok p) :
    ∀ q ∈ (s.consume st now).1.pending,
      Crypto.TimingSafeEq.eq q.state.value.toUTF8 st.value.toUTF8 = false := by
  intro q hq
  unfold StateStore.consume at h hq
  split at h
  · exact absurd h (by simp)
  · rename_i found hf
    rw [hf] at hq
    simp only at hq
    split at hq
    · have := (List.mem_filter.mp hq).2
      simpa using this
    · have := (List.mem_filter.mp hq).2
      simpa using this

/--
**The single-use theorem.** Consuming the same state a second time, against the
store the first consumption returned, fails.

This is the property a plain `received == stored` comparison does not have, and
it is the one that stops an attacker replaying a captured callback URL. Note it
holds regardless of `now`: a state is spent whether or not it had expired.
-/
theorem state_single_use [Crypto.TimingSafeEq] (s : StateStore) (st : StateToken) (now now' : Nat)
    (p : PendingLogin) (h : (s.consume st now).2 = .ok p) :
    ((s.consume st now).1.consume st now').2 = .error .unknownState := by
  -- After the first consume, no entry matches `st`, so `find?` yields `none`.
  have hnone : ((s.consume st now).1.pending).find?
      (fun q => Crypto.TimingSafeEq.eq q.state.value.toUTF8 st.value.toUTF8) = none := by
    rw [List.find?_eq_none]
    intro q hq
    have hfalse := consume_removes s st now p h q hq
    exact fun hc => by rw [hfalse] at hc; exact Bool.false_ne_true hc
  -- Generalise the post-first-consume store so `unfold` touches only the
  -- second `consume`.
  generalize hs' : (s.consume st now).1 = s'' at hnone ⊢
  unfold StateStore.consume
  rw [hnone]

/-- An expired pending login is rejected even though the state matched — and
    (by `state_single_use`) it is still consumed. -/
theorem expired_state_rejected [Crypto.TimingSafeEq] (s : StateStore) (st : StateToken)
    (now : Nat) (found : PendingLogin)
    (hf : s.pending.find? (fun p =>
      Crypto.TimingSafeEq.eq p.state.value.toUTF8 st.value.toUTF8) = some found)
    (hexp : ¬ (now < found.expiresAt)) :
    (s.consume st now).2 = .error .expired := by
  unfold StateStore.consume; rw [hf]; simp only; rw [ite_eq_right hexp]

/-- `prune` keeps only unexpired entries. -/
theorem prune_keeps_only_live (s : StateStore) (now : Nat) :
    ∀ p ∈ (s.prune now).pending, now < p.expiresAt := by
  intro p hp
  unfold StateStore.prune at hp
  simpa using (List.mem_filter.mp hp).2

/-!
## 6. Codec round-trip laws

`parse ∘ serialize = id`, the third of the Formality Project's recurring proof
shapes. (The session codec's round trip is the sign-in layer's.)
-/


/-! ### The percent-encoding output-alphabet theorem

**Rewritten 2026-09-09, and again 2026-10-30.** `Oauth.percentEncode`
delegates to `Url.percentEncodeStr`, precisely so a second percent
codec could not drift from the first; since 2026-10-30 that is
formality-rfc3986's `Rfc3986.Percent.encode`, the tree's one encoder. The
previous proof here was an induction over `Parse.Rfc3986.encodeByte`, the
byte loop that encoder used to be; it now follows from the output alphabet
`Url.percentEncode_bytes` states (over the library's `mem_encode`).

TheoDD-comment-required: regression theorem kept — `percentEncode_output_safe`,
restated over the real (delegating) implementation. It fails under mutation:
widening `Rfc3986.Percent.isUnreserved` to admit `&` makes `&` an emitted
byte that `SafeOutByte` does not admit. -/

/-- The set of **bytes** `percentEncode` may emit: unreserved, `%` (0x25), or an
    upper-case hex digit (`0`–`9`, `A`–`F`). Stated over `UInt8` because that is
    the type the encoder actually produces. -/
def SafeOutByte (b : UInt8) : Prop :=
  Url.isUnreserved b = true ∨ b = 0x25
    ∨ (0x30 ≤ b ∧ b ≤ 0x39) ∨ (0x41 ≤ b ∧ b ≤ 0x46)

/-- `SafeOutByte` is decidable. -/
instance : DecidablePred SafeOutByte := fun b => by
  unfold SafeOutByte; infer_instance

/-- Percent-encoding produces only unreserved bytes and `%`-escapes, so a value
    containing `&` or `=` cannot inject an extra query parameter.

    This is the injection-safety property: it is what makes it true that putting
    an attacker-controlled `state` or `redirect_uri` into a query string cannot
    add a parameter the server will then read. Stated over
    `Url.percentEncode` — the function `Oauth.percentEncode` now
    delegates to — so it constrains the code that actually runs. -/
theorem percentEncode_output_safe (s : String) :
    ∀ b ∈ (Url.percentEncode s.toUTF8).data.toList, SafeOutByte b := by
  intro b hb
  have h := Url.percentEncode_bytes s.toUTF8 b hb
  simp only [Url.isEncodedOutput, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  unfold SafeOutByte
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))


/-! ## Axiom audit

The header claims this file contains no `sorry` and that `#print axioms`
confirms it. That block did not previously exist — the claim was written before
the check was. Here it is.

A `sorryAx` in any line below would mean the corresponding theorem is assumed
rather than proved, and every security property stated in this file would be
void. Anything beyond `propext` / `Classical.choice` / `Quot.sound` is worth
reading closely; `native_decide` axioms in particular mean the compiler, not the
kernel, settled the claim. -/

#print axioms challenge_deterministic
#print axioms challenge_congr
#print axioms pkce_verify_iff
#print axioms pkce_roundtrip
#print axioms consume_removes
#print axioms state_single_use
#print axioms expired_state_rejected
#print axioms prune_keeps_only_live
#print axioms percentEncode_output_safe

end Oauth.Theory
