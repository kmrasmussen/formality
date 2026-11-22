-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9110
public import Spec
public meta import Spec

public section

/-!
# RFC 9110 §15 — what a status code means to the party that receives it

`Rfc9110.classify` says which class a number is in. This says what a
**client** does with a number it receives, which §15 fixes in two sentences:

* "a client MUST understand the class of any status code, as indicated by the
  first digit, and treat an unrecognized status code as being equivalent to
  the x00 status code of that class" (`rfc9110-15-1`);
* "A client that receives a response with an invalid status code SHOULD
  process the response as if it had a 5xx (Server Error) status code"
  (`rfc9110-15-2`).

`understood recognises n` is that rule, for any set of codes a client
recognises (`recognises` is a parameter: RFC 9110's own codes are
`definedBy9110`, and a client that also knows RFC 6585's `429` passes a
larger set — the theorems hold for every set). `understoodSpec` pins it with
the mistake people make: treating every code they do not recognise as an
error, which turns a `2xx` the client has never heard of into a failure.

And it says what a **server** may send as a final response (`isFinal`): a
`1xx` is interim (§15.2), so a response that ends an exchange with one leaves
the client waiting for a final response that the next exchange then supplies —
response desynchronisation.
-/

namespace Rfc9110

namespace StatusClass

/-- The `x00` code of a class: what an unrecognised code of the class is
treated as (§15).
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def base : StatusClass → Nat
  | .informational => 100
  | .successful => 200
  | .redirection => 300
  | .clientError => 400
  | .serverError => 500

theorem classify_base (c : StatusClass) : classify c.base = some c := by
  cases c <;> rfl

end StatusClass

namespace StatusCode

/-- The codes RFC 9110 §15 defines. `306` (§15.4.7) and `418` (§15.5.19) are
"(Unused)" — reserved, not defined — and are not here.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def definedCodes : List Nat :=
  [100, 101,
   200, 201, 202, 203, 204, 205, 206,
   300, 301, 302, 303, 304, 305, 307, 308,
   400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415,
   416, 417, 421, 422, 426,
   500, 501, 502, 503, 504, 505]

/-- Is this a code RFC 9110 defines?
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def definedBy9110 (n : Nat) : Bool := definedCodes.contains n

/-- **What a client treats a received status code as** (§15).

A valid code the client recognises is itself; a valid code it does not is the
`x00` of its class; a number outside 100–599 is treated as `500`.
`@[expose]`d: §15's rule for what a client acts on — a specification, stated
by `understood_class` and its siblings, and evaluated of literal codes. -/
@[expose] def understood (recognises : Nat → Bool) (n : Nat) : Nat :=
  match classify n with
  | none => 500
  | some c => if recognises n then n else c.base

/-- **The class survives** (§15-1): whatever a client recognises, the code it
acts on is in the class the first digit says. -/
theorem understood_class (recognises : Nat → Bool) {n : Nat} {c : StatusClass}
    (h : classify n = some c) : classify (understood recognises n) = some c := by
  simp only [understood, h]
  split
  · exact h
  · exact StatusClass.classify_base c

/-- **An unrecognised code is its class's `x00`** (§15-1). -/
theorem understood_unrecognised (recognises : Nat → Bool) {n : Nat} {c : StatusClass}
    (h : classify n = some c) (hr : recognises n = false) : understood recognises n = c.base := by
  simp [understood, h, hr]

/-- **A recognised code is itself.** -/
theorem understood_recognised (recognises : Nat → Bool) {n : Nat} {c : StatusClass}
    (h : classify n = some c) (hr : recognises n = true) : understood recognises n = n := by
  simp [understood, h, hr]

/-- **An invalid code is treated as a server error** (§15-2). -/
theorem understood_invalid (recognises : Nat → Bool) {n : Nat} (h : classify n = none) :
    understood recognises n = 500 := by
  simp [understood, h]

/-- What a client acts on is always a valid code, in exactly one class: the
class of `n` if `n` has one, `serverError` otherwise. -/
theorem classify_understood (recognises : Nat → Bool) (n : Nat) :
    classify (understood recognises n) = some ((classify n).getD .serverError) := by
  cases h : classify n with
  | none => rw [understood_invalid recognises h]; rfl
  | some c => exact understood_class recognises h

/-- The property a client's interpretation of status codes is held to (§15):
it lands in the class of the code received, or in `5xx` for an invalid one.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ClassFaithful (f : Nat → Nat) : Prop :=
  ∀ n, classify (f n) = some ((classify n).getD .serverError)

/-- The mistake: "anything I do not recognise is an error". A `299` (valid,
successful, not defined by RFC 9110) becomes a `500`. -/
def unrecognisedIsError (n : Nat) : Nat := if definedBy9110 n then n else 500

/-- **`understood` keeps the class; treating the unrecognised as an error does
not.** -/
def understoodSpec : Formality.Spec (Nat → Nat) where
  prop := ClassFaithful
  impl := understood definedBy9110
  satisfies := classify_understood definedBy9110
  counter := unrecognisedIsError
  rejects := fun h => by
    have := h 299
    revert this
    decide

/-- The other mistake, passing the number through: a `700` has no class at all,
so a client branching on the class has no branch for it. -/
theorem passThrough_not_faithful : ¬ ClassFaithful id := by
  intro h
  have := h 700
  revert this
  decide

/-! ## Final responses (§15.2) -/

/-- A status that can end an exchange: `2xx`–`5xx`. A `1xx` is interim
(§15.2: "A client MUST be able to parse one or more 1xx responses received
prior to a final response"), and anything outside 100–599 is not a status
code.
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def isFinal (n : Nat) : Bool := 200 ≤ n && n < 600

theorem isFinal_iff (n : Nat) :
    isFinal n = true ↔ ∃ c, classify n = some c ∧ c ≠ .informational := by
  unfold isFinal classify
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h3 : n < 300
    · exact ⟨.successful, by simp [show ¬ n < 100 by omega, show ¬ n < 200 by omega, h3], by decide⟩
    by_cases h4 : n < 400
    · exact ⟨.redirection, by simp [show ¬ n < 100 by omega, show ¬ n < 200 by omega, h3, h4],
        by decide⟩
    by_cases h5 : n < 500
    · exact ⟨.clientError, by simp [show ¬ n < 100 by omega, show ¬ n < 200 by omega, h3, h4, h5],
        by decide⟩
    · exact ⟨.serverError, by simp [show ¬ n < 100 by omega, show ¬ n < 200 by omega, h3, h4, h5,
        h.2], by decide⟩
  · rintro ⟨c, hc, hne⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split at hc
    · simp at hc
    split at hc
    · simp at hc; exact absurd hc.symm hne
    constructor
    · omega
    split at hc
    · omega
    split at hc
    · omega
    split at hc
    · omega
    split at hc
    · omega
    · simp at hc

/-- Content a final response with this status may carry. §15.3.5: a `204`
"cannot contain content"; §15.3.6: "a server MUST NOT generate content in a
205 response"; §15.4.5: a `304` "cannot contain content". (`allowsResponseBody`
in `Rfc9110` predates this and omits 205; it describes framing — 205
has none of 204's framing exemption — while this describes what a server
generates.)
`@[expose]`d: RFC 9110's own table — its body is its meaning; clients decide
it of literal values. -/
@[expose] def mayGenerateContent (n : Nat) : Bool := !(n == 204 || n == 205 || n == 304)

example : (understood definedBy9110 200 == 200) = true := by decide
example : (understood definedBy9110 299 == 200) = true := by decide
example : (understood definedBy9110 429 == 400) = true := by decide
example : (understood definedBy9110 418 == 400) = true := by decide
example : (understood definedBy9110 103 == 100) = true := by decide
example : (understood definedBy9110 600 == 500) = true := by decide
example : (understood definedBy9110 99 == 500) = true := by decide
example : (understood (fun n => definedBy9110 n || n == 429) 429 == 429) = true := by decide
example : (isFinal 200 && isFinal 599 && !isFinal 199 && !isFinal 600 && !isFinal 101) = true := by decide
example : (!mayGenerateContent 205 && !mayGenerateContent 204 && mayGenerateContent 200) = true := by decide

end StatusCode

end Rfc9110
