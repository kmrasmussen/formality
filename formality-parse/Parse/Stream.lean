-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
/-!
# `Parse.Stream` — tokenizing a byte stream that arrives in pieces

## The problem the rest of this library does not have

Every parser in `Parse.Core` is handed the **whole** input: a `Cursor` over a
complete `ByteArray`, where running off the end is an error. That is the right
model for a JSON document or a cookie header. It is the wrong model for bytes
that arrive from a socket or a terminal in `read(2)`-sized pieces, because there
"I ran off the end" has two meanings that must not be confused:

* the input is **malformed** — no amount of further bytes will help; and
* the input is **incomplete** — the next read may finish it.

`Parse.Result` has one failure constructor, so it cannot say the second thing.
This module is the missing piece: a tokenizer whose decision is *"here is a
token of length n"* or *"I need more bytes"*, and never "error".

## The property that matters: chunking does not change the answer

A stream tokenizer is fed `a`, then later `b`. The bytes the user sent were
`a ++ b`; where the kernel happened to split them is an accident of timing. So
the tokens must not depend on the split:

```
tokenize (a ++ b) = let (t₁, p) := tokenize a
                    let (t₂, q) := tokenize (p ++ b)
                    (t₁ ++ t₂, q)
```

That is `tokenize_append`, below. **It is the whole reason this module exists**,
and it is false for the obvious implementation. The bug it rules out is
concrete: a terminal sends the up-arrow as the three bytes `ESC [ A`; if a read
returns after the `ESC`, an eager decoder reports a bare *Escape* key, then the
literal characters `[` and `A`. That is a real defect class in terminal
libraries: the eager decoder is the natural counter-implementation for a
`Formality.Spec` of a key decoder.

## How the property is made easy to prove: decisions are made by an automaton

A token's extent is decided by a deterministic automaton that looks at one byte
at a time and either continues or stops. Because the automaton can only stop
*on a byte it has seen*, appending more bytes can never change a decision that
was already made (`next_append`). Chunk-invariance then follows by induction,
and holds for **every** automaton — it is proved once here, not once per
protocol.

What the automaton cannot do is decide at *end of input*. That is not an
omission: "the input ended, so the token ends" is exactly the eager decision
the property forbids. End-of-input is handled one layer up, by the caller, with
information this module does not have — typically a timeout.

## Bounded memory

An automaton carries a `cap`: a token that reaches `cap` bytes without
stopping is cut there. So the bytes held back as pending are always fewer than
`cap` (`tokenize_pending_lt_cap`), whatever a hostile peer sends. A stream
decoder whose buffer grows without bound is a memory-exhaustion bug waiting for
an input that never terminates its escape sequence.

## Nothing is lost

`tokenize_conserves`: the tokens, concatenated, followed by the pending bytes,
are exactly the input. No byte is dropped or duplicated, whatever the automaton
does.

This module imports nothing, like `Parse.Bytes.Theory`, so a package can depend
on it without elaborating the RFC stack.
-/

namespace Parse
namespace Stream

/-- What an automaton does with one more byte. -/
inductive Step (σ : Type) where
  /-- The token continues, and includes this byte. -/
  | more (s : σ)
  /-- The token ends. `incl` says whether this byte belongs to it (`true`)
  or begins the next token (`false`). -/
  | stop (incl : Bool)

/-- A tokenizer, as a byte-at-a-time automaton.

The first byte of a token always belongs to it (`start`), which is what makes
every token at least one byte long and so makes tokenizing terminate. -/
structure Automaton (σ : Type) where
  /-- The first byte of a token. -/
  start : UInt8 → Step σ
  /-- Every later byte. -/
  step  : σ → UInt8 → Step σ
  /-- A token that reaches this many bytes is cut. Also the bound on pending
  input. Values below 1 behave as 1. -/
  cap   : Nat

/-- The decision about the front of the input. -/
inductive Decision where
  /-- A complete token of this many bytes is at the front. -/
  | token (n : Nat)
  /-- The input so far is a proper prefix of a token; wait for more. -/
  | needMore
deriving DecidableEq, Repr

/-- The decoder state between reads: the bytes held back. -/
structure Feeder where
  pending : List UInt8 := []
deriving DecidableEq, Repr

namespace Automaton

variable {σ : Type} (A : Automaton σ)

/-- Continue a token that already holds `k` bytes. A procedure, reached
through `next`'s theorems below. -/
def scan : σ → List UInt8 → Nat → Decision
  | _, [], _ => .needMore
  | s, b :: bs, k =>
    match A.step s b with
    | .stop true => .token (k + 1)
    | .stop false => .token k
    | .more s' => if A.cap ≤ k + 1 then .token (k + 1) else scan s' bs (k + 1)

/-- Decide the token at the front of `bs`. A procedure: what a client relies
on is stated below (`next_append`, `next_bounds`, `next_needMore_lt`). -/
def next : List UInt8 → Decision
  | [] => .needMore
  | b :: bs =>
    match A.start b with
    | .stop _ => .token 1
    | .more s => if A.cap ≤ 1 then .token 1 else A.scan s bs 1

/-! Step equations, each by `(rfl)`. The proofs in this file unfold the hidden
bodies only through these: `simp [scan]` would realize `scan`'s equation
lemmas, and Lean 4.35 stores a realized lemma in the module's *exported*
part even when the definition is hidden, so an edit of the body would change
this module's interface. A `(rfl)` proof realizes nothing. Private: a client
reasons through the theorems below, not through the steps. -/

private theorem scan_nil (s : σ) (k : Nat) : A.scan s [] k = .needMore := (rfl)

private theorem scan_cons (s : σ) (b : UInt8) (bs : List UInt8) (k : Nat) :
    A.scan s (b :: bs) k =
      match A.step s b with
      | .stop true => .token (k + 1)
      | .stop false => .token k
      | .more s' => if A.cap ≤ k + 1 then .token (k + 1) else A.scan s' bs (k + 1) := (rfl)

/-- **The empty input is undecided** — so the empty `Feeder` holds no complete
token, which is `feedAll_eq_tokenize`'s hypothesis for a decoder's start state. -/
theorem next_nil : A.next [] = .needMore := (rfl)

private theorem next_cons (b : UInt8) (bs : List UInt8) :
    A.next (b :: bs) =
      match A.start b with
      | .stop _ => .token 1
      | .more s => if A.cap ≤ 1 then .token 1 else A.scan s bs 1 := (rfl)

/-! ### Decisions are stable under appending -/

theorem scan_append (s : σ) (bs ys : List UInt8) (k n : Nat)
    (h : A.scan s bs k = .token n) : A.scan s (bs ++ ys) k = .token n := by
  induction bs generalizing s k with
  | nil => simp [scan_nil] at h
  | cons b bs ih =>
    simp only [List.cons_append, scan_cons] at h ⊢
    cases hs : A.step s b with
    | stop incl => cases incl <;> simp_all
    | more s' =>
      simp only [hs] at h ⊢
      by_cases hc : A.cap ≤ k + 1
      · simp_all
      · simp only [hc, ite_false] at h ⊢
        exact ih s' (k + 1) h

/-- **A decision, once made, survives more input.** The automaton stops only
on bytes it has seen, so bytes after the stop cannot reach it. -/
theorem next_append (bs ys : List UInt8) (n : Nat)
    (h : A.next bs = .token n) : A.next (bs ++ ys) = .token n := by
  cases bs with
  | nil => simp [next_nil] at h
  | cons b bs =>
    simp only [List.cons_append, next_cons] at h ⊢
    cases hs : A.start b with
    | stop incl => simp_all
    | more s =>
      simp only [hs] at h ⊢
      by_cases hc : A.cap ≤ 1
      · simp_all
      · simp only [hc, ite_false] at h ⊢
        exact A.scan_append s bs ys 1 n h

/-! ### Every token is non-empty and fits in the input -/

theorem scan_bounds (s : σ) (bs : List UInt8) (k n : Nat) (hk : 1 ≤ k)
    (h : A.scan s bs k = .token n) : 1 ≤ n ∧ n ≤ k + bs.length := by
  induction bs generalizing s k with
  | nil => simp [scan_nil] at h
  | cons b bs ih =>
    simp only [scan_cons] at h
    split at h
    · simp at h; simp; omega
    · simp at h; simp; omega
    · split at h
      · simp at h; simp; omega
      · have := ih _ (k + 1) (by omega) h
        simp; omega

theorem next_bounds (bs : List UInt8) (n : Nat)
    (h : A.next bs = .token n) : 1 ≤ n ∧ n ≤ bs.length := by
  cases bs with
  | nil => simp [next_nil] at h
  | cons b bs =>
    simp only [next_cons] at h
    split at h
    · simp at h; simp; omega
    · split at h
      · simp at h; simp; omega
      · have := A.scan_bounds _ bs 1 n (Nat.le_refl 1) h
        simp; omega

/-! ### Pending input is bounded by the cap -/

theorem scan_needMore_lt (s : σ) (bs : List UInt8) (k : Nat) (hk : k < A.cap)
    (h : A.scan s bs k = .needMore) : k + bs.length < A.cap := by
  induction bs generalizing s k with
  | nil => simpa using hk
  | cons b bs ih =>
    simp only [scan_cons] at h
    split at h
    · simp at h
    · simp at h
    · split at h
      · simp at h
      · have := ih _ (k + 1) (by omega) h
        simp; omega

theorem next_needMore_lt (bs : List UInt8) (h : A.next bs = .needMore) :
    bs.length < max A.cap 1 := by
  cases bs with
  | nil => exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  | cons b bs =>
    simp only [next_cons] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · have := A.scan_needMore_lt _ bs 1 (by omega) h
        simp; omega

/-! ### Tokenizing -/

/-- Tokenize with an explicit step budget. Structural recursion on the
budget, so the kernel can *evaluate* a tokenization — `decide` works on
concrete inputs in a file that sees the body, which well-founded recursion
would block. A procedure, reached through `tokenize`'s theorems. -/
def tokenizeF : Nat → List UInt8 → List (List UInt8) × List UInt8
  | 0, bs => ([], bs)
  | f + 1, bs =>
    match A.next bs with
    | .needMore => ([], bs)
    | .token n =>
      let r := tokenizeF f (bs.drop n)
      (bs.take n :: r.1, r.2)

private theorem tokenizeF_zero (bs : List UInt8) : A.tokenizeF 0 bs = ([], bs) := (rfl)

private theorem tokenizeF_succ (f : Nat) (bs : List UInt8) :
    A.tokenizeF (f + 1) bs =
      match A.next bs with
      | .needMore => ([], bs)
      | .token n => (bs.take n :: (A.tokenizeF f (bs.drop n)).1, (A.tokenizeF f (bs.drop n)).2) :=
  (rfl)

/-- Split `bs` into complete tokens and a pending tail. Total. The budget is
the input's length, which `tokenizeF_fuel` shows is always enough: every token
is at least one byte (`next_bounds`). Stated by `tokenize_needMore` and
`tokenize_token`, which determine it. -/
def tokenize (bs : List UInt8) : List (List UInt8) × List UInt8 :=
  A.tokenizeF bs.length bs

private theorem tokenize_def (bs : List UInt8) : A.tokenize bs = A.tokenizeF bs.length bs := (rfl)

/-- Any sufficient budget gives the same answer. -/
theorem tokenizeF_fuel (f : Nat) : ∀ (g : Nat) (bs : List UInt8),
    bs.length ≤ f → bs.length ≤ g → A.tokenizeF f bs = A.tokenizeF g bs := by
  induction f with
  | zero =>
    intro g bs hf hg
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases g with
    | zero => rfl
    | succ g => simp [tokenizeF_zero, tokenizeF_succ, next_nil]
  | succ f ih =>
    intro g bs hf hg
    cases g with
    | zero =>
      have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [tokenizeF_zero, tokenizeF_succ, next_nil]
    | succ g =>
      simp only [tokenizeF_succ]
      cases hn : A.next bs with
      | needMore => rfl
      | token n =>
        have hb := A.next_bounds bs n hn
        simp only
        rw [ih g (bs.drop n) (by simp; omega) (by simp; omega)]

theorem tokenize_needMore (bs : List UInt8) (h : A.next bs = .needMore) :
    A.tokenize bs = ([], bs) := by
  rw [tokenize_def]
  cases hl : bs.length with
  | zero => rfl
  | succ k => simp [tokenizeF_succ, h]

theorem tokenize_token (bs : List UInt8) (n : Nat) (h : A.next bs = .token n) :
    A.tokenize bs = (bs.take n :: (A.tokenize (bs.drop n)).1, (A.tokenize (bs.drop n)).2) := by
  have hb := A.next_bounds bs n h
  rw [tokenize_def, tokenize_def]
  cases hl : bs.length with
  | zero => omega
  | succ k =>
    simp only [tokenizeF_succ, h]
    rw [A.tokenizeF_fuel k (bs.drop n).length (bs.drop n) (by simp; omega) (by simp)]

/-- **Nothing is lost.** The tokens, then the pending tail, are the input. -/
theorem tokenize_conserves (bs : List UInt8) :
    (A.tokenize bs).1.flatten ++ (A.tokenize bs).2 = bs := by
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | _ len ih =>
    cases hn : A.next bs with
    | needMore => simp [A.tokenize_needMore bs hn]
    | token n =>
      have hb := A.next_bounds bs n hn
      rw [A.tokenize_token bs n hn]
      have := ih (bs.drop n).length (by simp; omega) (bs.drop n) rfl
      simp only [List.flatten_cons, List.append_assoc, this, List.take_append_drop]

/-- **Pending input is bounded.** Whatever arrives, fewer than `cap` bytes are
ever held back (or none at all, for `cap ≤ 1`). -/
theorem tokenize_pending_lt_cap (bs : List UInt8) :
    (A.tokenize bs).2.length < max A.cap 1 := by
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | _ len ih =>
    cases hn : A.next bs with
    | needMore => rw [A.tokenize_needMore bs hn]; exact A.next_needMore_lt bs hn
    | token n =>
      have hb := A.next_bounds bs n hn
      rw [A.tokenize_token bs n hn]
      exact ih (bs.drop n).length (by simp; omega) (bs.drop n) rfl

/-- **Chunking does not change the answer.** Tokenizing `a`, then the pending
tail of `a` followed by `b`, gives exactly the tokens of `a ++ b`. -/
theorem tokenize_append (a b : List UInt8) :
    A.tokenize (a ++ b) =
      ((A.tokenize a).1 ++ (A.tokenize ((A.tokenize a).2 ++ b)).1,
       (A.tokenize ((A.tokenize a).2 ++ b)).2) := by
  induction h : a.length using Nat.strongRecOn generalizing a with
  | _ len ih =>
    cases hn : A.next a with
    | needMore => simp [A.tokenize_needMore a hn]
    | token n =>
      have hb := A.next_bounds a n hn
      have hn' := A.next_append a b n hn
      rw [A.tokenize_token (a ++ b) n hn', A.tokenize_token a n hn]
      have hdrop : (a ++ b).drop n = a.drop n ++ b := List.drop_append_of_le_length hb.2
      have htake : (a ++ b).take n = a.take n := List.take_append_of_le_length hb.2
      rw [hdrop, htake, ih (a.drop n).length (by simp; omega) (a.drop n) rfl]
      simp

/-! ### Feeding: the form a caller actually uses -/

/-- Feed one chunk. Returns the completed tokens and the new state. Stated by
`feed_eq`: feeding is tokenizing the pending bytes followed by the chunk. -/
def feed (f : Feeder) (chunk : List UInt8) : List (List UInt8) × Feeder :=
  let r := A.tokenize (f.pending ++ chunk)
  (r.1, { pending := r.2 })

/-- **Feeding is tokenizing what was pending followed by the chunk**: the
tokens are the complete ones, the new state holds the undecided tail. -/
theorem feed_eq (f : Feeder) (chunk : List UInt8) :
    A.feed f chunk = ((A.tokenize (f.pending ++ chunk)).1,
                      { pending := (A.tokenize (f.pending ++ chunk)).2 }) := (rfl)

/-- Feed a sequence of chunks, collecting every token. Stated by
`feedAll_eq_tokenize`. -/
def feedAll (f : Feeder) : List (List UInt8) → List (List UInt8) × Feeder
  | [] => ([], f)
  | c :: cs =>
    let (t₁, f₁) := A.feed f c
    let (t₂, f₂) := feedAll f₁ cs
    (t₁ ++ t₂, f₂)

private theorem feedAll_nil (f : Feeder) : A.feedAll f [] = ([], f) := (rfl)

private theorem feedAll_cons (f : Feeder) (c : List UInt8) (cs : List (List UInt8)) :
    A.feedAll f (c :: cs) =
      ((A.feed f c).1 ++ (A.feedAll (A.feed f c).2 cs).1, (A.feedAll (A.feed f c).2 cs).2) :=
  (rfl)

/-- The pending tail of a tokenize is itself undecided: `next` says
`needMore` on it. So a `Feeder` built by `feed` never holds a complete token. -/
theorem tokenize_pending_needMore (bs : List UInt8) :
    A.next (A.tokenize bs).2 = .needMore := by
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | _ len ih =>
    cases hn : A.next bs with
    | needMore => rw [A.tokenize_needMore bs hn]; exact hn
    | token n =>
      have hb := A.next_bounds bs n hn
      rw [A.tokenize_token bs n hn]
      exact ih (bs.drop n).length (by simp; omega) (bs.drop n) rfl

/-- **However the bytes were split into reads, the tokens are the same as if
they had arrived at once.** The caller-facing form of `tokenize_append`.

The hypothesis says the feeder holds no complete token, which is true of the
empty feeder and is preserved by `feed` (`tokenize_pending_needMore`). -/
theorem feedAll_eq_tokenize (f : Feeder) (hf : A.next f.pending = .needMore)
    (cs : List (List UInt8)) :
    A.feedAll f cs = ((A.tokenize (f.pending ++ cs.flatten)).1,
                      { pending := (A.tokenize (f.pending ++ cs.flatten)).2 }) := by
  induction cs generalizing f with
  | nil => simp [feedAll_nil, A.tokenize_needMore _ hf]
  | cons c cs ih =>
    simp only [feedAll_cons, feed_eq]
    rw [ih _ (A.tokenize_pending_needMore _)]
    simp only [List.flatten_cons, ← List.append_assoc]
    rw [A.tokenize_append (f.pending ++ c) cs.flatten]

end Automaton
end Stream
end Parse
