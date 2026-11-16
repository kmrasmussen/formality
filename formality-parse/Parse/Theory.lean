-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
-- The package's own theory sees its own implementation: `Parse.Core`'s
-- procedures are not exposed (`Parse.Core`'s header, "What is exposed").
import all Parse.Core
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
# Theory — what is actually proved about the combinators

**No `sorry` in this file.** The headline results rest only on `propext`,
`Classical.choice` and `Quot.sound`; an axiom audit that computes each
declaration's axioms from its body checks that (this file is a `module`, where
`#print axioms` would read Lean's exported axiom summary instead, which has
been observed to under-report).

## Where the totality proof actually lives

The library's central claim is **termination on all inputs**, and it is
discharged *by construction* rather than by any theorem here. Not one definition
in `Parse.Core` is `partial`, so the kernel has already accepted a termination
argument for every recursive combinator — the `termination_by`/`decreasing_by`
obligations **are** the proofs, checked at elaboration time. In Lean a function
of type `Cursor → Result α` that is not `partial` is total, full stop; there is
no separate theorem to state.

So "every parser in this library terminates on every input" reduces to a
syntactic fact anyone can check in one second:

```
$ grep -c '^partial\|[^a-z]partial def' Parse/Core.lean
0
```

Contrast `Std.Internal.Parsec`, which has **ten** `partial def`s including
`manyCore` — the very combinator whose termination is in question. A `partial
def` compiles to an opaque constant with no equations available to the kernel,
so no theorem about its behaviour can even be *stated*. That is the gap this
package closes, and it is why we did not simply add proofs on top of Parsec.

## What this file adds that termination alone does not

1. **`Consuming` / `Monotone` / `Pure`** — semantic predicates saying what a
   parser actually does to the cursor, plus proofs that every primitive
   satisfies the one its `Bool` index claims. This is what makes the index
   *sound* rather than a comment: `Parser true` is not merely a promise, it is
   earned. Without it, `many p` could silently stop after one iteration.
2. **Compositionality** — the key result the design rests on: if `p` and `q` are
   honest then so are `bind p f`, `orElse p q`, `map f p`, and `many p`. The
   `bind`/`orElse` lemmas are also the *justification for the index arithmetic*:
   `bind` uses `c₁ || c₂` and one consuming side suffices; `orElse` uses
   `c₁ && c₂` and needs both. Getting either operator wrong would make the index
   unsound, and these two lemmas are exactly what rules that out.
3. **The no-overrun theorem** — no parser can leave the cursor past the end of
   its input. Short, because the invariant lives in `Cursor`'s type.
4. **Progress for `many`** — it never rewinds.
5. **`Yields`** — what a parser does to its *value*: every value it returns
   satisfies a property, composed through the combinators the same way. The
   JSON depth bound (`Rfc8259/Depth.lean`) is built on it.
What each combinator *returns* — its functional specification, the laws a
client proves against instead of unfolding `manyAux` or `bytesAux` — is
`Parse.Laws`, which builds on this file.
-/

namespace Parse
namespace Theory

open Parser

variable {α β : Type} {c₁ c₂ : Bool}

/-! ## The no-overrun theorem

A parser can only ever leave the cursor somewhere legal. This is not proved by
inspecting each combinator; it is true because `Cursor` carries
`hle : pos ≤ input.size` as a **field**, so an out-of-range cursor is not a
value that exists.

The practical reading: **there is no bounds check to forget**, because the
alternative to checking is not "read garbage", it is "fail to compile". Every
byte access in `Parse.Core` goes through `Cursor.curr`, which demands a proof
that there is a byte there. -/

/-- A cursor is always within its input. -/
theorem cursor_in_bounds (c : Cursor) : c.pos ≤ c.input.size := c.hle

/-- **No parser reads beyond its input.** Holds for *every* `Parser`, including
ones written by hand with `Parser.mk`, because the offending cursor is
unconstructible. -/
theorem no_overrun (p : Parser c₁ α) (c : Cursor) {a : α} {rest : Cursor}
    (_h : p.run c = .ok a rest) : rest.pos ≤ rest.input.size :=
  rest.hle

/-! ## `Consuming` — making the index honest -/

/-- `p` genuinely advances the cursor whenever it succeeds. This is the semantic
content of the `true` index. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Consuming (p : Parser c₁ α) : Prop :=
  ∀ (c : Cursor) (a : α) (rest : Cursor), p.run c = .ok a rest → c.pos < rest.pos

/-- `p` never moves the cursor backwards. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Monotone (p : Parser c₁ α) : Prop :=
  ∀ (c : Cursor) (a : α) (rest : Cursor), p.run c = .ok a rest → c.pos ≤ rest.pos

/-- `p` returns a cursor into the **same** input it was handed.

This is not free, and the fact that it is not is worth stating. A `Parser` is
any function `Cursor → Result α`, so a hand-written one *can* return a cursor
into a different byte array — advancing `pos` while making `remaining` larger,
which would defeat `many`'s termination measure. It does not actually happen:
`manyAux` carries a runtime `if hlt` guard, so `many` stays total even then, and
every combinator in `Parse.Core` preserves the input because the only way any of
them produces a cursor is `Cursor.next` (see `Cursor.next_input`). But the
*type* does not enforce it, so the theorems below take it as a hypothesis rather
than pretending. Closing this properly means making `Parser` a function
`(c : Cursor) → Result' c.input`, indexing the result by the input — a real
improvement, and a gap the README's honest wall lists. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Preserves (p : Parser c₁ α) : Prop :=
  ∀ (c : Cursor) (a : α) (rest : Cursor), p.run c = .ok a rest → rest.input = c.input

/-- `p` never touches the cursor at all. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Pure (p : Parser c₁ α) : Prop :=
  ∀ (c : Cursor) (a : α) (rest : Cursor), p.run c = .ok a rest → rest = c

theorem Consuming.monotone {p : Parser c₁ α} (h : Consuming p) : Monotone p :=
  fun c a rest hr => Nat.le_of_lt (h c a rest hr)

theorem Pure.monotone {p : Parser c₁ α} (h : Pure p) : Monotone p := by
  intro c a rest hr
  rw [h c a rest hr]
  exact Nat.le_refl _

/-! ### The primitives are honest -/

theorem satisfy_consuming (pred : UInt8 → Bool) (e : String) :
    Consuming (satisfy pred e) := by
  intro c a rest h
  simp only [satisfy] at h
  split at h
  · next hn =>
    split at h
    · injection h with _ h2; subst h2; simp [Cursor.next]
    · simp at h
  · simp at h

theorem anyByte_consuming : Consuming anyByte := satisfy_consuming _ _

theorem byte_consuming (b : UInt8) : Consuming (byte b) := satisfy_consuming _ _

theorem pure_pure (a : α) : Pure (Parser.pure a) := by
  intro c x rest h
  simp only [Parser.pure] at h
  injection h with _ h2
  exact h2.symm

/-- `fail` is vacuously consuming: it never succeeds, so the implication is
never triggered. This is why `fail`'s index may be polymorphic. -/
theorem fail_consuming (e : String) : Consuming (fail e : Parser c₁ α) := by
  intro c a rest h
  unfold fail at h
  simp only at h
  exact absurd h (by simp)

theorem eof_pure : Pure eof := by
  intro c x rest h
  simp only [eof] at h
  split at h
  · simp at h
  · injection h with _ h2; exact h2.symm

theorem peek_pure : Pure peek := by
  intro c x rest h
  simp only [peek] at h
  injection h with _ h2
  exact h2.symm

theorem position_pure : Pure position := by
  intro c x rest h
  simp only [position] at h
  injection h with _ h2
  exact h2.symm

/-! ### Consumption composes

The compositional results the whole design rests on. Read them as a
justification of `Parse.Core`'s index arithmetic:

* `bind` is indexed `c₁ || c₂` — and indeed **one** consuming side suffices
  (`bind_consuming_left`, `bind_consuming_right`).
* `orElse` is indexed `c₁ && c₂` — and indeed **both** branches must consume
  (`orElse_consuming`), because either may be the one that runs. Had `orElse`
  been given `||`, `many (byte 0x61 <||> pure 0)` would typecheck and then stop
  after one item on any input — a silent wrong answer rather than a hang. -/

/-- `bind` is consuming if the **first** parser is. -/
theorem bind_consuming_left {p : Parser c₁ α} {f : α → Parser c₂ β}
    (hp : Consuming p) (hf : ∀ a, Monotone (f a)) : Consuming (bind p f) := by
  intro c b rest h
  unfold Parser.bind at h
  simp only at h
  split at h
  · next a mid heq =>
    have h1 : c.pos < mid.pos := hp c a mid heq
    have h2 : mid.pos ≤ rest.pos := hf a mid b rest h
    omega
  · simp at h

/-- `bind` is consuming if the **second** parser is. -/
theorem bind_consuming_right {p : Parser c₁ α} {f : α → Parser c₂ β}
    (hp : Monotone p) (hf : ∀ a, Consuming (f a)) : Consuming (bind p f) := by
  intro c b rest h
  unfold Parser.bind at h
  simp only at h
  split at h
  · next a mid heq =>
    have h1 : c.pos ≤ mid.pos := hp c a mid heq
    have h2 : mid.pos < rest.pos := hf a mid b rest h
    omega
  · simp at h

theorem bind_monotone {p : Parser c₁ α} {f : α → Parser c₂ β}
    (hp : Monotone p) (hf : ∀ a, Monotone (f a)) : Monotone (bind p f) := by
  intro c b rest h
  unfold Parser.bind at h
  simp only at h
  split at h
  · next a mid heq =>
    have h1 : c.pos ≤ mid.pos := hp c a mid heq
    have h2 : mid.pos ≤ rest.pos := hf a mid b rest h
    omega
  · simp at h

theorem map_consuming {p : Parser c₁ α} (f : α → β) (hp : Consuming p) :
    Consuming (map f p) := by
  intro c b rest h
  simp only [map] at h
  split at h
  · next a mid heq => injection h with _ h2; subst h2; exact hp c a mid heq
  · simp at h

theorem map_monotone {p : Parser c₁ α} (f : α → β) (hp : Monotone p) :
    Monotone (map f p) := by
  intro c b rest h
  simp only [map] at h
  split at h
  · next a mid heq => injection h with _ h2; subst h2; exact hp c a mid heq
  · simp at h

theorem map_pure {p : Parser c₁ α} (f : α → β) (hp : Pure p) : Pure (map f p) := by
  intro c b rest h
  simp only [map] at h
  split at h
  · next a mid heq => injection h with _ h2; subst h2; exact hp c a mid heq
  · simp at h

/-- `capture` earns the index of the parser it wraps: it moves the cursor
exactly as `p` does. -/
theorem capture_consuming {p : Parser c₁ α} (hp : Consuming p) : Consuming (capture p) := by
  intro c b rest h
  simp only [capture] at h
  split at h
  · next a mid heq => injection h with _ h2; subst h2; exact hp c a mid heq
  · simp at h

theorem capture_monotone {p : Parser c₁ α} (hp : Monotone p) : Monotone (capture p) := by
  intro c b rest h
  simp only [capture] at h
  split at h
  · next a mid heq => injection h with _ h2; subst h2; exact hp c a mid heq
  · simp at h

/-- **`orElse` is consuming only if both branches are.** The justification for
the `&&` in `Parse.Core`'s index. -/
theorem orElse_consuming {p : Parser c₁ α} {q : Parser c₂ α}
    (hp : Consuming p) (hq : Consuming q) : Consuming (orElse p q) := by
  intro c a rest h
  simp only [orElse] at h
  split at h
  · next v mid heq => injection h with h1 h2; subst h1; subst h2; exact hp c v mid heq
  · split at h
    · next v mid heq => injection h with h1 h2; subst h1; subst h2; exact hq c v mid heq
    · simp at h

theorem orElse_monotone {p : Parser c₁ α} {q : Parser c₂ α}
    (hp : Monotone p) (hq : Monotone q) : Monotone (orElse p q) := by
  intro c a rest h
  simp only [orElse] at h
  split at h
  · next v mid heq => injection h with h1 h2; subst h1; subst h2; exact hp c v mid heq
  · split at h
    · next v mid heq => injection h with h1 h2; subst h1; subst h2; exact hq c v mid heq
    · simp at h

theorem seqRight_consuming_left {p : Parser c₁ α} {q : Parser c₂ β}
    (hp : Consuming p) (hq : Monotone q) : Consuming (seqRight p q) :=
  bind_consuming_left hp (fun _ => hq)

theorem seqRight_consuming_right {p : Parser c₁ α} {q : Parser c₂ β}
    (hp : Monotone p) (hq : Consuming q) : Consuming (seqRight p q) :=
  bind_consuming_right hp (fun _ => hq)

theorem seqLeft_consuming_left {p : Parser c₁ α} {q : Parser c₂ β}
    (hp : Consuming p) (hq : Monotone q) : Consuming (seqLeft p q) :=
  bind_consuming_left hp (fun _ => map_monotone _ hq)

theorem seqRight_monotone {p : Parser c₁ α} {q : Parser c₂ β}
    (hp : Monotone p) (hq : Monotone q) : Monotone (seqRight p q) :=
  bind_monotone hp (fun _ => hq)

/-! ### Error decoration preserves everything -/

theorem label_consuming {p : Parser c₁ α} (s : String) (hp : Consuming p) :
    Consuming (label p s) := by
  intro c a rest h
  simp only [label] at h
  split at h
  · next v mid heq => injection h with h1 h2; subst h1; subst h2; exact hp c v mid heq
  · simp at h

theorem inContext_consuming {p : Parser c₁ α} (s : String) (hp : Consuming p) :
    Consuming (inContext p s) := by
  intro c a rest h
  simp only [inContext] at h
  split at h
  · next v mid heq => injection h with h1 h2; subst h1; subst h2; exact hp c v mid heq
  · simp at h

/-! ### Lookahead is Pure — which is why it is typed `Parser false`

Typing `lookahead` as `Parser true` would be **unsound**: it restores the cursor,
so it consumes nothing, and `many (lookahead p)` would be a genuine infinite
loop. This theorem is the reason for the type. -/

theorem lookahead_pure (p : Parser c₁ α) : Pure (lookahead p) := by
  intro c a rest h
  simp only [lookahead] at h
  split at h
  · injection h with _ h2; exact h2.symm
  · simp at h

theorem notFollowedBy_pure (p : Parser c₁ α) (s : String) : Pure (notFollowedBy p s) := by
  intro c a rest h
  simp only [notFollowedBy] at h
  split at h
  · simp at h
  · injection h with _ h2; exact h2.symm

/-- `optional` is `Pure` only when its argument is; in general it is
`Monotone`. This is why `optional` is typed `Parser false`: the `none` branch
consumes nothing, so `many (optional p)` must not typecheck — and it does not. -/
theorem optional_monotone {p : Parser c₁ α} (hp : Monotone p) : Monotone (optional p) := by
  intro c a rest h
  unfold Parser.optional at h
  simp only at h
  split at h
  · next x mid heq => injection h with h1 h2; subst h2; exact hp c x mid heq
  · injection h with h1 h2; subst h2; exact Nat.le_refl _

/-! ## `takeWhile` / `takeWhile1` -/

/-- The `takeWhile` worker never rewinds. -/
private theorem takeWhileAux_monotone (pred : UInt8 → Bool) (acc : ByteArray) (c : Cursor) :
    c.pos ≤ (takeWhileAux pred acc c).2.pos := by
  unfold takeWhileAux
  split
  · next h =>
    split
    · have ih := takeWhileAux_monotone pred (acc.push (c.curr h)) (c.next h)
      rw [Cursor.next_pos] at ih
      omega
    · simp
  · simp
  termination_by c.remaining
  decreasing_by
    next h _ => exact Cursor.next_remaining_lt c h

/-- `takeWhile` never leaves the input it was given. -/
private theorem takeWhileAux_input (pred : UInt8 → Bool) (acc : ByteArray) (c : Cursor) :
    (takeWhileAux pred acc c).2.input = c.input := by
  unfold takeWhileAux
  split
  · next h =>
    split
    · have ih := takeWhileAux_input pred (acc.push (c.curr h)) (c.next h)
      rw [Cursor.next_input] at ih
      exact ih
    · simp
  · simp
  termination_by c.remaining
  decreasing_by
    next h _ => exact Cursor.next_remaining_lt c h

theorem takeWhile_monotone (pred : UInt8 → Bool) : Monotone (takeWhile pred) := by
  intro c a rest h
  simp only [takeWhile] at h
  injection h with _ h2
  subst h2
  exact takeWhileAux_monotone pred ByteArray.empty c

/-- `takeWhile1` consumes: it demands one matching byte before looping. -/
theorem takeWhile1_consuming (pred : UInt8 → Bool) (e : String) :
    Consuming (takeWhile1 pred e) := by
  intro c a rest h
  simp only [takeWhile1] at h
  split at h
  · next hn =>
    split at h
    · injection h with _ h2
      subst h2
      have hm := takeWhileAux_monotone pred (ByteArray.empty.push (c.curr hn)) (c.next hn)
      rw [Cursor.next_pos] at hm
      omega
    · simp at h
  · simp at h

/-! ## `many` — termination and progress

Termination is already established: `Parser.manyAux` carries
`termination_by c.remaining` and the kernel accepted it, so `many p` is a total
function for **every** `p : Parser true α` and **every** input. No fuel, no step
budget, no input that hangs.

What is left worth proving is **progress** — that `many` does not rewind — and
that its result is a genuine fixpoint: it stops only where `p` actually fails.
Note `manyAux_monotone` needs the `Consuming` hypothesis, which is precisely
why `Consuming` exists: the runtime `if hlt` guard in `manyAux` keeps it total
*unconditionally*, but only the semantic hypothesis tells you the loop went as
far as it should have. -/

/-- `manyAux` never moves the cursor backwards. -/
private theorem manyAux_monotone (p : Parser true α) (hp : Monotone p) (acc : Array α) (c : Cursor) :
    c.pos ≤ (manyAux p acc c).2.pos := by
  unfold manyAux
  split
  · simp
  · next a rest heq =>
    have hle : c.pos ≤ rest.pos := hp c a rest heq
    split
    · next hlt =>
      have ih := manyAux_monotone p hp (acc.push a) rest
      omega
    · simp; omega
  termination_by c.remaining
  decreasing_by next hlt => exact hlt

theorem many_monotone (p : Parser true α) (hp : Monotone p) : Monotone (many p) := by
  intro c a rest h
  simp only [many] at h
  injection h with _ h2
  subst h2
  exact manyAux_monotone p hp #[] c

/-- **`many` stops exactly where `p` fails.** The fixpoint property: after
`many p`, running `p` again on the returned cursor must fail — otherwise `many`
gave up early and quietly returned a short list. That is a *correctness* bug
that termination alone would never catch, and it is the reason the `Consuming`
index has to be sound rather than merely declared. -/
private theorem manyAux_exhaustive (p : Parser true α) (hp : Consuming p) (hpre : Preserves p)
    (acc : Array α) (c : Cursor) :
    ∀ (a : α) (rest : Cursor), p.run (manyAux p acc c).2 = .ok a rest → False := by
  unfold manyAux
  split
  · next heq =>
    intro a rest hr
    simp only at hr
    rw [heq] at hr
    simp at hr
  · next a' rest' heq =>
    split
    · next hlt => exact manyAux_exhaustive p hp hpre (acc.push a') rest'
    · next hnlt =>
      -- Unreachable: `hp` says `p` advanced and `hpre` says it stayed in the
      -- same input, so the measure really did decrease. The `if hlt` guard in
      -- `manyAux` therefore never fires for an honest parser — it exists only
      -- so that `manyAux` is total *unconditionally*, without needing `hp`.
      exact absurd
        (measure_decreases p hp c a' rest' heq (by rw [hpre c a' rest' heq]))
        hnlt
  termination_by c.remaining
  decreasing_by next hlt => exact hlt
where
  /-- A `Consuming` parser strictly decreases the measure — **provided it does
      not swap the underlying input out from under itself**. That extra
      hypothesis is not decoration: a `Parser` is any function `Cursor → Result`,
      and nothing in the type stops a hand-written one from returning a cursor
      into a *different, longer* byte array, which would advance `pos` while
      *increasing* `remaining`. Every combinator in `Parse.Core` preserves the
      input (they only ever call `Cursor.next`, and `Cursor.next_input` says so),
      but that is a property of those definitions, not of the type — see the
      `Preserves` gap in the README's honest wall. -/
  measure_decreases (p : Parser true α) (hp : Consuming p) (c : Cursor)
      (a : α) (rest : Cursor) (heq : p.run c = .ok a rest)
      (hsame : rest.input.size = c.input.size)
      : rest.remaining < c.remaining := by
    have h1 : c.pos < rest.pos := hp c a rest heq
    have h2 : rest.pos ≤ rest.input.size := rest.hle
    simp only [Cursor.remaining]
    omega

/-! ## `Yields` — a property of every value a parser returns

`Consuming`, `Monotone` and `Pure` say what a parser does to the *cursor*.
`Yields p P` says what it does to the *value*: whatever `p` returns, from any
cursor, satisfies `P`. It is the shape of every "the parser never produces X"
guarantee — a JSON value nested deeper than its budget
(`Rfc8259/Depth.lean`, the first user), a header value holding a CR, a number
past a bound — and it composes through the combinators below, so such a
guarantee is proved once per combinator and once per grammar rule, not by
reading the parser.

It says nothing about *which* inputs succeed: `fail` yields every property.
That is the right reading for a refusal guarantee — a parser that refuses
everything is safe — and whether a parser refuses too much is a completeness
theorem, stated elsewhere (`Rfc8259/Complete.lean`). -/

/-- Every value `p` returns, from any cursor, satisfies `P`. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Yields (p : Parser c₁ α) (P : α → Prop) : Prop :=
  ∀ (c : Cursor) (a : α) (rest : Cursor), p.run c = .ok a rest → P a

theorem Yields.mono {p : Parser c₁ α} {P Q : α → Prop} (h : Yields p P)
    (hPQ : ∀ a, P a → Q a) : Yields p Q :=
  fun c a rest hr => hPQ a (h c a rest hr)

/-- The trivial property: what a sequence step yields when only its successor's
value is kept. -/
theorem yields_true (p : Parser c₁ α) : Yields p (fun _ => True) :=
  fun _ _ _ _ => trivial

theorem yields_pure {a : α} {P : α → Prop} (h : P a) : Yields (Parser.pure a) P := by
  intro c a' rest hr
  simp only [Parser.pure] at hr
  injection hr with h1 _
  exact h1 ▸ h

theorem yields_fail (e : String) (P : α → Prop) : Yields (Parser.fail e : Parser c₁ α) P := by
  intro c a rest hr
  simp [Parser.fail] at hr

/-- `bind`, using what `p` is known to yield. -/
theorem yields_bind {p : Parser c₁ α} {f : α → Parser c₂ β} {Q : α → Prop} {P : β → Prop}
    (hp : Yields p Q) (hf : ∀ a, Q a → Yields (f a) P) : Yields (Parser.bind p f) P := by
  intro c b rest hr
  simp only [Parser.bind] at hr
  split at hr
  · next a r heq => exact hf a (hp c a r heq) _ _ _ hr
  · cases hr

theorem yields_map {p : Parser c₁ α} {f : α → β} {Q : α → Prop} {P : β → Prop}
    (hp : Yields p Q) (hf : ∀ a, Q a → P (f a)) : Yields (Parser.map f p) P := by
  intro c b rest hr
  simp only [Parser.map] at hr
  split at hr
  · next a r heq =>
    injection hr with h1 _
    exact h1 ▸ hf a (hp c a r heq)
  · cases hr

theorem yields_seqRight {p : Parser c₁ α} {q : Parser c₂ β} {P : β → Prop}
    (hq : Yields q P) : Yields (Parser.seqRight p q) P :=
  yields_bind (yields_true p) (fun _ _ => hq)

theorem yields_seqLeft {p : Parser c₁ α} {q : Parser c₂ β} {P : α → Prop}
    (hp : Yields p P) : Yields (Parser.seqLeft p q) P :=
  yields_bind hp (fun _ ha => yields_map (yields_true q) (fun _ _ => ha))

theorem yields_orElse {p : Parser c₁ α} {q : Parser c₂ α} {P : α → Prop}
    (hp : Yields p P) (hq : Yields q P) : Yields (Parser.orElse p q) P := by
  intro c a rest hr
  simp only [Parser.orElse] at hr
  split at hr
  · next a' r heq =>
    injection hr with h1 _
    exact h1 ▸ hp c a' r heq
  · split at hr
    · next a' r heq =>
      injection hr with h1 _
      exact h1 ▸ hq c a' r heq
    · cases hr

theorem yields_label {p : Parser c₁ α} {P : α → Prop} (s : String)
    (hp : Yields p P) : Yields (Parser.label p s) P := by
  intro c a rest hr
  simp only [Parser.label] at hr
  split at hr
  · next a' r heq =>
    injection hr with h1 _
    exact h1 ▸ hp c a' r heq
  · cases hr

theorem yields_weaken {p : Parser true α} {P : α → Prop} (hp : Yields p P) :
    Yields (Parser.weaken p) P := hp

theorem yields_cast {p : Parser c₁ α} {P : α → Prop} (h : c₁ = c₂) (hp : Yields p P) :
    Yields (Parser.cast h p) P := hp

/-- `manyAux` keeps an accumulator all of whose elements satisfy `P`. -/
private theorem manyAux_yields {p : Parser true α} {P : α → Prop} (hp : Yields p P)
    (acc : Array α) (c : Cursor) (hacc : ∀ x ∈ acc, P x) :
    ∀ x ∈ (manyAux p acc c).1, P x := by
  unfold manyAux
  split
  · exact hacc
  · next a rest heq =>
    have hpush : ∀ x ∈ acc.push a, P x := by
      intro x hx
      rcases Array.mem_push.mp hx with hx | rfl
      · exact hacc x hx
      · exact hp c x rest heq
    split
    · exact manyAux_yields hp (acc.push a) rest hpush
    · exact hpush
  termination_by c.remaining
  decreasing_by next hlt => exact hlt

/-- **Every element `many p` collects is one `p` returned**, so it satisfies
whatever `p` yields. -/
theorem yields_many {p : Parser true α} {P : α → Prop} (hp : Yields p P) :
    Yields (Parser.many p) (fun arr => ∀ x ∈ arr, P x) := by
  intro c arr rest hr
  simp only [Parser.many] at hr
  injection hr with h1 _
  subst h1
  exact manyAux_yields hp #[] c (by simp)

/-- **A complete parse returns only what the parser yields** — the bridge from
a `Yields` fact about a grammar rule to the entry point a caller runs. -/
theorem parseComplete_yields {p : Parser c₁ α} {P : α → Prop} (hp : Yields p P)
    {b : ByteArray} {a : α} (h : parseComplete p b = .ok a) : P a := by
  unfold parseComplete runOn at h
  split at h
  · next v rest heq =>
    split at h
    · injection h with h1
      exact h1 ▸ hp _ v rest heq
    · cases h
  · cases h

theorem parseCompleteStr_yields {p : Parser c₁ α} {P : α → Prop} (hp : Yields p P)
    {s : String} {a : α} (h : parseCompleteStr p s = .ok a) : P a :=
  parseComplete_yields hp h

/-! ## Round-trip: the general statement

A round-trip law says `parse ∘ serialize = id`. Stated once, generically, so
each concrete parser can instantiate it rather than re-inventing the phrasing —
and, more importantly, so that the *converse* has a name to be denied.

Which direction holds is the crux of the query-string bug that motivated this
library (`?%6Fwner=x` decoding to key `owner` but not matching it on re-encode).
See `RoundTrip` and `NotSurjective` below. -/

/-- `parse ∘ serialize = id` for a serializer `ser` and parser `p`. This is the
direction that **should** hold, and the one worth proving for every codec.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def RoundTrip (ser : α → ByteArray) (p : Parser c₁ α) : Prop :=
  ∀ a : α, parseComplete p (ser a) = .ok a

/-- `serialize ∘ parse = id`. This direction usually **fails** — whitespace,
ordering, case of hex digits, and any canonicalization break it. Naming it makes
the honest denial statable rather than merely mentioned in prose. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def RoundTripInverse (ser : α → ByteArray) (p : Parser c₁ α) : Prop :=
  ∀ (b : ByteArray) (a : α), parseComplete p b = .ok a → ser a = b

/-- Injectivity of a serializer. Follows from `RoundTrip`: if two values
serialize to the same bytes, parsing those bytes gives both, and parsing is a
function. This is the general form of the cookie quote-collision property —
`sid="abc"` and `sid=abc` must not both yield `abc`. -/
theorem RoundTrip.injective {ser : α → ByteArray} {p : Parser c₁ α}
    (h : RoundTrip ser p) : Function.Injective ser := by
  intro a b hab
  have ha := h a
  have hb := h b
  rw [hab] at ha
  rw [ha] at hb
  injection hb with hb'

/-! ## Axioms

The axiom audit computes each declaration's axioms from the bodies (README.md,
"Axioms"). There are no `#print axioms` lines here because this file is a
`module`: inside one they read Lean's exported axiom summary, a cache that has
been observed to under-report. -/

end Theory
end Parse
