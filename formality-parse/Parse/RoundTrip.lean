-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
-- The package's own theory sees its own implementation: `Parse.Core`'s
-- procedures are not exposed (NOTES.md, "What is exposed, and why").
import all Parse.Core
-- Proofs here reduce core String/ByteArray bodies, which modules do not export:
-- visible to this file only.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString

public section

/-!
# Round-trip laws for parsers: `Runs` and `RunsUpTo`

The vocabulary in which this package's round-trip theorems are stated — "the
parser reads back what the printer wrote" — and the laws that let such a
statement be proved one combinator at a time. It is about **parsers, not
values or grammars**: it imports `Parse.Core` and nothing else, so every RFC
module that proves its printer and parser agree (formality-rfc8259's JSON,
`Rfc9112`'s HTTP/1.1 heads and chunked bodies) states it in the same
terms, and none of them reaches another's grammar to do so.

Moved here from `Parse.Rfc.Rfc8259.RoundTrip` on 2026-11-12 (FP-wm6mdjn5),
where it was written for the JSON round trip and from where `Parse.Rfc9112`
had been borrowing it: `Rfc9112/Request.lean` recorded that these laws,
"despite their home, are about the combinators and not about JSON". The
declarations kept their names and moved from `Parse.Rfc8259` to `Parse`, so an
old qualified name (`Parse.Rfc8259.runs_bind`) is an unknown identifier rather
than a silent re-resolution. The greedy-parser half, `RunsBefore`, is
`Parse.RoundTrip.Greedy`.

## Three predicates, and why one is not enough

The single most useful thing this development learned is that **`Runs` alone
cannot state a round-trip law for a real parser**, and that the repair is not
one predicate but three, each fitting a different class of parser. They were
found by trying the simple thing and watching it be false.

| Predicate | Says | For |
|---|---|---|
| `Runs p bs v` | from *any* cursor seeing `bs`, `p` consumes exactly `bs` and yields `v` | suffix-*insensitive* parsers: literals, `bytes1`, `satisfy`, JSON's `jsonString` |
| `RunsUpTo p bs v term` | the same, from a cursor seeing `bs ++ term` | parsers with a *known* terminator: `many` inside `jsonString`, which stops at `"` |
| `RunsBefore p bs v bad` | the same, provided the byte after `bs` is absent or rejected by `bad` | *greedy* parsers: anything over `takeWhile` (`Parse.RoundTrip.Greedy`) |

`Runs` is the strongest and the one to reach for first. It fails for exactly two
reasons, both real:

* **`many` is suffix-sensitive.** Whether `many p` stops after `bs` depends
  entirely on what follows. `many stringChar` over `abc` followed by `"` reads
  three characters; over `abc` followed by `d` it reads four. No suffix-free
  statement about `many` is true. The naive repair — folding the terminator into
  what is consumed — is *wrong*, because the terminator belongs to the enclosing
  parser: `jsonString`'s closing `"` is consumed by the `bytes1` after the
  `many`, not by the `many`. Hence a separate parameter, and
  `runsUpTo_bind_terminator`, which discharges the obligation against the very
  parser that consumes it.
* **`takeWhile` is greedy.** Its output is a function of the input *and* its
  suffix. JSON's `number.run` over `"123"` returns `⟨123,0⟩`, while
  `printNumber ⟨12,0⟩` is `"12"` — three bytes to refute `Runs number`.
  `Parse.RoundTrip.Greedy` carries this one, with a *predicate* rather than a
  terminator byte, because an array element needs "not `,` `]` `}` or
  whitespace" — a set, which composes without a case split.

Both collapse at the top level: a whole-document parse requires end of input,
so there is no following byte, and `RunsBefore`'s `= some x → …` phrasing makes
that the vacuous case for free (`parse_of_runsBefore` in
`Rfc8259/Integer.lean`). That is why the side conditions are phrased with
`getElem?` and an implication rather than with a byte.

**The generalisable claim:** a round-trip law for a maximal-munch parser cannot
be stated without saying something about the suffix. It was discovered by
writing the obvious statement and finding a counterexample, not by foresight.

## Proving rather than evaluating

`Parse.Core`'s recursive helpers are well-founded, hence `@[irreducible]` to the
elaborator: plain `decide` cannot run the parser. The kernel can
(`decide +kernel`; `Rfc8259/KernelChecked.lean` explains why), but evaluation
only ever settles one input.

Nothing here evaluates. `Runs` and its relatives reason about `p.run c`
**symbolically**, through the combinator laws (`runs_bind`, `runs_orElse_*`,
`runs_many`, …), and the only place `bytesAux` is unfolded at all is
`bytesAux_run_of_sees`, which does its own induction on `lit.size - i`. That is
what lets the statements quantify over inputs.

## `Sees`: the input begins with these bytes

The relation this whole development is phrased in terms of. Stated with
`getElem?` rather than `getElem` deliberately: a proof-carrying index makes the
motive of a `rw` ill-typed the moment the index expression has to be normalised,
which it does at every recursive step. `getElem?` is proof-free and the rewrites
go through.
-/

namespace Parse

open Parse.Parser


/-- `Sees c bs` — the cursor's remaining input begins with `bs`. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Sees (c : Cursor) (bs : ByteArray) : Prop :=
  ∀ k, k < bs.size → c.input[c.pos + k]? = bs[k]?

/-- **The literal-matching lemma.** `bytesAux` succeeds from index `i` whenever
the cursor's input carries the rest of the literal.

This is the base case of every terminal parser in the module: `true`, `false`,
`null`, `[`, `]`, `{`, `}`, `,`, `:` and the string delimiters all reduce to
`bytes1`, which is `bytesAux` at index 0.

The induction is on `lit.size - i` rather than on the cursor, matching
`bytesAux`'s own `termination_by`. -/
private theorem bytesAux_of_sees (lit : ByteArray) :
    ∀ (i : Nat) (c : Cursor),
      (∀ k, i ≤ k → k < lit.size → c.input[c.pos + (k - i)]? = lit[k]?) →
      ∃ rest, bytesAux lit i c = .ok () rest := by
  intro i
  induction hd : (lit.size - i) generalizing i with
  | zero => intro c _; exact ⟨c, by rw [bytesAux]; rw [dite_eq_right (by omega)]⟩
  | succ n ih =>
    intro c hsee
    have hi : i < lit.size := by omega
    have h0 := hsee i (Nat.le_refl i) hi
    simp only [Nat.sub_self, Nat.add_zero] at h0
    have hlt : c.pos < c.input.size := by
      rcases Nat.lt_or_ge c.pos c.input.size with h | h
      · exact h
      · rw [show c.input[c.pos]? = none by simp [Nat.not_lt.mpr h],
            show lit[i]? = some lit[i] by simp [hi]] at h0
        simp at h0
    have hnext : c.hasNext = true := by rw [Cursor.hasNext_iff]; exact hlt
    have heq : c.curr hnext = lit[i] := by
      rw [show c.input[c.pos]? = some c.input[c.pos] by simp [hlt],
          show lit[i]? = some lit[i] by simp [hi]] at h0
      rw [Cursor.curr]; exact Option.some.inj h0
    rw [bytesAux, dite_eq_left hi, dite_eq_left hnext, ite_eq_left heq]
    refine ih (i+1) (by omega) (c.next hnext) ?_
    intro k hik hk
    have := hsee k (by omega) hk
    have hidx : (c.next hnext).pos + (k - (i+1)) = c.pos + (k - i) := by
      simp only [Cursor.next]; omega
    rw [hidx]
    simpa [Cursor.next] using this

/-- The form the parser combinators actually present: `bytes1`/`bytes` start at
index 0, so `Sees` is exactly the hypothesis they need. -/
private theorem bytesAux_of_Sees {lit : ByteArray} {c : Cursor} (h : Sees c lit) :
    ∃ rest, bytesAux lit 0 c = .ok () rest :=
  bytesAux_of_sees lit 0 c (fun k _ hk => by simpa using h k hk)

/-! ## Appends: what the printer's output looks like to a cursor

The round-trip hypothesis gives a printed string; the cursor is positioned at
the front of that string followed by whatever the enclosing context adds. These
two lemmas turn that into `Sees`. -/

/-- `getElem?` on the left of an append. Core states the proof-carrying
`getElem_append_left` but not this form, which is the one that survives a
rewrite under a motive. -/
theorem ba_getElem?_append_left (a b : ByteArray) (k : Nat) (hk : k < a.size) :
    (a ++ b)[k]? = a[k]? := by
  have h1 : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [show (a ++ b)[k]? = some (a ++ b)[k] by simp,
      show a[k]? = some a[k] by simp [hk]]
  rw [ByteArray.getElem_append_left hk]

/-- A cursor at the start of `pre ++ post` sees `pre`. -/
theorem sees_of_append (pre post : ByteArray) :
    Sees (Cursor.ofByteArray (pre ++ post)) pre := by
  intro k hk
  simp [Cursor.ofByteArray]
  exact ba_getElem?_append_left pre post k hk

/-- `bytes1` succeeds wherever the cursor sees its literal. -/
theorem bytes1_of_sees {lit : ByteArray} {h : 0 < lit.size} {c : Cursor}
    (hs : Sees c lit) : ∃ r, (Parser.bytes1 lit h).run c = .ok () r :=
  bytesAux_of_Sees hs

/-- The negative counterpart: `bytesAux` fails when the first byte differs.
Needed because `literal` is an `orElse` chain — proving the `null` branch is
reached means proving the `true` and `false` branches are not. -/
private theorem bytesAux_ne (lit : ByteArray) (c : Cursor) (hi : 0 < lit.size)
    (hn : c.hasNext = true) (hne : c.curr hn ≠ lit[0]) :
    ∃ e, bytesAux lit 0 c = .err e := by
  rw [bytesAux, dite_eq_left hi, dite_eq_left hn, ite_eq_right hne]
  exact ⟨_, rfl⟩

/-! ## The literals round-trip, over every suffix

The first fully general case: not "`null` parses to `Json.null`" for one input,
but for the printed form followed by *any* bytes at all. That quantification is
the whole point — it is what an array element needs, since it is followed by
`,` or `]` rather than by end of input. -/

/-- The first byte of a cursor over `lit ++ rest`, when `lit` is nonempty. -/
theorem curr_of_append (lit rest : ByteArray) (h : 0 < lit.size)
    (hn : (Cursor.ofByteArray (lit ++ rest)).hasNext = true) :
    (Cursor.ofByteArray (lit ++ rest)).curr hn = lit[0] := by
  rw [Cursor.curr]
  simp only [Cursor.ofByteArray]
  exact ByteArray.getElem_append_left h

/-! ## `Runs`: the composable round-trip statement

The literal lemmas above are stated for a cursor at position 0 of a
specifically-shaped input. That does not compose: an array element sits at a
nonzero offset inside a larger buffer, and the enclosing proof would then have
to rebuild the `Cursor.ofByteArray` shape, which it cannot.

`Runs p bs v` is the form that does compose. It says: **from any cursor whose
remaining input begins with `bs`, `p` succeeds, returns `v`, and advances
exactly `bs.size` bytes, staying in the same input.** Nothing is said about what
follows `bs`, which is exactly the quantification an element parser needs, and
the exact advance is what lets one `Runs` be chained onto the next.

The "exact advance" half is not decoration. Without it `bind` cannot compose:
the second parser has to be told *where* it starts, and "somewhere at or after
`c.pos`" is not enough to conclude it sees its own bytes. -/

/-- Advance a cursor by `n` bytes within the same input, given the bound.
`@[expose]`d: specification vocabulary — the cursor every `Runs` statement
names; its body is its meaning. -/
@[expose] def advCur (c : Cursor) (n : Nat) (h : c.pos + n ≤ c.input.size) : Cursor :=
  ⟨c.input, c.pos + n, h⟩

@[simp] theorem advCur_pos (c : Cursor) (n) (h) : (advCur c n h).pos = c.pos + n := rfl
@[simp] theorem advCur_input (c : Cursor) (n) (h) : (advCur c n h).input = c.input := rfl

/-- **Cursor extensionality.** Two cursors are equal when input and position
are; the `hle` field is a `Prop` and so is proof-irrelevant.

This is the workhorse that keeps the proof-carrying-index trap at bay. Every
place where two `advCur`s must be identified, the offsets are compared as plain
`Nat`s and this discharges the rest — no `rw` under a dependent motive, which is
what fails (see the module header). -/
theorem cursor_ext {c d : Cursor} (hi : c.input = d.input) (hp : c.pos = d.pos) : c = d := by
  cases c; cases d; cases hi; cases hp; rfl

/-- Advancing by zero is the identity. Needed wherever a `pure` or a failed
`optional` consumes nothing. -/
theorem advCur_zero (c : Cursor) (h : c.pos + 0 ≤ c.input.size) : advCur c 0 h = c :=
  cursor_ext rfl (by simp only [advCur_pos, Nat.add_zero])

/-- Two `advCur`s of the same cursor agree when the offsets do. -/
theorem advCur_congr {c : Cursor} {m n : Nat} {hm hn} (h : m = n) :
    advCur c m hm = advCur c n hn :=
  cursor_ext rfl (by simp only [advCur_pos, h])

/-- Two successive advances are one. -/
theorem advCur_advCur (c : Cursor) (m n : Nat) (hm) (hmn) (h) :
    advCur (advCur c m hm) n hmn = advCur c (m + n) h :=
  cursor_ext rfl (by simp only [advCur_pos]; omega)

/-- `Runs p bs v` — `p` consumes exactly `bs` and yields `v`, from anywhere.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Runs {α : Type} {b : Bool} (p : Parser b α) (bs : ByteArray) (v : α) : Prop :=
  ∀ (c : Cursor) (_ : Sees c bs) (h : c.pos + bs.size ≤ c.input.size),
    p.run c = .ok v (advCur c bs.size h)

/-! ### The `Sees` algebra

Splitting an append is the only structural fact `Runs` composition needs. -/

/-- Seeing `a ++ b` implies seeing `a`. -/
theorem sees_prefix {c : Cursor} {a b : ByteArray} (h : Sees c (a ++ b)) : Sees c a := by
  intro k hk
  have h1 : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [h k h1, ba_getElem?_append_left a b k hk]

/-- After advancing past `a`, the cursor sees `b`. -/
theorem sees_suffix {c : Cursor} {a b : ByteArray} (h : Sees c (a ++ b))
    (hb : c.pos + (a ++ b).size ≤ c.input.size) :
    Sees (advCur c a.size (by rw [ByteArray.size_append] at hb; omega)) b := by
  intro k hk
  have h1 : a.size + k < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have hh := h (a.size + k) h1
  simp only [advCur]
  rw [show c.pos + a.size + k = c.pos + (a.size + k) by omega, hh]
  rw [show (a ++ b)[a.size + k]? = some (a ++ b)[a.size + k] by simp,
      show b[k]? = some b[k] by simp]
  rw [ByteArray.getElem_append_right (by omega)]
  simp

/-- `Sees` transfers along equality of the byte string. -/
theorem sees_congr {c : Cursor} {a b : ByteArray} (h : a = b) (hs : Sees c a) : Sees c b := by
  subst h; exact hs

/-! ### `bytesAux`, with the resulting cursor pinned down

`bytesAux_of_sees` says the literal matches; this says *where it stops*. The
strengthening is what makes literal matching usable inside a `bind`. -/

/-- `bytesAux` from index `i` lands exactly `lit.size - i` bytes further on. -/
private theorem bytesAux_run_of_sees (lit : ByteArray) :
    ∀ (i : Nat) (c : Cursor),
      (∀ k, i ≤ k → k < lit.size → c.input[c.pos + (k - i)]? = lit[k]?) →
      ∀ (h : c.pos + (lit.size - i) ≤ c.input.size),
        bytesAux lit i c = .ok () (advCur c (lit.size - i) h) := by
  intro i
  induction hd : (lit.size - i) generalizing i with
  | zero =>
    intro c _ h
    rw [bytesAux, dite_eq_right (by omega)]
    simp only [advCur, Nat.add_zero]
  | succ n ih =>
    intro c hsee h
    have hi : i < lit.size := by omega
    have h0 := hsee i (Nat.le_refl i) hi
    simp only [Nat.sub_self, Nat.add_zero] at h0
    have hlt : c.pos < c.input.size := by
      rcases Nat.lt_or_ge c.pos c.input.size with hh | hh
      · exact hh
      · rw [show c.input[c.pos]? = none by simp [Nat.not_lt.mpr hh],
            show lit[i]? = some lit[i] by simp [hi]] at h0
        simp at h0
    have hnext : c.hasNext = true := by rw [Cursor.hasNext_iff]; exact hlt
    have heq : c.curr hnext = lit[i] := by
      rw [show c.input[c.pos]? = some c.input[c.pos] by simp [hlt],
          show lit[i]? = some lit[i] by simp [hi]] at h0
      rw [Cursor.curr]; exact Option.some.inj h0
    rw [bytesAux, dite_eq_left hi, dite_eq_left hnext, ite_eq_left heq]
    have hrec := ih (i + 1) (by omega) (c.next hnext) ?_ ?_
    · rw [hrec]
      simp only [advCur, Cursor.next]
      have hpn : c.pos + 1 + n = c.pos + (n + 1) := by omega
      simp only [hpn]
    · intro k hik hk
      have hk2 := hsee k (by omega) hk
      have hidx : (c.next hnext).pos + (k - (i + 1)) = c.pos + (k - i) := by
        simp only [Cursor.next]; omega
      rw [hidx]
      simpa [Cursor.next] using hk2
    · simp only [Cursor.next]
      have hd' : lit.size - i = n + 1 := hd
      omega

/-- **`bytes1` runs its literal.** The base case of every `Runs` proof below. -/
theorem runs_bytes1 (lit : ByteArray) (h0 : 0 < lit.size) :
    Runs (Parser.bytes1 lit h0) lit () := by
  intro c hs hle
  show bytesAux lit 0 c = _
  rw [bytesAux_run_of_sees lit 0 c (fun k _ hk => by simpa using hs k hk) (by simpa using hle)]
  exact congrArg _ (advCur_congr (Nat.sub_zero _))

/-- `bytes` (the possibly-empty form) runs its literal too. -/
theorem runs_bytes (lit : ByteArray) : Runs (Parser.bytes lit) lit () := by
  intro c hs hle
  show bytesAux lit 0 c = _
  rw [bytesAux_run_of_sees lit 0 c (fun k _ hk => by simpa using hs k hk) (by simpa using hle)]
  exact congrArg _ (advCur_congr (Nat.sub_zero _))

/-! ### `Runs` composes

The combinator laws. Each mirrors the corresponding clause of `Parse.Core`, and
together they let a `Runs` proof be assembled the same way the parser is. -/

theorem runs_map {α β : Type} {b : Bool} {p : Parser b α} {bs v} (f : α → β)
    (h : Runs p bs v) : Runs (Parser.map f p) bs (f v) := by
  intro c hs hle
  simp only [Parser.map, h c hs hle]

/-- Bind: the two consumed strings concatenate. -/
theorem runs_bind {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {bs1 bs2 : ByteArray} {v : α} {w : β}
    (hp : Runs p bs1 v) (hf : Runs (f v) bs2 w) :
    Runs (Parser.bind p f) (bs1 ++ bs2) w := by
  intro c hs hle
  rw [ByteArray.size_append] at hle
  have hle1 : c.pos + bs1.size ≤ c.input.size := by omega
  show (match p.run c with
        | .ok a rest => (f a).run rest
        | .err e => .err e) = _
  rw [hp c (sees_prefix hs) hle1]
  have hs2 := sees_suffix hs (by rw [ByteArray.size_append]; omega)
  have hle2 : (advCur c bs1.size hle1).pos + bs2.size ≤ (advCur c bs1.size hle1).input.size := by
    simp only [advCur_pos, advCur_input]; omega
  simp only []
  rw [hf _ hs2 hle2]
  refine congrArg _ ?_
  refine cursor_ext rfl ?_
  simp only [advCur_pos, ByteArray.size_append]
  omega

theorem runs_seqRight {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {bs1 bs2 : ByteArray} {v : α} {w : β}
    (hp : Runs p bs1 v) (hq : Runs q bs2 w) :
    Runs (Parser.seqRight p q) (bs1 ++ bs2) w :=
  runs_bind hp hq

theorem runs_seqLeft {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {bs1 bs2 : ByteArray} {v : α} {w : β}
    (hp : Runs p bs1 v) (hq : Runs q bs2 w) :
    Runs (Parser.seqLeft p q) (bs1 ++ bs2) v :=
  runs_bind hp (runs_map (fun _ => v) hq)

theorem runs_pure {α : Type} (v : α) : Runs (Parser.pure v) ByteArray.empty v := by
  intro c _ hle
  show Result.ok v c = _
  exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos]; rfl))

theorem runs_cast {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {bs v} (h : b1 = b2)
    (hp : Runs p bs v) : Runs (Parser.cast h p) bs v := hp

theorem runs_weaken {α : Type} {p : Parser true α} {bs v} (hp : Runs p bs v) :
    Runs (Parser.weaken p) bs v := hp

theorem runs_label {α : Type} {b : Bool} {p : Parser b α} {bs v} (s : String)
    (hp : Runs p bs v) : Runs (Parser.label p s) bs v := by
  intro c hs hle
  simp only [Parser.label, hp c hs hle]

/-- Choice, left branch: if the first alternative runs, the choice does. -/
theorem runs_orElse_left {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {bs v} (hp : Runs p bs v) : Runs (Parser.orElse p q) bs v := by
  intro c hs hle
  simp only [Parser.orElse, hp c hs hle]

/-- Choice, right branch: needs the left alternative to *fail* at this cursor.
That obligation is the price of `orElse`'s full backtracking, and it is what the
"literal does not match" lemmas below exist to discharge. -/
theorem runs_orElse_right {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {bs v} (hq : Runs q bs v)
    (hp : ∀ c : Cursor, Sees c bs → c.pos + bs.size ≤ c.input.size →
            ∃ e, p.run c = .err e) : Runs (Parser.orElse p q) bs v := by
  intro c hs hle
  obtain ⟨e, he⟩ := hp c hs hle
  simp only [Parser.orElse, he, hq c hs hle]

/-- `optional p` consumes nothing when `p` fails. -/
theorem runs_optional_none {α : Type} {b : Bool} {p : Parser b α}
    (hp : ∀ c : Cursor, ∃ e, p.run c = .err e) :
    Runs (Parser.optional p) ByteArray.empty none := by
  intro c _ hle
  obtain ⟨e, he⟩ := hp c
  show (match p.run c with
        | .ok a rest => Result.ok (some a) rest
        | .err _ => Result.ok none c) = _
  rw [he]
  show Result.ok none c = _
  exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos]; rfl))

/-- `optional p` runs `p` when `p` runs. -/
theorem runs_optional_some {α : Type} {b : Bool} {p : Parser b α} {bs v}
    (hp : Runs p bs v) : Runs (Parser.optional p) bs (some v) := by
  intro c hs hle
  show (match p.run c with
        | .ok a rest => Result.ok (some a) rest
        | .err _ => Result.ok none c) = _
  rw [hp c hs hle]

/-! ### Appending the empty array

`runs_pure` produces `ByteArray.empty`, so every `bind` ending in `pure` leaves
a `bs ++ ByteArray.empty` that has to be normalised away. -/

theorem ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a :=
  ByteArray.append_empty

theorem ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a :=
  ByteArray.empty_append

/-- Transfer a `Runs` along an equality of consumed bytes. -/
theorem runs_congr {α : Type} {b : Bool} {p : Parser b α} {bs bs' : ByteArray} {v}
    (h : bs = bs') (hp : Runs p bs v) : Runs p bs' v := by subst h; exact hp


/-! ## Failure lemmas: what an `orElse` chain needs

`Parser.orElse` backtracks fully, so reaching the `n`th alternative means
proving the first `n-1` **fail** at that cursor. Every such proof bottoms out in
one of two facts: a literal whose first byte differs, or a `satisfy` whose
predicate rejects the byte under the cursor.

Both are stated in terms of `Sees c bs` plus a fact about `bs[0]`, because that
is what the caller has: it knows what the *printer emitted*, not what the cursor
holds.
-/

/-- The byte under a cursor that sees a nonempty `bs`. -/
theorem curr_of_sees {c : Cursor} {bs : ByteArray} (hs : Sees c bs) (h0 : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) :
    ∃ hn : c.hasNext = true, c.curr hn = bs[0] := by
  have hlt : c.pos < c.input.size := by omega
  have hn : c.hasNext = true := by rw [Cursor.hasNext_iff]; exact hlt
  refine ⟨hn, ?_⟩
  have := hs 0 h0
  rw [show c.pos + 0 = c.pos by omega] at this
  rw [show c.input[c.pos]? = some c.input[c.pos] by simp [hlt],
      show bs[0]? = some bs[0] by simp [h0]] at this
  rw [Cursor.curr]
  exact Option.some.inj this

/-- `bytes1` fails when the first byte of what the cursor sees differs from the
first byte of the literal. The negative counterpart of `runs_bytes1`. -/
theorem bytes1_fails {lit : ByteArray} {h0 : 0 < lit.size} {c : Cursor} {bs : ByteArray}
    (hs : Sees c bs) (hb : 0 < bs.size) (hle : c.pos + bs.size ≤ c.input.size)
    (hne : bs[0] ≠ lit[0]) : ∃ e, (Parser.bytes1 lit h0).run c = .err e := by
  obtain ⟨hn, hcur⟩ := curr_of_sees hs hb hle
  have hstep : (Parser.bytes1 lit h0).run c
      = .err { pos := c.pos, expected := s!"byte {lit[0].toNat} of literal" } := by
    show bytesAux lit 0 c = _
    rw [bytesAux, dite_eq_left h0, dite_eq_left hn, ite_eq_right (by rw [hcur]; exact hne)]
  exact ⟨_, hstep⟩

/-- `satisfy` fails when the predicate rejects the byte the cursor sees. -/
theorem satisfy_fails {pred : UInt8 → Bool} {e : String} {c : Cursor} {bs : ByteArray}
    (hs : Sees c bs) (hb : 0 < bs.size) (hle : c.pos + bs.size ≤ c.input.size)
    (hp : pred bs[0] = false) : ∃ er, (Parser.satisfy pred e).run c = .err er := by
  obtain ⟨hn, hcur⟩ := curr_of_sees hs hb hle
  have hstep : (Parser.satisfy pred e).run c = .err { pos := c.pos, expected := e } := by
    show (if h : c.hasNext then
            let b := c.curr h
            if pred b then Result.ok b (c.next h)
            else .err { pos := c.pos, expected := e }
          else .err { pos := c.pos, expected := e ++ " (got end of input)" }) = _
    rw [dite_eq_left hn]
    simp only []
    rw [ite_eq_right (by rw [hcur, hp]; exact Bool.false_ne_true)]
  exact ⟨_, hstep⟩

/-- `satisfy` runs a single accepted byte. -/
theorem runs_satisfy {pred : UInt8 → Bool} {e : String} {b : UInt8} (hp : pred b = true) :
    Runs (Parser.satisfy pred e) (ByteArray.mk #[b]) b := by
  intro c hs hle
  have hb : 0 < (ByteArray.mk #[b]).size := Nat.zero_lt_one
  obtain ⟨hn, hcur⟩ := curr_of_sees hs hb hle
  have hb0 : (ByteArray.mk #[b])[0] = b := rfl
  rw [hb0] at hcur
  show (if h : c.hasNext then
          let x := c.curr h
          if pred x then Result.ok x (c.next h)
          else .err { pos := c.pos, expected := e }
        else .err { pos := c.pos, expected := e ++ " (got end of input)" }) = _
  rw [dite_eq_left hn]
  simp only []
  rw [ite_eq_left (by rw [hcur]; exact hp), hcur]
  exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos, Cursor.next]; rfl))

/-! ### Failure propagates through the combinators

A failing alternative is usually wrapped: `literal`'s branches are
`map _ (bytes1 ...)`, `parseValue`'s are `weaken (map ...)`. These push a
failure out through the wrapper. -/

/-- `map` fails when its parser does. -/
theorem map_fails {α β : Type} {b : Bool} {p : Parser b α} (f : α → β) {c : Cursor}
    (h : ∃ e, p.run c = .err e) : ∃ e, (Parser.map f p).run c = .err e := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by simp only [Parser.map, he]⟩

/-- `bind` fails when its first parser does. -/
theorem bind_fails_left {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    (f : α → Parser b2 β) {c : Cursor} (h : ∃ e, p.run c = .err e) :
    ∃ e, (Parser.bind p f).run c = .err e := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by
    show (match p.run c with
          | .ok a rest => (f a).run rest
          | .err e => Result.err e) = _
    rw [he]⟩

/-- `weaken` and `cast` are the identity on `run`, so failure passes straight
through. -/
theorem weaken_fails {α : Type} {p : Parser true α} {c : Cursor}
    (h : ∃ e, p.run c = .err e) : ∃ e, (Parser.weaken p).run c = .err e := h

theorem cast_fails {α : Type} {b1 b2 : Bool} {p : Parser b1 α} (hb : b1 = b2) {c : Cursor}
    (h : ∃ e, p.run c = .err e) : ∃ e, (Parser.cast hb p).run c = .err e := h

/-- `orElse` fails only when both branches do. -/
theorem orElse_fails {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {c : Cursor} (hp : ∃ e, p.run c = .err e) (hq : ∃ e, q.run c = .err e) :
    ∃ e, (Parser.orElse p q).run c = .err e := by
  obtain ⟨e1, he1⟩ := hp
  obtain ⟨e2, he2⟩ := hq
  exact ⟨if e2.pos ≥ e1.pos then e2 else e1, by simp only [Parser.orElse, he1, he2]⟩

/-- `label` only rewrites the expectation. -/
theorem label_fails {α : Type} {b : Bool} {p : Parser b α} (s : String) {c : Cursor}
    (h : ∃ e, p.run c = .err e) : ∃ e, (Parser.label p s).run c = .err e := by
  obtain ⟨e, he⟩ := h
  exact ⟨{ e with expected := s }, by simp only [Parser.label, he]⟩

/-! ## `many`, and why it needs a terminator

`Runs p bs v` says nothing about what follows `bs`, and for most parsers that is
exactly right. For `many` it is **not right, and cannot be made right**: whether
`many p` stops after `bs` depends entirely on what comes next. `many stringChar`
over `abc` followed by `"` reads three characters; over `abc` followed by `d` it
reads four. No hypothesis-free statement about `many` is true.

So `many` gets its own shape, carrying the obligation explicitly:

```
RunsMany p bss vs  :  from any cursor that sees (concat bss ++ tail) where p
                      fails at the tail, many p consumes exactly concat bss
```

The `p` fails at the tail obligation is discharged by the caller — for
`jsonString` it is `stringChar` failing on `"`, which is `satisfy_fails` plus
`bytes1_fails`.

**This is a genuine finding about the combinator library**, not an artefact of
the proof: `takeWhile`, `takeWhile1`, `many`, `many1`, `skipMany` and `sepBy`
are all suffix-sensitive in the same way, and any round-trip statement about
them has to say so. `Parse.Theory` had no lemma about `many` beyond monotonicity
and the fixpoint property; these are the first.
-/

/-- Concatenate a list of byte arrays. `@[expose]`d: specification vocabulary
(the bytes a list of parts is, in `runsUpTo_many`'s statement). -/
@[expose] def baConcat : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ baConcat bs

@[simp] theorem baConcat_nil : baConcat [] = ByteArray.empty := rfl
@[simp] theorem baConcat_cons (b : ByteArray) (bs : List ByteArray) :
    baConcat (b :: bs) = b ++ baConcat bs := rfl

/-- `Fails p bs` — `p` fails at every cursor that sees `bs`. The negative
counterpart of `Runs`, and the hypothesis `many` needs to know where to stop.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Fails {α : Type} {b : Bool} (p : Parser b α) (bs : ByteArray) : Prop :=
  ∀ (c : Cursor), Sees c bs → c.pos + bs.size ≤ c.input.size → ∃ e, p.run c = .err e

/-- The measure `manyAux` decreases on. Spelled out because the induction below
is on it rather than on the list of parts. -/
theorem runs_advances {α : Type} {p : Parser true α} {bs v} (_h : Runs p bs v)
    {c : Cursor} (_hs : Sees c bs) (hle : c.pos + bs.size ≤ c.input.size) (hpos : 0 < bs.size) :
    (advCur c bs.size hle).remaining < c.remaining := by
  simp only [Cursor.remaining, advCur_pos, advCur_input]
  have := c.hle
  omega

/-- **`many` consumes exactly the concatenation.** By induction on the list of
parts, with the cursor generalised — the hypothesis is that each part is run by
`p` from wherever the previous one left off, and that `p` fails at the tail. -/
private theorem runs_many {α : Type} {p : Parser true α} :
    ∀ (parts : List (ByteArray × α)) (tail : ByteArray),
      (∀ q ∈ parts, Runs p q.1 q.2) →
      (∀ q ∈ parts, 0 < q.1.size) →
      Fails p tail →
      ∀ (acc : Array α) (c : Cursor),
        Sees c (baConcat (parts.map (·.1)) ++ tail) →
        c.pos + (baConcat (parts.map (·.1)) ++ tail).size ≤ c.input.size →
        ∀ (h : c.pos + (baConcat (parts.map (·.1))).size ≤ c.input.size),
          Parser.manyAux p acc c
            = (acc ++ (parts.map (·.2)).toArray,
               advCur c (baConcat (parts.map (·.1))).size h) := by
  intro parts
  induction parts with
  | nil =>
    intro tail _ _ hfail acc c hs hle h
    rw [Parser.manyAux]
    have hst : Sees c tail := by
      simpa [ba_empty_append] using (sees_congr (by simp) hs :
        Sees c tail)
    obtain ⟨e, he⟩ := hfail c hst (by
      simpa [ByteArray.size_append] using hle)
    rw [he]
    refine Prod.ext ?_ ?_
    · simp
    · exact (cursor_ext rfl rfl).symm
  | cons q rest ih =>
    intro tail hruns hpos hfail acc c hs hle h
    have hq : Runs p q.1 q.2 := hruns q (by simp)
    have hqpos : 0 < q.1.size := hpos q (by simp)
    -- Reassociate so the head literal is a visible prefix.
    have hassoc : baConcat ((q :: rest).map (·.1)) ++ tail
        = q.1 ++ (baConcat (rest.map (·.1)) ++ tail) := by
      simp only [List.map_cons, baConcat_cons, ByteArray.append_assoc]
    have hs' : Sees c (q.1 ++ (baConcat (rest.map (·.1)) ++ tail)) := sees_congr hassoc hs
    have hle' : c.pos + (q.1 ++ (baConcat (rest.map (·.1)) ++ tail)).size ≤ c.input.size := by
      rw [← hassoc]; exact hle
    have hleq : c.pos + q.1.size ≤ c.input.size := by
      rw [ByteArray.size_append] at hle'; omega
    rw [Parser.manyAux, hq c (sees_prefix hs') hleq]
    simp only []
    -- The recursive call, from the advanced cursor.
    have hc2 := sees_suffix hs' hle'
    have hlt : (advCur c q.1.size hleq).remaining < c.remaining :=
      runs_advances hq (sees_prefix hs') hleq hqpos
    rw [dite_eq_left hlt]
    have hle2 : (advCur c q.1.size hleq).pos
        + (baConcat (rest.map (·.1)) ++ tail).size ≤ (advCur c q.1.size hleq).input.size := by
      simp only [advCur_pos, advCur_input]
      simp only [ByteArray.size_append] at hle' ⊢
      omega
    have h2 : (advCur c q.1.size hleq).pos + (baConcat (rest.map (·.1))).size
        ≤ (advCur c q.1.size hleq).input.size := by
      simp only [advCur_pos, advCur_input]
      simp only [List.map_cons, baConcat_cons, ByteArray.size_append] at h
      omega
    rw [ih tail (fun x hx => hruns x (by simp [hx])) (fun x hx => hpos x (by simp [hx]))
          hfail (acc.push q.2) _ hc2 hle2 h2]
    refine Prod.ext ?_ ?_
    · simp
    · simp only []
      refine cursor_ext rfl ?_
      simp only [advCur_pos, List.map_cons, baConcat_cons, ByteArray.size_append]
      omega

/-- `many` in `Runs` form. The `Fails` hypothesis is the terminator obligation
made explicit; see the section header for why it cannot be dropped. -/
theorem runs_many' {α : Type} {p : Parser true α} (parts : List (ByteArray × α))
    (tail : ByteArray)
    (hruns : ∀ q ∈ parts, Runs p q.1 q.2) (hpos : ∀ q ∈ parts, 0 < q.1.size)
    (hfail : Fails p tail) (c : Cursor)
    (hs : Sees c (baConcat (parts.map (·.1)) ++ tail))
    (hle : c.pos + (baConcat (parts.map (·.1)) ++ tail).size ≤ c.input.size)
    (h : c.pos + (baConcat (parts.map (·.1))).size ≤ c.input.size) :
    (Parser.many p).run c
      = .ok (parts.map (·.2)).toArray (advCur c (baConcat (parts.map (·.1))).size h) := by
  show (let (arr, rest) := Parser.manyAux p #[] c; Result.ok arr rest) = _
  rw [runs_many parts tail hruns hpos hfail #[] c hs hle h]
  simp


/-! ## `RunsUpTo`: composition in the presence of a terminator

`Runs p bs v` quantifies over every suffix, and `runs_many` showed that some
parsers cannot satisfy it — `many`'s behaviour depends on what follows. The
usual repair is to carry the terminator, but *where* to carry it matters.

The naive move — bake the terminator into the consumed string — is wrong,
because the terminator is consumed by the **enclosing** parser, not this one.
`jsonString` is exactly that shape: `many stringChar` must stop at `"`, but the
`"` belongs to the `bytes1` that follows, not to the `many`.

So the terminator is a separate parameter:

```
RunsUpTo p bs v term  :  from any cursor seeing `bs ++ term ++ anything`,
                         `p` succeeds, returns `v`, and advances `bs.size`
```

`Runs p bs v` is `RunsUpTo p bs v ByteArray.empty` strengthened — every `Runs`
gives a `RunsUpTo` for any terminator (`runsUpTo_of_runs`), and the composition
laws let a `RunsUpTo` sit in the left position of a `bind` whose right side
supplies the terminator (`runsUpTo_bind_terminator`). That last lemma is what
closes `jsonString`. -/

/-- `p` consumes exactly `bs`, from any cursor that sees `bs` followed by
`term` — and nothing is assumed about what follows `term`. `@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def RunsUpTo {α : Type} {b : Bool} (p : Parser b α) (bs : ByteArray) (v : α)
    (term : ByteArray) : Prop :=
  ∀ (c : Cursor) (_ : Sees c (bs ++ term)) (h : c.pos + (bs ++ term).size ≤ c.input.size),
    p.run c = .ok v (advCur c bs.size (by rw [ByteArray.size_append] at h; omega))

/-- A suffix-agnostic parser satisfies the terminator-carrying form for every
terminator. -/
theorem runsUpTo_of_runs {α : Type} {b : Bool} {p : Parser b α} {bs v}
    (h : Runs p bs v) (term : ByteArray) : RunsUpTo p bs v term := by
  intro c hs hle
  rw [ByteArray.size_append] at hle
  exact h c (sees_prefix hs) (by omega)

/-- **`many` in terminator-carrying form.** The statement `runs_many'` should
have had: the terminator is a parameter, not part of what is consumed. -/
theorem runsUpTo_many {α : Type} {p : Parser true α} (parts : List (ByteArray × α))
    (term : ByteArray)
    (hruns : ∀ q ∈ parts, Runs p q.1 q.2) (hpos : ∀ q ∈ parts, 0 < q.1.size)
    (hfail : Fails p term) :
    RunsUpTo (Parser.many p) (baConcat (parts.map (·.1))) (parts.map (·.2)).toArray term := by
  intro c hs hle
  have h : c.pos + (baConcat (parts.map (·.1))).size ≤ c.input.size := by
    rw [ByteArray.size_append] at hle; omega
  exact runs_many' parts term hruns hpos hfail c hs hle h

/-- **The composition law that closes `jsonString`.** If `p` runs `bs1` given
the terminator `bs2`, and `q` runs `bs2` outright, then `p >>= q` runs
`bs1 ++ bs2`. The terminator is discharged by the very parser that consumes it.

This is where the terminator obligation *goes away*: the `many` inside needs to
know a `"` follows, and the `bytes1 "\""` after it is exactly the evidence. -/
theorem runsUpTo_bind_terminator {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    {f : α → Parser b2 β} {bs1 bs2 : ByteArray} {v : α} {w : β}
    (hp : RunsUpTo p bs1 v bs2) (hf : Runs (f v) bs2 w) :
    Runs (Parser.bind p f) (bs1 ++ bs2) w := by
  intro c hs hle
  rw [ByteArray.size_append] at hle
  have hle1 : c.pos + bs1.size ≤ c.input.size := by omega
  show (match p.run c with
        | .ok a rest => (f a).run rest
        | .err e => .err e) = _
  rw [hp c hs (by rw [ByteArray.size_append]; omega)]
  have hs2 := sees_suffix hs (by rw [ByteArray.size_append]; omega)
  have hle2 : (advCur c bs1.size hle1).pos + bs2.size ≤ (advCur c bs1.size hle1).input.size := by
    simp only [advCur_pos, advCur_input]; omega
  simp only []
  rw [hf _ hs2 hle2]
  refine congrArg _ ?_
  refine cursor_ext rfl ?_
  simp only [advCur_pos, ByteArray.size_append]
  omega

/-- The same, one level out: a `seqRight` on the left of a `bind`. `jsonString`
is `(bytes1 "\"" *>> many stringChar) >>== ...`, so the `many` sits inside a
`seqRight` and the terminator has to be threaded through it. -/
theorem runsUpTo_seqRight {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {bs1 bs2 : ByteArray} {v : α} {w : β} (term : ByteArray)
    (hp : Runs p bs1 v) (hq : RunsUpTo q bs2 w term) :
    RunsUpTo (Parser.seqRight p q) (bs1 ++ bs2) w term := by
  intro c hs hle
  rw [ByteArray.size_append, ByteArray.size_append] at hle
  have hle1 : c.pos + bs1.size ≤ c.input.size := by omega
  have hs1 : Sees c bs1 :=
    sees_prefix (sees_congr (ByteArray.append_assoc (a := bs1) (b := bs2) (c := term)) hs)
  show (match p.run c with
        | .ok a rest => q.run rest
        | .err e => .err e) = _
  rw [hp c hs1 hle1]
  simp only []
  have hs2 : Sees (advCur c bs1.size hle1) (bs2 ++ term) := by
    have := sees_suffix (a := bs1) (b := bs2 ++ term)
      (sees_congr (ByteArray.append_assoc (a := bs1) (b := bs2) (c := term)) hs)
      (by rw [ByteArray.size_append, ByteArray.size_append]; omega)
    exact this
  have hle2 : (advCur c bs1.size hle1).pos + (bs2 ++ term).size
      ≤ (advCur c bs1.size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append]; omega
  rw [hq _ hs2 hle2]
  refine congrArg _ ?_
  refine cursor_ext rfl ?_
  simp only [advCur_pos, ByteArray.size_append]
  omega

/-! ## The remaining combinator facts

Small laws the round-trip proofs of more than one grammar reach for: `satisfy`
failing at a cursor whose next byte is absent or rejected, `skipManyAux`
stopping on a failure, `seqRight` failing with its left side, the whole-input
cursor, and reading a byte through `getElem?`. -/

/-- `skipManyAux` stops immediately when its parser fails. -/
private theorem skipManyAux_of_fail {α : Type} {p : Parser true α} {c : Cursor}
    (h : ∃ e, p.run c = .err e) : Parser.skipManyAux p c = c := by
  obtain ⟨e, he⟩ := h
  rw [Parser.skipManyAux, he]

/-- **`satisfy` fails when the next byte is absent or rejected.** The
end-of-input-tolerant companion of `satisfy_fails`, phrased over `getElem?` so
that "no byte there" is the vacuous case.

This is what an `optional` after a greedy scanner needs: after a number there
may be nothing at all, and `optional` must still take its `none` branch. -/
theorem satisfy_fails_at {pred : UInt8 → Bool} {e : String} {c : Cursor}
    (h : ∀ x, c.input[c.pos]? = some x → pred x = false) :
    ∃ er, (Parser.satisfy pred e).run c = .err er := by
  by_cases hn : c.hasNext
  · have hlt : c.pos < c.input.size := by rw [Cursor.hasNext_iff] at hn; exact hn
    have hcur : c.input[c.pos]? = some (c.curr hn) := by
      rw [Cursor.curr]; simp [hlt]
    refine ⟨{ pos := c.pos, expected := e }, ?_⟩
    show (if hh : c.hasNext then
            let b := c.curr hh
            if pred b then Result.ok b (c.next hh)
            else .err { pos := c.pos, expected := e }
          else .err { pos := c.pos, expected := e ++ " (got end of input)" }) = _
    rw [dite_eq_left hn]
    simp only []
    rw [ite_eq_right (by rw [h _ hcur]; exact Bool.false_ne_true)]
  · refine ⟨{ pos := c.pos, expected := e ++ " (got end of input)" }, ?_⟩
    show (if hh : c.hasNext then
            let b := c.curr hh
            if pred b then Result.ok b (c.next hh)
            else .err { pos := c.pos, expected := e }
          else .err { pos := c.pos, expected := e ++ " (got end of input)" }) = _
    rw [dite_eq_right hn]

/-- A cursor that sees `bs` and is bounded reads `bs`'s bytes at the expected
offsets — the `getElem?` form `optional`'s side conditions are discharged in. -/
theorem sees_getElem?_at {c : Cursor} {bs : ByteArray} (hs : Sees c bs) {i : Nat}
    (hi : i < bs.size) : c.input[c.pos + i]? = bs[i]? := hs i hi

/-- `seqRight` fails when its left parser does — a wrapper over
`bind_fails_left` that saves unfolding `seqRight` at the call site. -/
theorem seqRight_fails_left {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {c : Cursor} (h : ∃ e, p.run c = .err e) :
    ∃ e, (Parser.seqRight p q).run c = .err e := bind_fails_left _ h

/-- `bind` fails when its left parser does, at `seqRight`-shaped goals too. -/
theorem bind_seqRight_fails {α β γ : Type} {b1 b2 b3 : Bool} {p : Parser b1 α}
    {q : Parser b2 β} {f : β → Parser b3 γ} {c : Cursor} (h : ∃ e, p.run c = .err e) :
    ∃ e, (Parser.bind (Parser.seqRight p q) f).run c = .err e :=
  bind_fails_left _ (seqRight_fails_left h)

/-- `baConcat` distributes over list append — the fact every lifting below
needs. -/
theorem baConcat_append (a b : List ByteArray) :
    baConcat (a ++ b) = baConcat a ++ baConcat b := by
  induction a with
  | nil => simp only [List.nil_append, baConcat_nil, ba_empty_append]
  | cons x t ih =>
    simp only [List.cons_append, baConcat_cons, ih, ByteArray.append_assoc]

/-- A cursor over exactly `bs` sees `bs`, and the bound is tight. -/
theorem sees_self (bs : ByteArray) : Sees (Cursor.ofByteArray bs) bs := by
  intro k hk
  simp [Cursor.ofByteArray]

/-- Turn a `getElem?` fact into the proof-carrying `getElem` the `bytes1_fails`
lemmas want. Kept separate because doing it inline re-introduces exactly the
dependent-motive problem `getElem?` was adopted to avoid. -/
theorem ba_getElem_of_getElem? {bs : ByteArray} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) (hi : i < bs.size) : bs[i] = b := by
  rw [show bs[i]? = some bs[i] by simp [hi]] at h
  exact Option.some.inj h

end Parse
