-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Theory
public import Spec
import all Parse.Core

public section

/-!
# Laws — what each combinator *returns*

`Parse.Theory` says what a parser does to the cursor (`Consuming`, `Monotone`,
`Preserves`) and to its values in bulk (`Yields`). This file says what each
combinator **computes**: for every combinator in `Parse.Core`, the result of
`run` as a function of its arguments' results and of the remaining input. It is
the specification a client proves against, so that no client needs to unfold
`manyAux`, `bytesAux`, `takeWhileAux` or `parseComplete` — and, once the clients
have migrated, so that those bodies can stop being exported at all
(`Parse.Core`'s header, "What is exposed").

## The vocabulary: the remaining input as a list

A cursor is an array and an offset, which is the right *representation* and the
wrong *specification*: statements about offsets are index arithmetic. The laws
are stated over two derived notions instead:

* `Cursor.rest c : List UInt8` — the bytes from the cursor to the end;
* `Cursor.drop c n : Cursor` — the cursor `n` bytes on (total: it stops at the
  end of input), with `(c.drop n).rest = c.rest.drop n`.

A byte-level combinator is then characterised by list functions a reader
already knows: `takeWhile pred` returns `c.rest.takeWhile pred` and leaves the
cursor at `c.drop` of its length; `bytes lit` succeeds exactly when
`lit.data.toList <+: c.rest`; `satisfy pred` looks at `c.rest.head?`.

## What is characterised, and how completely

* **Primitives and byte scanners** (`pure`, `fail`, `position`, `peek`, `eof`,
  `satisfy`, `byte`, `anyByte`, `bytes`, `bytes1`, `str`, `takeWhile`,
  `takeWhile1`, `skipWhile`, `take`): a success law over `rest`/`drop` that
  determines the value and the cursor completely, and a failure law saying
  exactly when they fail. Error *diagnostics* (the `expected` text) are stated
  only where they are the combinator's purpose (`fail`, `label`, `inContext`,
  `orElse`'s furthest-error rule).
* **Sequencing and choice** (`bind`, `map`, `seqLeft`, `seqRight`, `orElse`,
  `optional`, `lookahead`, `notFollowedBy`, `label`, `inContext`, `capture`,
  `weaken`, `cast`): the defining equation in conditional form
  (`run_bind_of_ok`, `run_orElse_of_err`, …), plus the monad, functor and
  choice laws (`pure_bind`, `bind_assoc`, `orElse_assoc`, …).
* **Repetition**: `many` is characterised by a big-step relation `ManyRun`
  (`run_many_eq_ok_iff`), which is functional (`ManyRun.det`) and total
  (`ManyRun.total`); for a parser that advances, the run stops exactly at the
  first failure (`ManyRun.stops` — maximal munch). **`many_unique`**: any
  parser satisfying `many`'s three step laws *is* `many` — the laws are a
  complete specification, not a partial one. `many1`, `skipMany`, `sepBy1`,
  `sepBy` are then *equal* to their textbook definitions in terms of `many`
  (`many1_eq`, `skipMany_eq`, `sepBy1_eq`, `sepBy_eq`), and `manyUpTo n`
  is `many` refusing — not truncating — more than `n` items
  (`run_manyUpTo_eq_ok_iff`).
* **Entry points**: `parseComplete` succeeds iff the parser succeeds at the
  start of the input and stops at its end (`parseComplete_eq_ok_iff`).

## The stall branch, stated rather than hidden

`manyAux` guards each iteration with "did the measure decrease?", so that it is
total even for a hand-written `Parser true` that lies about consuming. For such
a parser `many` returns the item that failed to advance and stops. `ManyRun`
has a constructor for exactly that (`stall`), so the characterisation holds for
*every* parser; `ManyRun.stops` shows it cannot fire for a parser that
`Advances`, which is every parser built from this library
(`Advances.of_consuming`). The same gap — `Preserves` is not enforced by the
type (README.md, "The honest wall") — shows in `parseComplete`, whose law is stated
with `r.pos = b.size` (what it checks) and, for a parser that keeps its input,
with `r.rest = []` (what it means).
-/

namespace Parse

/-! ## The remaining input -/

namespace Cursor

/-- **The remaining input**: the bytes from the cursor to the end of its input.
Exposed because it *is* specification vocabulary, not an implementation: every
law below is stated through it. -/
@[expose] def rest (c : Cursor) : List UInt8 := c.input.data.toList.drop c.pos

/-- **The cursor `n` bytes on**, stopping at the end of input. Total — no proof
argument — so a law can name the cursor a combinator leaves without carrying
the bound that makes it legal. Exposed as specification vocabulary. -/
@[expose] def drop (c : Cursor) (n : Nat) : Cursor :=
  { input := c.input, pos := min (c.pos + n) c.input.size, hle := Nat.min_le_right _ _ }

/-- Two cursors are equal when their input and offset are. -/
theorem ext {c d : Cursor} (hi : c.input = d.input) (hp : c.pos = d.pos) : c = d := by
  cases c; cases d; cases hi; cases hp; rfl

@[simp] theorem length_rest (c : Cursor) : c.rest.length = c.remaining := by
  simp [rest, remaining]

/-- A cursor is determined by its input and what remains of it. -/
theorem ext_rest {c d : Cursor} (hi : c.input = d.input) (hr : c.rest = d.rest) : c = d := by
  apply ext hi
  have h1 := congrArg List.length hr
  simp only [length_rest, remaining] at h1
  have hc := c.hle
  have hd := d.hle
  rw [hi] at hc h1
  omega

@[simp] theorem input_drop (c : Cursor) (n : Nat) : (c.drop n).input = c.input := rfl

theorem pos_drop (c : Cursor) (n : Nat) : (c.drop n).pos = min (c.pos + n) c.input.size := rfl

@[simp] theorem rest_drop (c : Cursor) (n : Nat) : (c.drop n).rest = c.rest.drop n := by
  simp only [rest, drop, List.drop_drop]
  rcases Nat.le_total (c.pos + n) c.input.size with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le, List.drop_eq_nil_of_le] <;> simp <;> omega

@[simp] theorem remaining_drop (c : Cursor) (n : Nat) : (c.drop n).remaining = c.remaining - n := by
  rw [← length_rest, ← length_rest, rest_drop, List.length_drop]

@[simp] theorem drop_zero (c : Cursor) : c.drop 0 = c :=
  ext rfl (by simp only [pos_drop, Nat.add_zero]; exact Nat.min_eq_left c.hle)

theorem drop_drop (c : Cursor) (m n : Nat) : (c.drop m).drop n = c.drop (m + n) :=
  ext rfl (by simp only [pos_drop, input_drop]; omega)

theorem next_eq_drop (c : Cursor) (h : c.hasNext = true) : c.next h = c.drop 1 := by
  have := (hasNext_iff c).mp h
  exact ext rfl (by simp only [next_pos, pos_drop]; omega)

theorem rest_eq_nil_iff (c : Cursor) : c.rest = [] ↔ c.hasNext = false := by
  have := c.hle
  simp only [rest, List.drop_eq_nil_iff, Array.length_toList, hasNext, decide_eq_false_iff_not,
    Nat.not_lt]
  exact Iff.rfl

theorem rest_eq_nil_iff_pos (c : Cursor) : c.rest = [] ↔ c.pos = c.input.size := by
  have := c.hle
  rw [rest_eq_nil_iff]
  simp only [hasNext, decide_eq_false_iff_not, Nat.not_lt]
  omega

/-- With a byte under the cursor, the remaining input is that byte, then what
remains after `next`. -/
theorem rest_eq_cons (c : Cursor) (h : c.hasNext = true) : c.rest = c.curr h :: (c.next h).rest := by
  have hlt : c.pos < c.input.data.toList.length := by
    have := (hasNext_iff c).mp h
    simpa using this
  simp only [rest, curr, next]
  rw [List.drop_eq_getElem_cons hlt]
  simp [ByteArray.getElem_eq_getElem_data]

/-- The same, in offset form: for a client that holds `c.pos < c.input.size`
rather than `hasNext`. -/
theorem rest_eq_cons_of_lt (c : Cursor) (h : c.pos < c.input.size) :
    c.rest = c.input[c.pos] :: (c.drop 1).rest := by
  have hn : c.hasNext = true := (hasNext_iff c).mpr h
  rw [rest_eq_cons c hn, curr_eq, next_eq_drop]

/-- The first remaining byte is the byte at the offset. -/
theorem head?_rest (c : Cursor) : c.rest.head? = c.input[c.pos]? := by
  rcases Nat.lt_or_ge c.pos c.input.size with h | h
  · rw [rest_eq_cons_of_lt c h, List.head?_cons, getElem?_pos c.input c.pos h]
  · rw [(rest_eq_nil_iff_pos c).mpr (Nat.le_antisymm c.hle h), List.head?_nil,
      getElem?_neg c.input c.pos (Nat.not_lt.mpr h)]

/-- One byte on, when there is one: the offset moves by one. -/
theorem drop_one_of_lt (c : Cursor) (h : c.pos < c.input.size) :
    c.drop 1 = ⟨c.input, c.pos + 1, h⟩ :=
  ext rfl (by simp only [pos_drop]; omega)

@[simp] theorem rest_ofByteArray (b : ByteArray) : (ofByteArray b).rest = b.data.toList := by
  simp [rest, ofByteArray]

@[simp] theorem input_ofByteArray (b : ByteArray) : (ofByteArray b).input = b := (rfl)
@[simp] theorem pos_ofByteArray (b : ByteArray) : (ofByteArray b).pos = 0 := (rfl)

end Cursor

namespace Parser

variable {α β γ : Type} {b₁ b₂ b₃ : Bool}

/-- Parsers are equal when they run alike on every cursor. -/
theorem ext {p q : Parser b₁ α} (h : ∀ c, p.run c = q.run c) : p = q := by
  cases p; cases q; congr; funext c; exact h c

/-! ## Primitives -/

@[simp] theorem run_pure (a : α) (c : Cursor) : (Parser.pure a).run c = .ok a c := (rfl)

@[simp] theorem run_fail (s : String) (c : Cursor) :
    (fail s : Parser b₁ α).run c = .err { pos := c.pos, expected := s } := (rfl)

@[simp] theorem run_position (c : Cursor) : position.run c = .ok c.pos c := (rfl)

/-- `peek` returns the first remaining byte, if any, and does not move. -/
@[simp] theorem run_peek (c : Cursor) : peek.run c = .ok c.rest.head? c := by
  simp only [peek]
  split
  · next h => rw [Cursor.rest_eq_cons c h]; rfl
  · next h => rw [(Cursor.rest_eq_nil_iff c).mpr (by simpa using h)]; rfl

/-- `eof` succeeds, without moving, exactly when nothing remains. -/
theorem run_eof (c : Cursor) :
    eof.run c = if c.rest = [] then .ok () c else .err { pos := c.pos, expected := "end of input" } := by
  simp only [eof, Cursor.rest_eq_nil_iff]
  cases c.hasNext <;> rfl

/-- **`satisfy`, completely**: it looks at the first remaining byte; if there is
one and `pred` holds of it, it returns it and moves one byte on. -/
theorem run_satisfy (pred : UInt8 → Bool) (e : String) (c : Cursor) :
    (satisfy pred e).run c =
      match c.rest with
      | [] => .err { pos := c.pos, expected := e ++ " (got end of input)" }
      | x :: _ => if pred x then .ok x (c.drop 1) else .err { pos := c.pos, expected := e } := by
  simp only [satisfy]
  split
  · next h => rw [Cursor.rest_eq_cons c h, Cursor.next_eq_drop]
  · next h => rw [(Cursor.rest_eq_nil_iff c).mpr (by simpa using h)]

theorem run_satisfy_of_cons {pred : UInt8 → Bool} {e : String} {c : Cursor} {x : UInt8}
    {t : List UInt8} (h : c.rest = x :: t) (hx : pred x = true) :
    (satisfy pred e).run c = .ok x (c.drop 1) := by
  rw [run_satisfy, h]; simp [hx]

theorem run_satisfy_eq_ok_iff {pred : UInt8 → Bool} {e : String} {c : Cursor} {x : UInt8}
    {r : Cursor} :
    (satisfy pred e).run c = .ok x r ↔ c.rest.head? = some x ∧ pred x = true ∧ r = c.drop 1 := by
  rw [run_satisfy]
  cases c.rest with
  | nil => simp
  | cons y t =>
    by_cases hy : pred y = true
    · simp only [hy, ite_true, Result.ok.injEq, List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, hy, rfl⟩
      · rintro ⟨rfl, -, rfl⟩; exact ⟨rfl, rfl⟩
    · simp only [hy, List.head?_cons, Option.some.injEq]
      constructor
      · simp
      · rintro ⟨rfl, h, -⟩; exact absurd h hy

/-- `satisfy` fails exactly when the next byte is missing or rejected. -/
theorem run_satisfy_eq_err_iff {pred : UInt8 → Bool} {e : String} {c : Cursor} :
    (∃ err, (satisfy pred e).run c = .err err) ↔ ∀ x ∈ c.rest.head?, pred x = false := by
  rw [run_satisfy]
  cases c.rest with
  | nil => simp
  | cons y t => cases hy : pred y <;> simp [hy]

theorem byte_eq (b : UInt8) :
    byte b = satisfy (· == b) s!"byte 0x{String.ofList (Nat.toDigits 16 b.toNat)}" := (rfl)

theorem anyByte_eq : anyByte = satisfy (fun _ => true) "any byte" := (rfl)

theorem run_byte_eq_ok_iff {b x : UInt8} {c r : Cursor} :
    (byte b).run c = .ok x r ↔ c.rest.head? = some b ∧ x = b ∧ r = c.drop 1 := by
  rw [byte_eq, run_satisfy_eq_ok_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : x = b := by simpa using h2
    subst this; exact ⟨h1, rfl, h3⟩
  · rintro ⟨h1, rfl, h3⟩; exact ⟨h1, by simp, h3⟩

theorem run_anyByte_eq_ok_iff {x : UInt8} {c r : Cursor} :
    anyByte.run c = .ok x r ↔ c.rest.head? = some x ∧ r = c.drop 1 := by
  rw [anyByte_eq, run_satisfy_eq_ok_iff]; simp

/-! ## Sequencing -/

/-- `bind`'s defining equation: run `p`, then `f` of its value from where it stopped;
a failure of `p` is the failure of the whole. -/
theorem run_bind (p : Parser b₁ α) (f : α → Parser b₂ β) (c : Cursor) :
    (bind p f).run c = (match p.run c with
      | .ok a m => (f a).run m
      | .err e => .err e) := (rfl)

theorem run_bind_of_ok {p : Parser b₁ α} {f : α → Parser b₂ β} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (bind p f).run c = (f a).run m := by
  rw [run_bind, h]

theorem run_bind_of_err {p : Parser b₁ α} {f : α → Parser b₂ β} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (bind p f).run c = .err e := by
  rw [run_bind, h]

theorem run_bind_eq_ok_iff {p : Parser b₁ α} {f : α → Parser b₂ β} {c r : Cursor} {v : β} :
    (bind p f).run c = .ok v r ↔ ∃ a m, p.run c = .ok a m ∧ (f a).run m = .ok v r := by
  rw [run_bind]
  cases h : p.run c with
  | ok a m =>
    constructor
    · intro hf; exact ⟨a, m, rfl, hf⟩
    · rintro ⟨a', m', hp, hf⟩; cases hp; exact hf
  | err e => simp

theorem run_map (f : α → β) (p : Parser b₁ α) (c : Cursor) :
    (map f p).run c = (match p.run c with
      | .ok a m => .ok (f a) m
      | .err e => .err e) := (rfl)

theorem run_map_of_ok {f : α → β} {p : Parser b₁ α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (map f p).run c = .ok (f a) m := by
  rw [run_map, h]

theorem run_map_of_err {f : α → β} {p : Parser b₁ α} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (map f p).run c = .err e := by
  rw [run_map, h]

theorem run_map_eq_ok_iff {f : α → β} {p : Parser b₁ α} {c r : Cursor} {v : β} :
    (map f p).run c = .ok v r ↔ ∃ a, p.run c = .ok a r ∧ f a = v := by
  rw [run_map]
  cases h : p.run c with
  | ok a m =>
    constructor
    · intro hv; cases hv; exact ⟨a, rfl, rfl⟩
    · rintro ⟨a', hp, rfl⟩; cases hp; rfl
  | err e => simp

theorem seqRight_eq (p : Parser b₁ α) (q : Parser b₂ β) : seqRight p q = bind p (fun _ => q) := (rfl)

theorem seqLeft_eq (p : Parser b₁ α) (q : Parser b₂ β) :
    seqLeft p q = bind p (fun a => map (fun _ => a) q) := (rfl)

/-- `seqRight`'s defining equation. -/
theorem run_seqRight (p : Parser b₁ α) (q : Parser b₂ β) (c : Cursor) :
    (seqRight p q).run c = (match p.run c with
      | .ok _ m => q.run m
      | .err e => .err e) := (rfl)

/-- `seqLeft`'s defining equation. -/
theorem run_seqLeft (p : Parser b₁ α) (q : Parser b₂ β) (c : Cursor) :
    (seqLeft p q).run c = (match p.run c with
      | .ok a m => (map (fun _ => a) q).run m
      | .err e => .err e) := (rfl)

theorem run_seqRight_of_ok {p : Parser b₁ α} {q : Parser b₂ β} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (seqRight p q).run c = q.run m :=
  run_bind_of_ok h

theorem run_seqRight_of_err {p : Parser b₁ α} {q : Parser b₂ β} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (seqRight p q).run c = .err e :=
  run_bind_of_err h

theorem run_seqLeft_of_ok {p : Parser b₁ α} {q : Parser b₂ β} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (seqLeft p q).run c = (map (fun _ => a) q).run m :=
  run_bind_of_ok h

theorem run_seqLeft_of_err {p : Parser b₁ α} {q : Parser b₂ β} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (seqLeft p q).run c = .err e :=
  run_bind_of_err h

/-- `seqRight` succeeds exactly when `p` does and then `q` does from where `p` stopped. -/
theorem run_seqRight_eq_ok_iff {p : Parser b₁ α} {q : Parser b₂ β} {c r : Cursor} {v : β} :
    (seqRight p q).run c = .ok v r ↔ ∃ a m, p.run c = .ok a m ∧ q.run m = .ok v r := by
  rw [seqRight_eq, run_bind_eq_ok_iff]

/-- `seqLeft` succeeds exactly when `p` does and then `q` does from where `p`
stopped; the value is `p`'s, the cursor `q`'s. -/
theorem run_seqLeft_eq_ok_iff {p : Parser b₁ α} {q : Parser b₂ β} {c r : Cursor} {v : α} :
    (seqLeft p q).run c = .ok v r ↔ ∃ m, p.run c = .ok v m ∧ ∃ w, q.run m = .ok w r := by
  rw [seqLeft_eq, run_bind_eq_ok_iff]
  constructor
  · rintro ⟨a, m, hp, hq⟩
    obtain ⟨w, hw, rfl⟩ := run_map_eq_ok_iff.mp hq
    exact ⟨m, hp, w, hw⟩
  · rintro ⟨m, hp, w, hw⟩
    exact ⟨v, m, hp, run_map_eq_ok_iff.mpr ⟨w, hw, rfl⟩⟩

/-! ### The monad and functor laws

`Parser` is not a `Monad` instance (its index moves under `bind`), so the laws
are stated here rather than inherited. Where the two sides' indices are equal
only propositionally (`b₁ || false` against `b₁`) the law is stated on `run`. -/

theorem pure_bind (a : α) (f : α → Parser b₂ β) : bind (Parser.pure a) f = f a := (rfl)

theorem bind_pure (p : Parser b₁ α) : (bind p Parser.pure).run = p.run := by
  funext c; rw [run_bind]; cases p.run c <;> rfl

theorem bind_assoc (p : Parser b₁ α) (f : α → Parser b₂ β) (g : β → Parser b₃ γ) :
    (bind (bind p f) g).run = (bind p (fun a => bind (f a) g)).run := by
  funext c; simp only [run_bind]; cases p.run c <;> rfl

theorem map_id (p : Parser b₁ α) : map id p = p :=
  ext fun c => by rw [run_map]; cases p.run c <;> rfl

theorem map_map (f : α → β) (g : β → γ) (p : Parser b₁ α) : map g (map f p) = map (g ∘ f) p :=
  ext fun c => by simp only [run_map]; cases p.run c <;> rfl

theorem map_eq_bind (f : α → β) (p : Parser b₁ α) :
    (map f p).run = (bind p (fun a => Parser.pure (f a))).run := by
  funext c; rw [run_map, run_bind]; cases p.run c <;> rfl

/-! ## Choice -/

/-- `orElse`'s defining equation: the first success wins; when both fail, the
failure that got further is reported (the later one on a tie). -/
theorem run_orElse (p : Parser b₁ α) (q : Parser b₂ α) (c : Cursor) :
    (orElse p q).run c = (match p.run c with
      | .ok a m => .ok a m
      | .err e₁ => match q.run c with
        | .ok a m => .ok a m
        | .err e₂ => .err (if e₂.pos ≥ e₁.pos then e₂ else e₁)) := (rfl)

theorem run_orElse_of_ok {p : Parser b₁ α} {q : Parser b₂ α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (orElse p q).run c = .ok a m := by
  rw [run_orElse, h]

/-- **Full backtracking**: when `p` fails, `q` runs from the *original* cursor,
however far `p` read. -/
theorem run_orElse_of_err {p : Parser b₁ α} {q : Parser b₂ α} {c m : Cursor} {e : Error} {a : α}
    (hp : p.run c = .err e) (hq : q.run c = .ok a m) : (orElse p q).run c = .ok a m := by
  rw [run_orElse, hp, hq]

theorem run_orElse_of_err_err {p : Parser b₁ α} {q : Parser b₂ α} {c : Cursor} {e₁ e₂ : Error}
    (hp : p.run c = .err e₁) (hq : q.run c = .err e₂) :
    (orElse p q).run c = .err (if e₂.pos ≥ e₁.pos then e₂ else e₁) := by
  rw [run_orElse, hp, hq]

theorem run_orElse_eq_ok_iff {p : Parser b₁ α} {q : Parser b₂ α} {c r : Cursor} {v : α} :
    (orElse p q).run c = .ok v r ↔
      p.run c = .ok v r ∨ ((∃ e, p.run c = .err e) ∧ q.run c = .ok v r) := by
  rw [run_orElse]
  cases hp : p.run c with
  | ok a m => simp
  | err e₁ => cases hq : q.run c <;> simp

/-- **Choice is associative** — including which failure is reported. -/
theorem orElse_assoc (p : Parser b₁ α) (q : Parser b₂ α) (s : Parser b₃ α) :
    (orElse (orElse p q) s).run = (orElse p (orElse q s)).run := by
  funext c
  simp only [run_orElse]
  cases p.run c with
  | ok => rfl
  | err e₁ =>
    cases q.run c with
    | ok => rfl
    | err e₂ =>
      cases s.run c with
      | ok => rfl
      | err e₃ =>
        simp only [Result.err.injEq]
        by_cases h12 : e₂.pos ≥ e₁.pos <;> by_cases h23 : e₃.pos ≥ e₂.pos <;>
          by_cases h13 : e₃.pos ≥ e₁.pos <;>
          simp only [h12, h23, h13, ite_true, ite_false] <;> first | rfl | (exfalso; omega)

/-- A succeeding left branch is never left: `pure a <||> q` is `pure a`. -/
theorem pure_orElse (a : α) (q : Parser b₂ α) : orElse (Parser.pure a) q = Parser.pure a := (rfl)

theorem run_optional (p : Parser b₁ α) (c : Cursor) :
    (optional p).run c = (match p.run c with
      | .ok a m => .ok (some a) m
      | .err _ => .ok none c) := (rfl)

theorem run_optional_of_ok {p : Parser b₁ α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (optional p).run c = .ok (some a) m := by
  rw [run_optional, h]

theorem run_optional_of_err {p : Parser b₁ α} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (optional p).run c = .ok none c := by
  rw [run_optional, h]

theorem run_lookahead (p : Parser b₁ α) (c : Cursor) :
    (lookahead p).run c = (match p.run c with
      | .ok a _ => .ok a c
      | .err e => .err e) := (rfl)

theorem run_lookahead_of_ok {p : Parser b₁ α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (lookahead p).run c = .ok a c := by
  simp only [lookahead, h]

theorem run_lookahead_of_err {p : Parser b₁ α} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (lookahead p).run c = .err e := by
  simp only [lookahead, h]

theorem run_notFollowedBy (p : Parser b₁ α) (s : String) (c : Cursor) :
    (notFollowedBy p s).run c = (match p.run c with
      | .ok _ _ => .err { pos := c.pos, expected := s }
      | .err _ => .ok () c) := (rfl)

theorem run_notFollowedBy_of_ok {p : Parser b₁ α} {s : String} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (notFollowedBy p s).run c = .err { pos := c.pos, expected := s } := by
  simp only [notFollowedBy, h]

theorem run_notFollowedBy_of_err {p : Parser b₁ α} {s : String} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (notFollowedBy p s).run c = .ok () c := by
  simp only [notFollowedBy, h]

/-! ## Error decoration, capture, and the index -/

/-- `label`'s defining equation: a success passes through; a failure keeps its
position and context and takes the new expectation. -/
theorem run_label (p : Parser b₁ α) (s : String) (c : Cursor) :
    (label p s).run c = (match p.run c with
      | .ok a m => .ok a m
      | .err e => .err { e with expected := s }) := (rfl)

theorem run_label_of_ok {p : Parser b₁ α} {s : String} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (label p s).run c = .ok a m := by
  simp only [label, h]

theorem run_label_of_err {p : Parser b₁ α} {s : String} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (label p s).run c = .err { e with expected := s } := by
  simp only [label, h]

theorem run_inContext (p : Parser b₁ α) (s : String) (c : Cursor) :
    (inContext p s).run c = (match p.run c with
      | .ok a m => .ok a m
      | .err e => .err { e with context := s :: e.context }) := (rfl)

theorem run_inContext_of_ok {p : Parser b₁ α} {s : String} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (inContext p s).run c = .ok a m := by
  simp only [inContext, h]

theorem run_inContext_of_err {p : Parser b₁ α} {s : String} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (inContext p s).run c = .err { e with context := s :: e.context } := by
  simp only [inContext, h]

theorem run_capture (p : Parser b₁ α) (c : Cursor) :
    (capture p).run c = (match p.run c with
      | .ok a m => .ok (a, c.input.extract c.pos m.pos) m
      | .err e => .err e) := (rfl)

/-- `capture` returns the slice of the input between where `p` started and
where it stopped. -/
theorem run_capture_of_ok {p : Parser b₁ α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) : (capture p).run c = .ok (a, c.input.extract c.pos m.pos) m := by
  simp only [capture, h]

theorem run_capture_of_err {p : Parser b₁ α} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (capture p).run c = .err e := by
  simp only [capture, h]

/-- Weakening the index changes nothing that runs. -/
@[simp] theorem run_weaken (p : Parser true α) : (weaken p).run = p.run := (rfl)

@[simp] theorem run_cast (h : b₁ = b₂) (p : Parser b₁ α) : (cast h p).run = p.run := (rfl)

/-! ## Byte scanners -/

private theorem takeWhileAux_eq (pred : UInt8 → Bool) (acc : ByteArray) (c : Cursor) :
    takeWhileAux pred acc c =
      (⟨(acc.data.toList ++ c.rest.takeWhile pred).toArray⟩,
        c.drop (c.rest.takeWhile pred).length) := by
  rw [takeWhileAux]
  split
  · next h =>
    have hr := Cursor.rest_eq_cons c h
    split
    · next hp =>
      rw [takeWhileAux_eq pred _ (c.next h), hr, Cursor.next_eq_drop, Cursor.drop_drop]
      simp [hp, ByteArray.push, Nat.add_comm]
    · next hp =>
      rw [hr]
      simp [hp]
  · next h =>
    rw [(Cursor.rest_eq_nil_iff c).mpr (by simpa using h)]
    simp
  termination_by c.remaining
  decreasing_by exact Cursor.next_remaining_lt c ‹_›

/-- **`takeWhile`, completely**: it returns the longest prefix of the remaining
input whose bytes satisfy `pred`, and stops just after it. Never fails. -/
theorem run_takeWhile (pred : UInt8 → Bool) (c : Cursor) :
    (takeWhile pred).run c =
      .ok ⟨(c.rest.takeWhile pred).toArray⟩ (c.drop (c.rest.takeWhile pred).length) := by
  simp only [takeWhile, takeWhileAux_eq]
  simp

theorem skipWhile_eq (pred : UInt8 → Bool) : skipWhile pred = map (fun _ => ()) (takeWhile pred) :=
  ext fun c => by
    rw [run_map, run_takeWhile]
    simp only [skipWhile, takeWhileAux_eq]

/-- `takeWhile1` is `takeWhile` refusing an empty match. -/
theorem run_takeWhile1_of_ne_nil {pred : UInt8 → Bool} {e : String} {c : Cursor}
    (h : c.rest.takeWhile pred ≠ []) : (takeWhile1 pred e).run c = (takeWhile pred).run c := by
  rw [run_takeWhile]
  simp only [takeWhile1]
  split
  · next hn =>
    have hr := Cursor.rest_eq_cons c hn
    rw [hr] at h ⊢
    split
    · next hp =>
      rw [takeWhileAux_eq, Cursor.next_eq_drop, Cursor.drop_drop]
      simp [hp, ByteArray.push, Nat.add_comm]
    · next hp => simp [hp] at h
  · next hn =>
    rw [(Cursor.rest_eq_nil_iff c).mpr (by simpa using hn)] at h
    simp at h

theorem run_takeWhile1_eq_err_iff {pred : UInt8 → Bool} {e : String} {c : Cursor} :
    (∃ err, (takeWhile1 pred e).run c = .err err) ↔ c.rest.takeWhile pred = [] := by
  constructor
  · intro ⟨err, h⟩
    apply Classical.byContradiction
    intro hne
    rw [run_takeWhile1_of_ne_nil hne, run_takeWhile] at h
    cases h
  · intro h
    simp only [takeWhile1]
    split
    · next hn =>
      rw [Cursor.rest_eq_cons c hn] at h
      split
      · next hp => simp [hp] at h
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **Where `takeWhile1` fails**: at the cursor, with no context frame. -/
theorem run_takeWhile1_err {pred : UInt8 → Bool} {s : String} {c : Cursor} {e : Error}
    (h : (takeWhile1 pred s).run c = .err e) : e.pos = c.pos ∧ e.context = [] := by
  simp only [takeWhile1] at h
  split at h
  · split at h
    · revert h
      generalize takeWhileAux _ _ _ = x
      obtain ⟨b, r⟩ := x
      intro h; cases h
    · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

private theorem bytesAux_eq_ok_iff (lit : ByteArray) (i : Nat) (c r : Cursor) :
    bytesAux lit i c = .ok () r ↔
      lit.data.toList.drop i <+: c.rest ∧ r = c.drop (lit.size - i) := by
  rw [bytesAux]
  split
  · next hi =>
    have hlt : i < lit.data.toList.length := by simpa using hi
    have hd : lit.data.toList.drop i = lit[i] :: lit.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hlt]; simp [ByteArray.getElem_eq_getElem_data]
    split
    · next h =>
      have hr := Cursor.rest_eq_cons c h
      split
      · next heq =>
        rw [bytesAux_eq_ok_iff lit (i + 1) (c.next h) r, hd, hr, List.cons_prefix_cons,
          Cursor.next_eq_drop, Cursor.drop_drop, heq]
        have : 1 + (lit.size - (i + 1)) = lit.size - i := by omega
        rw [this]; simp
      · next hne =>
        rw [hd, hr, List.cons_prefix_cons]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hh, -⟩
        exact hne (by first | exact hh.1.symm | exact hh.2.symm | exact hh.1 | exact hh.2)
    · next h =>
      rw [hd, (Cursor.rest_eq_nil_iff c).mpr (by simpa using h)]
      simp
  · next hi =>
    have hd : lit.data.toList.drop i = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [hd, show lit.size - i = 0 by omega, Cursor.drop_zero]
    simp only [Result.ok.injEq, true_and, List.nil_prefix]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  termination_by lit.size - i
  decreasing_by omega

/-- **`bytes`, completely**: it succeeds exactly when the literal is a prefix of
the remaining input, and then stops just after it. -/
theorem run_bytes_eq_ok_iff {lit : ByteArray} {c r : Cursor} {u : Unit} :
    (bytes lit).run c = .ok u r ↔ lit.data.toList <+: c.rest ∧ r = c.drop lit.size := by
  cases u
  show bytesAux lit 0 c = .ok () r ↔ _
  have := bytesAux_eq_ok_iff lit 0 c r
  simpa using this

theorem run_bytes_of_prefix {lit : ByteArray} {c : Cursor} (h : lit.data.toList <+: c.rest) :
    (bytes lit).run c = .ok () (c.drop lit.size) :=
  run_bytes_eq_ok_iff.mpr ⟨h, rfl⟩

theorem run_bytes_eq_err_iff {lit : ByteArray} {c : Cursor} :
    (∃ e, (bytes lit).run c = .err e) ↔ ¬ lit.data.toList <+: c.rest := by
  constructor
  · rintro ⟨e, he⟩ hp
    rw [run_bytes_of_prefix hp] at he; cases he
  · intro hn
    cases h : (bytes lit).run c with
    | ok u r => exact absurd (run_bytes_eq_ok_iff.mp h).1 hn
    | err e => exact ⟨e, rfl⟩

private theorem bytesAux_err (lit : ByteArray) (i : Nat) (c : Cursor) :
    ∀ e, bytesAux lit i c = .err e → c.pos ≤ e.pos ∧ e.context = [] := by
  induction i, c using bytesAux.induct lit with
  | case1 i c hi h heq ih =>
    intro e he
    rw [bytesAux, dite_eq_left hi, dite_eq_left h, ite_eq_left heq] at he
    have := ih e he
    exact ⟨Nat.le_trans (Nat.le_succ _) this.1, this.2⟩
  | case2 i c hi h hne =>
    intro e he
    rw [bytesAux, dite_eq_left hi, dite_eq_left h, ite_eq_right hne] at he
    cases he; exact ⟨Nat.le_refl _, rfl⟩
  | case3 i c hi h =>
    intro e he
    rw [bytesAux, dite_eq_left hi, dite_eq_right h] at he
    cases he; exact ⟨Nat.le_refl _, rfl⟩
  | case4 i c hi =>
    intro e he
    rw [bytesAux, dite_eq_right hi] at he
    cases he

/-- **Where `bytes` fails.** A failure is reported at or after the cursor (at
the first byte that differs, or at the end of input), and carries no context
frame. The expectation text is not specified. -/
theorem run_bytes_err {lit : ByteArray} {c : Cursor} {e : Error}
    (h : (bytes lit).run c = .err e) : c.pos ≤ e.pos ∧ e.context = [] :=
  bytesAux_err lit 0 c e h

/-- … and exactly at the cursor when the very first byte already differs (or
none remains). This is what lets a choice between literals report the furthest
failure predictably. -/
theorem run_bytes_eq_err_of_head {lit : ByteArray} {c : Cursor} (h0 : 0 < lit.size)
    (hx : c.rest.head? ≠ some lit[0]) :
    ∃ s, (bytes lit).run c = .err { pos := c.pos, expected := s } := by
  show ∃ s, bytesAux lit 0 c = _
  rw [bytesAux, dite_eq_left h0]
  split
  · next h =>
    have hne : c.curr h ≠ lit[0] := by
      intro heq; apply hx; rw [Cursor.rest_eq_cons c h, heq]; rfl
    rw [ite_eq_right hne]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

@[simp] theorem run_bytes1 (lit : ByteArray) (h : 0 < lit.size) : (bytes1 lit h).run = (bytes lit).run :=
  (rfl)

theorem str_eq (s : String) : str s = bytes s.toUTF8 := (rfl)

private theorem takeAux_eq_ok (n : Nat) (acc : ByteArray) (c : Cursor) (h : n ≤ c.remaining) :
    takeAux n acc c = .ok ⟨(acc.data.toList ++ c.rest.take n).toArray⟩ (c.drop n) := by
  induction n generalizing acc c with
  | zero => simp [takeAux]
  | succ n ih =>
    have hn : c.hasNext = true := by
      simp only [Cursor.hasNext, Cursor.remaining] at h ⊢; simp; omega
    simp only [takeAux, hn, dite_true]
    have hr := Cursor.rest_eq_cons c hn
    rw [ih _ _ (by rw [Cursor.next_eq_drop, Cursor.remaining_drop]; omega), hr,
      Cursor.next_eq_drop, Cursor.drop_drop]
    simp [ByteArray.push, Nat.add_comm]

private theorem takeAux_err (n : Nat) (acc : ByteArray) (c : Cursor) (h : c.remaining < n) :
    ∃ e, takeAux n acc c = .err e := by
  induction n generalizing acc c with
  | zero => omega
  | succ n ih =>
    simp only [takeAux]
    split
    · next hn =>
      exact ih _ _ (by rw [Cursor.next_eq_drop, Cursor.remaining_drop]
                       have := (Cursor.hasNext_iff c).mp hn
                       simp only [Cursor.remaining] at h ⊢; omega)
    · exact ⟨_, rfl⟩

/-- **`take n`, completely**: with at least `n` bytes left it returns the next
`n` and stops after them; with fewer it fails — never a short value. -/
theorem run_take_of_le {n : Nat} {c : Cursor} (h : n ≤ c.remaining) :
    (take n).run c = .ok ⟨(c.rest.take n).toArray⟩ (c.drop n) := by
  simp only [take]
  rw [takeAux_eq_ok n _ c h]
  simp

theorem run_take_of_lt {n : Nat} {c : Cursor} (h : c.remaining < n) :
    ∃ e, (take n).run c = .err e :=
  takeAux_err n _ c h

/-! ## Repetition

`many p` runs `p` until it fails. Its semantics is the big-step relation
`ManyRun p c xs r`: starting at `c`, repeated runs of `p` return `xs` and leave
the cursor at `r`. -/

/-- **The big-step semantics of `many`.** `stop`: `p` fails, nothing is
collected and the cursor stays. `step`: `p` succeeds and moves the cursor
closer to the end, and the repetition continues from there. `stall`: `p`
succeeds *without* moving closer to the end — impossible for a parser that
`Advances`, and stated so that the characterisation holds for every parser; the
item is kept and the repetition stops. -/
inductive ManyRun (p : Parser true α) : Cursor → List α → Cursor → Prop where
  | stop {c : Cursor} {e : Error} : p.run c = .err e → ManyRun p c [] c
  | step {c m r : Cursor} {a : α} {xs : List α} :
      p.run c = .ok a m → m.remaining < c.remaining → ManyRun p m xs r → ManyRun p c (a :: xs) r
  | stall {c m : Cursor} {a : α} :
      p.run c = .ok a m → ¬ m.remaining < c.remaining → ManyRun p c [a] m

/-- A parser that, whenever it succeeds, leaves strictly less input than it was
given. This is what `many` needs of its argument, and what every `Parser true`
built from this library satisfies (`Advances.of_consuming`). -/
def Advances (p : Parser b₁ α) : Prop :=
  ∀ (c : Cursor) (a : α) (r : Cursor), p.run c = .ok a r → r.remaining < c.remaining

theorem Advances.of_consuming {p : Parser b₁ α} (hc : Theory.Consuming p)
    (hp : Theory.Preserves p) : Advances p := by
  intro c a r h
  have h1 := hc c a r h
  have h2 := hp c a r h
  have := r.hle
  simp only [Cursor.remaining]
  rw [h2] at this ⊢
  omega

theorem advances_satisfy (pred : UInt8 → Bool) (e : String) : Advances (satisfy pred e) := by
  intro c a r h
  obtain ⟨h1, -, rfl⟩ := run_satisfy_eq_ok_iff.mp h
  have : 0 < c.remaining := by
    rw [← Cursor.length_rest]; cases hc : c.rest <;> simp_all
  rw [Cursor.remaining_drop]; omega

theorem advances_bytes1 (lit : ByteArray) (h0 : 0 < lit.size) : Advances (bytes1 lit h0) := by
  intro c a r h
  have h : (bytes lit).run c = .ok a r := h
  obtain ⟨hp, rfl⟩ := run_bytes_eq_ok_iff.mp h
  have := hp.length_le
  simp only [Cursor.length_rest, Array.length_toList, ByteArray.size_data] at this
  rw [Cursor.remaining_drop]; omega

/-- `bytes1` consumes: its `true` index, earned from the law. -/
theorem bytes1_consuming (lit : ByteArray) (h0 : 0 < lit.size) : Theory.Consuming (bytes1 lit h0) := by
  intro c a r h
  rw [run_bytes1] at h
  obtain ⟨hp, rfl⟩ := run_bytes_eq_ok_iff.mp h
  have := hp.length_le
  have hle := c.hle
  simp only [Cursor.length_rest, Array.length_toList, ByteArray.size_data, Cursor.remaining] at this
  rw [Cursor.pos_drop]; omega

theorem advances_takeWhile1 (pred : UInt8 → Bool) (e : String) : Advances (takeWhile1 pred e) := by
  intro c a r h
  have hne : c.rest.takeWhile pred ≠ [] := by
    intro h0
    obtain ⟨err, he⟩ := run_takeWhile1_eq_err_iff.mpr h0
    rw [he] at h; cases h
  rw [run_takeWhile1_of_ne_nil hne, run_takeWhile] at h
  cases h
  have h1 : 0 < (c.rest.takeWhile pred).length := List.length_pos_iff.mpr hne
  have h2 : (c.rest.takeWhile pred).length ≤ c.rest.length := by
    have := congrArg List.length (List.takeWhile_append_dropWhile (p := pred) (l := c.rest))
    rw [List.length_append] at this; omega
  rw [Cursor.length_rest] at h2
  rw [Cursor.remaining_drop]; omega

private theorem manyAux_spec (p : Parser true α) (acc : Array α) (c : Cursor) :
    ∃ xs, ManyRun p c xs (manyAux p acc c).2 ∧ (manyAux p acc c).1 = acc ++ xs.toArray := by
  rw [manyAux]
  split
  · next e he => exact ⟨[], .stop he, by simp⟩
  · next a m he =>
    split
    · next hlt =>
      obtain ⟨xs, h1, h2⟩ := manyAux_spec p (acc.push a) m
      exact ⟨a :: xs, .step he hlt h1, by rw [h2]; simp⟩
    · next hlt => exact ⟨[a], .stall he hlt, by simp⟩
  termination_by c.remaining
  decreasing_by assumption

/-- `ManyRun` is functional: a repetition has one outcome. -/
theorem ManyRun.det {p : Parser true α} {c r s : Cursor} {xs ys : List α}
    (h1 : ManyRun p c xs r) (h2 : ManyRun p c ys s) : xs = ys ∧ r = s := by
  induction h1 generalizing ys s with
  | stop he =>
    cases h2 with
    | stop _ => exact ⟨rfl, rfl⟩
    | step h _ _ => rw [he] at h; cases h
    | stall h _ => rw [he] at h; cases h
  | step ha hlt _ ih =>
    cases h2 with
    | stop he => rw [he] at ha; cases ha
    | step hb _ hm =>
      rw [ha] at hb; cases hb
      obtain ⟨rfl, rfl⟩ := ih hm
      exact ⟨rfl, rfl⟩
    | stall hb hn => rw [ha] at hb; cases hb; exact absurd hlt hn
  | stall ha hn =>
    cases h2 with
    | stop he => rw [he] at ha; cases ha
    | step hb hlt _ => rw [ha] at hb; cases hb; exact absurd hlt hn
    | stall hb _ => rw [ha] at hb; cases hb; exact ⟨rfl, rfl⟩

/-- `ManyRun` is total: every repetition has an outcome. -/
theorem ManyRun.total (p : Parser true α) (c : Cursor) : ∃ xs r, ManyRun p c xs r := by
  obtain ⟨xs, h, -⟩ := manyAux_spec p #[] c
  exact ⟨xs, _, h⟩

/-- **Maximal munch.** For a parser that advances, a repetition stops exactly
where `p` fails: `many` never gives up early and returns a short list. -/
theorem ManyRun.stops {p : Parser true α} (hp : Advances p) {c r : Cursor} {xs : List α}
    (h : ManyRun p c xs r) : ∃ e, p.run r = .err e := by
  induction h with
  | stop he => exact ⟨_, he⟩
  | step _ _ _ ih => exact ih
  | stall ha hn => exact absurd (hp _ _ _ ha) hn

/-- **`many`, completely**: it always succeeds, and its value and stopping point
are the outcome of the repetition. -/
theorem run_many_eq_ok_iff {p : Parser true α} {c r : Cursor} {xs : Array α} :
    (many p).run c = .ok xs r ↔ ManyRun p c xs.toList r := by
  obtain ⟨ys, hy, heq⟩ := manyAux_spec p #[] c
  have hrun : (many p).run c = .ok (manyAux p #[] c).1 (manyAux p #[] c).2 := rfl
  rw [hrun, heq]
  constructor
  · intro h; cases h; simpa using hy
  · intro h
    obtain ⟨rfl, rfl⟩ := ManyRun.det hy h
    simp

theorem run_many_of_err {p : Parser true α} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (many p).run c = .ok #[] c :=
  run_many_eq_ok_iff.mpr (.stop h)

theorem run_many_of_ok {p : Parser true α} {c m r : Cursor} {a : α} {xs : Array α}
    (h : p.run c = .ok a m) (hlt : m.remaining < c.remaining) (hm : (many p).run m = .ok xs r) :
    (many p).run c = .ok (#[a] ++ xs) r :=
  run_many_eq_ok_iff.mpr (by simpa using ManyRun.step h hlt (run_many_eq_ok_iff.mp hm))

theorem run_many_of_stall {p : Parser true α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) (hn : ¬ m.remaining < c.remaining) : (many p).run c = .ok #[a] m :=
  run_many_eq_ok_iff.mpr (by simpa using ManyRun.stall h hn)

/-- `many` never fails. -/
theorem run_many_exists (p : Parser true α) (c : Cursor) : ∃ xs r, (many p).run c = .ok xs r := by
  obtain ⟨xs, r, h⟩ := ManyRun.total p c
  exact ⟨xs.toArray, r, run_many_eq_ok_iff.mpr (by simpa using h)⟩

/-- **`many` is the only parser satisfying its step laws.** Any `q` that, like
`many p`, returns nothing where `p` fails, prepends `p`'s value to its own result
where `p` advances, and stops after a stalled item, *is* `many p`. So the three
laws above are a complete specification of `many`, not a partial description. -/
theorem many_unique {p : Parser true α} {q : Parser false (Array α)}
    (h_stop : ∀ c e, p.run c = .err e → q.run c = .ok #[] c)
    (h_step : ∀ c a m, p.run c = .ok a m → m.remaining < c.remaining →
      ∀ xs r, q.run m = .ok xs r → q.run c = .ok (#[a] ++ xs) r)
    (h_stall : ∀ c a m, p.run c = .ok a m → ¬ m.remaining < c.remaining → q.run c = .ok #[a] m) :
    q = many p := by
  apply ext
  intro c
  obtain ⟨xs, r, h⟩ := ManyRun.total p c
  have hm : (many p).run c = .ok xs.toArray r := run_many_eq_ok_iff.mpr (by simpa using h)
  rw [hm]
  clear hm
  induction h with
  | stop he => exact h_stop _ _ he
  | step ha hlt _ ih => simpa using h_step _ _ _ ha hlt _ _ ih
  | stall ha hn => simpa using h_stall _ _ _ ha hn

/-- **`many` stops exactly where `p` fails**, for a parser that advances: what
follows a `many` is never something `p` would have accepted. -/
theorem run_many_stops {p : Parser true α} (hp : Advances p) {c r : Cursor} {xs : Array α}
    (h : (many p).run c = .ok xs r) : ∃ e, p.run r = .err e :=
  (run_many_eq_ok_iff.mp h).stops hp

private theorem manyAux_append (p : Parser true α) (acc : Array α) (c : Cursor) :
    manyAux p acc c = (acc ++ (manyAux p #[] c).1, (manyAux p #[] c).2) := by
  obtain ⟨xs, h1, h2⟩ := manyAux_spec p acc c
  obtain ⟨ys, h3, h4⟩ := manyAux_spec p #[] c
  obtain ⟨rfl, hr⟩ := ManyRun.det h1 h3
  refine Prod.ext ?_ hr
  show (manyAux p acc c).1 = acc ++ (manyAux p #[] c).1
  rw [h2, h4]; simp

/-- `many1 p` is `p`, then `many p`. -/
theorem many1_eq (p : Parser true α) :
    many1 p = bind p (fun a => map (fun xs => #[a] ++ xs) (many p)) :=
  ext fun c => by
    rw [run_bind]
    simp only [many1]
    cases p.run c with
    | err e => rfl
    | ok a m =>
      dsimp only
      rw [manyAux_append]
      rfl

private theorem skipManyAux_eq (p : Parser true α) (acc : Array α) (c : Cursor) :
    skipManyAux p c = (manyAux p acc c).2 := by
  rw [skipManyAux, manyAux]
  split
  · rfl
  · next a m he =>
    split
    · next hlt => exact skipManyAux_eq p (acc.push a) m
    · rfl
  termination_by c.remaining
  decreasing_by assumption

/-- `skipMany p` is `many p` with the values discarded. -/
theorem skipMany_eq (p : Parser true α) : skipMany p = map (fun _ => ()) (many p) :=
  ext fun c => by
    simp only [skipMany, run_map, many, skipManyAux_eq p #[] c]

/-- `skipMany p` after an item that advanced continues from where it stopped. -/
theorem run_skipMany_of_ok {p : Parser true α} {c m : Cursor} {a : α}
    (h : p.run c = .ok a m) (hlt : m.remaining < c.remaining) :
    (skipMany p).run c = (skipMany p).run m := by
  obtain ⟨xs, r, hm⟩ := run_many_exists p m
  rw [skipMany_eq, run_map_of_ok (run_many_of_ok h hlt hm), run_map_of_ok hm]

/-- `skipMany p` where `p` fails at once consumes nothing. -/
theorem run_skipMany_of_err {p : Parser true α} {c : Cursor} {e : Error}
    (h : p.run c = .err e) : (skipMany p).run c = .ok () c := by
  rw [skipMany_eq, run_map_of_ok (run_many_of_err h)]

/-- `sepBy1 p sep` is `p`, then `many (sep *> p)`. -/
theorem sepBy1_eq (p : Parser true α) (sep : Parser true β) :
    sepBy1 p sep = bind p (fun a => map (fun xs => #[a] ++ xs) (many (seqRight sep p))) :=
  ext fun c => by
    rw [run_bind]
    simp only [sepBy1]
    cases p.run c with
    | err e => rfl
    | ok a m =>
      dsimp only
      rw [manyAux_append]
      rfl

/-- `sepBy p sep` is `sepBy1 p sep`, or nothing. -/
theorem sepBy_eq (p : Parser true α) (sep : Parser true β) :
    sepBy p sep = orElse (sepBy1 p sep) (Parser.pure #[]) :=
  ext fun c => by
    simp only [sepBy, run_orElse]
    cases (sepBy1 p sep).run c <;> rfl

private theorem manyUpToAux_iff {p : Parser true α} (hp : Advances p) {c r : Cursor}
    {xs : List α} (hrun : ManyRun p c xs r) :
    ∀ (n : Nat) (acc ys : Array α) (s : Cursor),
      manyUpToAux p n acc c = .ok ys s ↔ xs.length ≤ n ∧ ys = acc ++ xs.toArray ∧ s = r := by
  induction hrun with
  | @stop c' _ he =>
    intro n acc ys s
    have h0 : manyUpToAux p n acc c' = .ok acc c' := by
      cases n <;> simp only [manyUpToAux, he]
    rw [h0]
    constructor
    · intro h; cases h; simp
    · rintro ⟨-, rfl, rfl⟩; simp
  | step ha _ _ ih =>
    intro n acc ys s
    cases n with
    | zero => simp [manyUpToAux, ha]
    | succ n =>
      simp only [manyUpToAux, ha]
      rw [ih n (acc.push _) ys s]
      simp
  | stall ha hn => exact absurd (hp _ _ _ ha) hn

/-- **Bounded repetition refuses rather than truncates.** For a parser that
advances, `manyUpTo p n` succeeds exactly when `many p` does with at most `n`
items, with the same result… -/
theorem run_manyUpTo_eq_ok_iff {p : Parser true α} (hp : Advances p) {n : Nat} {c r : Cursor}
    {xs : Array α} :
    (manyUpTo p n).run c = .ok xs r ↔ (many p).run c = .ok xs r ∧ xs.size ≤ n := by
  obtain ⟨ys, s, hrun⟩ := ManyRun.total p c
  have hm : (many p).run c = .ok ys.toArray s := run_many_eq_ok_iff.mpr (by simpa using hrun)
  simp only [manyUpTo]
  rw [manyUpToAux_iff hp hrun n #[] xs r, hm]
  constructor
  · rintro ⟨h1, rfl, rfl⟩; simpa using h1
  · rintro ⟨h1, h2⟩
    cases h1
    simpa using h2

/-- …and fails exactly when there are more than `n`: a long input is an error,
never a silently shortened list. -/
theorem run_manyUpTo_eq_err_iff {p : Parser true α} (hp : Advances p) {n : Nat} {c : Cursor} :
    (∃ e, (manyUpTo p n).run c = .err e) ↔ ∃ xs r, (many p).run c = .ok xs r ∧ n < xs.size := by
  obtain ⟨ys, s, hrun⟩ := ManyRun.total p c
  have hm : (many p).run c = .ok ys.toArray s := run_many_eq_ok_iff.mpr (by simpa using hrun)
  constructor
  · rintro ⟨e, he⟩
    refine ⟨_, _, hm, ?_⟩
    apply Classical.byContradiction
    intro hle
    have := (run_manyUpTo_eq_ok_iff hp (n := n)).mpr ⟨hm, by simpa using hle⟩
    rw [he] at this; cases this
  · rintro ⟨xs, r, h1, h2⟩
    cases h : (manyUpTo p n).run c with
    | err e => exact ⟨e, rfl⟩
    | ok ys' s' =>
      obtain ⟨h3, h4⟩ := (run_manyUpTo_eq_ok_iff hp).mp h
      rw [h1] at h3; cases h3
      omega

/-! ## Entry points -/

theorem runOn_eq (p : Parser b₁ α) (b : ByteArray) : p.runOn b = p.run (Cursor.ofByteArray b) := (rfl)

theorem parseCompleteStr_eq (p : Parser b₁ α) (s : String) :
    p.parseCompleteStr s = p.parseComplete s.toUTF8 := (rfl)

/-- `parseComplete`'s defining equation, from a run that succeeded: it checks
that the parser stopped at the end of the input. -/
theorem parseComplete_of_run_ok {p : Parser b₁ α} {b : ByteArray} {v : α} {r : Cursor}
    (h : p.run (Cursor.ofByteArray b) = .ok v r) :
    p.parseComplete b =
      if r.pos = b.size then .ok v else .error { pos := r.pos, expected := "end of input" } := by
  simp only [parseComplete, runOn, h]

/-- … and from a run that failed: the parser's own error. -/
theorem parseComplete_of_run_err {p : Parser b₁ α} {b : ByteArray} {e : Error}
    (h : p.run (Cursor.ofByteArray b) = .err e) : p.parseComplete b = .error e := by
  simp only [parseComplete, runOn, h]

/-- **`parseComplete`, completely**: it returns `v` exactly when `p` returns `v`
from the start of the input and stops at its end. -/
theorem parseComplete_eq_ok_iff {p : Parser b₁ α} {b : ByteArray} {v : α} :
    p.parseComplete b = .ok v ↔ ∃ r, p.run (Cursor.ofByteArray b) = .ok v r ∧ r.pos = b.size := by
  simp only [parseComplete, runOn]
  cases h : p.run (Cursor.ofByteArray b) with
  | ok a r =>
    by_cases hr : r.pos = b.size
    · simp only [hr, ite_true, Except.ok.injEq]
      exact ⟨fun h => ⟨r, by rw [h], hr⟩, fun ⟨r', h1, _⟩ => by cases h1; rfl⟩
    · simp only [hr, ite_false, reduceCtorEq, false_iff, not_exists, not_and]
      intro r' h1 h2; cases h1; exact hr h2
  | err e => simp

/-- The same, for a parser that keeps its input (every parser of this library):
"stops at the end" is "nothing remains". -/
theorem parseComplete_eq_ok_iff_of_preserves {p : Parser b₁ α} (hp : Theory.Preserves p)
    {b : ByteArray} {v : α} :
    p.parseComplete b = .ok v ↔ ∃ r, p.run (Cursor.ofByteArray b) = .ok v r ∧ r.rest = [] := by
  rw [parseComplete_eq_ok_iff]
  constructor
  · rintro ⟨r, h1, h2⟩
    have hi := hp _ _ _ h1
    refine ⟨r, h1, (Cursor.rest_eq_nil_iff_pos r).mpr ?_⟩
    rw [hi, h2]; rfl
  · rintro ⟨r, h1, h2⟩
    have hi := hp _ _ _ h1
    refine ⟨r, h1, ?_⟩
    rw [(Cursor.rest_eq_nil_iff_pos r).mp h2, hi]; rfl

/-- `parseComplete` fails with `p`'s own error, or at the first unconsumed byte. -/
theorem parseComplete_eq_error_iff {p : Parser b₁ α} {b : ByteArray} {e : Error} :
    p.parseComplete b = .error e ↔
      p.run (Cursor.ofByteArray b) = .err e ∨
      ∃ v r, p.run (Cursor.ofByteArray b) = .ok v r ∧ r.pos ≠ b.size ∧
        e = { pos := r.pos, expected := "end of input" } := by
  simp only [parseComplete, runOn]
  cases h : p.run (Cursor.ofByteArray b) with
  | ok a r =>
    by_cases hr : r.pos = b.size
    · simp [hr]
    · simp only [hr, ite_false, Except.error.injEq, reduceCtorEq, false_or]
      constructor
      · intro he; exact ⟨a, r, rfl, hr, he.symm⟩
      · rintro ⟨v, r', h1, -, rfl⟩; cases h1; rfl
  | err e' => simp [eq_comm]

/-! ## The laws have teeth

Two `Formality.Spec`s, one per repetition guarantee that a plausible
implementation gets wrong. Each property is stated over *implementations* of
the combinator, holds of ours, and rejects the mistake named. -/

/-- A repetition is **maximal**: for an element parser that advances, it stops
only where the element parser fails. -/
def Maximal (many' : Parser true UInt8 → Parser false (Array UInt8)) : Prop :=
  ∀ p, Advances p → ∀ c xs r, (many' p).run c = .ok xs r → ∃ e, p.run r = .err e

/-- The mistake: a repetition that gives up after one item — what `many` would
silently become if its index were unsound (`Theory`, "Consumption composes"). -/
def manyAtMostOne (p : Parser true UInt8) : Parser false (Array UInt8) :=
  map Option.toArray (optional p)

private theorem anyByte_run_12 :
    anyByte.run (Cursor.ofByteArray ⟨#[1, 2]⟩) = .ok 1 ((Cursor.ofByteArray ⟨#[1, 2]⟩).drop 1) :=
  run_anyByte_eq_ok_iff.mpr ⟨by simp, rfl⟩

/-- **`many` is maximal; stopping after one item is not.** -/
def manyMaximalSpec : Formality.Spec (Parser true UInt8 → Parser false (Array UInt8)) where
  prop := Maximal
  impl := many
  satisfies := fun _ hp _ _ _ h => run_many_stops hp h
  counter := manyAtMostOne
  rejects := fun h => by
    have hrun : (manyAtMostOne anyByte).run (Cursor.ofByteArray ⟨#[1, 2]⟩) =
        .ok #[1] ((Cursor.ofByteArray ⟨#[1, 2]⟩).drop 1) :=
      run_map_of_ok (run_optional_of_ok anyByte_run_12)
    obtain ⟨e, he⟩ := h anyByte (advances_satisfy _ _) _ _ _ hrun
    have h2 : anyByte.run ((Cursor.ofByteArray ⟨#[1, 2]⟩).drop 1) =
        .ok 2 (((Cursor.ofByteArray ⟨#[1, 2]⟩).drop 1).drop 1) :=
      run_anyByte_eq_ok_iff.mpr ⟨by simp, rfl⟩
    rw [h2] at he; cases he

/-- A bounded repetition **refuses rather than truncates**: whatever it returns,
`many` returns too — so a long input never comes back as a shortened list. -/
def RefusesOverflow (upTo : Parser true UInt8 → Nat → Parser false (Array UInt8)) : Prop :=
  ∀ p n, Advances p → ∀ c xs r, (upTo p n).run c = .ok xs r → (many p).run c = .ok xs r

/-- The mistake the `manyUpTo` docstring warns of: keep the first `n` items and
carry on — "how a length-confusion bug is born". -/
def manyTruncating (p : Parser true UInt8) (n : Nat) : Parser false (Array UInt8) :=
  map (fun xs => xs.extract 0 n) (many p)

/-- **`manyUpTo` refuses an overflow; truncating does not.** -/
def manyUpToSpec : Formality.Spec (Parser true UInt8 → Nat → Parser false (Array UInt8)) where
  prop := RefusesOverflow
  impl := manyUpTo
  satisfies := fun _ _ hp _ _ _ h => ((run_manyUpTo_eq_ok_iff hp).mp h).1
  counter := manyTruncating
  rejects := fun h => by
    let c := Cursor.ofByteArray ⟨#[1]⟩
    have h1 : anyByte.run c = .ok 1 (c.drop 1) := run_anyByte_eq_ok_iff.mpr ⟨by simp [c], rfl⟩
    have h2 : (many anyByte).run (c.drop 1) = .ok #[] (c.drop 1) :=
      run_many_of_err (e := { pos := (c.drop 1).pos, expected := "any byte (got end of input)" })
        (by rw [anyByte_eq, run_satisfy]; simp [c])
    have hm : (many anyByte).run c = .ok #[1] (c.drop 1) := by
      have := run_many_of_ok h1 (by rw [Cursor.remaining_drop]; simp [c, Cursor.remaining]; decide) h2
      simpa using this
    have ht : (manyTruncating anyByte 0).run c = .ok #[] (c.drop 1) := by
      simp only [manyTruncating]; rw [run_map_of_ok hm]; rfl
    have := h anyByte 0 (advances_satisfy _ _) _ _ _ ht
    rw [hm] at this; cases this

end Parser
end Parse
