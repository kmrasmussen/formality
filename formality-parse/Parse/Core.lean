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
# The core parser type

A parser is a **pure total function** from a cursor into a result. Nothing here
is `partial`, nothing here is `IO`, and nothing here can panic: every array
access goes through a proof-carrying `getElem` or an `Option`.

## Why not `Std.Internal.Parsec`?

Std ships `Std.Internal.Parsec` (Basic/String/ByteArray, ~800 lines) and it is a
good ergonomic parser library. It is not usable as a *foundation for proofs*, for
one blunt reason: ten of its definitions are `partial def`.

```
$ grep -n partial .../Std/Internal/Parsec/*.lean
Basic.lean:153:      partial def manyCore
Basic.lean:248:      partial def manyCharsCore
ByteArray.lean:130:  private partial def digitsCore
ByteArray.lean:190:  private partial def skipWs
ByteArray.lean:219:  private partial def scanWhile
ByteArray.lean:233:  private partial def scanWhileUpTo
ByteArray.lean:250:  partial def takeWhile
ByteArray.lean:270:  partial def skipWhile
ByteArray.lean:290:  partial def takeWhileUpTo
ByteArray.lean:350:  partial def skipWhileUpTo
```

A `partial def` is compiled to an opaque constant. Its equations are not
available to the kernel, so *no theorem about its behaviour can be stated*, let
alone proved. `Parsec.many` is exactly the combinator whose termination is in
question — `many (pure 0)` diverges — and it is the one that is `partial`.

So this library re-derives the combinator layer with termination proofs. It is
not a fork of Parsec and not an attempt to beat it on ergonomics; where you do
not need proofs, use Parsec.

## The termination argument

The parser type is indexed by a `Bool` saying whether the parser is
**guaranteed to consume at least one byte on success**:

```
Parser (consumes : Bool) (α : Type)
```

`many p` is only well-typed when `p : Parser true α`. So `many (pure 0)` — the
classic divergence — is a **type error**, not a runtime hang. The recursion in
`many` then terminates structurally on `input.size - pos`, which strictly
decreases at every step because the index says `p` moved the cursor.

The index is not merely a promise: `Parse.Theory` proves that every `Parser true`
constructed by these combinators really does advance the cursor
(`Theory.consumes_sound`), so the index cannot lie about a parser built from this
API.

## What is exposed

Exposure means interface: a body is exported because it *is* what a client is
entitled to compute with, never because some client happened to evaluate it
(NOTES.md, "What is exposed, and why", for the table and its measurement).

* **Interface types**: `Cursor`, `Error`, `Result`, `Parser` — structures, whose
  fields are the interface.
* **Specification vocabulary**: `Cursor.remaining`, `Cursor.hasNext` (and, in
  `Parse.Laws`, `Cursor.rest`, `Cursor.drop`) — every law is stated in them.
* **Index bookkeeping**: `weaken`, `cast` — the same parser at another type.
* **Aliases**: `byte`, `anyByte`, `seqRight`, `seqLeft`, `str` — each body is an
  equation in other combinators, so exposing it hides nothing.
* **Hidden** — every other combinator and worker (`bind`, `map`, `orElse`,
  `satisfy`, `many`/`manyAux`, `bytes`/`bytesAux`, `takeWhile`/`takeWhileAux`,
  `take`/`takeAux`, `parseComplete`, `runOn`, `Cursor.ofByteArray`/`curr`/
  `next`, …). What each *returns* is stated in `Parse.Laws` (and what it does to
  the cursor in `Parse.Theory`); a client proves through those laws, never by
  unfolding a body, so the bodies are free to change. A client that needs a
  closed parse *evaluated by the kernel* does it in a plain (non-`module`)
  file, which sees every body (formality-rfc8259's `KernelChecked`,
  formality-rfc9112's, formality-url's `QueryKernel`).
-/

namespace Parse

/-- Parser input: the whole byte array, plus the current offset.

`pos` is allowed to equal `input.size` (end of input) but the invariant `hle`
forbids it from running past the end. Every consuming combinator preserves it,
which is how "a parser never reads beyond its input" is enforced *structurally*
rather than by a bounds check that might be forgotten. -/
structure Cursor where
  input : ByteArray
  pos   : Nat
  hle   : pos ≤ input.size

instance : Inhabited Cursor where
  default := { input := ByteArray.empty, pos := 0, hle := Nat.le_refl 0 }

instance : Repr Cursor where
  reprPrec c _ := s!"Cursor(pos={c.pos}, size={c.input.size})"

namespace Cursor

/-- How many bytes remain. This is the termination measure for every recursive
combinator in the library. `@[expose]`d: specification vocabulary — the
measure every termination argument and every law's length bound is stated in;
its body is its meaning. -/
@[inline, expose] def remaining (c : Cursor) : Nat := c.input.size - c.pos

/-- Are there bytes left? `@[expose]`d: specification vocabulary — the test
every proof-carrying access is guarded by (`curr`, `next` take its proof). -/
@[inline, expose] def hasNext (c : Cursor) : Bool := c.pos < c.input.size

theorem hasNext_iff (c : Cursor) : c.hasNext = true ↔ c.pos < c.input.size := by
  simp [hasNext]

/-- The byte under the cursor, given a proof there is one. Total: no `panic`,
no `get!`, no default byte papering over an out-of-range read. -/
@[inline] def curr (c : Cursor) (h : c.hasNext = true) : UInt8 :=
  c.input[c.pos]'(by simpa [hasNext] using h)

/-- Advance one byte, given a proof there is one. -/
@[inline] def next (c : Cursor) (h : c.hasNext = true) : Cursor :=
  { input := c.input, pos := c.pos + 1, hle := by
      have : c.pos < c.input.size := by simpa [hasNext] using h
      omega }

/-- A cursor at the start of `b`. -/
@[inline] def ofByteArray (b : ByteArray) : Cursor :=
  { input := b, pos := 0, hle := Nat.zero_le _ }

/-- `next` moves the offset by one … -/
theorem next_pos (c : Cursor) (h : c.hasNext = true) : (c.next h).pos = c.pos + 1 := (rfl)
/-- … over the same input. With `Cursor.ext` these two determine `next`. -/
theorem next_input (c : Cursor) (h : c.hasNext = true) : (c.next h).input = c.input := (rfl)

/-- `curr` is the byte at the offset. The characterisation of `curr`, so that
no client needs its body. -/
theorem curr_eq (c : Cursor) (h : c.hasNext = true) :
    c.curr h = c.input[c.pos]'(by simpa [hasNext] using h) := (rfl)

/-- Advancing strictly decreases the measure. The engine of every termination
proof in the library. -/
theorem next_remaining_lt (c : Cursor) (h : c.hasNext = true) :
    (c.next h).remaining < c.remaining := by
  have hp : c.pos < c.input.size := by simpa [hasNext] using h
  simp [remaining, next]
  omega

end Cursor

/-- A parse error: *where* it happened and *what was expected*. Carrying the
expectation set (not just "failed") is what makes an error message actionable. -/
structure Error where
  /-- Byte offset into the original input. -/
  pos : Nat
  /-- What the parser was looking for, e.g. `"digit"`, `"'='"`. -/
  expected : String
  /-- Optional additional context, innermost first, e.g. `["cookie-pair", "Cookie header"]`. -/
  context : List String := []
deriving Repr, Inhabited, DecidableEq

instance : ToString Error where
  toString e :=
    let ctx := if e.context.isEmpty then "" else s!" (in {String.intercalate " < " e.context})"
    s!"at byte {e.pos}: expected {e.expected}{ctx}"

/-- The result of running a parser. -/
inductive Result (α : Type) where
  /-- Success: the value and the cursor *after* what was consumed. -/
  | ok (val : α) (rest : Cursor)
  /-- Failure. -/
  | err (e : Error)
deriving Inhabited

/-- `Parser c α` parses an `α`. When `c = true` the parser is guaranteed to
consume at least one byte whenever it succeeds — the property that makes `many`
terminate.

It is a plain structure wrapping a total function, so:
* it cannot be `partial`;
* it cannot loop, because every recursive combinator below has a decreasing
  measure the kernel checks;
* it cannot panic, because it never indexes without a proof.

The `Bool` index is *phantom* in the runtime representation (`run` ignores it),
so indexing costs nothing at run time. -/
structure Parser (consumes : Bool) (α : Type) where
  run : Cursor → Result α

namespace Parser

variable {α β : Type} {c₁ c₂ : Bool}

/-! ## Running a parser -/

/-- Run a parser over a whole byte array. -/
@[inline] def runOn (p : Parser c₁ α) (b : ByteArray) : Result α :=
  p.run (Cursor.ofByteArray b)

/-- Run a parser over a byte array, requiring it to consume everything.
This is the entry point you want for a complete message: a parser that
succeeds having read only a prefix has, in a security context, ignored an
attacker-controlled tail. -/
def parseComplete (p : Parser c₁ α) (b : ByteArray) : Except Error α :=
  match p.runOn b with
  | .ok v rest =>
      if rest.pos = b.size then .ok v
      else .error { pos := rest.pos, expected := "end of input" }
  | .err e => .error e

/-- Convenience for text: parse a `String` via its UTF-8 bytes. -/
def parseCompleteStr (p : Parser c₁ α) (s : String) : Except Error α :=
  parseComplete p s.toUTF8

/-! ## Primitive parsers -/

/-- Succeed without consuming. Necessarily `Parser false`. -/
@[inline] def pure (a : α) : Parser false α := ⟨fun c => .ok a c⟩

/-- Fail with an expectation. Its index is polymorphic: a parser that never
succeeds vacuously satisfies "consumes on success". -/
@[inline] def fail (expected : String) : Parser c₁ α :=
  ⟨fun c => .err { pos := c.pos, expected }⟩

/-- Consume one byte satisfying `pred`. The archetypal `Parser true`. -/
@[inline] def satisfy (pred : UInt8 → Bool) (expected : String := "byte") : Parser true UInt8 :=
  ⟨fun c =>
    if h : c.hasNext then
      let b := c.curr h
      if pred b then .ok b (c.next h)
      else .err { pos := c.pos, expected }
    else .err { pos := c.pos, expected := expected ++ " (got end of input)" }⟩

/-- Consume any one byte. `@[expose]`d: an alias — its body is an equation in
`satisfy`, so it hides nothing (`anyByte_eq`). -/
@[inline, expose] def anyByte : Parser true UInt8 := satisfy (fun _ => true) "any byte"

/-- Consume exactly the byte `b`. `@[expose]`d: an alias of `satisfy`
(`byte_eq`). -/
@[inline, expose] def byte (b : UInt8) : Parser true UInt8 :=
  satisfy (· == b) s!"byte 0x{String.ofList (Nat.toDigits 16 b.toNat)}"

/-- Succeed exactly at end of input, consuming nothing. -/
@[inline] def eof : Parser false Unit :=
  ⟨fun c => if c.hasNext then .err { pos := c.pos, expected := "end of input" } else .ok () c⟩

/-- Look at the next byte without consuming it. -/
@[inline] def peek : Parser false (Option UInt8) :=
  ⟨fun c => .ok (if h : c.hasNext then some (c.curr h) else none) c⟩

/-- The current byte offset. Useful for error messages and for slicing. -/
@[inline] def position : Parser false Nat := ⟨fun c => .ok c.pos c⟩

/-! ## Sequencing

Sequencing is where the consumption index composes: `p >>= f` consumes if
*either* side does. `c₁ || c₂` is exactly that. -/

/-- Monadic bind. Note the index arithmetic: the result consumes if either
component does. -/
@[inline] def bind (p : Parser c₁ α) (f : α → Parser c₂ β) : Parser (c₁ || c₂) β :=
  ⟨fun c =>
    match p.run c with
    | .ok a rest => (f a).run rest
    | .err e => .err e⟩

/-- Map. Cannot change what is consumed. -/
@[inline] def map (f : α → β) (p : Parser c₁ α) : Parser c₁ β :=
  ⟨fun c => match p.run c with
    | .ok a rest => .ok (f a) rest
    | .err e => .err e⟩

/-- Sequence, keeping the right value. `@[expose]`d: an alias — `bind` with the
value discarded is its whole definition (`seqRight_eq`). -/
@[inline, expose] def seqRight (p : Parser c₁ α) (q : Parser c₂ β) : Parser (c₁ || c₂) β :=
  bind p (fun _ => q)

/-- Sequence, keeping the left value. `@[expose]`d: an alias of `bind` and `map`
(`seqLeft_eq`). -/
@[inline, expose] def seqLeft (p : Parser c₁ α) (q : Parser c₂ β) : Parser (c₁ || c₂) α :=
  bind p (fun a => map (fun _ => a) q)

/-! ## Choice

`orElse` **always backtracks**: if `p` fails, `q` is tried from the original
cursor, regardless of how far `p` got. Parsec instead backtracks only when `p`
consumed nothing, which is faster but means `p <|> q` has a meaning that depends
on `p`'s internals. For a security-relevant parser, "which alternative matched"
should not depend on how far a failing branch happened to read, so we take the
predictable rule and pay for it. `Theory.orElse_comm_disjoint` gives the
condition under which the choice is order-independent. -/

/-- Ordered choice with full backtracking. Consumes only if *both* branches
do — the conservative index, since either branch may be the one that runs. -/
@[inline] def orElse (p : Parser c₁ α) (q : Parser c₂ α) : Parser (c₁ && c₂) α :=
  ⟨fun c =>
    match p.run c with
    | .ok a rest => .ok a rest
    | .err e₁ =>
      match q.run c with
      | .ok a rest => .ok a rest
      -- Report the error from whichever branch got further: that is almost
      -- always the branch the author meant, and "expected X" at byte 0 for a
      -- 4KB header is useless.
      | .err e₂ => .err (if e₂.pos ≥ e₁.pos then e₂ else e₁)⟩

/-- Optionally run `p`. Never consumes-guaranteed, since the `none` branch
consumes nothing. -/
@[inline] def optional (p : Parser c₁ α) : Parser false (Option α) :=
  ⟨fun c =>
    match p.run c with
    | .ok a rest => .ok (some a) rest
    | .err _ => .ok none c⟩

/-- Run `p` but restore the cursor on success as well: pure lookahead. -/
@[inline] def lookahead (p : Parser c₁ α) : Parser false α :=
  ⟨fun c =>
    match p.run c with
    | .ok a _ => .ok a c
    | .err e => .err e⟩

/-- Succeed iff `p` fails, consuming nothing. -/
@[inline] def notFollowedBy (p : Parser c₁ α) (expected : String) : Parser false Unit :=
  ⟨fun c =>
    match p.run c with
    | .ok _ _ => .err { pos := c.pos, expected }
    | .err _ => .ok () c⟩

/-! ## Error decoration -/

/-- Replace the expectation of a failure. -/
@[inline] def label (p : Parser c₁ α) (expected : String) : Parser c₁ α :=
  ⟨fun c => match p.run c with
    | .ok a rest => .ok a rest
    | .err e => .err { e with expected }⟩

/-- Push a context frame onto a failure, e.g. `"cookie-pair"`. -/
@[inline] def inContext (p : Parser c₁ α) (ctx : String) : Parser c₁ α :=
  ⟨fun c => match p.run c with
    | .ok a rest => .ok a rest
    | .err e => .err { e with context := ctx :: e.context }⟩

/-! ## The bytes a parser consumed -/

/-- Run `p` and also return the bytes it consumed — the *spelling* of what it
read, for a caller that must keep it (`Rfc8259.ListJson` keeps a number's
spelling beside its value: `1e3` and `1000` are one `JsonNumber`, and a JWT
reader that refuses the first must still be able to see it). Consumption is
unchanged (`Theory.capture_consuming`); the slice is of the input `p` was run
on, from where it started to where it stopped. -/
@[inline] def capture (p : Parser c₁ α) : Parser c₁ (α × ByteArray) :=
  ⟨fun c => match p.run c with
    | .ok a rest => .ok (a, c.input.extract c.pos rest.pos) rest
    | .err e => .err e⟩

/-! ## Weakening the index

A `Parser true` may always be *used* where a `Parser false` is expected: the
guarantee "consumes on success" is extra information, and discarding it is
sound. The converse is of course not available. -/

/-- Forget the consumption guarantee. `@[expose]`d: index bookkeeping, not a
procedure — `weaken p` *is* `p` at another type, and clients rely on that
holding definitionally (`run_weaken` states it). -/
@[inline, expose] def weaken (p : Parser true α) : Parser false α := ⟨p.run⟩

/-- Coerce a parser's index along a proof that the indices are equal. Used to
tidy up `c || false` vs `c` mismatches without any runtime cost. `@[expose]`d
for the reason `weaken` is: it changes the type, not the parser. -/
@[inline, expose] def cast (_h : c₁ = c₂) (p : Parser c₁ α) : Parser c₂ α := ⟨p.run⟩

/-! ## Repetition — the part that needs a termination proof

`many p` requires `p : Parser true α`. That is the whole trick: the classic
divergence `many (pure x)` cannot be written, because `pure x : Parser false α`
and `many` does not accept it. Compare `Std.Internal.Parsec.manyCore`, which
accepts any parser and is therefore `partial`.

Termination is then structural on `Cursor.remaining`: each iteration runs `p`,
which by its index has advanced the cursor, so the measure strictly decreases.
The kernel checks this — there is no `partial`, no `unsafe`, and no fuel
parameter that could silently truncate a long input. -/

/-- Worker for `many`. Terminates on `c.remaining`.

The `_hlt` proof obligation is discharged from `hcons`, the run-time evidence
that `p` advanced the cursor. We take that evidence as a hypothesis rather than
deriving it from the index, so this function is *self-contained*: it terminates
even if the index were wrong. `Theory.consumes_sound` separately shows the index
is never wrong for parsers built from this API. -/
def manyAux (p : Parser true α) (acc : Array α) (c : Cursor) : Array α × Cursor :=
  match p.run c with
  | .err _ => (acc, c)
  | .ok a rest =>
    if _hlt : rest.remaining < c.remaining then
      manyAux p (acc.push a) rest
    else
      -- Unreachable for any `p` built from this library (see
      -- `Theory.consumes_sound`), but handling it keeps `manyAux` total
      -- *unconditionally*, which is stronger than total-given-the-index.
      -- Stopping (rather than looping) is the safe choice.
      (acc.push a, rest)
  termination_by c.remaining
  decreasing_by exact _hlt

/-- Zero or more occurrences of `p`. Total for every input. -/
@[inline] def many (p : Parser true α) : Parser false (Array α) :=
  ⟨fun c => let (arr, rest) := manyAux p #[] c; .ok arr rest⟩

/-- One or more occurrences of `p`. -/
@[inline] def many1 (p : Parser true α) : Parser true (Array α) :=
  ⟨fun c =>
    match p.run c with
    | .err e => .err e
    | .ok a rest => let (arr, rest') := manyAux p #[a] rest; .ok arr rest'⟩

/-- Skip zero or more occurrences of `p`, without building an array. -/
def skipManyAux (p : Parser true α) (c : Cursor) : Cursor :=
  match p.run c with
  | .err _ => c
  | .ok _ rest =>
    if _hlt : rest.remaining < c.remaining then skipManyAux p rest else rest
  termination_by c.remaining
  decreasing_by exact _hlt

/-- Skip zero or more occurrences of `p`: `many` with the value discarded
(`skipMany_eq`, in `Parse.Laws`). -/
@[inline] def skipMany (p : Parser true α) : Parser false Unit :=
  ⟨fun c => .ok () (skipManyAux p c)⟩

/-- `sepBy1 p sep`: one or more `p`, separated by `sep`. The separator must be
consuming; otherwise the list could grow without the cursor moving. -/
@[inline] def sepBy1 (p : Parser true α) (sep : Parser true β) : Parser true (Array α) :=
  ⟨fun c =>
    match p.run c with
    | .err e => .err e
    | .ok a rest =>
      let (arr, rest') := manyAux (cast (by rfl) (seqRight sep p)) #[a] rest
      .ok arr rest'⟩

/-- Zero or more `p` separated by `sep`. -/
@[inline] def sepBy (p : Parser true α) (sep : Parser true β) : Parser false (Array α) :=
  ⟨fun c => match (sepBy1 p sep).run c with
    | .ok arr rest => .ok arr rest
    | .err _ => .ok #[] c⟩

/-! ## Bounded repetition

`many` is unbounded, which for a network parser is a denial-of-service hazard
even when it terminates: a 4 GB header is "just" a very long parse. `manyUpTo`
caps the count, and *fails* rather than truncating — silently accepting a
prefix is how a length-confusion bug is born. -/

/-- At most `n` occurrences of `p`; fails if a further one is available. -/
def manyUpToAux (p : Parser true α) (n : Nat) (acc : Array α) (c : Cursor) : Result (Array α) :=
  match n with
  | 0 =>
    match p.run c with
    | .err _ => .ok acc c
    | .ok _ _ => .err { pos := c.pos, expected := "no more than the allowed number of items" }
  | n + 1 =>
    match p.run c with
    | .err _ => .ok acc c
    | .ok a rest => manyUpToAux p n (acc.push a) rest

/-- At most `n` occurrences of `p`, refusing a further one
(`run_manyUpTo_eq_ok_iff`, in `Parse.Laws`). -/
@[inline] def manyUpTo (p : Parser true α) (n : Nat) : Parser false (Array α) :=
  ⟨fun c => manyUpToAux p n #[] c⟩

/-! ## Byte-string helpers -/

/-- Consume the given literal bytes. Consuming *is* guaranteed only when the
literal is non-empty, so the index takes the emptiness as a parameter and the
usual entry point `bytes` (below) is the `Parser false` version; use
`bytes1` when you have a non-empty literal and need the `true` index. -/
def bytesAux (lit : ByteArray) (i : Nat) (c : Cursor) : Result Unit :=
  if hi : i < lit.size then
    if h : c.hasNext then
      if c.curr h = lit[i] then
        bytesAux lit (i + 1) (c.next h)
      else .err { pos := c.pos, expected := s!"byte {lit[i].toNat} of literal" }
    else .err { pos := c.pos, expected := "more input for literal" }
  else .ok () c
  termination_by lit.size - i
  decreasing_by omega

/-- Match a literal byte string. -/
@[inline] def bytes (lit : ByteArray) : Parser false Unit := ⟨fun c => bytesAux lit 0 c⟩

/-- Match a non-empty literal byte string, retaining the consumption guarantee.
The `h` argument is the proof that makes the `true` index honest. -/
@[inline] def bytes1 (lit : ByteArray) (_h : 0 < lit.size := by first | decide | (simp; decide)) : Parser true Unit :=
  ⟨fun c => bytesAux lit 0 c⟩

/-- Match an ASCII literal, case-sensitively. `@[expose]`d: an alias of `bytes`
on the UTF-8 encoding (`str_eq`). -/
@[inline, expose] def str (s : String) : Parser false Unit := bytes s.toUTF8

/-- Take bytes while `pred` holds, as a `ByteArray`. Zero matches is a success
with an empty array, so this is `Parser false`. -/
def takeWhileAux (pred : UInt8 → Bool) (acc : ByteArray) (c : Cursor) : ByteArray × Cursor :=
  if h : c.hasNext then
    if pred (c.curr h) then takeWhileAux pred (acc.push (c.curr h)) (c.next h)
    else (acc, c)
  else (acc, c)
  termination_by c.remaining
  decreasing_by exact Cursor.next_remaining_lt c h

/-- The longest run of bytes satisfying `pred`; never fails
(`run_takeWhile`, in `Parse.Laws`). -/
@[inline] def takeWhile (pred : UInt8 → Bool) : Parser false ByteArray :=
  ⟨fun c => let (b, rest) := takeWhileAux pred ByteArray.empty c; .ok b rest⟩

/-- Take one or more bytes matching `pred`. -/
@[inline] def takeWhile1 (pred : UInt8 → Bool) (expected : String := "byte") :
    Parser true ByteArray :=
  ⟨fun c =>
    if h : c.hasNext then
      if pred (c.curr h) then
        let (b, rest) := takeWhileAux pred (ByteArray.empty.push (c.curr h)) (c.next h)
        .ok b rest
      else .err { pos := c.pos, expected }
    else .err { pos := c.pos, expected := expected ++ " (got end of input)" }⟩

/-- Skip bytes while `pred` holds. -/
@[inline] def skipWhile (pred : UInt8 → Bool) : Parser false Unit :=
  ⟨fun c => let (_, rest) := takeWhileAux pred ByteArray.empty c; .ok () rest⟩

/-- Take exactly `n` bytes, failing if fewer remain. Used for length-prefixed
framing (`Content-Length`, git object bodies, packfile records) where reading
*fewer* than promised must be an error rather than a short value. -/
def takeAux (n : Nat) (acc : ByteArray) (c : Cursor) : Result ByteArray :=
  match n with
  | 0 => .ok acc c
  | n + 1 =>
    if h : c.hasNext then takeAux n (acc.push (c.curr h)) (c.next h)
    else .err { pos := c.pos, expected := s!"{n + 1} more byte(s)" }

/-- Exactly `n` bytes, or a failure — never a short value
(`run_take_of_le`, `run_take_of_lt`, in `Parse.Laws`). -/
@[inline] def take (n : Nat) : Parser false ByteArray := ⟨fun c => takeAux n ByteArray.empty c⟩

/-! ## Monad-ish notation

`Parser` is not a `Monad` instance: `bind`'s index depends on both arguments, so
its type is not `m α → (α → m β) → m β` for a fixed `m`. That is the price of
the index, and it is the right price — the alternative is `many` accepting a
non-consuming parser. We provide `do`-free operators instead. -/

@[inherit_doc bind] scoped infixl:55 " >>== " => Parser.bind
@[inherit_doc seqRight] scoped infixl:60 " *>> " => Parser.seqRight
@[inherit_doc seqLeft] scoped infixl:60 " <<* " => Parser.seqLeft
@[inherit_doc orElse] scoped infixr:50 " <||> " => Parser.orElse
@[inherit_doc map] scoped infixl:65 " <$$> " => Parser.map

end Parser
end Parse
