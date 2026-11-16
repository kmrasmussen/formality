-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Lexical
public import Parse.RoundTrip
import Parse.Laws
-- Proofs here reduce core String/ByteArray bodies, which modules do not export:
-- visible to this file only. (Since 2026-11-15 the package's own modules are
-- `import all`ed where a proof needs a sibling's body — the cost noted here
-- before: Lake hashes an `import all` target's `.olean.server` into this file's
-- trace, so a proof edit there rebuilds this file.)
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
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical

public section

/-!
# Toward the universal round-trip law (RFC 8259)

`Equiv.lean` establishes *what* the law says for `Lean.Json` — round trip up
to content equality, because propositional equality is false for its objects;
for `JsonValue` it is propositional (`ValueRoundTrip.lean`). The machinery both
proofs use is not JSON's: `Runs`, `RunsUpTo` and the combinator laws are
`Parse.RoundTrip`, `RunsBefore` and the `takeWhile` laws `Parse.RoundTrip.Greedy`,
the UTF-8 facts `Parse.Bytes.Utf8` (all three moved out of this module and
`Number.lean` on 2026-11-12, so that an HTTP/1.1 parser uses them
without importing JSON). This module re-exports them for the JSON development
and adds the one fact about JSON's own lexical layer every container case
needs: the printer writes no whitespace. It **imports no `Lean*` module**
(since 2026-11-11).


## The shape of the argument

The law one states at the top level is about a whole document:

```lean
print j = some out → parse out = .ok j'  with  Equiv j' j
```

but that statement is not what induction can consume. An array's elements are
each followed by `,` or `]`, so the induction hypothesis has to describe parsing
a printed value **from a position with arbitrary bytes after it**. The
generalised form is therefore about a cursor sitting in front of `print j`:

```lean
print? d j = some out → running (parseValue d) on a cursor whose remaining
input begins with `out` succeeds, returns something `Equiv` to `j`, and
advances exactly `out.utf8ByteSize` bytes
```

The JSON modules built on this one (`Number`, `StringRT`, `ContainerRT`,
`ValueRoundTrip`, …) build toward that.

-/

namespace Rfc8259
open Parse

open Parse Parse.Parser

/-! ## Whitespace: the printer never emits any

`ws` is `skipMany (satisfy isWs)`, which consumes as many whitespace bytes as it
finds. The printer emits none — its output is canonical, with no insignificant
whitespace — so on printed input `ws` always consumes exactly zero bytes.

That is again a suffix-sensitive statement (`ws` looks at what follows), so it
takes the same `Fails`-style hypothesis: `ws` consumes nothing at a cursor whose
next byte is not whitespace. -/

/-- **`ws` consumes nothing before a non-whitespace byte.** -/
theorem runs_ws_nil {bs : ByteArray} (hb : 0 < bs.size) (hnw : isWs bs[0] = false) :
    RunsUpTo ws ByteArray.empty () bs := by
  intro c hs hle
  have hs' : Sees c bs := by
    have := sees_congr (ba_empty_append bs) hs
    exact this
  have hle' : c.pos + bs.size ≤ c.input.size := by
    rw [ByteArray.size_append] at hle
    simpa using hle
  obtain ⟨_, he⟩ := satisfy_fails (e := "whitespace") hs' hb hle' hnw
  rw [ws, run_skipMany_of_err he]
  exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos]; rfl))

end Rfc8259
