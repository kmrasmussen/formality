-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Number
import Rfc8259.Lexical
import Parse.Laws
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.Number

public section

/-!
# A number written alone reads back alone

`runsBefore_number` (`Number.lean`) says the number parser consumes exactly
what `printNumber` writes, from any cursor that sees it followed by a byte that
cannot extend a number. This module states the
consequence a *codec* needs: `printNumber n`, parsed as a complete input by
`number` alone, is `n`. formality-json uses it for `UInt64` and `Int64`, which
it writes as a JSON **string** holding the number (RFC 7493 §2.2: an integer
beyond 2^53 is not interchangeable as a JSON number), and reads back with the
same `number` parser the JSON reader uses — so the string form accepts exactly
the JSON number grammar, and its round trip is this theorem, not a second
decimal reader with its own proof.

No `Lean*` module at any phase.
-/

namespace Rfc8259
open Parse

open Parse.Parser

/-- **A parser that reads exactly `bs` before any byte `bad` refuses reads `bs` as
a complete input** — at the end of the input there is no next byte to refuse. -/
theorem parseComplete_of_runsBefore_end {α : Type} {b : Bool} {p : Parser b α}
    {bs : ByteArray} {v : α} {bad : UInt8 → Bool} (h : RunsBefore p bs v bad) :
    Parser.parseComplete p bs = .ok v := by
  have hr := h (Cursor.ofByteArray bs) (fun k _ => by simp)
    (by simp) (fun b hb => by simp at hb)
  rw [Parser.parseComplete_of_run_ok hr, ite_eq_left (by simp)]

/-- **`printNumber n`, read alone by `number`, is `n`** — every `Decimal`. -/
theorem parseCompleteStr_number_printNumber (n : Decimal) :
    Parser.parseCompleteStr number (printNumber n) = .ok n := by
  rw [Parser.parseCompleteStr_eq]
  exact parseComplete_of_runsBefore_end (runsBefore_number n)

end Rfc8259
