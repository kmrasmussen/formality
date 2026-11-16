-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Lexical
public import Parse.Bytes.Utf8
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical

public section

/-!
# How long a printed JSON string is (RFC 8259 §7)

A consumer that must fit a value into a size limit — an MCP tool result under a
client's character budget, a log line, a header — needs to know what the
printer's escaping costs. `printString` (this package's printer, the one
an MCP server's framing puts on the wire) escapes by a fixed rule, so its cost is a
theorem, not an estimate:

* **in general**, a character costs at most 6 bytes of output: `\u00XX` for a
  C0 control without a short escape (`printString_utf8ByteSize_le_six`);
* **for text with no such control** (`shortEscapable`: everything but
  U+0000–U+001F other than `\b \t \n \f \r`), a character costs at most TWICE
  its own UTF-8 size: the escaped ones (`"`, `\`, the five short controls) are
  one byte in, two out, and every other character is printed as itself
  (`printString_utf8ByteSize_le_two`).

Both are stated in UTF-8 BYTES of output, the strongest unit: a string's
Unicode scalar count is at most its byte count (`length_le_utf8ByteSize`,
which with the other facts about a `String`'s byte size that mention no JSON
is in `Parse.Bytes.Utf8` since 2026-11-12),
and so is its UTF-16 code-unit count (a 1–3 byte scalar is one unit, a 4-byte
one two), so one byte bound covers a limit counted in any of the three. The
UTF-16 half is arithmetic stated here, not a theorem: Lean's `utf16Length`
lives in `Lean.Data.Lsp`, which a byte-level package does not import.
-/

namespace Rfc8259
open Parse

/-! ## One character -/

/-- The characters the printer renders in at most two bytes per input byte:
everything but the C0 controls that have no short escape. `@[expose]`d: a
decidable specification — the size bound is stated through it (§7's short
escapes), and a client decides it of the lines it will print (a log line
whose size it must bound, say). -/
@[expose] def shortEscapable (c : Char) : Bool :=
  !(c.toNat < 0x20) || c == '\n' || c == '\r' || c == '\t' || c.toNat == 0x08 || c.toNat == 0x0C

private theorem hex2_utf8ByteSize (n : Nat) : (hex2 n).utf8ByteSize = 2 := by
  -- every hex digit, and the default, is ASCII
  have hd : ∀ k, ("0123456789abcdef".toList.getD k '0').utf8Size = 1 := by
    intro k
    unfold List.getD
    cases hk : "0123456789abcdef".toList[k]? with
    | none => rfl
    | some c =>
      have : ∀ c ∈ "0123456789abcdef".toList, c.utf8Size = 1 := by decide
      exact this c (List.mem_of_getElem? hk)
  unfold hex2
  rw [utf8ByteSize_ofList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hd]; rfl

/-- **Any character costs at most 6 bytes** (`\u00XX`, the longest escape). -/
theorem escapeChar_utf8ByteSize_le_six (c : Char) : (escapeChar c).utf8ByteSize ≤ 6 * c.utf8Size := by
  have hp := Char.utf8Size_pos c
  unfold escapeChar
  repeat' split
  all_goals try (exact Nat.le_trans (by decide) (by omega : 2 ≤ 6 * c.utf8Size))
  · rw [String.utf8ByteSize_append, hex2_utf8ByteSize]
    exact Nat.le_trans (by decide) (by omega : 6 ≤ 6 * c.utf8Size)
  · simp only [String.utf8ByteSize_singleton]; omega

/-- **A short-escapable character costs at most twice its own size**: the
seven escaped ones are one byte in and two out; every other is itself. -/
theorem escapeChar_utf8ByteSize_le_two (c : Char) (h : shortEscapable c = true) :
    (escapeChar c).utf8ByteSize ≤ 2 * c.utf8Size := by
  have hp := Char.utf8Size_pos c
  simp only [shortEscapable] at h
  unfold escapeChar
  repeat' split
  all_goals try (exact Nat.le_trans (by decide) (by omega : 2 ≤ 2 * c.utf8Size))
  · -- a C0 control without a short escape: `h` excludes it
    exfalso; simp_all
  · simp only [String.utf8ByteSize_singleton]; omega

/-! ## A whole string -/

theorem printString_utf8ByteSize (s : String) :
    (printString s).utf8ByteSize = 2 + (s.toList.map fun c => (escapeChar c).utf8ByteSize).sum := by
  simp only [printString, String.utf8ByteSize_append, utf8ByteSize_join, List.map_map]
  have : ("\"" : String).utf8ByteSize = 1 := by decide
  rw [this]
  simp only [Function.comp_def]
  omega

private theorem sum_le_mul {l : List Char} {f g : Char → Nat} (k : Nat) (h : ∀ c ∈ l, f c ≤ k * g c) :
    (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h c List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Any string prints in at most six times its size, plus the quotes.** -/
theorem printString_utf8ByteSize_le_six (s : String) :
    (printString s).utf8ByteSize ≤ 6 * s.utf8ByteSize + 2 := by
  rw [printString_utf8ByteSize, utf8ByteSize_eq_sum s]
  have := sum_le_mul (l := s.toList) 6 fun c _ => escapeChar_utf8ByteSize_le_six c
  omega

/-- **A string of short-escapable characters prints in at most twice its
size, plus the quotes.** -/
theorem printString_utf8ByteSize_le_two (s : String) (h : ∀ c ∈ s.toList, shortEscapable c = true) :
    (printString s).utf8ByteSize ≤ 2 * s.utf8ByteSize + 2 := by
  rw [printString_utf8ByteSize, utf8ByteSize_eq_sum s]
  have := sum_le_mul (l := s.toList) 2 fun c hc => escapeChar_utf8ByteSize_le_two c (h c hc)
  omega

/-- …and in characters (a limit counted in Unicode scalars). -/
theorem printString_length_le_two (s : String) (h : ∀ c ∈ s.toList, shortEscapable c = true) :
    (printString s).length ≤ 2 * s.utf8ByteSize + 2 :=
  Nat.le_trans (length_le_utf8ByteSize _) (printString_utf8ByteSize_le_two s h)

end Rfc8259
