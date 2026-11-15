-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.ListJsonDenote
import Rfc8259.ValueRoundTrip
import KernelDecide
import Spec

/-!
# `JsonValue`'s grammar and denotation theorems

`JsonValue.parse_eq_listJson` (`Rfc8259/ListJson.lean`) says the stack's
parser is the member-list parser with each number's spelling forgotten:

```
JsonValue.parse s d = (ListJson.parse s d).map ListJson.toValue
```

Since 2026-11-11 (FP-nkahmgsx) the grammar theorems are *proved* for
`JsonValue` — `JsonValue` is the hub — and `ListJson` inherits them across
that equation; the denotation (`ListJson.Den`) needs the spellings, so it is
proved for `ListJson` and carried here. FP-3zqf1b9n's criterion (c) —
*ListJson's grammar and denotation theorems hold for the new type* — is this
table:

| theorem | `JsonValue` | `ListJson` |
|---|---|---|
| `parse_ok_iff` — the language is exactly `JsonText within d` | `Sound.lean` | `ListJsonGrammar` (transfer) |
| `parse_sound`, `parse_grammatical` | `Sound.lean` | `ListJsonGrammar` (transfer) |
| `parse_complete` | `Complete.lean` | `ListJsonGrammar` (transfer) |
| `parse_ws_around` | here | `ListJsonGrammar` |
| `parse_string` — a string text reads as what it denotes | `ListJsonGrammar` | `ListJsonGrammar` (transfer) |
| `parse_denotes` — the value is what the text denotes | here (transfer) | `ListJsonDenote` |
| `parse_print` — the round trip, propositionally | `ValueRoundTrip` | — |

The denotation of a text as a `JsonValue` is `ValueDen`: some `ListJson` the
text denotes (`ListJson.Den`, RFC 8259 §3–§7 written beside the grammar
without reference to the parser), with its spellings forgotten. So every
member name, at every depth, is the characters its token denotes; members
and items keep document order and repeats; numbers are their exact values.

**No `Lean*` module of formality-parse is under this file** (since
2026-11-11; until then every proof here passed through the `Lean.Json` group
and the bridge). `KernelDecide`, which the kernel-checked instances use, is
formality-core's and still imports the elaborator at run time (goal
FP-vpemghft's KernelDecide issue). A plain file (not a `module`), as the
other grammar files are.
-/

namespace Rfc8259
open Parse

open Grammar Accept Parse.Parser

namespace JsonValue

open ListJson (toValue)

/-! ## §2 — whitespace around a text -/

/-- Whitespace around a text is accepted and changes nothing about whether it
parses. -/
theorem parse_ws_around {w₁ w₂ t : Text} (h₁ : Ws w₁) (h₂ : Ws w₂) {d : Nat}
    (ht : JsonText within d t) : ∃ v, parse (String.ofList (w₁ ++ t ++ w₂)) d = .ok v := by
  apply parse_complete
  obtain ⟨a, v, b, ha, hv, hb, rfl⟩ := ht
  refine ⟨w₁ ++ a, v, b ++ w₂, ?_, hv, ?_, by simp [List.append_assoc]⟩
  · intro c hc; rcases List.mem_append.mp hc with h | h; exact h₁ c h; exact ha c h
  · intro c hc; rcases List.mem_append.mp hc with h | h; exact hb c h; exact h₂ c h

/-! ## §3–§7 — what a document denotes -/

/-- **What a value text of nesting at most `d` stands for, as a `JsonValue`**:
some `ListJson` it denotes (`ListJson.Den`), spellings forgotten. -/
def ValueDen (d : Nat) (t : Text) (v : JsonValue) : Prop :=
  ∃ l, ListJson.Den d t l ∧ toValue l = v

/-- `JSON-text = ws value ws`, and what it stands for. -/
def JsonTextDen (d : Nat) (t : Text) (v : JsonValue) : Prop :=
  ∃ w₁ u w₂, Ws w₁ ∧ ValueDen d u v ∧ Ws w₂ ∧ t = w₁ ++ u ++ w₂

/-- **What `JsonValue.parse` returns is what the text denotes**: whitespace, a
value text, whitespace, and the value is what that text stands for — every
member name, at every depth, the characters its token denotes; members and
items in document order, repeats kept; every number its exact value; every
string its token's denotation. -/
theorem parse_denotes {s : String} {d : Nat} {v : JsonValue} (h : parse s d = .ok v) :
    JsonTextDen d s.toList v := by
  rw [parse_eq_listJson] at h
  cases hl : ListJson.parse s d with
  | ok l =>
    rw [hl] at h
    obtain ⟨w₁, u, w₂, h₁, hu, h₂, ht⟩ := ListJson.parse_denotes hl
    exact ⟨w₁, u, w₂, h₁, ⟨l, hu, by injection h⟩, h₂, ht⟩
  | error e => rw [hl] at h; cases h

/-- Whatever a value text denotes is of the grammar. -/
theorem valueDen_value {d : Nat} {t : Text} {v : JsonValue} (h : ValueDen d t v) :
    Value within d t := by
  obtain ⟨l, hl, -⟩ := h
  exact ListJson.den_value d t l hl

/-! ## Kernel-checked instances, on the parser that runs

`kernel_decide`, never a failing `decide +kernel`. Stated through
`toOption`, because `Parse.Error` has no decidable equality. -/

/-- The names of a parse's top-level object, in document order. -/
def namesOf (s : String) : Option (List String) :=
  match parse s with
  | .ok v => some v.names
  | .error _ => none

/-- **Repeated names are kept** — the parser takes no decision about them. -/
theorem duplicates_kept : namesOf "{\"a\":1,\"a\":2}" = some ["a", "a"] := by kernel_decide

/-- Document order is kept. -/
theorem order_kept : namesOf "{\"b\":1,\"a\":2}" = some ["b", "a"] := by kernel_decide

/-- The detector finds the repeat. -/
theorem duplicate_detected :
    ((parse "{\"exp\":1,\"exp\":9}").toOption.bind duplicateName?) = some "exp" := by
  kernel_decide

/-- A number is its exact value: `1E+03` and `1000` are one `JsonValue`. -/
theorem exponent_folded : (parse "1E+03").toOption = some (.num ⟨1000, 0⟩) := by kernel_decide

/-- … and `1.50` keeps its scale: `⟨150, 2⟩`, not `⟨15, 1⟩`. The value is the
digits read, exactly; it is not normalised. -/
theorem scale_kept : (parse "1.50").toOption = some (.num ⟨150, 2⟩) := by kernel_decide

/-- A whole document, value for value. -/
theorem document :
    (parse " {\"a\" : [1, true, null], \"b\" : {\"c\" : \"d\"}} ").toOption =
      some (.obj [("a", .arr [.num ⟨1, 0⟩, .bool true, .null]),
                 ("b", .obj [("c", .str "d")])]) := by kernel_decide

/-- RFC 7515 §10.12's example of trailing characters, refused. -/
theorem trailing_refused : (parse "{\"tag\":\"value\"}ABCD").toOption.isNone = true := by
  kernel_decide

/-- A second document after the first, refused. -/
theorem second_document_refused : (parse "{\"a\":1} {\"b\":2}").toOption.isNone = true := by
  kernel_decide

/-- The G clef, U+1D11E, as a surrogate pair, is one character. -/
theorem g_clef_pair :
    (parse "\"\\uD834\\uDD1E\"").toOption = some (.str (String.singleton (Char.ofNat 0x1D11E))) := by
  kernel_decide

/-- A lone surrogate is refused, not replaced. -/
theorem lone_surrogate_refused : (parse "\"\\uD834\"").toOption.isNone = true := by kernel_decide

/-! ## The round trip as a policy, with a printer it rejects

`parse_print` (`Rfc8259/ValueRoundTrip.lean`) is a fact about `print`. Stated
as a property of *printers*, it has a plausible wrong implementation: one that
writes a string's characters between quotes without escaping them — correct
on every identifier, which is all a hand-written printer is usually tested
on, and wrong the first time a value contains `"`. -/

/-- A printer that quotes strings without escaping them, and is `print`
everywhere else. -/
def printNoEscape (j : JsonValue) : Option String :=
  match j with
  | .str s => some ("\"" ++ s ++ "\"")
  | j => print j

/-- **The printer policy**: whatever the printer writes, `parse` reads back as
the value it was given — FP-3zqf1b9n criterion (b) as a property of printers.
The counter is `printNoEscape`: `.str "\""` prints as `"""`, which does not
parse. -/
def printerSpec : Formality.Spec (JsonValue → Option String) where
  prop pr := ∀ j out, pr j = some out → parse out = .ok j
  impl := print
  satisfies := fun _ _ h => parse_print h
  counter := printNoEscape
  rejects := by
    intro h
    have h1 := h (.str "\"") ("\"" ++ "\"" ++ "\"") rfl
    have h2 : (parse ("\"" ++ "\"" ++ "\"")).toOption = none := by kernel_decide
    rw [h1] at h2
    cases h2

/-- A text the printer wrote, read back: a value with a repeated name, an
object inside an object, a string that needs escaping and a fractional
number — every case the `Lean.Json` law excludes or weakens. -/
theorem print_parse_example :
    ((print (.obj [("a", .num ⟨-150, 2⟩), ("a", .obj [("q\"", .str "line\nbreak")])])).bind
      (fun out => (parse out).toOption))
      = some (.obj [("a", .num ⟨-150, 2⟩), ("a", .obj [("q\"", .str "line\nbreak")])]) := by
  kernel_decide

end JsonValue
end Rfc8259
