-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.PrettyRoundTrip
import KernelDecide
import Spec

/-!
# The pretty printer: its layout, kernel-checked, and its read-back as a policy

`Rfc8259/Pretty.lean` defines the layout and proves the linear printer writes
it; `Rfc8259/PrettyRoundTrip.lean` proves that whatever it writes reads back.
Neither pins the *bytes*: the read-back holds of any layout that puts
whitespace only where RFC 8259 §2 allows it, and the equality would hold of
two printers changed together. The examples here are those bytes — the layout
every Ndugueo document (`/openapi.json`, committed API surfaces, skilltree's
`web/openapi.json`) is served and committed in — evaluated by the kernel.

A plain file, as `ValueGrammar.lean` is: `kernel_decide` (formality-core)
imports the elaborator at run time.
-/

namespace Rfc8259
open Parse
namespace JsonValue

/-- A container that fits on its line is written on it: a space after each `,`
and `:`, empty containers as `{}`, a fraction from its exact decimal. -/
theorem pretty_flat_example :
    pretty (.obj [("a", .num ⟨1, 0⟩), ("b", .arr [.num ⟨2, 0⟩, .num ⟨-35, 1⟩]), ("c", .obj [])])
      = "{\"a\": 1, \"b\": [2, -3.5], \"c\": {}}" := by
  kernel_decide

/-- One that does not fit (80 columns, counting its indentation and its member
name) is broken, a member per line, two spaces deeper; its children decide
again, each at its own column. -/
theorem pretty_broken_example :
    pretty (.obj [
      ("info", .obj [("title", .str "a \"quoted\" title"), ("version", .str "1")]),
      ("paths", .obj [("/items/{id}", .obj [("get", .obj [
        ("summary", .str "read one item, by the identifier the client was given"),
        ("tags", .arr [.str "items"])])])])])
      = "{\n  \"info\": {\"title\": \"a \\\"quoted\\\" title\", \"version\": \"1\"},\n  \"paths\": {\n    \"/items/{id}\": {\n      \"get\": {\n        \"summary\": \"read one item, by the identifier the client was given\",\n        \"tags\": [\"items\"]\n      }\n    }\n  }\n}" := by
  kernel_decide

/-! ## The read-back law as a policy, with a printer it rejects

`parse_pretty` is a fact about `pretty`. As a property of pretty printers it
has a plausible wrong implementation: one that writes a member's name between
quotes as it is — names are identifiers, nearly always, and a hand-written
pretty printer is tested on identifiers. It is wrong the first time a name
holds a `"` (an OpenAPI document's `"/items/{id}"` is fine; a JSON pointer
or a user-supplied key is not). -/

/-- A pretty printer that writes a one-member object's name unescaped, and is
`pretty` everywhere else. -/
def prettyRawName (v : JsonValue) : String :=
  match v with
  | .obj [(k, x)] => "{\"" ++ k ++ "\": " ++ pretty x ++ "}"
  | v => pretty v

/-- **The pretty-printer policy**: every value `parse` accepts reads back from
the printer's text as itself. The counter is `prettyRawName`:
`{"a\"b": null}` written raw is `{"a"b": null}`, which does not parse. -/
def prettyReadsBackSpec : Formality.Spec (JsonValue → String) where
  prop pr := ∀ v, depth v ≤ defaultMaxDepth → parse (pr v) = .ok v
  impl := pretty
  satisfies := fun _ h => pretty_round_trip h
  counter := prettyRawName
  rejects := by
    intro h
    have h1 := h (.obj [("a\"b", .null)]) (by kernel_decide)
    have h2 : (parse (prettyRawName (.obj [("a\"b", .null)]))).toOption = none := by kernel_decide
    rw [h1] at h2
    cases h2

/-- The broken layout, read back: the text above is the value. -/
theorem pretty_parse_example :
    (parse (pretty (.obj [("paths", .obj [("/items/{id}", .obj [("get", .obj [
        ("summary", .str "read one item, by the identifier the client was given"),
        ("tags", .arr [.str "items", .str "a \"quoted\" tag"])])])])]))).toOption
      = some (.obj [("paths", .obj [("/items/{id}", .obj [("get", .obj [
        ("summary", .str "read one item, by the identifier the client was given"),
        ("tags", .arr [.str "items", .str "a \"quoted\" tag"])])])])]) := by
  kernel_decide

end JsonValue
end Rfc8259
