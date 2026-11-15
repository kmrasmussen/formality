-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below. `Std.Format` is
-- Lean's `Init`, not `Lean`.
#lean_free_at_runtime

public section

/-!
# `Json.LeanPrettyLayout` — `Lean.Json.pretty`'s layout, over a `JsonValue`

Files the stack records were written for years by `Lean.Json.pretty`: fpm's
issue store (one committed JSON file per issue, ~2700 files), the migration
records (`row-surface.json`, `migration-plan.json` and their ledgers, compared
byte for byte by the gate). Moving their writers onto the stack's own JSON
(`Rfc8259.JsonValue`, goal FP-vpemghft) must leave those bytes alone:
a committed file that changes layout diffs in full the next time it is
written, and a generated file that changes layout fails the gate.

`layout` is `Lean.Json.render` (Lean 4.35, `Lean/Data/Json/Printer.lean`) —
the same `Std.Format` document, built from the same combinators in the same
shape — over a member list instead of a `TreeMap`; `render` is
`Lean.Json.pretty` at width 80 plus the final newline the files carry.

**What differs from `Lean.Json.pretty`, and why it does not show in a
recorded file.**

* **Member order is the value's.** `Lean.Json` held an object as a `TreeMap`,
  sorted by name, and `render` wrote it in *descending* order (it folds the map
  into a list by consing). A writer that wants the old bytes declares its
  members in that order — fpm's `RawIssue` and the migration records do.
* **Strings are escaped by formality-parse's `printString`**: `\b`, `\t`, `\f`
  in the short form, where Lean wrote `\u0008`, `\u0009`, `\u000c`. The same
  string to every reader. Pinned by the differential below as the one
  difference; no recorded file in the tree holds one (checked over every
  committed issue and record, 2026-11-12).
* **Numbers by `printNumber`**: plain decimal, where `Lean.JsonNumber` may
  write an exponent for a very small fraction. No recorded file holds a number.

**Evidence, not a theorem.** `Std.Format.pretty` is a `partial def`, so "lays
out as Lean did" has no equation to state. `test/LeanPrettyLayoutDiff.lean`
(a default-target library nothing links; the only place here `Lean.Data.Json`
is imported) renders 600 generated values both ways at build time; seen
failing at width 81 and with a member's `group` dropped (FP-fssrdky4, when
this lived in formality-migrate as `Migrate.JsonFile`). Each writer adds its
own corpus check: fpm re-renders every committed issue (`fpmtest`).

**Moved down from formality-migrate** (FP-zbdz2qe8, 2026-11-12): fpm's store
needed the same layout, and two copies of one layout are two facts that can
disagree. formality-migrate's `Migrate.JsonFile.render` is this `render`.

**Not the stack's pretty printer.** That is formality-rfc8259's
`JsonValue.pretty`, which has a read-back law (`parse_pretty`). This module
exists so files written before it keep their bytes; a store that is
regenerated once (all of it, in one commit) can switch.
-/

namespace Json.LeanPrettyLayout

open Rfc8259 (JsonValue printString printNumber)
open Std (Format)

/-- **`Lean.Json.render`, over a member list**: an array or an object is
`Format.bracket` around its parts joined by `,` and a line break; a member is a
`group` of its name, `:`, a line break and its value. -/
def layout : JsonValue → Format
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => printNumber n
  | .str s => printString s
  | .arr items =>
    Format.bracket "[" (Format.joinSep (items.attach.map fun ⟨v, _⟩ => layout v) ("," ++ Format.line)) "]"
  | .obj ms =>
    Format.bracket "{"
      (Format.joinSep (ms.attach.map fun ⟨(k, v), _⟩ =>
        Format.group (printString k ++ ":" ++ Format.line ++ layout v)) ("," ++ Format.line)) "}"
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem ‹v ∈ items›; omega
  · have := List.sizeOf_lt_of_mem ‹(k, v) ∈ ms›; simp at this; omega

/-- **A recorded file's text**: `layout` at width 80 (`Lean.Json.pretty`'s),
then a newline. -/
def render (v : JsonValue) : String := (layout v).pretty 80 ++ "\n"

end Json.LeanPrettyLayout
