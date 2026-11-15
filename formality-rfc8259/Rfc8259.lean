-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The Lean-free core: tokens, `Decimal`, `JsonValue` and its parser and
-- printer, `ListJson`. A run-time module that needs JSON imports these, not
-- this file (FP-3zqf1b9n).
public import Rfc8259.Lexical
public import Rfc8259.Value
public import Rfc8259.ListJson
-- What runs: `JsonValue.parse` compiles to `JsonValue.Fast.parse`, by the
-- `@[csimp]` theorem `parse_eq_fast` (FP-5b0sbx72). A run-time module that
-- imports `Value` alone gets the specification's code, which is correct and
-- 5× slower; import this one, or `ValueFastEq`.
public import Rfc8259.ValueFastEq
-- No `Lean.Json` view (FP-5rptb5z3, 2026-11-12). Until then this umbrella
-- re-exported `LeanJson`/`LeanBridge` TRANSITIONALLY, so every importer linked
-- libLean. A module that needs `Lean.Json` (a byte differential, a reader of a
-- file still written by `Lean.Json`) imports `Rfc8259.LeanJson` or
-- `.LeanBridge` itself, by name. Pinned: `Rfc8259.All`'s
-- `#forbid_runtime_imports from Rfc8259 : Lean`.

public section

/-!
# RFC 8259 — JSON

A **total** JSON parser: no `partial def`, no panic, no unbounded recursion.

## Why this exists when `Lean.Json` already works

`Lean.Data.Json` is 962 lines and is used everywhere, including by this tree. It
is not deficient as an implementation. But its parser is built from **six
`partial def`s** (`strCore`, `natCore`, `natCoreNumDigits`, `arrayCore`,
`objectCore`, `anyCore`), and a `partial def` compiles to an *opaque constant*:
its defining equations are never given to the kernel. So the module contains
**zero theorems**, and that zero is a structural consequence rather than an
oversight — you cannot state a theorem about a constant whose equations do not
exist, let alone prove one.

Until 2026-11 this module re-derived only the parser and the printer and
reused Lean's value type (`Lean.Json`, `Lean.JsonNumber`), so that it was a
drop-in for `Ndugueo`, `formality-openrouter` and `harness`. **That changed
with FP-3zqf1b9n** (goal FP-vpemghft, "service executables need no libLean at
run time"): `Lean.Json` is not meant for use outside Lean, and importing it at
run time costs every executable ~75 MB of libLean and ~55 ms per start. The
value is now the stack's own:

| Piece | Where | Lean-free |
|---|---|---|
| tokens, `Decimal` (exact base 10, no `Float`) | `Rfc8259/Lexical.lean` | yes |
| `JsonValue`, its parser and printer | `Rfc8259/Value.lean` | yes |
| `ListJson` (spellings kept), the simulations | `Rfc8259/ListJson.lean` | yes |
| `Lean.Json`'s parser/printer | `Rfc8259/LeanJson.lean` | no — not re-exported here |
| `toLean`, `toJson`, the lockstep theorems | `Rfc8259/LeanBridge.lean` | no — not re-exported here |

"Does ours agree with Lean's?" stays directly executable through the bridge:
`test/Conformance.lean` runs the differential oracle against `Lean.Json.parse`.

**This module is now an umbrella**: it re-exports all five, the `Lean.Json`
view included, so that nothing that imports it changes meaning.

## The measured motivation

`MEASUREMENTS.md` in `formality-json/` records this, and it corrects an
overstated claim rather than supporting one. `Lean.Json` survives **7,000,000**
levels of array nesting and dies at **8,000,000** (~16 MB of input) with
`Stack overflow detected. Aborting.` — SIGABRT, core dumped.

So Lean's parser is *far* more robust than "unbounded recursion" suggests, and
any server with a sane body-size limit sits well below the threshold. The
argument for a depth bound is therefore **not** that Lean's parser is fragile.
It is that:

1. the failure is `abort()`, not an exception — uncatchable, taking the whole
   process and every other in-flight connection with it; and
2. safety today depends on a limit enforced *somewhere else, by convention* —
   precisely the layer-boundary handoff this project exists to refuse.

Here the bound is intrinsic: `depth` is a `Nat` parameter that **strictly
decreases** on every descent into an array or object. Termination is not an
argument about the input, it is the shape of the recursion: `parseValue`'s
`termination_by` is a function of `depth` alone.

## Architecture (after `rao107/rfc4648`)

That package is the model for this one, and its discipline is worth naming:

1. a **specification** by structural recursion, written to be obviously the RFC;
2. an **implementation** that is fast and looks nothing like it;
3. a **bridge theorem** (`encode_eq_model`) proving they agree, so every
   property proved of the readable version transfers to the code that runs;
4. **compile-time test vectors** — `#guard`, checked by `lake build`.

These files are layers 1 and 4. Layers 2 and 3 for the parser are
`Rfc8259/ValueFast.lean` (the implementation) and `Rfc8259/ValueFastEq.lean`
(`JsonValue.Fast.parse_eq_fast : @JsonValue.parse = @Fast.parse`, registered
`@[csimp]`), FP-5b0sbx72. The specification is kept, deliberately, as the thing
theorems are stated against; the compiler runs the implementation.
-/
