-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean.Elab.Term
public meta import Lean.ToExpr
public import Parse.Text.Regex
public meta import Parse.Text.Regex
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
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

-- `rx%` runs only while a file elaborates; what it leaves behind is a `Pat`
-- literal, which needs `Parse.Text.Regex` at run time and nothing of `Lean`.
-- So the `Lean` imports are `meta` only (FP-vpemghft). Until then they were
-- also plain `public import`s, and `Parse.Text` re-exports this module — so
-- every executable reaching `Parse.Text` linked libLean. Checked by the
-- compiler's own rule (formality-core/LeanFree.lean).
#lean_free_at_runtime

public section

/-!
# `rx%` — a regular expression read at compile time

```lean
def OFFER_RE : Pat := rx% "udlejes|til\\s+leje|for\\s+rent"
```

The string is read by `Parse.Text.Regex.parse` **while the file elaborates**,
and the resulting `Pat` is spliced in as a literal term. So:

* a malformed or unsupported expression is a **compile error** at the string,
  naming the construct — the same discipline as `formality-orm`'s `col%`, where
  a column name the table does not declare does not compile;
* there is no runtime parse, so no runtime failure path and no `Except` for the
  caller to forget to handle;
* the pattern is case-folded (`ignoreCase := true`). Match it against
  `Parse.Text.foldChars` of the input. `rxcs%` reads case-sensitively.

Kept in its own module because it imports the elaborator; nothing else in
`Parse.Text` needs `Lean`, and this module needs it only at compile time
(`meta import`), so importing it costs an executable nothing.
-/

namespace Parse.Text

open Lean Elab Term

meta section
deriving instance ToExpr for Cls
deriving instance ToExpr for Assert
deriving instance ToExpr for Pat
end

/-- `rx% "…"`: a case-insensitive pattern, read at compile time. -/
syntax (name := rxTerm) "rx% " str : term

/-- `rxcs% "…"`: a case-SENSITIVE pattern, read at compile time. -/
syntax (name := rxcsTerm) "rxcs% " str : term

private meta def elabRegex (ic : Bool) (stx : Syntax) : TermElabM Expr := do
  let some src := stx[1].isStrLit? | throwErrorAt stx[1] "rx%: expected a string literal"
  match Regex.parse src ic with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[1] s!"rx%: {e}"

@[term_elab rxTerm] meta def elabRx : TermElab := fun stx _ => elabRegex true stx
@[term_elab rxcsTerm] meta def elabRxcs : TermElab := fun stx _ => elabRegex false stx

end Parse.Text
