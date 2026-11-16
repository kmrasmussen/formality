-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Text.Fold
public import Parse.Text.Pattern
public import Parse.Text.Regex
public import Parse.Text.RegexElab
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
# `Parse.Text` — character-level text: case folding, and regular patterns

The rest of `formality-parse` works on BYTES, because the grammars it carries
(HTTP framing, JSON, cookies, base64) are defined on octets. Free text a person
wrote — a housing post, a message — is not: its units are characters, it is
case-insensitive in a language-specific way, and the questions asked of it are
"does this phrase occur near that number", not "is this a valid token".

* `Parse.Text.Fold` — lower-casing that is right for Danish, which Lean's own
  `Char.toLower` is not.
* `Parse.Text.Pattern` — regular patterns with lookaround, a total matcher, and
  `run_isSome_iff`: the matcher is sound and complete for a declarative
  semantics.
* `Parse.Text.Regex` / `rx%` — Python regular-expression syntax, read into a
  `Pat` at compile time.

Built for a port of a housing-listing classifier's Python heuristics; nothing
in it is specific to housing.
-/
