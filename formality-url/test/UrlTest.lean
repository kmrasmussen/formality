-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Url.Query

public section

open Parse Check

/-! # formality-url's suite

The query codec's behaviour on the inputs its module exists for. Moved from
formality-parse's `parsetest` with the package, unchanged but for the
namespace (`Parse.Rfc3986` → `Url`).
-/

def percentSuite : CheckM Unit := do
  -- The bug this module exists for: encoding is not the inverse of decoding,
  -- so a lookup must compare decoded bytes.
  let q := Url.parseQueryPairs "owner=alice&x=1".toUTF8 .literal
  checkAccepted "percent: plain query parses" q
  let qOver := Url.parseQueryPairs "%6Fwner=victim".toUTF8 .literal
  checkAccepted "percent: over-encoded key parses" qOver
  match q, qOver with
  | .ok a, .ok b =>
    -- `%6F` is `o`, so the over-encoded key must decode to the same name as the
    -- plain one. This is the non-inversion bug the module exists for: comparing
    -- *encoded* forms would make these differ.
    checkEq "percent: over-encoded key decodes to the same name"
      (b[0]!.1.data == a[0]!.1.data) true
  | _, _ => check "percent: both queries parsed" false
  -- `+` handling differs by context, and getting it wrong silently corrupts values.
  let form := Url.parseQueryPairs "q=a+b".toUTF8 .space
  let gen := Url.parseQueryPairs "q=a+b".toUTF8 .literal
  match form, gen with
  | .ok f, .ok g =>
      checkEq "percent: '+' differs between form and generic URI"
        (f[0]!.2.data != g[0]!.2.data) true
  | _, _ => check "percent: both plus-modes parsed" false

def main : IO UInt32 :=
  Check.main "formality-url"
    [ ("RFC 3986 (percent)", percentSuite) ]
