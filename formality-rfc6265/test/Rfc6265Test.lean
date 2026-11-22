-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Rfc6265

public section

open Parse Check

/-! # formality-rfc6265's suite

Moved from formality-parse's `parsetest` with the package, unchanged but for
the namespaces.
-/

def cookieSuite : CheckM Unit := do
  let p (s : String) := Rfc6265.parseCookieHeader s.toUTF8
  let count (s : String) : Option Nat := (p s).toOption.map (·.size)
  checkEq "cookie: single pair" (count "sid=abc") (some 1)
  checkEq "cookie: two pairs, with space" (count "a=1; b=2") (some 2)
  checkEq "cookie: two pairs, no space" (count "a=1;b=2") (some 2)
  checkEq "cookie: extra whitespace" (count "a=1;   b=2") (some 2)
  checkEq "cookie: empty value" (count "a=") (some 1)
  checkRejected "cookie: empty header" (p "")
  checkRejected "cookie: name without '='" (p "a")
  checkRejected "cookie: CRLF injection" (p "a=1\r\nX-Evil: 1")
  checkRejected "cookie: NUL in value" (p "a=\u0000")
  checkRejected "cookie: semicolon in value" (p "a=x;y=z;")


def main : IO UInt32 :=
  Check.main "formality-rfc6265"
    [ ("RFC 6265 (cookies)", cookieSuite) ]
