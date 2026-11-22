-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc6265
public import Rfc9110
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
# Cross-RFC consistency

RFCs are not independent documents. They import each other's grammar rules by
reference, and when two modules in this tree each implement a rule that one RFC
*borrowed* from another, "do our two versions agree?" stops being a stylistic
question and becomes a specification requirement.

Reading the source text makes these findable rather than guessed at. RFC 6265
§4.1.1 does not restate HTTP's token grammar; it writes:

```
token             = <token, defined in [RFC2616], Section 2.2>
sane-cookie-date  = <rfc1123-date, defined in [RFC2616], Section 3.3.1>
```

Those angle brackets are a normative hole. The cookie grammar is *incomplete*
without HTTP's, so a cookie parser whose `token` differs from its HTTP parser's
`token` is not two opinions — one of them is wrong.

This module holds theorems that pin such agreements. They are cheap to state,
they catch a class of drift that no single-module test would (each module's own
tests pass; it is the *relationship* that breaks), and they make the dependency
between layers visible in the proof graph rather than only in prose.

## Why this belongs here rather than in either module

Putting it in `Rfc6265` would make the cookie module import HTTP; putting it in
`Rfc9110` would make the HTTP module import cookies. Neither dependency is real
— the relationship is between them, not within either — so it gets its own file.

The HTTP side is RFC 9110's alone (`tchar`, §5.6.2; `field-vchar`, §5.5): since
2026-11-12 both rules are in `Rfc9110`, and this module no
longer imports the HTTP/1.1 wire format to state them.
-/

namespace Rfc6265

set_option maxRecDepth 10000

/-- **RFC 6265's `token` is HTTP's `token`.**

RFC 6265 §4.1.1 imports the rule rather than restating it, so the two
implementations in this package must agree on every byte. They were written
independently — `Rfc6265.isTokenByte` as explicit ranges with the punctuation
spelled out, `Rfc9110.isTChar` as a different arrangement of the same set — and
this checks that independence did not produce a divergence.

Proved by exhaustion over all 256 bytes. A cookie name accepted by one and
rejected by the other would be a parser disagreement inside a single process,
which is the shape of every smuggling and injection bug in this area. -/
theorem cookie_token_is_http_token (b : UInt8) :
    Rfc6265.isTokenByte b = Rfc9110.isTChar b := by -- gitleaks:allow: an equation of two predicates, not a key
  have := Rfc6265.UInt8.forall_bool
    (fun x => Rfc6265.isTokenByte x == Rfc9110.isTChar x) (by decide) b -- gitleaks:allow: the same equation
  simpa using this

/-- The forbidden bytes agree too: what terminates a header early is a property
of HTTP's message framing, and the cookie module's `isForbiddenHeaderByte`
exists to respect it. CR, LF and NUL are excluded from HTTP's field-value
characters, so neither module may admit them. -/
theorem forbidden_excluded_from_fieldVChar (b : UInt8) :
    Rfc6265.isForbiddenHeaderByte b = true → Rfc9110.isFieldVChar b = false := by
  intro h
  have := Rfc6265.UInt8.forall_bool
    (fun x => !Rfc6265.isForbiddenHeaderByte x || !Rfc9110.isFieldVChar x)
    (by decide) b
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h1 | h1
  · rw [h] at h1; exact absurd h1 (by decide)
  · exact h1

/-- **The character-level `tchar` is the byte-level one.** `Rfc9110.isTokenChar`
exists so that a token can be checked on a decoded `String` literal under
`decide` (a framework's typed cookie name, the `Authorization` scheme); this pins that it
is the same set as the wire parser's `Rfc9110.isTChar`, byte for byte, and that
no character above ASCII is a `tchar`.

Without it there would be three independently-written token predicates in one
package — this one, `Rfc9110.isTChar` and `Rfc6265.isTokenByte` — and a cookie
name that the framework's type accepts but the cookie parser rejects would be a
name no request can ever carry: a silent, permanent `absent`. -/
theorem tokenChar_is_tchar (n : Nat) (h : n < 256) :
    Rfc9110.isTokenChar (Char.ofNat n) = Rfc9110.isTChar (UInt8.ofNat n) := by
  have := List.all_eq_true.mp (show (List.range 256).all (fun n =>
      Rfc9110.isTokenChar (Char.ofNat n) == Rfc9110.isTChar (UInt8.ofNat n)) = true by decide)
    n (by simp [List.mem_range]; exact h)
  simpa using this

/-- And so, by `cookie_token_is_http_token`, it is RFC 6265's cookie-name byte
class too. -/
theorem tokenChar_is_cookie_token (n : Nat) (h : n < 256) :
    Rfc9110.isTokenChar (Char.ofNat n) = Rfc6265.isTokenByte (UInt8.ofNat n) := by
  rw [tokenChar_is_tchar n h, cookie_token_is_http_token]

end Rfc6265
