-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
public import Spec
public meta import Parse.Core
public meta import Spec
-- Proofs here reduce bodies modules do not export (core String/ByteArray,
-- this package's own private helpers): visible to this file only.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
import all Init.Prelude
import all Init.Data.Array.Basic

public section

/-!
# RFC 6265 cookies — parsing `Cookie:`, rendering `Set-Cookie:`

This module is **deliberately stricter than RFC 6265** in two places. Both
strictnesses exist because the RFC was written to describe what browsers do, and
"what browsers do" includes accepting several spellings of the same thing. A
specification may enjoy that latitude. A *credential parser* may not: two
spellings the server cannot tell apart is an authentication bug waiting for
someone to notice.

## The four bugs this file is shaped around

These are not hypothetical. They were found in a working web layer built on
this stack by an independent review that swept the
whole byte/codepoint space with compiled probes rather than by reading source.
Three of the four are in scope here, and this module is arranged so each is
*unrepresentable* rather than merely fixed:

**1. Quote collision (MEDIUM).** `sid="abc"` and `sid=abc` both yielded `abc`.
Yet the server's own `validCookieValue` rejected `"`, so the quoted form was
*unrepresentable server-side* but *accepted from a client*. Combined with
"duplicates kept, first one wins" — which is what every consumer of a cookie
header does — `Cookie: sid="attacker"; sid=victim` let the attacker win while
looking, to every later reader, exactly like the victim's cookie.

Here `0x22` (`"`) is simply not in `isCookieOctet`, and no unquoting step exists
anywhere in this file, so `sid="abc"` is a **parse error**, not an alias.
The theorem form of "no two spellings collide" is `parsePair_injective`: two
pieces that parse to the same pair are equal after leading OWS
(`parsePair_injective_of_no_ows` drops the caveat), with `parsePair_no_dquote`,
`dquote_not_cookieOctet` and `parsePair_render` beside it. (This docstring named a
`value_injective` that did not exist until this theorem was written.) Injectivity of the
*combinator* `parseCookieHeader` itself is not stated; the pair-level parser is
the one the server edge uses.

**2. Normalising hostile bytes before checking them (MEDIUM).** Lean's
`Char.isWhitespace` counts CR and LF, so a `String.trimAscii` call stripped them
*before* validation ran and `"sid=abc\r\n"` parsed clean. Nothing downstream was
corrupted, but a large set of distinct byte strings collapsed onto one session
id: a silently widened equivalence class for a credential.

Here `isOWS` is **SP and HTAB only** — which is also RFC 6265's actual OWS — and
it is used only *between* cookie-pairs, never inside a name or value. CR, LF and
NUL are outside `isCookieOctet` and outside `isTokenByte`, so they cannot appear
in either position; and because `parseCookieHeader` goes through
`Parser.parseComplete`, a trailing `\r\n` is a hard error ("expected end of
input") rather than something quietly trimmed. (`parsed_name_safe` and
`parsed_value_safe` are the byte-level facts; `parsePair_piece_noForbidden` and
`admitted_noForbidden` lift them to whole pieces and lines — the
`noCRLF_of_parse` this docstring cited before it existed.)

The general lesson, worth more than the instance: **never normalise before you
validate.** Normalisation is a many-to-one map; running it first means the
validator is checking a representative, not the attacker's actual bytes.

**3. Header injection via `Set-Cookie` (the rendering direction).**
A server carries `SetCookie.Checked`, a cookie paired with the proof that it
renders, and `Checked.header` is the only way one becomes a `String`. So "every
`Set-Cookie` this process emits passed the checks" is a property of a type, not
of every call site. `Checked.header_safe` proves the output carries no CR, LF or
NUL over **all** inputs, which is the thing a test sweep can only sample. (Until
2026-10-18 this paragraph cited a `render?_noCRLFNUL` that did not exist; the
proved fact was, and is, `renderChecked_safe`.)

**4. Non-injective coercion (LOW)** concerned query-string JSON coercion and is
out of scope for this file — but it is the same shape as (1), and the same
answer applies: a decoder worth trusting is injective.

## What is *not* here

**No signing, no encryption.** A cookie value is plaintext the client can read
and forge. Putting a user id in one and trusting it is an authorization bug. Use
an opaque random id whose meaning lives server-side, or a signed token; that
belongs a layer up.

**No `Expires` date parsing.** RFC 6265 §5.1.1's date algorithm is a
five-alternative mess whose whole purpose is to accept things that are not
dates. Rendering an `Expires` value here takes an **opaque, validated string**:
we check that it cannot break the header, and say nothing about whether it means
a time. Parsing it into a date is a separate job with separate hazards, and
pretending otherwise would be the "normalise before validate" mistake again.

**No `Cookie2`, no RFC 2965 `$Path`/`$Domain`.** Dead for over a decade.
`$`-prefixed names are ordinary names here (`$` is a valid token byte), which
matches what browsers send.

## Round-tripping: which direction actually holds

Stated honestly, because the interesting half is the half that fails.

* **`parse ∘ render = id` — HOLDS**, for valid inputs, and is proved:
  `parseRenderRoundTrip` shows
  `parseCookieHeader (renderCookiePair n v) = .ok #[(n, v)]`
  whenever `n` is a non-empty token and `v` is cookie-octets.

* **`render ∘ parse = id` — DOES NOT HOLD.** It is not close. Concrete
  counterexample: the two headers

  ```
  a=1;b=2
  a=1; b=2
  ```

  both parse to `#[("a","1"), ("b","2")]`, and `renderCookieHeader` of that
  produces `a=1; b=2`. So the first input is not recovered. `; ` versus `;` is
  the smallest witness; runs of SP/HTAB between pairs give infinitely many more
  (`a=1;` + `k` spaces + `b=2` for every `k`). Parsing is deliberately
  many-to-one *on separator whitespace* — the one place where being lenient
  costs nothing, because separator whitespace is not part of any name or value
  and so cannot smuggle a second reading of a credential.

  This is the exact distinction that matters: **many-to-one on structure is
  fine; many-to-one on a *credential* is the bug.** An injectivity theorem would
  pin down the second (it is not yet written; see above).

## Design: one semantics, two presentations

Every parser here is built from `Parse.Core` combinators, so it inherits
totality: no `partial`, no `sorry`, no fuel. Proofs about the pair grammar are
stated at list level (`parsePair`, over `List UInt8`), where induction is easy;
a proof about the combinator parser itself goes through formality-parse's laws
(`Parse.Laws`, `Cursor.rest`), never through a combinator's body.

## Why this is not `formality-cookies`

Asked directly, 2026-09-08, and the answer is a judgement worth recording rather
than re-litigating.

Cookies stay here because `formality-parse` is not "the JSON package" — it is
the package that parses untrusted bytes and proves things about the result,
which is exactly what this module does. At ~670 lines it sits between RFC 3986
(~690) and RFC 9112 (~1650); nothing is straining.

The stronger argument is `Rfc6265.HttpToken`. RFC 6265 §4.1.1 does not define
its own `token` — it writes `<token, defined in [RFC2616], Section 2.2>`, a
normative hole HTTP fills. `cookie_token_is_http_token` proves this module's
`isTokenByte` agrees with `Rfc9110.isTChar` on all 256 bytes. In one package
that theorem is an import; split apart, it needs a third package depending on
both, or it does not get written — and not written is how the two definitions
drift.

Contrast the TLS binding, which *was* split out: that is a different **kind** of
thing (OpenSSL FFI, sockets, an axiom about the world), not merely a big one.
Cookies are byte-grammar-with-proofs, the same kind of thing as everything else
here.

The trigger that would change the answer is the **public suffix list** — a large
external data file on its own update cadence, not a grammar. That is what stops
`Domain=.co.uk`, and it is a package.

Cookie *policy* short of the PSL is a different matter, and the first version of
this note had it backwards by listing it as a reason to split. It is a reason to
**build**, here:

* the grammar stops you emitting a malformed header — a hygiene property;
* the policy decides **who your cookie is sent to** — the security property.

## Missing, and wanted: §5.1.3 domain-match and §5.1.4 path-match

Both are pure string predicates with no I/O and no clock, and both have named
failure modes that are exactly regression theorems:

| Rule | The classic bug | Statable as |
|---|---|---|
| domain-match | `evilexample.com` matches domain `example.com` | `¬ domainMatch "evilexample.com" "example.com"` |
| domain-match | an IP address treated as a host name | `isIP d → h ≠ d → ¬ domainMatch h d` |
| path-match | `/admin` matches request path `/administrator` | `¬ pathMatch "/administrator" "/admin"` |

The RFC's own wording shows why: domain-match is three conditions (suffix, the
preceding character is a dot, the string is a host name and not an IP), and
dropping any one of them is a cookie-scope vulnerability. Path-match is likewise
three, and the commonly-omitted third is the one that stops `/admin` matching
`/administrator`.

This stays here rather than moving out: domain-match needs `isIP`, and RFC 3986
— already in this package — has the IP-literal grammar.

### Neither gap blocks a server

Worth stating so it is not re-checked. RFC 6265 splits into §4 **Server
Requirements** and §5 **User Agent Requirements**, and a login flow needs only
the first.

* **domain-match and path-match are §5** — they tell a *browser* which stored
  cookies to attach to a request. A server emits `Path=/` with no `Domain`, the
  narrowest scope there is, and the browser does the matching. These become
  ours the moment something here *stores* cookies and decides where to send
  them — an HTTP client with a cookie jar, or an agent visiting sites. Not
  today.

* **`Expires` is not needed to set a session.** `Max-Age` is supported and RFC
  6265 §4.1.2.2 makes it take precedence over `Expires` where both appear.
  `sane-cookie-date` matters for *reading* a `Set-Cookie` someone else sent,
  which is again the client side.

So the security property those theorems would pin is, for a server, enforced by
the user agent. That is a real limitation of what we can promise — a browser
that gets domain-match wrong is outside anything provable here — and it is a
reason to build them when the client side arrives, not before.

## RFC 6265 coverage

The requirements of the RFC this file carries: `SetCookie.Checked.header_grammar` (every
header a server can carry is in §4.1.1's grammar, attribute by attribute,
`Attr.render_cookieAv`), `attrs_names_nodup` (no repeated attribute name),
`parsePair_ows` / `admitted_ows` (OWS before a pair is skipped). The one
reading the matrix records against us here: `Max-Age=0` is an `extension-av`,
not a `max-age-av` (its finding F1).

## Known gap: `sane-cookie-date` (§5.1.1)

`Max-Age` is supported; `Expires` is not, because the `cookie-date` grammar and
its five-step parsing algorithm are unimplemented. The algorithm is fiddly on
purpose (two-digit years map to 1900s or 2000s by a cutoff, the year must be
≥ 1601, day-of-month 1–31) and it is exactly the sort of thing worth proving
rather than testing. Recorded as absent rather than left to be discovered.
-/

namespace Rfc6265
open Parse

open Parse.Parser

/-! ## Byte classes

All of RFC 6265's character classes, as decidable `UInt8 → Bool`. They are
`Bool`-valued rather than `Prop`-valued so that `decide` closes membership goals
and so that the parser can branch on them with no instance search at run time.

Writing them out as explicit ranges rather than deriving them from `Char`
predicates is not verbosity for its own sake: bug (2) above was *caused* by a
`Char` predicate (`Char.isWhitespace`) whose membership differed from the RFC's
by exactly CR and LF. A range table is auditable against the ABNF by eye. -/

/-- `NUL`. Never valid anywhere in a cookie.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def NUL : UInt8 := 0x00
/-- `HTAB`. Valid as OWS *between* pairs; never inside a name or value.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def HTAB : UInt8 := 0x09
/-- `LF`. Never valid anywhere. The half of CRLF that actually terminates a
header line in every parser that has ever existed, including the lenient ones.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def LF : UInt8 := 0x0A
/-- `CR`. Never valid anywhere.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def CR : UInt8 := 0x0D
/-- `SP`. Valid as OWS between pairs; never inside a name or value.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def SP : UInt8 := 0x20
/-- `"` — `DQUOTE`. **Deliberately excluded from `isCookieOctet`**, which is what
makes `sid="x"` a parse error rather than an alias for `sid=x`. See bug (1).
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def DQUOTE : UInt8 := 0x22
/-- `;` — the cookie-pair separator.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def SEMI : UInt8 := 0x3B
/-- `=` — the name/value separator.
`@[expose]`d: a named octet of the grammar; its value is its meaning. -/
@[expose] def EQ : UInt8 := 0x3D

/-- RFC 6265 §4.1.1 `cookie-octet`:

```
cookie-octet = %x21 / %x23-2B / %x2D-3A / %x3C-5B / %x5D-7E
```

US-ASCII excluding CTLs, whitespace, DQUOTE, comma, semicolon and backslash.

Note what falls out of the gaps, and why each gap is load-bearing:
* `0x22` `"` — the quote-collision bug. Excluded, so quoted values do not parse.
* `0x2C` `,` — historic `Set-Cookie` folding separator.
* `0x3B` `;` — would let a value smuggle a second pair.
* `0x5C` `\` — would let a value contain an escape a downstream reader might
  honour, reintroducing "two spellings, one meaning" one layer up.
* `0x00`–`0x20` and `0x7F` — CTLs, which includes CR, LF, NUL and both OWS
  bytes. This is the *structural* reason a `noCRLF_of_parse` would be true: it is not a
  separate check that could be forgotten, it is the absence of three points from
  a range table.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isCookieOctet (b : UInt8) : Bool :=
  b == 0x21
  || (0x23 ≤ b && b ≤ 0x2B)
  || (0x2D ≤ b && b ≤ 0x3A)
  || (0x3C ≤ b && b ≤ 0x5B)
  || (0x5D ≤ b && b ≤ 0x7E)

/-- RFC 7230 `token` (which RFC 6265 borrows for `cookie-name`):

```
token = 1*tchar
tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
        "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA
```

`$` is included, so RFC 2965's `$Path` parses as an ordinary cookie name — which
is what browsers send and what every real server treats it as.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isTokenByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39)          -- DIGIT
  || (0x41 ≤ b && b ≤ 0x5A)       -- A-Z
  || (0x61 ≤ b && b ≤ 0x7A)       -- a-z
  || b == 0x21                    -- !
  || (0x23 ≤ b && b ≤ 0x27)       -- # $ % & '
  || b == 0x2A || b == 0x2B       -- * +
  || b == 0x2D || b == 0x2E       -- - .
  || b == 0x5E || b == 0x5F       -- ^ _
  || b == 0x60                    -- `
  || b == 0x7C || b == 0x7E       -- | ~

/-- RFC 6265's OWS: **SP and HTAB only**.

This is the whole of bug (2) in one definition. Lean's `Char.isWhitespace`
returns `true` for CR and LF; using it to trim meant CR and LF were removed
*before* the validator saw them, so `sid=abc\r\n` validated as `sid=abc`. Many
byte strings, one session id.

`isOWS` is used *only* to skip bytes between cookie-pairs. It is never applied
to a name or a value, so there is no position in which trimming could hide a
byte from validation.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isOWS (b : UInt8) : Bool := b == SP || b == HTAB

/-- A byte that can never appear in any rendered header, in any position:
CR, LF, NUL. The three that let a value become a new header line.

CR alone is included because some intermediaries treat a bare CR as a line
terminator; requiring the full CRLF sequence before objecting is exactly the
kind of "accept what you can make sense of" that creates request smuggling.
`@[expose]`d: the header-injection rule (CR, LF, NUL) every safety theorem
here is stated through; clients decide it of literal bytes. -/
@[expose] def isForbiddenHeaderByte (b : UInt8) : Bool := b == CR || b == LF || b == NUL

/-! ### The structural facts

These lemmas are what every later security theorem rests on. Each is a finite
check over all 256 bytes.

Lean 4.33 has no `Decidable` instance for `∀ b : UInt8, P b` (`UInt8` is a
`BitVec 8` wrapper with no `Fintype`-driven quantifier instance), so `by decide`
does not apply directly to such a statement. `UInt8.forall_bool` supplies the
missing reduction once: a `Bool` predicate holding on `UInt8.ofNat n` for every
`n < 256` holds on every `UInt8`. The security lemmas are then genuine kernel
enumerations — not `native_decide`, no `ofReduceBool` axiom, no trusted
compiler. That distinction is the point of this package. -/

set_option maxRecDepth 8000

/-- Reduce a universally-quantified statement over `UInt8` to an exhaustive
check over `List.range 256`, which `decide` can close in the kernel. -/
theorem UInt8.forall_bool (p : UInt8 → Bool)
    (h : (List.range 256).all (fun n => p (UInt8.ofNat n)) = true) : ∀ b : UInt8, p b = true := by
  intro b
  have hb : b.toNat < 256 := b.toNat_lt
  have hbe : b = UInt8.ofNat b.toNat := by simp
  rw [hbe]
  exact List.all_eq_true.mp h (b.toNat) (by simp [List.mem_range]; exact hb)

/-- A cookie-octet is never CR, LF or NUL. The structural core of "a parsed
cookie value cannot contain a header terminator": it is not a check that could be
forgotten, it is the absence of three points from a range table. -/
theorem isCookieOctet_not_forbidden :
    ∀ b : UInt8, (!isCookieOctet b || !isForbiddenHeaderByte b) = true :=
  UInt8.forall_bool _ (by decide)

/-- Usable form of `isCookieOctet_not_forbidden`. -/
theorem not_forbidden_of_cookieOctet {b : UInt8} (h : isCookieOctet b = true) :
    isForbiddenHeaderByte b = false := by
  have := isCookieOctet_not_forbidden b
  simp [h] at this; exact this

/-- A token byte is never CR, LF or NUL. -/
theorem isTokenByte_not_forbidden :
    ∀ b : UInt8, (!isTokenByte b || !isForbiddenHeaderByte b) = true :=
  UInt8.forall_bool _ (by decide)

/-- Usable form of `isTokenByte_not_forbidden`. -/
theorem not_forbidden_of_tokenByte {b : UInt8} (h : isTokenByte b = true) :
    isForbiddenHeaderByte b = false := by
  have := isTokenByte_not_forbidden b
  simp [h] at this; exact this

/-- **The quote-collision fix, as a fact about the byte table.** `"` is not a
cookie-octet, so `sid="abc"` cannot parse at all — there is no unquoting step to
get wrong, because there is nothing for it to unquote. -/
theorem dquote_not_cookieOctet : isCookieOctet DQUOTE = false := by decide

/-- `;` is not a cookie-octet, so a value cannot contain a pair separator and
thereby smuggle an extra pair past a reader that splits on `;` itself. -/
theorem semi_not_cookieOctet : isCookieOctet SEMI = false := by decide

/-- `=` *is* a cookie-octet (RFC 6265 permits it in values), so `a=b=c` parses as
name `a`, value `b=c`. Only the **first** `=` separates. Recorded as a theorem
because it is the sort of thing a reader will otherwise assume the other way. -/
theorem eq_is_cookieOctet : isCookieOctet EQ = true := by decide

/-- `=` is not a token byte, so it can never be swallowed into a cookie *name* —
which is what makes "the first `=` separates" unambiguous. -/
theorem eq_not_tokenByte : isTokenByte EQ = false := by decide

/-- `;` is not a token byte. -/
theorem semi_not_tokenByte : isTokenByte SEMI = false := by decide

/-- OWS bytes are not cookie-octets, so a value can never begin or end with
whitespace — hence there is nothing for a trimmer to trim, hence no trimmer
exists here, hence bug (2) has no place to live. -/
theorem isOWS_not_cookieOctet :
    ∀ b : UInt8, (!isOWS b || !isCookieOctet b) = true :=
  UInt8.forall_bool _ (by decide)

/-- OWS bytes are not token bytes either. -/
theorem isOWS_not_tokenByte :
    ∀ b : UInt8, (!isOWS b || !isTokenByte b) = true :=
  UInt8.forall_bool _ (by decide)

/-- CR, LF and NUL are not OWS. The direct refutation of the `Char.isWhitespace`
behaviour that caused bug (2): the bytes that terminate a header line are exactly
the bytes an OWS trimmer must not touch. -/
theorem forbidden_not_OWS :
    ∀ b : UInt8, (!isForbiddenHeaderByte b || !isOWS b) = true :=
  UInt8.forall_bool _ (by decide)

/-- **The forbidden set is exactly CR, LF and NUL.** Every safety theorem above
is of the form "a byte of this class is not forbidden", which stays true if the
set shrinks: dropping NUL from `isForbiddenHeaderByte` left all of them
standing (mutation C5 survived until this theorem). This pins the set itself,
in both directions.

TheoDD-comment-required: regression theorem added — `forbidden_iff`; fails
  under mutation C5 (NUL dropped) and under a widened set (checked). -/
theorem forbidden_iff :
    ∀ b : UInt8, isForbiddenHeaderByte b = true ↔ (b = 0x00 ∨ b = 0x0A ∨ b = 0x0D) := by
  intro b
  have h : (isForbiddenHeaderByte b == (b == 0x00 || b == 0x0A || b == 0x0D)) = true :=
    UInt8.forall_bool (fun b => isForbiddenHeaderByte b == (b == 0x00 || b == 0x0A || b == 0x0D))
      (by decide) b
  have h' := beq_iff_eq.mp h
  rw [h']
  simp [or_assoc]

/-! ## The parser

The header docstring above described `parseCookieHeader`, `renderCookiePair`
and a round-trip theorem before any of them existed — the file stopped at the
bridge lemmas. These are the definitions it was describing.

`cookie-string = cookie-pair *( ";" SP cookie-pair )` (§4.2.1). The separator
accepts `;` with *any* amount of following whitespace, including none, which is
where the parser is deliberately many-to-one: `a=1;b=2` and `a=1;  b=2` give the
same result. That leniency is safe precisely because separator whitespace
belongs to no name and no value, so it cannot smuggle a second reading of a
credential — the distinction the byte-class theorems above are there to pin
down. -/

/-- `cookie-pair = cookie-name "=" cookie-value` (RFC 6265 §4.2.1). -/
def cookiePair : Parser true (ByteArray × ByteArray) :=
  Parser.cast rfl <|
    Parser.takeWhile1 isTokenByte "cookie-name token" >>== fun n =>
    Parser.satisfy (· == EQ) "'='" *>>
    Parser.takeWhile isCookieOctet >>== fun v =>
    Parser.pure (n, v)

/-- `; ` separator: a semicolon then optional whitespace. -/
def pairSep : Parser true Unit :=
  Parser.cast rfl <|
    Parser.satisfy (· == SEMI) "';'" *>>
    Parser.skipMany (Parser.satisfy isOWS "OWS")

/-- One or more cookie pairs. -/
def cookieHeader : Parser true (Array (ByteArray × ByteArray)) :=
  Parser.sepBy1 cookiePair pairSep

def parseCookieHeader (bs : ByteArray) : Except Error (Array (ByteArray × ByteArray)) :=
  Parser.parseComplete cookieHeader bs

/-- Render one pair. -/
def renderCookiePair (n v : ByteArray) : ByteArray := n ++ ByteArray.mk #[EQ] ++ v

/-- Injection safety: a parsed cookie name can never contain CR, LF or NUL,
because `isTokenByte` excludes them. This is what `isTokenByte_not_forbidden`
buys — a parsed name is safe to write back into a header. -/
theorem parsed_name_safe (b : UInt8) (h : isTokenByte b = true) :
    isForbiddenHeaderByte b = false := by
  have := isTokenByte_not_forbidden
  exact not_forbidden_of_tokenByte h

/-- The same for values. -/
theorem parsed_value_safe (b : UInt8) (h : isCookieOctet b = true) :
    isForbiddenHeaderByte b = false := not_forbidden_of_cookieOctet h

-- Behavioural checks, compile-time.
#guard (parseCookieHeader "a=1; b=2".toUTF8).toOption.map (·.size) = some 2
#guard (parseCookieHeader "sid=abc".toUTF8).toOption.map (·.size) = some 1
#guard (parseCookieHeader "a=1;b=2".toUTF8).toOption.map (·.size) = some 2
#guard (parseCookieHeader "".toUTF8).toOption.isNone
#guard (parseCookieHeader "a".toUTF8).toOption.isNone
#guard (parseCookieHeader "a=1\r\nX: y".toUTF8).toOption.isNone


/-! ## Pair by pair: skip, but never silently drop

`parseCookieHeader` is all-or-nothing over a line: one malformed pair and the
whole line contributes nothing. That is fail-closed, and it is also a lever — a
client (or anything that can add a cookie to the browser) decides, by adding one
bad pair, that the server sees *none* of the good ones, and nothing records that
anything was lost.

The rule for the server edge (2026-09-27): **comprehensive — may skip, but
never silently drop.** So this parses a line pair by pair:

* the line is split at every `;` (`splitSemis`) — **losslessly**
  (`joinSemis_splitSemis`: joining the pieces back with `;` gives the line);
* each piece is parsed on its own, with the same strict grammar as before
  (`parsePair`): leading OWS, a non-empty `token` name, `=`, `*cookie-octet`;
* each piece lands in **exactly one** of two lists — admitted, or rejected with
  a reason (`partition_complete`), so nothing vanishes;
* every piece, parseable or not, has the name it *claims* (`claimedName`: its
  bytes up to the first `=`), which is how a caller attributes a rejection to a
  cookie it cares about. For an admitted pair the claimed name is the parsed
  name (`claimedName_of_ok`).

Splitting at `;` loses no admissible pair: `;` is neither a `token` byte nor a
`cookie-octet` (`semi_not_tokenByte`, `semi_not_cookieOctet`), so it can only
ever be a separator.

Stated at list level rather than through `Parse.Core`'s cursor: the grammar of a
single pair has no alternatives and no repetition beyond "all of these bytes are
in a class", which a `List.all` states directly and induction proves things
about. The differential against the combinator parser `parseCookieHeader` is the
`#guard` block at the end of this section. -/

/-- Split at every `;`. Never empty: a line with no `;` is one piece. -/
def splitSemis : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b == SEMI then [] :: splitSemis rest
    else match splitSemis rest with
      | [] => [[b]]
      | p :: ps => (b :: p) :: ps

/-- Join pieces with `;`. -/
def joinSemis : List (List UInt8) → List UInt8
  | [] => []
  | [p] => p
  | p :: ps => p ++ SEMI :: joinSemis ps

theorem splitSemis_ne_nil (l : List UInt8) : splitSemis l ≠ [] := by
  cases l with
  | nil => simp [splitSemis]
  | cons b rest =>
    unfold splitSemis
    split
    · simp
    · split <;> simp

/-- **The split is lossless.** -/
theorem joinSemis_splitSemis (l : List UInt8) : joinSemis (splitSemis l) = l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    unfold splitSemis
    split
    · rename_i hb
      have hb' : b = SEMI := by simpa using hb
      subst hb'
      cases h : splitSemis rest with
      | nil => exact absurd h (splitSemis_ne_nil rest)
      | cons p ps =>
        rw [h] at ih
        simp [joinSemis, ih]
    · split
      · rename_i h; exact absurd h (splitSemis_ne_nil rest)
      · rename_i p ps h
        rw [h] at ih
        cases ps with
        | nil => simp [joinSemis] at ih ⊢; exact ih
        | cons q qs => simp [joinSemis] at ih ⊢; exact ih

/-- No piece contains a `;`. -/
theorem splitSemis_no_semi (l : List UInt8) : ∀ p ∈ splitSemis l, SEMI ∉ p := by
  induction l with
  | nil => simp [splitSemis]
  | cons b rest ih =>
    unfold splitSemis
    split
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · exact ih p hp
    · rename_i hb
      have hb' : b ≠ SEMI := by simpa using hb
      split
      · rename_i h; exact absurd h (splitSemis_ne_nil rest)
      · rename_i q qs h
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp only [List.mem_cons, not_or]
          exact ⟨fun e => hb' e.symm, ih q (by rw [h]; exact List.mem_cons_self)⟩
        · exact ih p (by rw [h]; exact List.mem_cons_of_mem _ hp)

/-- Why a piece was not admitted. -/
inductive PairRejection where
  /-- Nothing but whitespace (`a=1;;b=2`, or a trailing `;`). -/
  | empty
  /-- No `=`. -/
  | noEquals
  /-- The name is empty or has a byte outside `token`. -/
  | badName
  /-- The value has a byte outside `cookie-octet` (a quote, a space, a comma,
  a backslash, a control character). -/
  | badValue
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- The piece without its leading separator whitespace.
`@[expose]`d: part of `claimedName`; see it. -/
@[expose] def stripOWS (p : List UInt8) : List UInt8 := p.dropWhile isOWS

/-- The name a piece *claims*, parseable or not: its bytes up to the first `=`,
after leading whitespace.
`@[expose]`d: the name a cookie piece claims — the notion a server's
non-interference statements are stated in ("undeclared pieces change
nothing"), decided of literal pieces. -/
@[expose] def claimedName (p : List UInt8) : List UInt8 := (stripOWS p).takeWhile (· != EQ)

/-- One `cookie-pair`, strictly (RFC 6265 §4.2.1). -/
def parsePair (p : List UInt8) : Except PairRejection (List UInt8 × List UInt8) :=
  let s := stripOWS p
  if s.isEmpty then .error .empty
  else match s.dropWhile (· != EQ) with
    | [] => .error .noEquals
    | _ :: v =>
      let n := s.takeWhile (· != EQ)
      if n.isEmpty || !n.all isTokenByte then .error .badName
      else if !v.all isCookieOctet then .error .badValue
      else .ok (n, v)

private theorem split_at_eq (s : List UInt8) (v : List UInt8) (x : UInt8)
    (h : s.dropWhile (· != EQ) = x :: v) : s = s.takeWhile (· != EQ) ++ EQ :: v := by
  have hx : x = EQ := by
    have := List.head_dropWhile_not (· != EQ) (l := s) (by rw [h]; simp)
    simp only [h, List.head_cons] at this
    simpa using this
  have := List.takeWhile_append_dropWhile (p := (· != EQ)) (l := s)
  rw [h, hx] at this
  exact this.symm

/-- A token name is all before the `=`. -/
private theorem takeWhile_name (n v : List UInt8) (hn : n.all isTokenByte = true) :
    (n ++ EQ :: v).takeWhile (· != EQ) = n := by
  induction n with
  | nil => simp [EQ]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hn
    have ha : (a != EQ) = true := by
      have hne : a ≠ EQ := by intro e; subst e; exact absurd hn.1 (by decide)
      simpa using hne
    simp only [List.cons_append, List.takeWhile_cons, ha, ite_true]
    rw [ih hn.2]

private theorem dropWhile_name (n v : List UInt8) (hn : n.all isTokenByte = true) :
    (n ++ EQ :: v).dropWhile (· != EQ) = EQ :: v := by
  induction n with
  | nil => simp [EQ]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hn
    have ha : (a != EQ) = true := by
      have hne : a ≠ EQ := by intro e; subst e; exact absurd hn.1 (by decide)
      simpa using hne
    simp only [List.cons_append, List.dropWhile_cons, ha, ite_true]
    exact ih hn.2

/-- **Soundness.** An admitted piece is, after its leading whitespace, exactly
`name "=" value`, with a non-empty token name and cookie-octet value. -/
theorem parsePair_sound {p n v : List UInt8} (h : parsePair p = .ok (n, v)) :
    stripOWS p = n ++ EQ :: v ∧ n ≠ [] ∧ n.all isTokenByte = true
      ∧ v.all isCookieOctet = true := by
  unfold parsePair at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x v' hd
      split at h
      · cases h
      · rename_i hn
        split at h
        · cases h
        · rename_i hv
          cases h
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hn
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hv
          refine ⟨split_at_eq _ _ _ hd, ?_, hn.2, hv⟩
          intro he; rw [he] at hn; simp at hn

/-- **A piece without `=` is refused** (§4.2.1: `cookie-pair = cookie-name "="
cookie-value` — the `=` is not optional). The law a server's reader cites to
know that junk such as `"junk"` is never admitted. -/
theorem parsePair_error_of_no_eq {p : List UInt8} (h : EQ ∉ p) :
    ∃ e, parsePair p = .error e := by
  cases hp : parsePair p with
  | error e => exact ⟨e, rfl⟩
  | ok r =>
    obtain ⟨n, v⟩ := r
    obtain ⟨hs, _⟩ := parsePair_sound hp
    have hm : EQ ∈ p.dropWhile isOWS := by rw [← stripOWS, hs]; simp
    exact absurd ((List.dropWhile_sublist _).subset hm) h

/-- For an admitted piece, the claimed name is the parsed name. -/
theorem claimedName_of_ok {p n v : List UInt8} (h : parsePair p = .ok (n, v)) :
    claimedName p = n := by
  obtain ⟨hs, _, hn, _⟩ := parsePair_sound h
  unfold claimedName
  rw [hs]
  exact takeWhile_name n v hn

/-- **Round trip.** A well-formed pair parses back to itself. -/
theorem parsePair_render (n v : List UInt8) (hn : n ≠ []) (hnt : n.all isTokenByte = true)
    (hv : v.all isCookieOctet = true) : parsePair (n ++ EQ :: v) = .ok (n, v) := by
  have hstrip : stripOWS (n ++ EQ :: v) = n ++ EQ :: v := by
    cases n with
    | nil => exact absurd rfl hn
    | cons a as =>
      have ha := List.all_eq_true.mp hnt a List.mem_cons_self
      have : isOWS a = false := by
        cases h : isOWS a
        · rfl
        · exact absurd ha (by
            have := List.all_eq_true.mp
              (show (List.range 256).all (fun k => !isOWS (UInt8.ofNat k) || !isTokenByte (UInt8.ofNat k)) = true by decide)
              a.toNat (by simp [List.mem_range]; exact a.toNat_lt)
            simp [h] at this; simpa using this)
      simp [stripOWS, this]
  have htake := takeWhile_name n v hnt
  have hdrop := dropWhile_name n v hnt
  unfold parsePair
  simp only [hstrip, hdrop, htake]
  have hne : (n ++ EQ :: v).isEmpty = false := by simp
  simp [hne, hnt, hv, List.isEmpty_iff, hn]

/-- **OWS before a pair is skipped** (RFC 6265 §2.2, §4.2.1: `cookie-header =
"Cookie:" OWS cookie-string OWS`; and after each `;`, where a user agent writes
one SP). Any run of SP/HTAB in front of a piece leaves its outcome unchanged.
Trailing OWS of the field never reaches this parser: the HTTP/1.1 field parser
removes it (RFC 9112 §5, `field-line = field-name ":" OWS field-value OWS`). -/
theorem parsePair_ows (w p : List UInt8) (hw : w.all isOWS = true) :
    parsePair (w ++ p) = parsePair p := by
  have : stripOWS (w ++ p) = stripOWS p := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hw
      simp only [stripOWS, List.cons_append, List.dropWhile_cons, hw.1, ite_true] at ih ⊢
      exact ih hw.2
  unfold parsePair; rw [this]

/-- OWS contains no `;`, so it stays in the piece it precedes. -/
theorem splitSemis_ows (w l : List UInt8) (hw : w.all isOWS = true) :
    ∃ p ps, splitSemis l = p :: ps ∧ splitSemis (w ++ l) = (w ++ p) :: ps := by
  induction w with
  | nil =>
    cases h : splitSemis l with
    | nil => exact absurd h (splitSemis_ne_nil l)
    | cons p ps => exact ⟨p, ps, rfl, by simp [h]⟩
  | cons b w ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨p, ps, hl, hwl⟩ := ih hw.2
    have hb : (b == SEMI) = false := by
      have := List.all_eq_true.mp
        (show (List.range 256).all (fun k => !isOWS (UInt8.ofNat k) || !(UInt8.ofNat k == SEMI)) = true by decide)
        b.toNat (by simp [List.mem_range]; exact b.toNat_lt)
      simpa [hw.1] using this
    refine ⟨p, ps, hl, ?_⟩
    simp only [List.cons_append, splitSemis, hb, hwl]
    rfl

/-- A whole line, pair by pair: every piece with its outcome. -/
def classifyLine (line : List UInt8) :
    List (List UInt8 × Except PairRejection (List UInt8 × List UInt8)) :=
  (splitSemis line).map fun p => (p, parsePair p)

/-- An outcome's admitted pair, if it is one. -/
def admitOf (o : List UInt8 × Except PairRejection (List UInt8 × List UInt8)) :
    Option (List UInt8 × List UInt8) :=
  match o.2 with
  | .ok nv => some nv
  | .error _ => none

/-- An outcome's rejection, if it is one. -/
def rejectOf (o : List UInt8 × Except PairRejection (List UInt8 × List UInt8)) :
    Option (List UInt8 × PairRejection) :=
  match o.2 with
  | .ok _ => none
  | .error e => some (o.1, e)

/-- The admitted pairs of a line. -/
def admitted (line : List UInt8) : List (List UInt8 × List UInt8) :=
  (classifyLine line).filterMap admitOf

/-- The rejected pieces of a line, with their reasons. -/
def rejected (line : List UInt8) : List (List UInt8 × PairRejection) :=
  (classifyLine line).filterMap rejectOf

private theorem partition_length
    (L : List (List UInt8 × Except PairRejection (List UInt8 × List UInt8))) :
    (L.filterMap admitOf).length + (L.filterMap rejectOf).length = L.length := by
  induction L with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨p, r⟩ := o
    cases r <;> simp [List.filterMap_cons, admitOf, rejectOf] <;> omega

/-- **Nothing vanishes.** Every piece of the line is either admitted or
rejected — the counts add up to the number of pieces. -/
theorem partition_complete (line : List UInt8) :
    (admitted line).length + (rejected line).length = (splitSemis line).length := by
  unfold admitted rejected
  rw [partition_length]
  simp [classifyLine]

/-- **Leading OWS of a `Cookie` field changes nothing admitted.** -/
theorem admitted_ows (w l : List UInt8) (hw : w.all isOWS = true) :
    admitted (w ++ l) = admitted l := by
  obtain ⟨p, ps, hl, hwl⟩ := splitSemis_ows w l hw
  simp only [admitted, classifyLine, hl, hwl, List.map_cons, parsePair_ows w p hw,
    List.filterMap_cons]
  rfl

/-! ### Injectivity and header-safety of the pair parse

The theorems this file's docstring once cited (`value_injective`,
`noCRLF_of_parse`) and that did not exist. The honest shape of
"no two spellings of one credential" is *injectivity modulo leading OWS*: the
only many-to-one the pair grammar has is the whitespace in front of a piece,
which belongs to no name and no value. -/

/-- **Injectivity of the pair parse, modulo leading OWS.** Two pieces that parse to
the same `(name, value)` are the same bytes after their leading separator
whitespace. In particular no quoting, escaping, case or padding inside a name or
value gives a second spelling: the quote-collision defence (bug 1) as a theorem.

TheoDD-comment-required: regression theorem added — `parsePair_injective`, and it
  fails under mutation (checked, see report): a `parsePair` that unquotes a
  `"`-delimited value makes `stripOWS p = stripOWS q` false. -/
theorem parsePair_injective {p q : List UInt8} {r : List UInt8 × List UInt8}
    (hp : parsePair p = .ok r) (hq : parsePair q = .ok r) : stripOWS p = stripOWS q := by
  obtain ⟨n, v⟩ := r
  rw [(parsePair_sound hp).1, (parsePair_sound hq).1]

/-- Injectivity with no caveat: pieces that do not begin with OWS (the shape every
piece after the first has once the `;` is removed, and what `renderCookiePair`
writes) are equal if they parse to the same pair. -/
theorem parsePair_injective_of_no_ows {p q : List UInt8} {r : List UInt8 × List UInt8}
    (hp : parsePair p = .ok r) (hq : parsePair q = .ok r)
    (hp0 : p.head?.all (fun b => !isOWS b) = true)
    (hq0 : q.head?.all (fun b => !isOWS b) = true) : p = q := by
  have strip_id : ∀ l : List UInt8, l.head?.all (fun b => !isOWS b) = true → stripOWS l = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons b bs => simp at hl; simp [stripOWS, hl]
  have := parsePair_injective hp hq
  rwa [strip_id p hp0, strip_id q hq0] at this

/-- An admitted name and value contain no `"`: quoted values are refused, not
unquoted. -/
theorem parsePair_no_dquote {p n v : List UInt8} (h : parsePair p = .ok (n, v)) :
    DQUOTE ∉ n ∧ DQUOTE ∉ v := by
  obtain ⟨_, _, hn, hv⟩ := parsePair_sound h
  constructor
  · intro hm
    have := List.all_eq_true.mp hn _ hm
    rw [show isTokenByte DQUOTE = false by decide] at this; cases this
  · intro hm
    have := List.all_eq_true.mp hv _ hm
    rw [dquote_not_cookieOctet] at this; cases this

/-- **An admitted pair carries no CR, LF or NUL** — in name or value. -/
theorem parsePair_noForbidden {p n v : List UInt8} (h : parsePair p = .ok (n, v)) :
    (∀ b ∈ n, isForbiddenHeaderByte b = false) ∧ (∀ b ∈ v, isForbiddenHeaderByte b = false) := by
  obtain ⟨_, _, hn, hv⟩ := parsePair_sound h
  exact ⟨fun b hb => not_forbidden_of_tokenByte (List.all_eq_true.mp hn b hb),
         fun b hb => not_forbidden_of_cookieOctet (List.all_eq_true.mp hv b hb)⟩

/-- **The whole admitted piece is free of CR, LF and NUL**, leading whitespace
included: a piece that parses cannot be one a header terminator hides in. -/
theorem parsePair_piece_noForbidden {p n v : List UInt8} (h : parsePair p = .ok (n, v)) :
    ∀ b ∈ p, isForbiddenHeaderByte b = false := by
  obtain ⟨hs, _, hn, hv⟩ := parsePair_sound h
  intro b hb
  have hsplit := List.takeWhile_append_dropWhile (p := isOWS) (l := p)
  rw [← hsplit] at hb
  rcases List.mem_append.mp hb with hb | hb
  · have key : ∀ l : List UInt8, ∀ x ∈ l.takeWhile isOWS, isOWS x = true := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        intro x hx
        by_cases ha : isOWS a = true
        · simp only [List.takeWhile_cons, ha, ite_true, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ha
          · exact ih x hx
        · simp [ha] at hx
    have := key p b hb
    have hf := forbidden_not_OWS b
    simp [this] at hf; exact hf
  · rw [show p.dropWhile isOWS = stripOWS p from rfl, hs] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact not_forbidden_of_tokenByte (List.all_eq_true.mp hn b hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      · decide
      · exact not_forbidden_of_cookieOctet (List.all_eq_true.mp hv b hb)

/-- **`noCRLF_of_parse`, for the whole line.** Every admitted pair of any line
has a name and value free of CR, LF and NUL. -/
theorem admitted_noForbidden (line : List UInt8) :
    ∀ nv ∈ admitted line, (∀ b ∈ nv.1, isForbiddenHeaderByte b = false) ∧
      (∀ b ∈ nv.2, isForbiddenHeaderByte b = false) := by
  intro nv hnv
  obtain ⟨o, hmem, ho⟩ := List.mem_filterMap.mp hnv
  unfold classifyLine at hmem
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem
  cases hp : parsePair p with
  | error e => simp [admitOf, hp] at ho
  | ok r' =>
    simp only [admitOf, hp, Option.some.injEq] at ho
    subst ho
    exact parsePair_noForbidden hp

-- The differential against the whole-line combinator parser: on lines it
-- accepts, pair-by-pair admits the same pairs and rejects nothing.
private def pairsOf (s : String) : List (List UInt8 × List UInt8) :=
  match parseCookieHeader s.toUTF8 with
  | .ok ps => ps.toList.map fun (n, v) => (n.data.toList, v.data.toList)
  | .error _ => []
#guard admitted "a=1; b=2".toUTF8.data.toList = pairsOf "a=1; b=2"
#guard admitted "a=1;b=2".toUTF8.data.toList = pairsOf "a=1;b=2"
#guard admitted "sid=abc".toUTF8.data.toList = pairsOf "sid=abc"
#guard admitted "a=; b=2;\tc=3".toUTF8.data.toList = pairsOf "a=; b=2;\tc=3"
#guard (rejected "a=1; b=2".toUTF8.data.toList).isEmpty
-- ...and where the whole-line parser gives up, this keeps the good pairs and
-- names the bad one.
#guard (parseCookieHeader "a=1; sid=\"x\"; b=2".toUTF8).toOption.isNone
#guard (admitted "a=1; sid=\"x\"; b=2".toUTF8.data.toList).length = 2
#guard (rejected "a=1; sid=\"x\"; b=2".toUTF8.data.toList).map (·.2) = [.badValue]
#guard (rejected "a=1; sid=\"x\"; b=2".toUTF8.data.toList).map (claimedName ·.1)
  = ["sid".toUTF8.data.toList]
#guard (rejected "a=1;".toUTF8.data.toList).map (·.2) = [.empty]
#guard (rejected "session".toUTF8.data.toList).map (claimedName ·.1)
  = ["session".toUTF8.data.toList]

/-! ## Rendering `Set-Cookie` (§4.1)

The response direction.

**The design constraint is that `SetCookie.Checked` is the only thing a server
can carry.** A `SetCookie` is a *request* for a cookie; `SetCookie.check` turns
it into a `Checked`, or refuses. A `Checked` carries the proof that it renders,
so `Checked.header` is total — there is no `Option` left at the point where a
response is assembled, and therefore no branch in which a server could drop a
cookie, substitute a default, or fall back to a hand-written string. A
framework whose responses hold `List SetCookie.Checked` gives a raw
`Set-Cookie` string no way into a response at all. The failure moves to *construction*, where
the caller who chose the bytes is the one who has to handle the refusal.

**The defaults are the safe values** (`secure`, `httpOnly`, `SameSite=Lax`).
That is "the default policy verifies" stated for cookies: a caller who does
not ask for insecurity cannot get it, and one who does has to write
`secure := false` where a reviewer can see it. Until 2026-10-18 all three
defaulted to the permissive value, so `{ name, value }` rendered as a bare
`sid=abc` — readable by any script, sent over plaintext, and attached to
cross-site requests — and every caller that wanted a safe cookie had to
remember three fields. A sign-in layer routed around it with a builder of its
own; everyone else would have had to do the same, or not.

TheoDD-comment-required: regression theorem added — `defaultAttributesSpec`,
  whose `counter` is the attribute list the old defaults rendered (none), plus
  `default_renders` on the bytes. Checked under mutation: restoring
  `secure := false` as the default breaks both.
-/

/-- `SameSite` (RFC 6265bis §4.1.2.7). `Lax` is the modern browser default and
what a login flow wants: the cookie survives a top-level redirect back from the
identity provider, which `Strict` would drop. -/
inductive SameSite where
  | strict
  | lax
  | none
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- `@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's
`set-cookie-string`): the bytes a cookie is sent as are the interface — what a
browser receives — and clients pin them by evaluating this body on literal
cookies. -/
@[expose] def SameSite.render : SameSite → String
  | .strict => "Strict"
  | .lax => "Lax"
  | .none => "None"

/-- Is `b` allowed in an attribute value (`Path`, `Domain`)?

RFC 6265 §4.1.1: `path-value = <any CHAR except CTLs or ";">`, and a
`domain-value` is a `subdomain`, a strict subset of the same. So: printable
US-ASCII, `0x20`–`0x7E`, other than `;`.

**The bug this replaces.** Attribute values were checked only for CR, LF and
NUL (`hasForbidden`). That stops header *splitting*, but `;` is the attribute
separator, so `path := some "/; Domain=evil.example"` rendered as two
attributes and widened the cookie to a domain the caller never named. The
header was well-formed; that was the problem. A path derived from a request
(a mount point, a `return_to`) is exactly where such a value arrives.

TheoDD-comment-required: regression theorem added — `attr_semicolon_refused`
  (and `attr_ctl_refused`), which fail under mutation: restoring the
  `hasForbidden` check makes both false.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isAttrValueByte (b : UInt8) : Bool := 0x20 ≤ b && b ≤ 0x7E && b != SEMI

/-- An attribute-value byte is never CR, LF or NUL. -/
theorem isAttrValueByte_not_forbidden :
    ∀ b : UInt8, (!isAttrValueByte b || !isForbiddenHeaderByte b) = true :=
  UInt8.forall_bool _ (by decide)

/-- A `Set-Cookie` header, before checking.

Attributes that are genuinely optional (`Max-Age`, `Domain`, `Path`) are
`Option`, so "unset" and "empty" are different states. The three security
attributes are **not** optional and default to the safe value:

* `secure := true`. Plaintext development is a real need — a browser on
  `http://localhost` does not return a `Secure` cookie — so it is allowed, but
  only by writing `secure := false`; a caller can derive the flag from a
  transport whose plaintext arm must carry a reason.
* `httpOnly := true`. A script that needs to read a cookie is the exception and
  should say so.
* `sameSite := .lax`, and it is not an `Option`: an omitted `SameSite` means a
  different thing in different browsers (Lax-by-default in Chromium, no
  restriction in older Safari and Firefox), so every rendered cookie states it.

`SameSite=None` without `Secure` is refused by `check` (RFC 6265bis §4.1.2.7:
browsers reject it), so it has no `Checked` inhabitant. It is not excluded by
the field types because the two fields are set independently and naturally —
`secure` from the deployment's transport, `sameSite` from the cookie's purpose —
and a dependent field would make every `{ c with secure := t }` carry a proof
obligation for a rule that only bites on one of three `SameSite` values. -/
structure SetCookie where
  name : String
  value : String
  /-- `Max-Age`, in seconds. A `Nat`: a negative lifetime has no inhabitant
  (it was an `Int` until 2026-11-07, and `Max-Age=-1` rendered). `some 0`
  deletes the cookie (`Attr.render_cookieAv` says which production it is). -/
  maxAge : Option Nat := Option.none
  domain : Option String := Option.none
  path : Option String := Option.none
  secure : Bool := true
  httpOnly : Bool := true
  sameSite : SameSite := .lax

/-- RFC 1034 §3.5 `let-dig-hyp`, as RFC 1123 §2.1 relaxes it: a letter, a
digit or `-`.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isLdh (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) || b == 0x2D

/-- A `<label>` (RFC 1034 §3.5, with RFC 1123 §2.1's "either a letter or a
digit" first character): non-empty, letters, digits and hyphens, neither
beginning nor ending with a hyphen. (The 63-octet bound of RFC 1034 §3.1 is a
size limit, not grammar, and is not checked.)
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isLabel (l : List UInt8) : Bool :=
  !l.isEmpty && l.all isLdh && l.head? != some 0x2D && l.getLast? != some 0x2D

/-- **CK2.** A host name's top label is not all digits (RFC 1123
§2.1: "a valid host name can never have the dotted-decimal form #.#.#.#, since
at least the highest-level component label will be alphabetic"). Found by the
differential farm: `Domain=1.2` rendered here and Go refuses it. A strengthening
of RFC 6265's `<subdomain>` (RFC 1034 alone admits it), declared, not a
contradiction: it refuses only what no host name is. Pinned by
`Rfc6265.domain_numeric_tld_refused`.
`@[expose]`d with `isSubdomain`, which it is part of. -/
@[expose] def isDigitByte (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39


/-- RFC 6265 §4.1.1 `domain-value = <subdomain>` (RFC 1034 §3.5 as enhanced by
RFC 1123 §2.1): labels separated by single dots, no leading dot.

**The bug this replaces** (2026-11-07). `Domain` was checked only as an
attribute value (`isAttrValueByte`), so `Domain=a b` and `Domain=.x..y`
rendered: well-formed headers, outside `domain-av`. Nothing in the tree sets
`Domain` (a host-only cookie is the narrowest scope, and `__Host-` forbids
it), so this was latent.

TheoDD-comment-required: regression theorem added — `domain_not_subdomain_refused`
  (Rfc6265Plain), false under the old check (it held `isAttrValueByte` only).
`@[expose]`d: part of `SetCookie.valid`, the Set-Cookie spelling's checks; see
`SetCookie.render?`. -/
@[expose] def isSubdomain (s : String) : Bool :=
  let labels := s.toUTF8.data.toList.splitOn 0x2E
  labels.all isLabel && !(labels.getLast?.any (fun l => l.all isDigitByte))

/-- Does this string contain a byte that would terminate the header early? -/
def hasForbidden (s : String) : Bool :=
  s.toUTF8.data.any isForbiddenHeaderByte

/-- The name of an attribute this module renders (RFC 6265 §4.1.1 `cookie-av`;
`SameSite` is RFC 6265bis's, an `extension-av` to RFC 6265). There is no
`Expires`: nothing here renders one (`Max-Age` takes precedence, §5.3 step 3),
so no date format can be got wrong. -/
inductive AttrName where
  | maxAge
  | domain
  | path
  | secure
  | httpOnly
  | sameSite
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- The attribute-name as written on the wire.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def AttrName.render : AttrName → String
  | .maxAge => "Max-Age"
  | .domain => "Domain"
  | .path => "Path"
  | .secure => "Secure"
  | .httpOnly => "HttpOnly"
  | .sameSite => "SameSite"

/-- One attribute, typed. Its name is a function of its constructor, so "two
attributes with the same name" is a statement about a list of tags
(`attrs_names_nodup`), not a substring search. -/
inductive Attr where
  | maxAge (seconds : Nat)
  | domain (d : String)
  | path (p : String)
  | secure
  | httpOnly
  | sameSite (s : SameSite)

/-- `@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's
`set-cookie-string`): the bytes a cookie is sent as are the interface — what a
browser receives — and clients pin them by evaluating this body on literal
cookies. -/
@[expose] def Attr.name : Attr → AttrName
  | .maxAge _ => .maxAge
  | .domain _ => .domain
  | .path _ => .path
  | .secure => .secure
  | .httpOnly => .httpOnly
  | .sameSite _ => .sameSite

/-- The attribute-value, if the attribute has one.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def Attr.value? : Attr → Option String
  | .maxAge n => some (toString n)
  | .domain d => some d
  | .path p => some p
  | .secure => Option.none
  | .httpOnly => Option.none
  | .sameSite s => some s.render

/-- `name` or `name=value`: the rendering is the name, by construction.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def Attr.render (a : Attr) : String :=
  match a.value? with
  | Option.none => a.name.render
  | some v => a.name.render ++ "=" ++ v

/-- The attributes of a cookie, typed, in the order they are rendered.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def SetCookie.attrs (c : SetCookie) : List Attr :=
  (c.maxAge.map Attr.maxAge).toList
  ++ (c.domain.map Attr.domain).toList
  ++ (c.path.map Attr.path).toList
  ++ (if c.secure then [Attr.secure] else [])
  ++ (if c.httpOnly then [Attr.httpOnly] else [])
  ++ [Attr.sameSite c.sameSite]

/-- The attributes, in the order they are rendered, each without its `"; "`
separator. Public because it is what a theorem about "the header carries
`Secure`" can be stated over: `render?_eq` says the header *is* these, joined
onto `name=value`, so a fact about this list is a fact about the bytes. That is
the substring statement Lean 4.33 cannot otherwise make (no reducing
`isInfixOf`; see `Auth/Cookies.lean`), obtained by giving the output a
structure instead of searching it.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def SetCookie.attributes (c : SetCookie) : List String :=
  c.attrs.map Attr.render

/-- **No two attributes of a cookie share a name** (RFC 6265 §4.1.1: "servers
SHOULD NOT produce two attributes with the same name in the same
set-cookie-string"). For every cookie: each attribute is a field of
`SetCookie`, rendered at most once. -/
theorem attrs_names_nodup (c : SetCookie) : (c.attrs.map Attr.name).Nodup := by
  obtain ⟨_, _, ma, d, p, sec, ho, ss⟩ := c
  cases ma <;> cases d <;> cases p <;> cases sec <;> cases ho <;>
    simp [SetCookie.attrs, Attr.name]

/-- One attribute appended to a partial header.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def joinAttr (acc a : String) : String := acc ++ "; " ++ a

/-- Does the string begin or end with SP or HTAB? -/
@[expose] def hasEdgeOWS (s : String) : Bool :=
  let l := s.toUTF8.data.toList
  l.head?.any isOWS || l.getLast?.any isOWS

/-- **CK1.** The `Path` values this module RENDERS: `path-value`
and no leading or trailing SP/HTAB. Every user agent trims an attribute's
value (RFC 6265 §5.2: "Remove any leading or trailing WSP characters from the
attribute-name string and the attribute-value string"), so `Path= /a` would be
stored as `/a` while the server named ` /a`: the browser and the server
disagree about the path. Not in the grammar (§4.1.1 admits a space), so a
declared strengthening that only narrows; pinned by `path_edge_space_refused`. -/
@[expose] def isPathAttr (s : String) : Bool := (s.toUTF8.data.all isAttrValueByte) && !hasEdgeOWS s

/-- Every check `render?` makes, as one `Bool`.

The name must be a non-empty token and the value cookie-octets — both proved
above to exclude CR, LF and NUL. A `Domain` must be a `<subdomain>`
(`isSubdomain`), a `Path` `isPathAttr` (`path-value`, no edge whitespace: CK1).
And `SameSite=None` requires `Secure`.
`@[expose]`d: the checks a cookie must pass to be sent — a decidable
specification, part of the Set-Cookie spelling; see `SetCookie.render?`. -/
@[expose] def SetCookie.valid (c : SetCookie) : Bool :=
  !c.name.isEmpty
  && c.name.toUTF8.data.all isTokenByte
  && c.value.toUTF8.data.all isCookieOctet
  && c.domain.all isSubdomain
  && c.path.all isPathAttr
  && (c.sameSite != .none || c.secure)

/-- Render a `Set-Cookie` header value, or `none` if any check fails.

Returns `none` rather than escaping or trimming, for the reason the header
docstring gives: normalisation is a many-to-one map, so repairing input means the
validator checked a representative rather than the attacker's actual bytes.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def SetCookie.render? (c : SetCookie) : Option String :=
  if c.valid then some (c.attributes.foldl joinAttr (c.name ++ "=" ++ c.value))
  else Option.none

/-- **What `render?` emits is `name=value` followed by exactly `attributes`.**
The bridge that lets a theorem about the attribute list speak about the bytes. -/
theorem render?_eq {c : SetCookie} {s : String} (h : c.render? = some s) :
    s = c.attributes.foldl joinAttr (c.name ++ "=" ++ c.value) := by
  unfold SetCookie.render? at h
  split at h
  · injection h with h; exact h.symm
  · exact absurd h (by simp)

/-- A session cookie with the attributes a login flow needs. Since the defaults
became the safe values this only adds a lifetime and `Path=/`; the security
attributes are spelled anyway, because this is the definition a reader audits. -/
def sessionCookie (name value : String) (maxAge : Nat := 3600) : SetCookie :=
  { name, value, maxAge := some maxAge, path := some "/"
    secure := true, httpOnly := true, sameSite := .lax }

/-! ### Output safety

What is proved, and what is not — the distinction matters more than the theorem.

`render?` validates its *components* and then concatenates them with fixed
separators. Every component check is proved above to exclude CR, LF and NUL, so
the output cannot contain one. Proving that *directly* means reasoning about
`String` append through `toUTF8`, and Lean 4.33 does not ship the distribution
lemma that would need.

So `renderChecked` re-checks the finished header and `renderChecked_safe` proves
the guarantee unconditionally. That is weaker than a proof about `render?`
itself: it establishes the property by *checking*, not by construction. It is
also honest, cheap, and unconditional over all inputs.
-/

/-- Does this rendered header contain a byte that would terminate it early?
`@[expose]`d: the header-injection rule on a whole value — a decidable
specification `renderChecked_safe` is stated through. -/
@[expose] def headerSafe (s : String) : Bool := !s.toUTF8.data.any isForbiddenHeaderByte

/-- `render?`, with the finished header re-checked. Returns `none` if the result
would carry CR, LF or NUL — which the component checks should already prevent,
making this a belt-and-braces gate rather than the primary defence.
`@[expose]`d: the Set-Cookie spelling (RFC 6265 §4.1.1's `set-cookie-string`):
the bytes a cookie is sent as are the interface — what a browser receives —
and clients pin them by evaluating this body on literal cookies. -/
@[expose] def SetCookie.renderChecked (c : SetCookie) : Option String :=
  match c.render? with
  | some s => if headerSafe s then some s else Option.none
  | Option.none => Option.none

/-- **Every header this function emits is injection-free**, for all inputs.
Established by checking the output rather than by a structural argument about
`render?`. -/
theorem renderChecked_safe (c : SetCookie) (out : String)
    (h : c.renderChecked = some out) : headerSafe out = true := by
  unfold SetCookie.renderChecked at h
  split at h
  · next s hs =>
    split at h
    · next hsafe => injection h with h'; subst h'; exact hsafe
    · next => exact absurd h (by simp)
  · next => exact absurd h (by simp)

/-- `renderChecked` only ever narrows `render?`. -/
theorem render?_of_renderChecked {c : SetCookie} {s : String}
    (h : c.renderChecked = some s) : c.render? = some s := by
  unfold SetCookie.renderChecked at h
  split at h
  · next s' hs =>
    split at h
    · injection h with h'; subst h'; exact hs
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## `SetCookie.Checked`: a cookie that renders, by construction -/

/-- A `SetCookie` together with the proof that it renders.

This is what a response carries. Its `header` is total, so the code that
assembles a response has no `none` to handle and therefore no way to handle it
wrongly — drop it, default it, or replace it with a string. The constructor is
public on purpose: building one needs the proof, so the only ways in are
`SetCookie.check` (at runtime) or a proof the caller supplies (for a literal,
`by decide +kernel`). Neither admits a cookie that fails `renderChecked`. -/
structure SetCookie.Checked where
  cookie : SetCookie
  renders : cookie.renderChecked.isSome = true

/-- Check a cookie: `some` exactly when it renders safely. -/
def SetCookie.check (c : SetCookie) : Option SetCookie.Checked :=
  if h : c.renderChecked.isSome = true then some ⟨c, h⟩ else Option.none

/-- The `Set-Cookie` header value. The **only** way a checked cookie becomes a
string. -/
def SetCookie.Checked.header (c : SetCookie.Checked) : String :=
  c.cookie.renderChecked.get c.renders

namespace SetCookie.Checked

/-- The header is what `renderChecked` produced — not a re-rendering that could
drift from it. -/
theorem renderChecked_eq (c : SetCookie.Checked) :
    c.cookie.renderChecked = some c.header := by
  simp [header]

/-- And what `render?` produced, so `render?_eq` applies to it. -/
theorem render?_eq (c : SetCookie.Checked) : c.cookie.render? = some c.header :=
  render?_of_renderChecked c.renderChecked_eq

/-- **Every checked cookie's header is free of CR, LF and NUL.** No hypothesis:
it is a property of the type. -/
theorem header_safe (c : SetCookie.Checked) : headerSafe c.header = true :=
  renderChecked_safe _ _ c.renderChecked_eq

/-- A checked cookie passed every component check. -/
theorem valid (c : SetCookie.Checked) : c.cookie.valid = true := by
  have h := c.render?_eq
  unfold SetCookie.render? at h
  split at h
  · assumption
  · exact absurd h (by simp)

/-- **`SameSite=None` implies `Secure`, for every checked cookie** (RFC 6265bis
§4.1.2.7). -/
theorem sameSite_none_secure (c : SetCookie.Checked)
    (h : c.cookie.sameSite = .none) : c.cookie.secure = true := by
  have hv := c.valid
  simp only [SetCookie.valid, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hv
  rcases hv.2 with hne | hs
  · exact absurd h hne
  · exact hs

/-- The header is `name=value` followed by exactly the cookie's attributes. -/
theorem header_eq (c : SetCookie.Checked) :
    c.header = c.cookie.attributes.foldl joinAttr (c.cookie.name ++ "=" ++ c.cookie.value) :=
  Rfc6265.render?_eq c.render?_eq

end SetCookie.Checked

/-- `check` neither alters the cookie nor refuses one that renders. -/
theorem check_cookie {c : SetCookie} {k : SetCookie.Checked} (h : c.check = some k) :
    k.cookie = c := by
  unfold SetCookie.check at h
  split at h
  · injection h with h; subst h; rfl
  · exact absurd h (by simp)

theorem check_isSome_iff (c : SetCookie) : c.check.isSome = c.renderChecked.isSome := by
  unfold SetCookie.check
  split <;> simp_all

/-- Checking and then taking the header is `renderChecked`: `Checked` adds the
proof, never a different string. -/
theorem check_map_header (c : SetCookie) : c.check.map (·.header) = c.renderChecked := by
  unfold SetCookie.check
  split
  · next h => simp [SetCookie.Checked.header]
  · next h => simp_all

/-! ### Every checked header is in RFC 6265 §4.1.1's grammar

```
set-cookie-string = cookie-pair *( ";" SP cookie-av )
cookie-pair       = cookie-name "=" cookie-value
cookie-av         = expires-av / max-age-av / domain-av /
                    path-av / secure-av / httponly-av / extension-av
max-age-av        = "Max-Age=" non-zero-digit *DIGIT
domain-av         = "Domain=" domain-value
path-av           = "Path=" path-value
path-value        = <any CHAR except CTLs or ";">
extension-av      = <any CHAR except CTLs or ";">
```

`CookieAv` is that `cookie-av` without `expires-av`, which nothing here
produces — a sub-language, so membership in it is membership in the grammar.
`cookie-value`'s quoted alternative is likewise never produced (`"` is not a
`cookie-octet`, bug (1) above).

What the theorem says per attribute (`Attr.render_cookieAv`): `Max-Age=n` for
`n ≥ 1` is `max-age-av`; `Domain`, `Path`, `Secure`, `HttpOnly` are their own
productions; `SameSite=…` is an `extension-av` (RFC 6265 has no `SameSite`).
**`Max-Age=0`** — how a server commonly deletes a cookie — is **not**
`max-age-av` (`non-zero-digit`): it is in the grammar only as an
`extension-av`, which admits every attribute without CTLs or `;`. RFC 6265
§4.1.2 deletes with an `Expires` in the past; §5.2.2 makes a user agent treat
`Max-Age=0` as "expire now". That is a recorded choice, not hidden by the
`extension-av` reading. -/

/-- `non-zero-digit *DIGIT`.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isMaxAgeValue (s : String) : Bool :=
  match s.toList with
  | c :: cs => ('1' ≤ c && c ≤ '9') && cs.all Char.isDigit
  | [] => false

/-- `path-value` / `extension-av`: `<any CHAR except CTLs or ";">`.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isPathValue (s : String) : Bool := s.toUTF8.data.all isAttrValueByte


/-- `cookie-name = token`, non-empty.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isCookieName (s : String) : Bool := !s.isEmpty && s.toUTF8.data.all isTokenByte

/-- `cookie-value`, unquoted: `*cookie-octet`.
`@[expose]`d: RFC 6265's grammar (§4.1.1), which the parsers and the renderer
are specified by; clients decide it of literal bytes. -/
@[expose] def isCookieValue (s : String) : Bool := s.toUTF8.data.all isCookieOctet

/-- RFC 6265 §4.1.1 `cookie-av`, less `expires-av`. -/
inductive CookieAv : String → Prop where
  | maxAge (v : String) : isMaxAgeValue v = true → CookieAv ("Max-Age=" ++ v)
  | domain (v : String) : isSubdomain v = true → CookieAv ("Domain=" ++ v)
  | path (v : String) : isPathValue v = true → CookieAv ("Path=" ++ v)
  | secure : CookieAv "Secure"
  | httpOnly : CookieAv "HttpOnly"
  | extension (v : String) : isPathValue v = true → CookieAv v

/-- `*( ";" SP cookie-av )`, rendered. -/
def joinAvs : List String → String
  | [] => ""
  | a :: l => "; " ++ a ++ joinAvs l

/-- RFC 6265 §4.1.1 `set-cookie-string`.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def IsSetCookieString (s : String) : Prop :=
  ∃ n v avs, s = n ++ "=" ++ v ++ joinAvs avs ∧ isCookieName n = true
    ∧ isCookieValue v = true ∧ ∀ a ∈ avs, CookieAv a

theorem foldl_joinAttr (l : List String) (acc : String) :
    l.foldl joinAttr acc = acc ++ joinAvs l := by
  induction l generalizing acc with
  | nil => simp [joinAvs]
  | cons a l ih => simp [List.foldl, ih, joinAttr, joinAvs, String.append_assoc]

private theorem digit_head_pos : ∀ n, n < 10 → 0 < n →
    ('1' ≤ n.digitChar && n.digitChar ≤ '9') = true := by decide

/-- The decimal digits of a positive number begin with a non-zero digit. -/
theorem toDigits_head (n : Nat) (h : 0 < n) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ ('1' ≤ c && c ≤ '9') = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · exact ⟨_, [], rfl, digit_head_pos n (by assumption) h⟩
    · obtain ⟨c, cs, hd, hc⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨c, cs ++ [(n % 10).digitChar], by rw [hd]; rfl, hc⟩

/-- `toString n`, for `n ≥ 1`, is `non-zero-digit *DIGIT`. -/
theorem isMaxAgeValue_toString (n : Nat) (h : 0 < n) : isMaxAgeValue (toString n) = true := by
  have hl : (toString n).toList = Nat.toDigits 10 n := by
    rw [Nat.toString_eq_repr, Nat.toList_repr]
  obtain ⟨c, cs, hd, hc⟩ := toDigits_head n h
  unfold isMaxAgeValue
  rw [hl, hd]
  simp only [hc, Bool.true_and, List.all_eq_true]
  intro x hx
  exact Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) (by rw [hd]; exact List.mem_cons_of_mem _ hx)

/-- When an attribute's value passed `valid`'s check. -/
def Attr.ok : Attr → Bool
  | .domain d => isSubdomain d
  | .path p => isPathValue p
  | _ => true

/-- **Every attribute renders as a `cookie-av`**, and as which production. -/
theorem Attr.render_cookieAv (a : Attr) (h : a.ok = true) : CookieAv a.render := by
  cases a with
  | maxAge n =>
    by_cases hn : n = 0
    · subst hn
      exact .extension _ (by decide +kernel)
    · have := CookieAv.maxAge (toString n) (isMaxAgeValue_toString n (by omega))
      simpa [Attr.render, Attr.value?, Attr.name, AttrName.render, String.append_assoc] using this
  | domain d =>
    have := CookieAv.domain d h
    simpa [Attr.render, Attr.value?, Attr.name, AttrName.render, String.append_assoc] using this
  | path p =>
    have := CookieAv.path p h
    simpa [Attr.render, Attr.value?, Attr.name, AttrName.render, String.append_assoc] using this
  | secure => exact .secure
  | httpOnly => exact .httpOnly
  | sameSite ss => cases ss <;> exact .extension _ (by decide +kernel)

/-- A valid cookie's attributes all passed their checks. -/
theorem attrs_ok {c : SetCookie} (hv : c.valid = true) : ∀ a ∈ c.attrs, a.ok = true := by
  obtain ⟨_, _, ma, d, p, sec, ho, ss⟩ := c
  simp only [SetCookie.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨_, hd⟩, hp⟩⟩, _⟩ := hv
  intro a ha
  simp only [SetCookie.attrs, List.mem_append, List.mem_cons] at ha
  rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha | ha
  · cases ma <;> simp_all [Attr.ok]
  · cases d <;> simp_all [Attr.ok]
  · cases p <;> simp_all [Attr.ok, isPathAttr, isPathValue]
  · cases sec <;> simp_all [Attr.ok]
  · cases ho <;> simp_all [Attr.ok]
  · subst ha; rfl
  · simp at ha

/-- **Every `Set-Cookie` a server can carry is in RFC 6265 §4.1.1's grammar**
(rows `rfc6265-1-1`, `rfc6265-4.1.1-1`): `cookie-name "=" cookie-value`, then
`"; " cookie-av` per attribute. For every `Checked` cookie — the only kind
a response should hold. -/
theorem SetCookie.Checked.header_grammar (c : SetCookie.Checked) :
    IsSetCookieString c.header := by
  have hv := c.valid
  refine ⟨c.cookie.name, c.cookie.value, c.cookie.attributes, ?_, ?_, ?_, ?_⟩
  · rw [c.header_eq, foldl_joinAttr]
  · simp only [SetCookie.valid, Bool.and_eq_true] at hv
    simp only [isCookieName, Bool.and_eq_true]; exact hv.1.1.1.1
  · simp only [SetCookie.valid, Bool.and_eq_true] at hv
    exact hv.1.1.1.2
  · intro a ha
    simp only [SetCookie.attributes, List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact x.render_cookieAv (attrs_ok hv x hx)

/-! ### What a name and value alone give you

The defaults, stated as properties of the attribute list — and through
`render?_eq`, of the bytes. -/

/-- **The defaults render `Secure; HttpOnly; SameSite=Lax`, for every name and
value.** Kernel-checked by `rfl`: no assumption about any particular cookie. -/
theorem default_attributes (name value : String) :
    ({ name, value } : SetCookie).attributes = ["Secure", "HttpOnly", "SameSite=Lax"] := (rfl)


/-- The property, over what a bare `{ name, value }` renders as attributes.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def SafeByDefault (attrs : String → String → List String) : Prop :=
  ∀ name value, "Secure" ∈ attrs name value ∧ "HttpOnly" ∈ attrs name value
    ∧ "SameSite=Lax" ∈ attrs name value

/-- **The spec.** `impl` is today's defaults; `counter` is what the defaults
rendered until 2026-10-18 — no attributes at all, i.e. `sid=abc`. -/
def defaultAttributesSpec : Formality.Spec (String → String → List String) :=
  { prop := SafeByDefault
  , impl := fun name value => ({ name, value } : SetCookie).attributes
  , satisfies := fun name value => by
      simp only [default_attributes]; simp
  , counter := fun _ _ => []
  , rejects := fun h => by simpa using (h "sid" "abc").1 }

/-! ### `SameSite=None` requires `Secure` -/

/-- The property, over validators: anything accepted with `SameSite=None` is
`Secure`.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def NoneNeedsSecure (valid : SetCookie → Bool) : Prop :=
  ∀ c, valid c = true → c.sameSite = .none → c.secure = true

/-- The validator as it was until 2026-10-18 — every check but this one. The
module docstring and a framework's reserved-header list both *said* the rule
was enforced; it was not. -/
def validWithoutSameSiteRule (c : SetCookie) : Bool :=
  !c.name.isEmpty
  && c.name.toUTF8.data.all isTokenByte
  && c.value.toUTF8.data.all isCookieOctet
  && c.domain.all isSubdomain
  && c.path.all (fun p => p.toUTF8.data.all isAttrValueByte)

theorem valid_noneNeedsSecure : NoneNeedsSecure SetCookie.valid := by
  intro c hv hn
  simp only [SetCookie.valid, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hv
  rcases hv.2 with hne | hs
  · exact absurd hn hne
  · exact hs

/-- TheoDD-comment-required: regression theorem added — `sameSiteNoneSpec`;
  its `counter` is the shipped validator, and deleting the last conjunct of
  `SetCookie.valid` makes `satisfies` unprovable (checked). -/
def sameSiteNoneSpec : Formality.Spec (SetCookie → Bool) :=
  { prop := NoneNeedsSecure
  , impl := SetCookie.valid
  , satisfies := valid_noneNeedsSecure
  , counter := validWithoutSameSiteRule
  , rejects := fun h => by
      have := h { name := "sid", value := "x", secure := false, sameSite := .none }
        (by first | decide +kernel | (simp [validWithoutSameSiteRule]; decide) | simp [validWithoutSameSiteRule, isTokenByte] <;> decide) rfl
      exact Bool.noConfusion this }

/-! ### Regression theorems for attribute values -/



/-! ### Compile-time vectors -/

#guard (SetCookie.render? { name := "sid", value := "abc" })
  = some "sid=abc; Secure; HttpOnly; SameSite=Lax"
#guard (SetCookie.render? { name := "sid", value := "abc", secure := false, httpOnly := false })
  = some "sid=abc; SameSite=Lax"
#guard (SetCookie.render? (sessionCookie "sid" "abc")) =
  some "sid=abc; Max-Age=3600; Path=/; Secure; HttpOnly; SameSite=Lax"
#guard (SetCookie.render? { name := "", value := "x" }).isNone
#guard (SetCookie.render? { name := "a b", value := "x" }).isNone
#guard (SetCookie.render? { name := "sid", value := "a\rb" }).isNone
#guard (SetCookie.render? { name := "sid", value := "a\nb" }).isNone
#guard (SetCookie.render? { name := "sid", value := "a;b" }).isNone
#guard (SetCookie.render? { name := "sid", value := "x", domain := some "a\r\nX: y" }).isNone
#guard (SetCookie.render? { name := "sid", value := "x", path := some "/\r\n" }).isNone
#guard (SetCookie.render? { name := "sid", value := "x", sameSite := .none }) =
  some "sid=x; Secure; HttpOnly; SameSite=None"
#guard (SetCookie.render? { name := "sid", value := "x", sameSite := .none, secure := false }).isNone
#guard (SetCookie.renderChecked (sessionCookie "sid" "abc")) =
  some "sid=abc; Max-Age=3600; Path=/; Secure; HttpOnly; SameSite=Lax"
#guard (SetCookie.renderChecked { name := "sid", value := "a\r\nX: y" }).isNone
#guard ((sessionCookie "sid" "abc").check.map (·.header)) =
  some "sid=abc; Max-Age=3600; Path=/; Secure; HttpOnly; SameSite=Lax"

end Rfc6265
