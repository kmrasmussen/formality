-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
@[expose] section
/-
# `Html.Escape` — character-level escaping for HTML contexts

Extracted from the renderer written for this project's first application,
whose reasoning about *which* characters and *why one pass* is preserved below.
What is new here is the specification situation, which that file never had to
state because it was application code.

## HTML HAS NO RFC. THIS MATTERS FOR WHAT WE CAN CLAIM.

Every other `formality-*` parser in this tree is named for an IETF document
with a number and a date: `Rfc9110`, `Rfc8259`, `Rfc9112`.
HTML has no such document. It is the **WHATWG HTML Living Standard**
(https://html.spec.whatwg.org/), continuously revised, with no version number,
no release, and no IETF track. There is a W3C "HTML 5.2" REC, but it is
abandoned; WHATWG's document is the one browsers implement.

So this module is `Html.Escape`, not `Html.RfcNNNN`, and **no RFC number is
invented for it**. The sections cited are WHATWG's, and they are section
*names* as much as numbers because the numbering itself moves:

  * **§13.1.2.3 "Attributes"** — the attribute-value syntax, i.e. which
    characters terminate a quoted value. This is what `escapeAttr` is for.
  * **§13.5 "Named character references"** — the entity table, which is where
    `&amp;` `&lt;` `&gt;` `&quot;` `&#39;` come from.
  * **§13.2 "Parsing HTML documents"** — the tokenizer state machine, the thing
    we do *not* model. See `Html.Theory`'s honest wall.

The RFCs that genuinely apply at the edges, cited where relevant rather than
here: **RFC 9110 §8.3** (`text/html` as a media type — see
`formality-parse`'s `Rfc9110.MediaType`), **RFC 3986** (the URL syntax
`href`/`src` values must satisfy — see `Html.Url`), **RFC 2397** (`data:`
URLs, which `Html.Url` deliberately cannot express).

**The consequence, stated plainly because pretending otherwise would be
dishonest.** A proof about `Rfc8259` is a proof about a frozen document:
RFC 8259 cannot change under it. A proof about HTML is a proof about a
*moving target*. If WHATWG adds a character that can terminate an attribute
value, the theorems in `Html.Theory` remain true — they are theorems about
strings, and `escapeAttr s` will still contain no `"` — but they will have
stopped being *sufficient*. The theorem does not rot; its **relevance** does.

That is a weaker position than this project usually occupies and it is worth
naming rather than hiding behind the word "proved". The mitigation is that the
characters escaped here are the ones that have terminated an HTML attribute or
tag since 1993 and are not plausibly going to stop; a change to *that* would
break every page on the web. But "not plausibly going to change" is an
engineering judgement, not a theorem, and it is written down as one.

## THE CHARACTER SET, AND WHY EXACTLY THESE FIVE

`escapeText` escapes `& < >`; `escapeAttr` escapes those plus `"` and `'`.

  * `&` must be handled, and handled in the SAME pass — a two-pass
    `replace "<" "&lt;"` then `replace "&" "&amp;"` double-escapes into
    `&amp;lt;`, and the reverse order lets a literal `&lt;` in the *input*
    survive as an entity the browser decodes back to `<`. One pass over
    characters has no ordering to get wrong: each input character is mapped
    exactly once and the mapping's output is never re-examined. The classic
    double-escape bug is structurally impossible here, not merely avoided.
  * `<` opens a tag. This is the whole attack in text context.
  * `>` is not strictly required in text context (a lone `>` is data), but
    escaping it is cheap and removes a class of parser-quirk arguments.
  * `"` and `'` close an attribute value. The renderer ALWAYS quotes with `"`,
    so `'` is not strictly required — but attribute escaping that depends on
    which quote character the renderer happened to choose is exactly the
    two-facts-that-must-agree coupling this project exists to delete. Escape
    both; the renderer's choice then cannot matter, and `Html.Theory`'s
    `escapeAttr_safe` is stated over both so a renderer change cannot
    invalidate it.

## WHAT IS DELIBERATELY *NOT* HANDLED HERE, BECAUSE IT CANNOT BE

  * **`javascript:` URLs.** No amount of character escaping makes
    `<a href="javascript:alert(1)">` safe: every character in it is already
    innocuous. A *scheme* problem, not an *escaping* problem. Solved by a
    separate type in `Html.Url`.
  * **Unquoted attributes.** `<a href=%URL%>` is broken out of with a space,
    and escaping `"` does not help. The renderer always quotes and there is no
    API to emit an unquoted attribute.
  * **Raw `<script>` / `<style>` bodies.** Inside those elements HTML entities
    are NOT decoded (WHATWG §13.2.5, the script-data states), so escaping does
    not sanitise: `&lt;/script&gt;` in a script body is literal text and
    `</script>` still terminates it. The `Html` type has no constructor that
    puts a caller string in such a context — see `Html.Core`'s `RawText`.
  * **Attribute and tag NAMES.** `<div onload=alert(1)>` contains not one
    character this module escapes. Names are a separate type with a validity
    proof as a field; see `Html.Core`.
-/

namespace Html

/-! ## Character-level escaping

Both escapers are `Char → String` plus a fold rather than successive
`String.replace` calls, for the ordering reason in the header. The
`Char → String` shape is also what makes the theory tractable: "every character
the escaper can emit is safe" becomes a finite check on the literal branches
plus one hypothesis-driven step on the default, with no case analysis on the
input. That is why the theorems hold for inputs nobody thought to test — NUL,
unpaired surrogates, RTL overrides, astral-plane code points. -/

/-- Escape one character for HTML *text* content (between tags).

WHATWG §13.5 gives the named references; `&amp;` `&lt;` `&gt;` are the three
that predate everything and are safe in every parser. -/
@[inline] def escapeTextChar (c : Char) : String :=
  match c with
  | '&' => "&amp;"
  | '<' => "&lt;"
  | '>' => "&gt;"
  | c   => c.toString

/-- Escape one character for a *quoted attribute value* (either quote style).

`&#39;` rather than `&apos;` on purpose: `&apos;` is an XML entity that HTML
only adopted in HTML5, and numeric references are decoded by every parser that
has ever shipped. The cost is three bytes; the benefit is not having to reason
about a legacy parser's entity table. -/
@[inline] def escapeAttrChar (c : Char) : String :=
  match c with
  | '&'  => "&amp;"
  | '<'  => "&lt;"
  | '>'  => "&gt;"
  | '"'  => "&quot;"
  | '\'' => "&#39;"
  | c    => c.toString

/-- Escape a string for HTML text content. -/
def escapeText (s : String) : String :=
  s.foldl (fun acc c => acc ++ escapeTextChar c) ""

/-- Escape a string for a quoted HTML attribute value. -/
def escapeAttr (s : String) : String :=
  s.foldl (fun acc c => acc ++ escapeAttrChar c) ""

/-! ## The dangerous-character predicates

`Html.Theory` needs a name for "the characters that can change the parse", and
keeping it here — next to the escapers — means the theorem and the
implementation refer to the SAME list. A predicate defined in the theory file
would be a second spelling of the character set, i.e. exactly the two-facts
arrangement being eliminated. This is the `Rfc9110.MediaType` discipline:
**a spelling appears in exactly one place.** -/

/-- Characters that, unescaped, can terminate or alter the current HTML text
context. -/
def isDangerousText (c : Char) : Bool := c == '&' || c == '<' || c == '>'

/-- As `isDangerousText`, plus the two quote characters that can terminate an
attribute value. -/
def isDangerousAttr (c : Char) : Bool :=
  isDangerousText c || c == '"' || c == '\''

end Html
