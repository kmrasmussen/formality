-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-
# `Html.RawText` — the only things that may stand inside `<script>` and `<style>`

WHATWG HTML §13.1.2 ("Elements") sorts elements by how the tokenizer reads
their content. Two kinds are dangerous to a producer that escapes:

  * **Raw text elements: `script`, `style`.** The tokenizer reads their content
    in the RAWTEXT / script-data states, where character references are NOT
    decoded. Escaping therefore does not sanitise: `alert(1)` survives
    `escapeText` unchanged and runs; a CSS body is CSS whatever its entities
    say. The only `<` that matters is the one that starts `</script` or
    `</style` (or `<!--` in script data), which ends the element.
  * Escapable raw text elements (`textarea`, `title`) DO decode references, so
    escaped text is correct there, and they are ordinary `Html.element`s.

So a raw text element's body cannot be a `String`, and it cannot be an
`Html.text` either (which is a `String` with an escaping step that does not
help). This module is the two body types — `StaticScript`, `StaticStyle` —
each a string *together with* a proof that every character is in a small
alphabet with no `<`. `Html.Core`'s `RawText` is the only constructor that
holds them, and `Html.element` refuses the two tag names (`Html.Core`,
"Raw text elements").

The two types were born in `Html.Script` (2026-10-17, the `form_post` bounce
page) and `Html.Document` (2026-11-13, the shell stylesheet), each rendered
through `el "script" [] [.text s.source]` — an ordinary element with a text
child, which meant the same door admitted `el "script" [] [.text userInput]`.
They live here now because `Html.Core` needs them to state its type, and
`Html.Core` must not import the theory those modules import.

## What the alphabets are for

  * **No `<`** — `StaticScript.no_lt`, `StaticStyle.no_lt`. The element cannot
    be closed early, and `<!--` cannot move the tokenizer into the escaped
    script states. This is the structural property, and the one `Html.Theory`'s
    `<` budget uses.
  * **No quote** (both alphabets), so the body carries no string literal and
    hence no data: data belongs in the DOM, escaped by `escapeAttr`, where a
    script reads it.
  * **No `&`**, and (for a script) no `>`, so `escapeText` is the identity on a
    script body (`Html.escapeText_inert`, `Html.render_script`). Rendering is
    verbatim either way (`Html.render_script`, `Html.render_style`), so this no
    longer protects the CSP hash; it is what made the move from "a `.text`
    child" to "a raw text body" byte-identical for the pages that already
    existed. Until 2026-11-23 a stylesheet excluded `>` too, which was a
    narrowing a producer could not afford after all: the child combinator
    (`details>summary`) is legitimate CSS and a site could not write it
    (found when a site's `details>summary` rule was silently dropped, 2026-10-13). The alphabet's structural requirement
    was always only "no `<`", so `>` was admitted; `escapeText` rewrites it, so
    the byte-identity claim for style is now conditional on the sheet having no
    `>` (`Html.render_style_as_text_of_no_gt`) — every sheet written before
    that date qualifies. `&` stays excluded: it is not CSS syntax, so excluding
    it costs a producer nothing.

## What is NOT claimed

That a body is harmless, or a compile-time constant. A `StaticScript` runs —
that is the point. The `decide` default on `ofLit` checks the alphabet at
elaboration; a caller who wants a runtime body must write `⟨s, proof⟩`, which
is visible and greppable, not accidental.

TheoDD-comment-required: not provable — "this body was a compile-time
  constant" is a fact about where a term came from, which Lean cannot state
  about a value. What the type carries is the alphabet.
-/

namespace Html

/-! ## Scripts -/

/-- The characters a static inline script may contain: `[A-Za-z0-9]`,
`. ( ) [ ] ; _ =` and the space. No `<`, `>`, `&` and no quote. -/
def isScriptChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
    || c == '.' || c == '(' || c == ')' || c == '[' || c == ']' || c == ';'
    || c == '_' || c == '=' || c == ' '

/-- A script whose source is in `isScriptChar`'s alphabet. -/
structure StaticScript where
  source : String
  /-- Every character is inert in HTML text context, and none is `<`. -/
  inert : source.toList.all isScriptChar = true

/-- A static script from a literal, its alphabet checked at elaboration. -/
abbrev StaticScript.ofLit (s : String)
    (h : s.toList.all isScriptChar = true := by decide) : StaticScript := ⟨s, h⟩

/-- The empty script: the body of `<script src="…"></script>`. -/
def StaticScript.empty : StaticScript := ⟨"", rfl⟩

/-- A script source holds no `<`: in particular no `</script>` and no `<!--`. -/
theorem StaticScript.no_lt (s : StaticScript) : '<' ∉ s.source.toList := by
  intro hm
  have := List.all_eq_true.mp s.inert '<' hm
  simp [isScriptChar] at this

/-! ## Stylesheets -/

/-- The characters a static stylesheet may contain: CSS's syntax and
punctuation, without `<` (so `</style` cannot occur and the element cannot be
closed early), without `&` (not CSS syntax), without either quote (so the sheet
carries no string literal, hence no data), and without the backslash (so no CSS
escape can make the sheet mean something its characters do not show).

`>` is admitted (2026-11-23): in a raw text element it is ordinary data — the
tokenizer ends the element only at `</style` — and the child combinator
(`details>summary`) is legitimate CSS that a producer could not otherwise
write. `escapeText` would rewrite it, but the element is rendered verbatim
(`Html.render_style`), so only the old text-child door's byte identity is
affected. -/
def isStyleChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
    || c == ' ' || c == '{' || c == '}' || c == ':' || c == ';' || c == ','
    || c == '.' || c == '#' || c == '-' || c == '%' || c == '(' || c == ')'
    || c == '/' || c == '@' || c == '*' || c == '+' || c == '=' || c == '['
    || c == ']' || c == '_' || c == '!' || c == '>'

/-- A stylesheet whose every character is in `isStyleChar`'s alphabet. -/
structure StaticStyle where
  css : String
  /-- Every character is in the alphabet: none is `<` (so the element cannot be
  closed early), and the renderer emits the bytes verbatim. -/
  inert : css.toList.all isStyleChar = true

/-- A static stylesheet from a literal, its alphabet checked at elaboration
by kernel reduction (`kernel_decide`, so a literal outside the alphabet is a
compile error that costs only what the kernel spent). Keep each literal to a
rule or two: the kernel's reduction of `String.toList` on a ~1700-character
literal exceeds its recursion depth (measured 2026-11-13; ~180 is fine). A
sheet of many rules is a `List StaticStyle`, made one by `StaticStyle.join`. -/
abbrev StaticStyle.ofLit (s : String)
    (h : s.toList.all isStyleChar = true := by kernel_decide) : StaticStyle := ⟨s, h⟩

/-- Two stylesheets, one after the other: the alphabet is closed under it. -/
def StaticStyle.append (a b : StaticStyle) : StaticStyle :=
  ⟨a.css ++ b.css, by rw [String.toList_append, List.all_append, a.inert, b.inert]; rfl⟩

instance : Append StaticStyle := ⟨StaticStyle.append⟩

/-! ## Many sheets as one: `StaticStyle.join`

`join` is how a LIST of sheets becomes one sheet: a page that collects its
sections (`join [palette, layout, blocks, controls]`) or maps over them writes
no `++` chain, and the alphabet proof is ONE induction over the list instead of
an application of `StaticStyle.append` per pair.

**What it does not do, measured 2026-11-23.** It does not make a
sheet of many LITERALS elaborable where a `++` chain was not. The wall reported
for an 85-literal sheet is not the chain: 85 literals written as a plain
`List StaticStyle` (no chain at all), as a `join`, as a `++` chain, and as one
check over the whole list all exceed the elaborator's 200 000-heartbeat budget,
and 70 in a chain does too; 2 literals fit in 12 000 heartbeats and 85 copies
of ONE literal (one alphabet check) fit in 20 000. The cost is the alphabet
check each `.ofLit` runs, at roughly 2–3 thousand heartbeats per literal — not
the shape the literals are joined in. A sheet that long needs either its
sections as separate definitions (as `Html.Document` writes
`palette ++ layout ++ …`) or `set_option maxHeartbeats` on the definition;
making that check cheap is a separate open problem.

The bytes are unchanged either way: `join_css` says the joined sheet is the
parts' `++` chain, right-nested exactly as the source spells it, so replacing a
chain by `join` of the same parts is a no-op on the wire and on a CSP hash.

`String.join` would be the obvious value, and it is not usable: Lean 4.35's
`module` system does not expose its definition (`Init/Data/String/Defs.lean`
marks it `@[inline]`, not `@[expose]`), so a proof about `String.join v` cannot
unfold it — `rfl` does not see `String.join ["a","b"] = "ab"`. Hence the fold is
written here, where the proof and the value are one definition. Worth proposing
upstream: `@[expose] def String.join`, and the lemmas core lacks for it. -/

/-- **The alphabet is closed under concatenation**: every character of `a ++ b`
is in it when both parts' are. -/
theorem isStyleChar_append {a b : String}
    (ha : a.toList.all isStyleChar = true) (hb : b.toList.all isStyleChar = true) :
    (a ++ b).toList.all isStyleChar = true := by
  rw [String.toList_append, List.all_append, ha, hb]
  rfl

/-- **The alphabet is closed under the right fold** of `++`, from any starting
string. -/
theorem isStyleChar_foldr (l : List String) :
    ∀ (init : String), init.toList.all isStyleChar = true →
      (∀ s ∈ l, s.toList.all isStyleChar = true) →
      (l.foldr (fun s acc => s ++ acc) init).toList.all isStyleChar = true := by
  induction l with
  | nil => intro init hinit _; exact hinit
  | cons s rest ih =>
    intro init hinit h
    exact isStyleChar_append (h s (by simp))
      (ih init hinit (fun t ht => h t (by simp [ht])))

/-- **A list of stylesheets, as one sheet, with one proof.** The alphabet is
closed under it, and the bytes are the parts' (`join_css`). -/
def StaticStyle.join (ss : List StaticStyle) : StaticStyle :=
  ⟨(ss.map (fun s => s.css)).foldr (fun s acc => s ++ acc) "",
    isStyleChar_foldr _ "" rfl (fun _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact x.inert)⟩

/-- **The joined bytes are the parts' bytes, in order**, associated exactly as
a `++` chain associates them: replacing `a ++ (b ++ c)` by `join [a, b, c]`
changes no byte of any page and no CSP hash. -/
theorem StaticStyle.join_css (ss : List StaticStyle) :
    (join ss).css = ss.foldr (fun s acc => s.css ++ acc) "" := by
  unfold StaticStyle.join
  exact List.foldr_map

/-- One sheet, then the rest: how a `join` unfolds. -/
theorem StaticStyle.join_cons_css (s : StaticStyle) (ss : List StaticStyle) :
    (join (s :: ss)).css = (s ++ join ss).css := rfl

/-- A stylesheet holds no `<`: in particular no `</style>`. -/
theorem StaticStyle.no_lt (s : StaticStyle) : '<' ∉ s.css.toList := by
  intro hm
  have := List.all_eq_true.mp s.inert '<' hm
  simp [isStyleChar] at this

end Html
