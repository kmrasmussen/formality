-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Dsl
public import Spec
import Html.Theory

public section
@[expose] section

/-
# `Html.Script` — an inline script that is a constant, and can only be one

`Html.Dsl`'s header says there is no `H.script`, and why: inside `<script>` HTML
entities are not decoded (WHATWG §13.2.5, the script-data states), so escaping
does not sanitise, and "the only correct answer is to have no API for it."

That answer has to be revisited, because a page now needs a script: an OpenID
`form_post` *bounce page* must submit itself, and a form submits itself only by
script. The alternative — every login showing
a "Continue" button — is the no-JS fallback the page also carries, not a design.

So this module adds a script, and keeps the reason there was none. The script's
source is not a `String` a caller hands over; it is a `StaticScript`, whose
every character is in a small inert alphabet, **proved at elaboration** by the
same `decide` default `TagName.ofLit` uses. A runtime string cannot become one
without the caller writing a decision procedure into their own code, visibly.

## Why the alphabet, and what it buys

`isScriptChar` admits `[A-Za-z0-9]` and `. ( ) [ ] ; _ =` and the space. In
particular it excludes `<`, so the source cannot contain `</script` (which ends
the element whatever the source meant) or `<!--` (which moves the tokenizer into
the escaped script states). It excludes `&` and `>` too, so `escapeText` is the
identity on it — `render_script` below — and that is what makes the bytes a
`Content-Security-Policy` hash covers the same bytes this renderer emits.

It also excludes both quote characters, which rules out every string literal.
That is deliberate: a static script that needs a string literal is a script
that is starting to carry data, and data belongs in the DOM (an attribute,
escaped by `escapeAttr`), where the script reads it.

## What is NOT claimed

That the script is harmless. A `StaticScript` runs; that is the point. What is
claimed is that it is **constant** (no request can change a byte of it) and
that it is **rendered verbatim** (so a hash of `source` is a hash of what the
browser executes).

TheoDD-comment-required: not provable — "this `StaticScript` was a compile-time
  constant" is a fact about where a term came from, which Lean cannot state
  about a value. What the `decide` default enforces is the alphabet; a caller
  who wants a runtime script must write `⟨s, proof⟩` by hand, which is greppable
  and reviewable rather than accidental. Same position as `TagName.ofLit`.

Found while adding it and reported then: `H.el "script" [] [H.txt s]` also
elaborated — `script` was a valid tag name — and made a runtime string into
executable JavaScript. The Dsl header's "no API for it" was true of `H.script`
and false of `H.el`. Fixed 2026-11-14: `script`/`style` are raw
text elements that `Html.element` refuses, and the type and `H.script` moved to
`Html.RawText` / `Html.Dsl` so that `Html.Core` can name them.
-/

namespace Html

/-! ## The script is rendered verbatim -/

theorem isScriptChar_plain (c : Char) (h : isScriptChar c = true) :
    escapeTextChar c = c.toString := by
  unfold escapeTextChar
  split
  · simp [isScriptChar] at h
  · simp [isScriptChar] at h
  · simp [isScriptChar] at h
  · rfl

private theorem escapeTextL_plain (cs : List Char) (h : cs.all isScriptChar = true) :
    (escapeTextL cs).toList = cs := by
  induction cs with
  | nil => simp [escapeTextL]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [escapeTextL, String.toList_append, isScriptChar_plain c h.1, char_toList, ih h.2]
    rfl

/-- **`escapeText` does not change an inert string.** -/
theorem escapeText_inert (s : String) (h : s.toList.all isScriptChar = true) :
    escapeText s = s := by
  rw [escapeText_eq]
  apply String.ext
  exact escapeTextL_plain _ h

/-- **The script is emitted byte for byte.** What a `Content-Security-Policy`
`'sha256-…'` source must hash is exactly the element's text, so a hash computed
over `s.source` allows exactly the script this renderer writes. -/
theorem render_script (s : StaticScript) :
    render (H.script s) = "<script>" ++ s.source ++ "</script>" := by
  simp [H.script, render, RawText.render, renderAttrs, String.append_assoc]

/-- **And it is the bytes the old door wrote.** Before 2026-11-14 a script was
an ordinary element with an escaped text child; the alphabet makes that
escaping the identity, so moving the body into a raw text constructor changed
no byte of any page (and no CSP hash). -/
theorem render_script_as_text (s : StaticScript) :
    render (H.script s) = "<script>" ++ escapeText s.source ++ "</script>" := by
  rw [render_script, escapeText_inert _ s.inert]

/-- A string with a `<` is not a `StaticScript` source: in particular no
`</script>` and no `<!--` can be one. -/
theorem staticScript_no_lt (s : StaticScript) : '<' ∉ s.source.toList :=
  StaticScript.no_lt s

/-! ## The alphabet has teeth -/

/-- **The `Spec`.** The property: every character a script admits is inert in
text context (so `escapeText` leaves it alone) and is not `<`. The counter is the
alphabet someone writes first — "printable ASCII" — which admits `<` and so
admits `</script><script>…`. -/
def scriptAlphabetSpec : Formality.Spec (Char → Bool) where
  prop admit := ∀ c, admit c = true → escapeTextChar c = c.toString ∧ c ≠ '<'
  impl := isScriptChar
  satisfies := fun c h => ⟨isScriptChar_plain c h, by
    rintro rfl; simp [isScriptChar] at h⟩
  counter := fun c => ' ' ≤ c && c ≤ '~'
  rejects := by
    intro h
    exact (h '<' (by decide)).2 rfl

#print axioms escapeText_inert
#print axioms render_script
#print axioms render_script_as_text
#print axioms scriptAlphabetSpec

end Html
