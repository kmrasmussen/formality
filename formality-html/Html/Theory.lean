-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Core
public import Spec

public section
@[expose] section

/-
# `Html.Theory` — what is actually PROVED, and what is decoration

No `sorry`. `#print axioms` at the bottom confirms every theorem rests only on
`propext` / `Quot.sound` / `Classical.choice`, never on `sorryAx`.

## WHAT IS AND IS NOT CLAIMED — read this before trusting a heading

The headline property people want is *"rendering an `Html` value can never
produce a script tag the author did not write"*. Stating that in full generality
needs a model of the HTML5 parser — "produces a script tag" is a fact about how
a browser turns a byte string into a DOM, and Lean has no browser. Claiming to
have proved it would be the dishonesty this file exists to avoid.

What is proved instead is the strongest thing statable without a parser model,
and it is the load-bearing half:

  (A) TEXT NODES CANNOT CONTRIBUTE STRUCTURE. For every `s : String`,
      `render (.text s)` contains no `<` and no `>` at all. Not "no
      `<script>`" — no `<`. Every character that can begin, end or alter a tag
      is absent, so a text node cannot steer the parse whatever the parser does
      with the rest of the document.                       -> `render_text_safe`

  (B) ATTRIBUTE VALUES CANNOT ESCAPE THEIR QUOTES. `escapeAttr s` contains no
      double quote, single quote, `<` or `>`, so a value the renderer places
      between double quotes can neither terminate them nor introduce a new
      attribute — which is exactly the ` onmouseover=` breakout.
                                                            -> `escapeAttr_safe`

  (C) THE `<` COUNT IS EXACTLY THE AUTHOR'S. The number of `<` in `render h`
      equals `angleBudget h`, a function of `h`'s ELEMENT STRUCTURE that never
      inspects a user string. Swap every user string in a document for any
      other strings and the `<` count does not move. Since a new tag needs a
      new `<`, no user input can add a tag.                   -> `render_countLt`

  (D) NAMES ARE SAFE FOR ALL VALUES OF THE TYPE. Any `TagName` / `AttrName` —
      however built, including by structure-update syntax — contains only
      letters, digits and hyphen, because the validity proof is a FIELD.
                                                                -> `tagName_safe`

  (E) URLS CANNOT CARRY A DANGEROUS SCHEME, AND CANNOT BE SCHEME-RELATIVE.
      Two separate theorems, because the predecessor conflated them and got
      the second one wrong. See the audit below. -> `toString_scheme_shape`,
                                                    `toString_no_scheme_relative`

  (F) VOID ELEMENTS RENDER NO CLOSING TAG, and the type forbids their having
      children in the first place — that half is not a theorem at all but an
      uninhabited case.                                  -> `render_void_no_close`

  (G) NO ATTRIBUTE IS A HANDLER, A STYLE, A DOCUMENT OR AN ATTRIBUTE
      REFERENCE, AND NO URL-VALUED ONE TAKES A STRING. Every `Attr`'s name is of
      kind `.text` or `.url`, and every `.url` one renders a `Url`. Mostly an
      uninhabited case (the index of `AttrName`); the theorems state what the
      index means and that the classifier is case-blind.
                       -> `attr_kind_settable`, `attrKind_on`, `attrDoorSpec`

  (H) NOTHING BUT A CONSTANT STANDS INSIDE `<script>` OR `<style>`. `element`
      refuses both names; a `RawText` body is a `StaticScript`/`StaticStyle`,
      which has no `<`.
                       -> `rawText_elements_refused`, `elementDoorSpec`

The remaining gap between (A)-(F) and "no XSS" is exactly one thing: **an HTML
parser model**. That gap is named, not papered over, and the test suite closes
it empirically with real payloads.

## AUDIT OF THE PREDECESSOR'S 17 THEOREMS

The renderer this package replaced carries 17 named results. This package
inherits the good ones and reports the rest. The verdicts, in full, because a
vacuous theorem left unreported is worse than one never written:

**REAL AND LOAD-BEARING (kept, some strengthened):**
  1. `escapeTextChar_safe`   — real. Finite case analysis, no input assumptions.
  2. `escapeAttrChar_safe`   — real, and the quote clauses are the ones that
                               matter; this is what stops attribute breakout.
  3. `escapeText_eq`         — real bridging lemma (fold = structural shadow).
  4. `escapeAttr_eq`         — real bridging lemma.
  5. `escapeText_safe`       — real. THE headline property.
  6. `escapeAttr_safe`       — real. THE second headline property.
  7. `render_text_safe`      — real, though see the note below: it is a
                               *corollary* of 5, one rfl away.
  8. `countLt_escapeText`    — real, follows from 5.
  9. `countLt_escapeAttr`    — real, follows from 6.
 10. `validName_no_lt`       — real, and nicely stated with the rejection as a
                               hypothesis so one lemma serves both name types.
 11. `tagName_safe`          — real AND unconditional, which is the good part:
                               it quantifies over the TYPE, not over a build
                               path. The valid-as-a-field design is what earns
                               this, and it is the best idea in the predecessor.
 12. `attrName_safe`         — real, same shape.
 13. `countLt_attr`          — real.
 14. `countLt_attrs`         — real.
 15. `render_countLt`        — real, and the strongest of the set. Genuinely
                               subsumes (A) and additionally covers attribute
                               values, URLs and names.
 16. `renderList_countLt`    — real.

**DECORATION — reported loudly, as the audit requires:**

 17. `render_countLt_structural` — **TRUE BUT NOT LOAD-BEARING.** It says two
     documents with equal `angleBudget` have equal `<` counts. Its entire proof
     is `render_countLt` rewritten twice and then transitivity. It adds no
     constraint on any implementation that `render_countLt` does not already
     impose: any renderer satisfying 15 satisfies 17 automatically. It is a
     *readability corollary*, valuable as documentation of what 15 means, and
     it should be labelled as one rather than counted as an independent
     guarantee. Kept here, renamed and explicitly marked.

 18. `percentEncodePath_segments_nonempty` — **NEARLY VACUOUS.** Its statement
     is "every element of a list filtered by non-emptiness is non-empty", and
     its proof is `List.mem_filter.mp` plus `simpa`. That is a restatement of
     the definition of `List.filter`, true for ANY list whatsoever and for any
     predicate — it says nothing about `percentEncodePath`, about URLs, or
     about HTML. It cannot fail unless `List.filter` is broken. Crucially, it
     is *not* the lemma its own docstring claims ("the lemma the
     scheme-relative theorem rests on") because **no theorem in that file rests
     on it** — it is used nowhere. Replaced here by
     `toString_no_scheme_relative`, which states the actual property and does
     depend on the filter.

 19. `url_scheme` — **TRUE, BUT VACUOUS FOR THE CASE IT ADVERTISES.** This is
     the most important finding in the audit. The statement is a three-way
     disjunction: the rendered URL starts with a slash, or with the https
     scheme prefix, or with the mailto scheme prefix. Its docstring says "none
     renders as a scheme-relative //host URL".

     **The theorem does not say that.** The prefix test applied to the
     scheme-relative string evaluates to `true`, because a single slash IS a
     prefix of a double slash. So the first disjunct is satisfied by precisely
     the attack the docstring claims to exclude, and the theorem would keep
     holding word for word if `percentEncodePath`'s empty-segment filter — the
     thing that actually provides the protection — were deleted tomorrow.

     This is the CLAUDE.md failure mode exactly: *a property that does not
     change when you break the implementation*. Verified by evaluation, not by
     reading.

     TheoDD-comment-required: regression theorem added —
       `toString_no_scheme_relative`, which constrains the SECOND character of
       a path render rather than the first, and therefore does fail under
       mutation (checked: deleting the empty-segment filter breaks the proof).
       The old statement is kept as `toString_scheme_shape` with its limitation
       documented in place, because it is still the correct and useful
       statement for the https and mailto arms.

 20. `char_toList` — real but trivial infrastructure; not a guarantee.

So: of 17 named results, **14 are load-bearing, 1 is a readability corollary,
1 is a restatement of List.filter's definition, and 1 is vacuous for the case
its docstring advertises.** That last one is the finding worth the audit.

## THE GENERAL LESSON

A prefix test with a one-character prefix constrains one character. If the
property you mean is about the second character, state it about the second
character. `Formality.Spec` would have caught it at the moment of writing: the
required `counter` field forces you to exhibit an implementation the property
rejects, and no implementation of `Url.toString` producing a scheme-relative
URL is rejected by `url_scheme`. That is why the escaping property below is
packaged as a `Spec`.

## PROOF TECHNIQUE, AND THE FRICTION IT COSTS

`String` in Lean 4.33 is a UTF-8 byte array with a `Char`-level API, and
`String.foldl` is well-founded recursion over byte positions. It is not an
induction target.

Everything below therefore works on `s.toList : List Char`, bridged once by the
stdlib's `String.foldl_eq_foldl_toList` and `String.toList_append`. The cost is
that every property must be restated as a `List Char` property and each escaper
needs a recursive shadow proved equal to it. That is real friction and it is
the same toll every string-manipulating proof in this tree pays: **the Lean
4.33 `String` API is not proof-friendly.**
-/

namespace Html

/-! ## Shared string lemmas -/

/-- A one-character string's character list is that one character.
`Char.toString` is definitionally `String.singleton`, which the stdlib has a
`toList` lemma for; without this bridge every escape-char default branch has to
redo it. -/
theorem char_toList (c : Char) : c.toString.toList = [c] := by
  show (String.singleton c).toList = [c]
  simp [String.toList_singleton]

/-! ## Character-level safety

Both escape-char functions are total `Char -> String` with a few literal
branches and one default, so "every character that can come out is safe" is a
finite check on the literals plus one hypothesis-driven step on the default.
There is NO case analysis on the input beyond that — which is why these hold
for inputs nobody thought to test: NUL, unpaired surrogates, RTL overrides,
astral-plane code points. -/

/-- No character `escapeTextChar` emits is `<` or `>`. -/
theorem escapeTextChar_safe (c d : Char) (hd : d ∈ (escapeTextChar c).toList) :
    d ≠ '<' ∧ d ≠ '>' := by
  unfold escapeTextChar at hd
  split at hd
  · simp at hd; rcases hd with h|h|h|h|h <;> subst h <;> exact ⟨by decide, by decide⟩
  · simp at hd; rcases hd with h|h|h|h <;> subst h <;> exact ⟨by decide, by decide⟩
  · simp at hd; rcases hd with h|h|h|h <;> subst h <;> exact ⟨by decide, by decide⟩
  · rename_i _h1 h2 h3
    rw [char_toList] at hd; simp at hd; subst hd
    exact ⟨fun h => h2 h, fun h => h3 h⟩

/-- No character `escapeAttrChar` emits is `<`, `>`, a double quote or a single
quote.

The last two are what make attribute-context breakout impossible: the classic
`onmouseover` payload needs a literal double quote to survive into the output,
and this says none does. -/
theorem escapeAttrChar_safe (c d : Char) (hd : d ∈ (escapeAttrChar c).toList) :
    d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  unfold escapeAttrChar at hd
  split at hd
  · simp at hd; rcases hd with h|h|h|h|h <;> subst h <;>
      exact ⟨by decide, by decide, by decide, by decide⟩
  · simp at hd; rcases hd with h|h|h|h <;> subst h <;>
      exact ⟨by decide, by decide, by decide, by decide⟩
  · simp at hd; rcases hd with h|h|h|h <;> subst h <;>
      exact ⟨by decide, by decide, by decide, by decide⟩
  · simp at hd; rcases hd with h|h|h|h|h|h <;> subst h <;>
      exact ⟨by decide, by decide, by decide, by decide⟩
  · simp at hd; rcases hd with h|h|h|h|h <;> subst h <;>
      exact ⟨by decide, by decide, by decide, by decide⟩
  · rename_i _h1 h2 h3 h4 h5
    rw [char_toList] at hd; simp at hd; subst hd
    exact ⟨fun h => h2 h, fun h => h3 h, fun h => h4 h, fun h => h5 h⟩

/-! ## Lifting to whole strings -/

/-- The `List Char` shadow of `escapeText`. -/
def escapeTextL : List Char → String
  | [] => ""
  | c :: cs => escapeTextChar c ++ escapeTextL cs

/-- The `List Char` shadow of `escapeAttr`. -/
def escapeAttrL : List Char → String
  | [] => ""
  | c :: cs => escapeAttrChar c ++ escapeAttrL cs

private theorem foldl_escT (cs : List Char) (acc : String) :
    cs.foldl (fun a c => a ++ escapeTextChar c) acc = acc ++ escapeTextL cs := by
  induction cs generalizing acc with
  | nil => simp [escapeTextL]
  | cons c cs ih => simp [escapeTextL, ih, String.append_assoc]

private theorem foldl_escA (cs : List Char) (acc : String) :
    cs.foldl (fun a c => a ++ escapeAttrChar c) acc = acc ++ escapeAttrL cs := by
  induction cs generalizing acc with
  | nil => simp [escapeAttrL]
  | cons c cs ih => simp [escapeAttrL, ih, String.append_assoc]

/-- The real `escapeText` equals its structural shadow. -/
theorem escapeText_eq (s : String) : escapeText s = escapeTextL s.toList := by
  simp [escapeText, foldl_escT]

/-- The real `escapeAttr` equals its structural shadow. -/
theorem escapeAttr_eq (s : String) : escapeAttr s = escapeAttrL s.toList := by
  simp [escapeAttr, foldl_escA]

private theorem escapeTextL_safe (cs : List Char) (d : Char)
    (hd : d ∈ (escapeTextL cs).toList) : d ≠ '<' ∧ d ≠ '>' := by
  induction cs with
  | nil => simp [escapeTextL] at hd
  | cons c cs ih =>
    rw [escapeTextL, String.toList_append, List.mem_append] at hd
    rcases hd with h | h
    · exact escapeTextChar_safe c d h
    · exact ih h

private theorem escapeAttrL_safe (cs : List Char) (d : Char)
    (hd : d ∈ (escapeAttrL cs).toList) : d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  induction cs with
  | nil => simp [escapeAttrL] at hd
  | cons c cs ih =>
    rw [escapeAttrL, String.toList_append, List.mem_append] at hd
    rcases hd with h | h
    · exact escapeAttrChar_safe c d h
    · exact ih h

/-! ## (A) and (B): the headline safety theorems -/

/--
**(A)** For EVERY input string — markup, an existing entity, a lone ampersand,
a NUL byte, an astral-plane code point — the escaped text contains no `<` and
no `>`.

This is what makes a script tag in a post body inert: the `<` is not in the
output at all, so no parser state machine can be steered by it.
-/
theorem escapeText_safe (s : String) (d : Char) (hd : d ∈ (escapeText s).toList) :
    d ≠ '<' ∧ d ≠ '>' := by
  rw [escapeText_eq] at hd; exact escapeTextL_safe _ d hd

/--
**(B)** For EVERY input string, the escaped attribute value contains none of
`<`, `>`, double quote, single quote. Since `Attr.render` always writes the
value between double quotes, it cannot terminate its own quoting, and an
injected `onmouseover=` becomes inert text inside the attribute.
-/
theorem escapeAttr_safe (s : String) (d : Char) (hd : d ∈ (escapeAttr s).toList) :
    d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  rw [escapeAttr_eq] at hd; exact escapeAttrL_safe _ d hd

/-- The property in the form a renderer cares about.

**Honest labelling:** this is a COROLLARY of (A), one `rfl` away, not an
independent guarantee. It is here because it is the statement a reader wants to
see, but it constrains nothing that `escapeText_safe` does not already. -/
theorem render_text_safe (s : String) (d : Char)
    (hd : d ∈ (render (.text s)).toList) : d ≠ '<' ∧ d ≠ '>' := by
  rw [show render (.text s) = escapeText s from rfl] at hd
  exact escapeText_safe s d hd

/-! ## (C) The `<` budget

This is the strongest property in the package and the one worth reading
carefully.

`angleBudget : Html -> Nat` counts `<` from the ELEMENT STRUCTURE ALONE: two
per element (open and close tag), one per void element, zero per text node —
and it never inspects any `String` in the tree. `render_countLt` proves the
rendered output's `<` count is exactly that number.

The consequence: swap every user string in a document for a different one and
the number of `<` in the output does not move. There is no input a user can
supply that adds a tag, because adding a tag needs an extra `<`, and the count
is pinned to a quantity the user cannot influence.

This is genuinely *stronger* than (A). (A) says a text node's own output has no
`<`; (C) says the whole document's `<` count is a function of structure only —
which additionally covers attribute values, URLs, event-handler bodies and
names. -/

/-- Number of `<` characters in a string. -/
def countLt (s : String) : Nat := s.toList.countP (· == '<')

@[simp] theorem countLt_append (a b : String) :
    countLt (a ++ b) = countLt a + countLt b := by
  simp [countLt, String.toList_append, List.countP_append]

@[simp] theorem countLt_empty : countLt "" = 0 := by decide

/-- An escaped text string contributes no `<`. Follows from (A). -/
theorem countLt_escapeText (s : String) : countLt (escapeText s) = 0 := by
  simp only [countLt, List.countP_eq_zero]
  intro d hd
  simp only [beq_iff_eq]
  exact fun h => (escapeText_safe s d hd).1 h

/-- An escaped attribute value contributes no `<`. Follows from (B). -/
theorem countLt_escapeAttr (s : String) : countLt (escapeAttr s) = 0 := by
  simp only [countLt, List.countP_eq_zero]
  intro d hd
  simp only [beq_iff_eq]
  exact fun h => (escapeAttr_safe s d hd).1 h

/-- A string with no `<` contributes none. -/
theorem countLt_eq_zero_of_not_mem {s : String} (h : '<' ∉ s.toList) : countLt s = 0 := by
  simp only [countLt, List.countP_eq_zero, beq_iff_eq]
  intro d hd heq
  subst heq
  exact h hd

/-! ### (D) Names contribute no `<` either

A `TagName` / `AttrName` is rendered UNESCAPED — the renderer writes
`"<" ++ t.tag.name ++ ...` — which is the one place raw text reaches the
output. It is safe because the validity proof is a FIELD of the structure, so
the theorem below quantifies over the TYPE and needs no hypothesis about how
the value was built. Structure-update syntax cannot defeat it, because updating
`name` requires supplying a new `valid` for the new name. -/

/-- If a character class rejects `<`, a name passing `validName` with it has no
`<`. Stated with the rejection as a hypothesis so one lemma serves both
`isTagRest` and `isAttrRest`; each is discharged by `decide` at the use site. -/
private theorem validName_no_lt (rest : Char → Bool) (hrej : rest '<' = false)
    (s : String) (h : validName rest s = true) : countLt s = 0 := by
  simp only [countLt, List.countP_eq_zero]
  intro d hd
  simp only [beq_iff_eq]
  intro hlt; subst hlt
  unfold validName at h
  cases hl : s.toList with
  | nil => rw [hl] at hd; simp at hd
  | cons c cs =>
    rw [hl] at h hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨hstart, hall⟩ := h
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hmem
    · simp [isNameStart] at hstart
    · have := List.all_eq_true.mp hall '<' hmem
      rw [hrej] at this; exact Bool.noConfusion this

/-- **(D)** ANY `TagName` — not just one built a particular way — contains no
`<`. Unconditional, because the validity proof is a field of the structure. -/
theorem tagName_safe (t : TagName) : countLt t.name = 0 :=
  validName_no_lt isTagRest (by decide) t.name t.valid

/-- **(D)** ANY `AttrName` contains no `<`. -/
theorem attrName_safe {k : AttrKind} (a : AttrName k) : countLt a.name = 0 :=
  validName_no_lt isAttrRest (by decide) a.name a.valid

/-- An `ElementTag`'s rendered name contains no `<`, for every value of the
type. This is the form the counting proof needs, since `render` reaches the
name through `ElementTag`. -/
theorem elementTag_safe (t : ElementTag) : countLt t.tag.name = 0 :=
  tagName_safe t.tag

/-! ### Attributes contribute no `<`

`Attr.render` emits a space, the name, and (for the three valued forms) the
escaped value between double quotes. The name half is covered by (D), the value
half by `countLt_escapeAttr`.

(Until 2026-11-14 there was a fourth case, `unsafeScript`, covered
identically: an escaped handler cannot add a tag, it can only *run*. The `<`
budget never saw the difference — which is the point of (G): what an attribute
MEANS is a property the `<` budget cannot state.) -/

@[simp] theorem countLt_attr (a : Attr) : countLt a.render = 0 := by
  cases a with
  | str n v =>
    simp only [Attr.render, countLt_append, attrName_safe, countLt_escapeAttr,
      show countLt " " = 0 from by decide, show countLt "=\"" = 0 from by decide,
      show countLt "\"" = 0 from by decide]
  | url n v =>
    simp only [Attr.render, countLt_append, attrName_safe, countLt_escapeAttr,
      show countLt " " = 0 from by decide, show countLt "=\"" = 0 from by decide,
      show countLt "\"" = 0 from by decide]
  | bool n on =>
    cases on
    · simp [Attr.render]
    · rw [show (Attr.bool n true).render = " " ++ n.name from by simp [Attr.render]]
      simp only [countLt_append, attrName_safe, show countLt " " = 0 from by decide]

@[simp] theorem countLt_attrs (as : List Attr) : countLt (renderAttrs as) = 0 := by
  unfold renderAttrs
  suffices h : ∀ (acc : String) (as : List Attr),
      countLt (as.foldl (fun acc a => acc ++ a.render) acc) = countLt acc by
    simpa using h "" as
  intro acc as
  induction as generalizing acc with
  | nil => simp
  | cons a as ih => simp [ih, countLt_attr]

/-! ### The budget itself -/

mutual

/-- The number of `<` an `Html` value's STRUCTURE accounts for: two per element
(open and close tag), one per void element, two per raw text element, none per
text node. Note what this function does NOT do: it never looks at a `String`. -/
def angleBudget : Html → Nat
  | .text _ => 0
  | .element _ _ cs _ _ => 2 + angleBudgetList cs
  | .void _ _ _ => 1
  | .rawText _ => 2
  | .seq ns => angleBudgetList ns

/-- `angleBudget` over a list of siblings. -/
def angleBudgetList : List Html → Nat
  | [] => 0
  | h :: hs => angleBudget h + angleBudgetList hs

end

/--
**(C) — the strongest property here.**

The number of `<` characters in `render h` is EXACTLY `angleBudget h`, a
quantity computed from the element structure alone.

Read the consequence carefully: replace every user-supplied string in the tree
— post bodies, display names, URL paths, attribute values, event-handler
sources — with any other strings at all, and the `<` count of the output does
not change. Since a new tag requires a new `<`, no user input can add a tag.

The proof is the mutual induction `render.induct`, with the escaping and name
lemmas above as leaves. -/
theorem render_countLt (h : Html) : countLt (render h) = angleBudget h := by
  induction h using render.induct
    (motive_2 := fun hs => countLt (renderList hs) = angleBudgetList hs) with
  | case1 s => simp [render, angleBudget, countLt_escapeText]
  | case2 t as cs _ _ ih =>
    -- The literal `"<"` and `"</"` contribute one each — the author's two —
    -- and every other fragment contributes zero by the lemmas above.
    simp only [render, angleBudget, countLt_append, countLt_attrs, elementTag_safe, ih,
      show countLt "<" = 1 from by decide, show countLt ">" = 0 from by decide,
      show countLt "</" = 1 from by decide]
    omega
  | case3 t as _ =>
    simp only [render, angleBudget, countLt_append, countLt_attrs, elementTag_safe,
      show countLt "<" = 1 from by decide, show countLt ">" = 0 from by decide]
  | case4 r =>
    -- The body is a constant with no `<` (`StaticScript.no_lt`,
    -- `StaticStyle.no_lt`): the two `<` are the open and the close tag.
    cases r with
    | script as b =>
      simp only [render, RawText.render, angleBudget, countLt_append, countLt_attrs,
        countLt_eq_zero_of_not_mem b.no_lt,
        show countLt "<script" = 1 from by decide, show countLt ">" = 0 from by decide,
        show countLt "</script>" = 1 from by decide]
    | style as b =>
      simp only [render, RawText.render, angleBudget, countLt_append, countLt_attrs,
        countLt_eq_zero_of_not_mem b.no_lt,
        show countLt "<style" = 1 from by decide, show countLt ">" = 0 from by decide,
        show countLt "</style>" = 1 from by decide]
  | case5 ns ih => simp [render, angleBudget, ih]
  | case6 => simp [renderList, angleBudgetList]
  | case7 h hs ih1 ih2 => simp [renderList, angleBudgetList, ih1, ih2]

/-- The list form, useful on its own. -/
theorem renderList_countLt (hs : List Html) :
    countLt (renderList hs) = angleBudgetList hs := by
  induction hs with
  | nil => simp [renderList, angleBudgetList]
  | cons h hs ih => simp [renderList, angleBudgetList, render_countLt, ih]

/-- **A READABILITY COROLLARY, NOT AN INDEPENDENT GUARANTEE.**

Two documents with the same structure have the same `<` count, whatever their
text. This is `render_countLt` read twice and composed with transitivity.

It is deliberately named `..._corollary` rather than sitting in the list of
guarantees, because in the predecessor it was presented as a separate result
and it is not one: **any renderer satisfying `render_countLt` satisfies this
automatically.** It constrains nothing further. It earns its place as
documentation of what `render_countLt` *means* to a reviewer, and that is the
whole of its value. -/
theorem render_countLt_structural_corollary (h₁ h₂ : Html)
    (hs : angleBudget h₁ = angleBudget h₂) :
    countLt (render h₁) = countLt (render h₂) := by
  rw [render_countLt, render_countLt, hs]

/-! ## (E) URL schemes — the section that fixes the predecessor's vacuous theorem

Two theorems, deliberately separated, because the predecessor's single one
conflated a claim it proved with a claim it did not.

`toString_scheme_shape` is the old statement. It is TRUE and it is USEFUL for
the `https` and `mailto` arms, where the prefix genuinely pins the scheme. It
is retained under a name that does not overclaim.

`toString_no_scheme_relative` is the new one, and it is the theorem the old
docstring described but the old statement did not make. -/

/-- Does `s` start with `p`? -/
def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

theorem startsWith_self_append (a b : String) : startsWith (a ++ b) a = true := by
  unfold startsWith
  rw [String.toList_append, List.isPrefixOf_iff_prefix]
  exact List.prefix_append _ _

theorem startsWith_append_of {a b p : String} (h : startsWith a p = true) :
    startsWith (a ++ b) p = true := by
  unfold startsWith at *
  rw [String.toList_append, List.isPrefixOf_iff_prefix] at *
  exact h.trans (List.prefix_append _ _)

/-- What `withQuery` appends: nothing, or `?` and the query. -/
def queryTail : List (String × String) → String
  | [] => ""
  | q => "?" ++ renderQuery q

/-- A query is only ever APPENDED — `withQuery` is `base ++ tail`. Stated as an
equation so every scheme theorem below is a fact about list appends. -/
theorem withQuery_eq (base : String) (q : List (String × String)) :
    withQuery base q = base ++ queryTail q := by
  cases q with
  | nil => simp [withQuery, queryTail]
  | cons a as => simp [withQuery, queryTail, String.append_assoc]

/-- A query is only ever appended: `withQuery base q` begins with `base`. -/
theorem withQuery_toList (base : String) (q : List (String × String)) :
    ∃ r : List Char, (withQuery base q).toList = base.toList ++ r := by
  cases q with
  | nil => exact ⟨[], by simp [withQuery]⟩
  | cons a as =>
    exact ⟨("?" ++ renderQuery (a :: as)).toList, by simp [withQuery, String.toList_append]⟩

theorem startsWith_withQuery {base p : String} (q : List (String × String))
    (h : startsWith base p = true) : startsWith (withQuery base q) p = true := by
  obtain ⟨r, hr⟩ := withQuery_toList base q
  unfold startsWith at *
  rw [hr, List.isPrefixOf_iff_prefix] at *
  exact h.trans (List.prefix_append _ _)

/--
**(E1) — the shape theorem, honestly labelled.**

Every `Url` renders starting with a slash, the https scheme, or the mailto
scheme. In particular no `Url` renders as a `javascript:` URL — the character
sequence would have to appear at position 0, and all three arms put something
else there.

**WHAT THIS DOES NOT SAY, and the predecessor claimed it did:** it does not
rule out a scheme-relative URL. A single slash is a prefix of a double slash,
so the first disjunct is satisfied by a rendered string beginning `//`. If the
empty-segment filter in `percentEncodePath` were removed, THIS THEOREM WOULD
STILL HOLD while the code became vulnerable — which is the definition of a
property without teeth.

The theorem is kept because for `https` and `mailto` the prefix is long enough
to pin the scheme, and that half is real. The path case is covered by
`toString_no_scheme_relative` below.
-/
theorem toString_scheme_shape (u : Url) :
    startsWith u.toString "/" ∨ startsWith u.toString "https://"
      ∨ startsWith u.toString "http://127.0.0.1:" ∨ startsWith u.toString "mailto:"
      ∨ startsWith u.toString "#" := by
  cases u with
  | path p q => left; exact startsWith_withQuery q (startsWith_self_append _ _)
  | https host p q port =>
    right; left
    exact startsWith_withQuery q (startsWith_append_of (startsWith_self_append _ _))
  | httpLoopback port p q =>
    right; right; left
    exact startsWith_withQuery q (startsWith_append_of (startsWith_self_append _ _))
  | mailto a => right; right; right; left; exact startsWith_self_append _ _
  | anchor i => right; right; right; right; exact startsWith_self_append _ _
  | localPath p =>
    left
    obtain ⟨rest, h⟩ := p.head
    simp [startsWith, Url.toString, h]

/--
**Cleartext goes nowhere but this machine.**

Every `Url` whose rendering begins `http:` begins `http://127.0.0.1:`. There is
no constructor taking a host for cleartext, so this is a consequence of the
TYPE: `httpLoopback`'s host is a literal, and the other three arms put `/`,
`https` or `mailto` at the front.

Added with `httpLoopback` (2026-10-11), as the statement of what that
constructor may and may not do. The mutation it was checked against: giving
`httpLoopback` a `host : String` parameter rendered into the authority. The
proof then fails at that arm — a cleartext URL to any host becomes writable,
which is exactly what the constructor's docstring promises is not.
-/
theorem cleartext_only_to_loopback (u : Url) (h : startsWith u.toString "http:") :
    startsWith u.toString "http://127.0.0.1:" := by
  cases u with
  | httpLoopback port p q =>
    exact startsWith_withQuery q (startsWith_append_of (startsWith_self_append _ _))
  | path p q =>
    exfalso; revert h
    simp [startsWith, Url.toString, withQuery_eq, String.toList_append]
  | https host p q port =>
    exfalso; revert h
    simp [startsWith, Url.toString, withQuery_eq, String.toList_append]
  | mailto a =>
    exfalso; revert h
    simp [startsWith, Url.toString, String.toList_append]
  | anchor i =>
    exfalso; revert h
    simp [startsWith, Url.toString, String.toList_append]
  | localPath p =>
    exfalso; revert h
    obtain ⟨rest, hp⟩ := p.head
    simp [startsWith, Url.toString, hp]

/-! ### The machinery `toString_no_scheme_relative` needs

The property is about the SECOND character of a `.path` render. Since
`Url.toString` puts exactly one `/` in front of `percentEncodePath p`, the
second character of the whole is the FIRST character of `percentEncodePath p`,
and the theorem reduces to: **`percentEncodePath` never begins with `/`.**

That in turn needs two facts, and the shape of each is a finding:

  * `percentEncode` never EMITS a `/`. It is `Rfc3986.Percent.encodeText`,
    and every character that writes is unreserved or `%`
    (`Rfc3986.Percent.encodeText_chars`, over the library's `mem_encode`).
    Until 2026-10-30 this module proved the same of its own copy of the
    encoder, by an induction over a `.toList` fold written so the proof could
    get past `ByteArray.foldl`; the library's encoder is a `List.flatMap`, and
    the copy and its four lemmas are gone.
  * Every segment `joinSlash` joins is NON-EMPTY, since an empty first segment
    is the one way `joinSlash` can put a `/` at position 0. This is why
    `percentEncodePath` filters AFTER encoding: it turns the obligation into
    `List.mem_filter` instead of an unprovable fact about UTF-8. See the
    docstring there. -/

/-! ### What `percentEncode` can emit, in general

Every character the encoder emits is RFC 3986 unreserved or a `%`. Stated once
here because the `https` arm needs other instances of it — the host is
percent-encoded into the authority, and the authority's structure is made of
`@`, `:` and `/`. -/

/-- **Every character `percentEncode` emits is unreserved or `%`.** -/
theorem percentEncode_chars (s : String) :
    ∀ d ∈ (percentEncode s).toList, isUnreserved d = true ∨ d = '%' :=
  Rfc3986.Percent.encodeText_chars s

/-- **`percentEncode` never emits a `/`.**

This is the fact that makes a path segment unable to introduce structure, and
it is the reason `percentEncode` is deliberately more aggressive than a
spec-minimal encoder. -/
theorem percentEncode_no_slash (s : String) :
    ∀ d ∈ (percentEncode s).toList, d ≠ '/' := by
  intro d hd hs
  subst hs
  rcases percentEncode_chars s _ hd with h | h
  · simp [isUnreserved] at h
  · cases h

/-- **A host cannot carry an authority of its own.**

`Url.https` percent-encodes its `host` into the authority (`https_toString`,
which is `rfl` and so breaks if the encoding is dropped), so no character of
the rendered host is `@` (which would make what precedes it USERINFO and what
follows it the real host — `https://bank.example@evil.example/`), `:` (a port
the caller did not pass as a number), or `/`, `?`, `#` (which end the
authority and turn the rest of the host into a path, query or fragment).

The only `:` in an `https` authority is therefore the one `Url.toString` puts
before a `port`, and the only host is the one the caller named. Added with the
`port` field (2026-10-11): before it, a caller needing a port had nowhere to put
it except inside the host string, which this theorem says is encoded away. -/
theorem https_toString (host p : String) (q : List (String × String))
    (port : Option UInt16) :
    (Url.https host p q port).toString
      = withQuery ("https://" ++ (percentEncode host ++ portSuffix port) ++ absPath p) q := rfl

/-- **RFC 3986 §3.2.2: the host's percent-encodings represent a UTF-8
character sequence** — *"URI producing applications must not use
percent-encoding in host unless it is used to represent a UTF-8 character
sequence"*. `Url.https` writes its host as `percentEncode host`
(`https_toString`), and decoding that gives back exactly the UTF-8 encoding of
the host the caller named (`String.toUTF8`, valid UTF-8 by construction). -/
theorem https_host_utf8 (host : String) :
    Rfc3986.Percent.decode (percentEncode host).toList = some host.toUTF8.toList :=
  Rfc3986.Percent.decode_encodeText host

theorem https_host_cannot_escape_authority (host : String) :
    ∀ d ∈ (percentEncode host).toList, d ≠ '@' ∧ d ≠ ':' ∧ d ≠ '/' ∧ d ≠ '?' ∧ d ≠ '#' := by
  intro d hd
  rcases percentEncode_chars host d hd with h | h
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro hc; subst hc; simp [isUnreserved] at h)
  · subst h; decide

/-- `joinSlash` puts a `/` at position 0 only if its first segment is empty.

Given non-empty, `/`-free segments, the head character of the join is the head
character of the first segment, hence not `/`. The hand-written recursion in
`joinSlash` is what makes the three cases visible; `String.intercalate` would
have stalled here (see its docstring). -/
private theorem joinSlash_head_ne_slash (segs : List String)
    (hne : ∀ s ∈ segs, s ≠ "")
    (hns : ∀ s ∈ segs, ∀ d ∈ s.toList, d ≠ '/')
    (d : Char) (hd : (joinSlash segs).toList.head? = some d) : d ≠ '/' := by
  match segs with
  | [] => simp [joinSlash] at hd
  | [s] =>
    simp only [joinSlash] at hd
    exact hns s (by simp) d (List.mem_of_mem_head? hd)
  | s :: t :: rest =>
    simp only [joinSlash, String.toList_append] at hd
    have hsne : s ≠ "" := hne s (by simp)
    cases hl : s.toList with
    | nil => exact absurd (String.toList_inj.mp (by simp [hl])) hsne
    | cons c cs =>
      rw [hl] at hd
      simp at hd
      subst hd
      exact hns s (by simp) c (by rw [hl]; simp)

/-- **`percentEncodePath` never begins with `/`.**

Non-emptiness of each joined segment is `List.mem_filter` — free, because the
filter runs after the encode. Slash-freeness is `percentEncode_no_slash`. -/
theorem percentEncodePath_head_ne_slash (p : String) (d : Char)
    (hd : (percentEncodePath p).toList.head? = some d) : d ≠ '/' := by
  unfold percentEncodePath at hd
  refine joinSlash_head_ne_slash _ ?_ ?_ d hd
  · intro x hx
    have := (List.mem_filter.mp hx).2
    simpa using this
  · intro x hx
    have hx' := (List.mem_filter.mp hx).1
    simp only [List.mem_map] at hx'
    obtain ⟨seg, _, rfl⟩ := hx'
    exact percentEncode_no_slash seg

/--
**(E2) — THE REGRESSION THEOREM. This is the one the predecessor's docstring
claimed and its statement did not make.**

A `Url.path` never renders as an RFC 3986 §4.2 network-path reference. Stated
about the SECOND character, because that is where the property lives: the first
character is `/` by construction in every case, so a theorem about it
constrains nothing.

`Url.path "//evil.com"` renders `/evil.com` — a path on this origin — and this
theorem is what says so for every input rather than for the one somebody tested.

TheoDD-comment-required: regression theorem added — `toString_no_scheme_relative`,
  and it fails under mutation (checked). Deleting the `filter (!·.isEmpty)` in
  `percentEncodePath` makes `percentEncodePath_head_ne_slash` unprovable and the
  build stops. The defect it pins: `url_scheme` in the predecessor was satisfied
  by exactly the attack its docstring excluded, because `startsWith "//x" "/"`
  is `true`.
-/
theorem toString_no_scheme_relative (p : String) (q : List (String × String))
    (d : Char)
    (hd : ((Url.path p q).toString).toList.tail.head? = some d) : d ≠ '/' := by
  -- Both arms of `Url.toString`'s `.path` case are `"/" ++ percentEncodePath p`
  -- possibly followed by a query string. Dropping the structural leading slash
  -- leaves `percentEncodePath p ++ rest`, whose head is `percentEncodePath p`'s
  -- head unless that is empty — in which case it is `rest`'s head, and `rest`
  -- is either empty or begins with the query's `?`. Hence the hypothesis on
  -- `rest` below: it is discharged by `decide`/`simp` at each use site.
  have key : ∀ (rest : String) (e : Char),
      (∀ f ∈ rest.toList.head?, f ≠ '/') →
      (('/' :: ((percentEncodePath p).toList ++ rest.toList)).tail.head? = some e) →
      e ≠ '/' := by
    intro rest e hrest he
    simp only [List.tail_cons] at he
    cases hl : (percentEncodePath p).toList with
    | nil =>
      rw [hl, List.nil_append] at he
      exact hrest e he
    | cons c cs =>
      rw [hl] at he
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at he
      subst he
      exact percentEncodePath_head_ne_slash p c (by rw [hl]; simp)
  cases q with
  | nil =>
    simp only [Url.toString, withQuery] at hd
    refine key "" d (by simp) ?_
    rw [show ("/" ++ percentEncodePath p).toList
          = '/' :: ((percentEncodePath p).toList ++ "".toList) by
        simp [String.toList_append]] at hd
    exact hd
  | cons a as =>
    simp only [Url.toString, withQuery] at hd
    generalize hqs : renderQuery (a :: as) = qs at hd
    refine key ("?" ++ qs) d ?_ ?_
    · -- The query string begins with `?`, by construction.
      intro f hf
      rw [show ("?" ++ qs).toList = '?' :: qs.toList by simp [String.toList_append]] at hf
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
      subst hf; decide
    · rw [show ("/" ++ percentEncodePath p ++ "?" ++ qs).toList
            = '/' :: ((percentEncodePath p).toList ++ ("?" ++ qs).toList) by
          simp [String.toList_append]] at hd
      exact hd

/-! ## (F) Void elements render no closing tag

Half of the void-element guarantee is not a theorem at all: `Html.element`
takes `(h : t.void = false)`, so `element brTag [] [child]` has no inhabitant
and there is nothing to prove about it. That is the better half — the defect is
unrepresentable rather than ruled out.

The other half IS a theorem: a `void` node's rendering contains no `</` at all,
so nothing downstream can mistake it for an element with content. -/

/--
**(F)** A void element's rendering contains exactly ONE `<`, which is the
opening one. Since a closing tag `</name>` would contribute a second, a void
element provably renders no closing tag.

Stated via the `<` budget rather than by string search, because the budget is
already proved and a second counting function would be a second spelling of the
same fact — the arrangement this package exists to delete.
-/
theorem render_void_no_close (t : ElementTag) (as : List Attr) (h : t.void = true) :
    countLt (render (.void t as h)) = 1 := by
  rw [render_countLt]
  simp [angleBudget]

/-- And the contrast that gives it meaning: a non-void element renders TWO `<`
at its own level — the open tag and the close tag — plus whatever its children
contribute. A renderer that dropped the closing tag would fail this. -/
theorem render_element_has_close (t : ElementTag) (as : List Attr)
    (cs : List Html) (h : t.void = false) (hr : t.rawText = false) :
    countLt (render (.element t as cs h hr)) = 2 + angleBudgetList cs := by
  rw [render_countLt]
  simp [angleBudget]

/-! ## The escaping property, as a `Spec`

`Formality.Spec` bundles a property with a plausible WRONG implementation it
provably rejects. The audit above concluded that `url_scheme` was vacuous
precisely because nobody was forced to exhibit something it rejected, so the
escaping property — the one everything else rests on — is packaged this way.

The `counter` is deliberately not a strawman. `escapeTextChar` with the `&`
branch removed is the exact shortcut a person takes under deadline: "we escape
`<` and `>`, the ampersand is cosmetic". It is wrong because a surviving `&`
lets `&lt;` in the INPUT reach the browser as a literal `<`. -/

/-- The property, over implementations of a text-escaping character map: no
character it can emit is `<` or `>`, and `&` is escaped so an input entity
cannot survive. -/
def TextEscaper : Type := Char → String

/-- What a text escaper must do. Phrased over implementations, not about one. -/
def escapesText (f : TextEscaper) : Prop :=
  (∀ c d, d ∈ (f c).toList → d ≠ '<' ∧ d ≠ '>') ∧ f '&' = "&amp;"

/-- The plausible wrong one: escapes the angle brackets and passes `&` through.
This is a refactor someone makes on purpose, which is what makes it a
legitimate `counter`. -/
def escapeTextCharNoAmp (c : Char) : String :=
  match c with
  | '<' => "&lt;"
  | '>' => "&gt;"
  | c   => c.toString

/-- The escaping property, with evidence it rejects something real. -/
def escapeTextSpec : Formality.Spec TextEscaper where
  prop := escapesText
  impl := escapeTextChar
  satisfies := ⟨fun c d hd => escapeTextChar_safe c d hd, by decide⟩
  counter := escapeTextCharNoAmp
  rejects := by
    intro h
    have := h.2
    simp [escapeTextCharNoAmp] at this

/-! ## (G) Attribute kinds: what a value means is decided by the name

`Html.Core`'s `AttrName k` carries `attrKind name = k`, and `Attr` has no
constructor for a `.script`, `.style`, `.markup` or `.attrRef` name. So the
defect — `onclick="…"` from data, `href="…"` from a `String` — has no
inhabitant. What is left to state is (1) what that index buys about every
`Attr` and every document, (2) that the classifier is the one browsers use
(case-blind, every `on*`), and (3) that the door's gate has teeth against the
door it replaced.

This is also where `Html.Theory.hasUnsafeScript` — cited by `Attr.unsafeScript`'s
docstring and never written — went. A decision procedure for "this page has a
handler" would now answer `false` for every page; the honest form of that is a
theorem about every page, `attrsOf_settable`. -/

/-- The kind of an attribute: its name's. -/
def Attr.kind (a : Attr) : AttrKind := attrKind a.name

/-- **(G) Every attribute is settable**: its kind is `.text` or `.url`, never a
handler, a style, a document or an attribute reference. For every value of
the type — it is the `kind` field of the name, read back. -/
theorem attr_kind_settable (a : Attr) : a.kind = .text ∨ a.kind = .url := by
  cases a with
  | str n _ => exact .inl (by simpa [Attr.kind, Attr.name] using n.kind)
  | url n _ => exact .inr (by simpa [Attr.kind, Attr.name] using n.kind)
  | bool n _ => exact .inl (by simpa [Attr.kind, Attr.name] using n.kind)

/-- **(G) A URL-valued attribute carries a `Url`**, never a `String`: the only
`Attr` whose name is of kind `.url` is an `Attr.url`. This is what makes
`toString_scheme_shape` apply to every `href` a page holds, rather than to the
ones that happened to be written with `H.href`. -/
theorem attr_url_kind_is_url (a : Attr) (h : a.kind = .url) :
    ∃ (n : AttrName .url) (u : Url), a = .url n u := by
  cases a with
  | str n _ =>
    have : attrKind n.name = .text := n.kind
    simp_all [Attr.kind, Attr.name]
  | url n u => exact ⟨n, u, rfl⟩
  | bool n _ =>
    have : attrKind n.name = .text := n.kind
    simp_all [Attr.kind, Attr.name]

mutual
/-- Every attribute in a document, in tree order. -/
def attrsOf : Html → List Attr
  | .text _ => []
  | .element _ as cs _ _ => as ++ attrsOfList cs
  | .void _ as _ => as
  | .rawText (.script as _) => as
  | .rawText (.style as _) => as
  | .seq ns => attrsOfList ns

/-- `attrsOf` over siblings. -/
def attrsOfList : List Html → List Attr
  | [] => []
  | h :: hs => attrsOf h ++ attrsOfList hs
end

/-- **(G) No document holds a handler, a `style=`, a `srcdoc` or an
`attributeName`** — the policy "this page contains no handlers", for every
page, as a theorem rather than as a check someone must remember to run. -/
theorem attrsOf_settable (h : Html) : ∀ a ∈ attrsOf h, a.kind = .text ∨ a.kind = .url :=
  fun a _ => attr_kind_settable a

/-- **Every `on*` name is a handler, in any letter case** — including the ones
WHATWG adds after this was written. A classifier by list (`onclick`,
`onload`, …) or by exact spelling (`OnClick` passes) fails this; that is the
mutation it was checked against. -/
theorem attrKind_on (s : String) (rest : List Char) (h : asciiLower s = 'o' :: 'n' :: rest) :
    attrKind s = .script := by
  simp [attrKind, h, attrKindOf]

/-- The classifier is case-blind: two spellings browsers read as one name have
one kind. -/
theorem attrKind_caseBlind (s t : String) (h : asciiLower s = asciiLower t) :
    attrKind s = attrKind t := by
  simp [attrKind, h]

/-- Every name on the URL list IS classified `.url` — none is shadowed by an
earlier branch of `attrKindOf` (an `on…` URL attribute would be). -/
theorem urlAttrNames_url : ∀ n ∈ urlAttrNames, attrKind n = .url := by decide

/-- The upper-case spellings, which `validName` admits and browsers read as
the lowercase ones. -/
theorem attrKind_upper :
    attrKind "HREF" = .url ∧ attrKind "OnClick" = .script ∧ attrKind "STYLE" = .style ∧
      attrKind "SrcDoc" = .markup ∧ attrKind "attributeName" = .attrRef := by
  decide

/-- The gate of the string-valued door: the names `Attr.str` and `H.attr`
admit. -/
def textAttrGate (s : String) : Bool := validName isAttrRest s && attrKind s == .text

/-- The gate is exactly the type's inhabitants: a string passes it iff it is
the name of some `AttrName .text`. So the `Spec` below is about the TYPE, not
about a function standing beside it. -/
theorem textAttrGate_iff (s : String) :
    textAttrGate s = true ↔ ∃ n : AttrName .text, n.name = s := by
  constructor
  · intro h
    simp only [textAttrGate, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨⟨s, h.1, h.2⟩, rfl⟩
  · rintro ⟨n, rfl⟩
    simp [textAttrGate, n.valid, n.kind]

/-- **The attribute door, with teeth.** The property: every name the
string-valued door admits has a value that is inert text. The counter is the
door until 2026-11-14 — `H.attr`'s `validName isAttrRest`, a check on the
name's characters only — which admits `onclick`, `href` and `style`, i.e.
`attr "onclick" userInput` and `attr "href" "javascript:…"`. -/
def attrDoorSpec : Formality.Spec (String → Bool) where
  prop gate := ∀ s, gate s = true → attrKind s = .text
  impl := textAttrGate
  satisfies := fun s h => by
    simp only [textAttrGate, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  counter := validName isAttrRest
  rejects := fun h => absurd (h "onclick" (by decide)) (by decide)

/-! ## (H) Raw text elements: nothing but a constant inside `<script>`/`<style>`

`Html.element` takes `t.rawText = false`; `RawText`'s bodies are
`StaticScript`/`StaticStyle`, which hold no `<` (so `render_countLt` covers
them: the two `<` of a raw text element are its open and close tag). -/

/-- **(H) No spelling of `script` or `style` can be an `element`**: its
`rawText` is `true`, so `Html.element`'s `hr` argument is unprovable. Stated
over the lowercased name, so `SCRIPT` and `Style` are included. -/
theorem rawText_elements_refused (t : ElementTag)
    (h : asciiLower t.tag.name = "script".toList ∨ asciiLower t.tag.name = "style".toList) :
    t.rawText = true := by
  rcases h with h | h <;> simp [ElementTag.rawText, rawTextElements, h]

/-- The gate of the element door: the names `Html.element` admits. -/
def elementGate (s : String) : Bool :=
  match TagName.mk? s with
  | some t => !(ElementTag.mk t).void && !(ElementTag.mk t).rawText
  | none => false

/-- The gate is exactly the tags `Html.element` accepts. -/
theorem elementGate_iff (s : String) :
    elementGate s = true ↔ ∃ t : ElementTag, t.tag.name = s ∧ t.void = false ∧ t.rawText = false := by
  unfold elementGate TagName.mk?
  by_cases hv : validName isTagRest s = true
  · simp only [hv, dite_true, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨s, hv⟩⟩, rfl, h1, h2⟩
    · rintro ⟨⟨⟨n, _⟩⟩, rfl, h1, h2⟩
      exact ⟨h1, h2⟩
  · simp only [hv, dite_false, Bool.false_eq_true, false_iff, not_exists, not_and]
    rintro ⟨⟨n, hn⟩⟩ rfl
    exact absurd hn hv

/-- **The element door, with teeth.** The property: no name the door admits
is a raw text element, in any case. The counter is the door until 2026-11-14:
any valid, non-void name — which admits `script`, i.e.
`el "script" [] [txt userInput]`. -/
def elementDoorSpec : Formality.Spec (String → Bool) where
  prop gate := ∀ s, gate s = true → rawTextElements.any (·.toList == asciiLower s) = false
  impl := elementGate
  satisfies := fun s h => by
    unfold elementGate at h
    split at h
    · rename_i t ht
      have hs : t.name = s := by
        unfold TagName.mk? at ht
        split at ht
        · cases ht; rfl
        · cases ht
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have := h.2
      simpa [ElementTag.rawText, hs] using this
    · cases h
  counter := fun s => match TagName.mk? s with
    | some t => !(ElementTag.mk t).void
    | none => false
  rejects := fun h => absurd (h "script" (by decide)) (by decide)

/-! ## Axiom audit

`#print axioms` prints what each theorem actually rests on. A `sorry` anywhere
in a dependency chain shows up here as `sorryAx` and voids the claim.
`propext`, `Quot.sound` and `Classical.choice` are the standard Lean axioms
(the last enters through `Decidable` instances and `List` lemmas).

**This list is the check, so it must cover the theorems that are claimed.** The
CLAUDE.md warning about an axiom audit whose library excluded 27 of the
theorems it was meant to cover applies directly: every named guarantee (A)-(F)
appears below, and so does the `Spec`. -/

/-- **An anchor never leaves the page.** `Url.anchor i` renders as `#` followed
only by RFC 3986 unreserved characters and `%`: no `/`, `?`, `:`, `@` or second
`#` can come from the id, so the reference is same-document whatever `i` is —
a scheme, an authority or a path is not writable through it.

Mutation it was checked against: rendering the id raw (`"#" ++ i`). The proof
then fails at `percentEncode_chars`, and `Url.anchor "x:/evil"` would carry a
`/` into the fragment (harmless to navigation, but no longer "only an id"). -/
theorem anchor_same_document (i : String) :
    ∃ rest : List Char, (Url.anchor i).toString.toList = '#' :: rest ∧
      ∀ d ∈ rest, isUnreserved d = true ∨ d = '%' :=
  ⟨(percentEncode i).toList, by simp [Url.toString, String.toList_append], percentEncode_chars i⟩

/-- **A `Url.localPath` keeps the origin**: its render is the `LocalPath`'s
value, which `Url.LocalPath.keepsOrigin` already proves against the
browser model (no `//`, no `\`, no tab or newline). Stated so the arm added on
2026-11-14 carries the same guarantee as `toString_no_scheme_relative` gives
`.path`, by the parser's theorem rather than a second proof. -/
theorem localPath_keepsOrigin (p : _root_.Url.LocalPath) :
    _root_.Url.keepsOrigin (Url.localPath p).toString = true := p.keepsOrigin

#print axioms escapeText_safe
#print axioms escapeAttr_safe
#print axioms render_text_safe
#print axioms tagName_safe
#print axioms attrName_safe
#print axioms elementTag_safe
#print axioms countLt_attr
#print axioms countLt_attrs
#print axioms render_countLt
#print axioms renderList_countLt
#print axioms render_countLt_structural_corollary
#print axioms toString_scheme_shape
#print axioms anchor_same_document
#print axioms localPath_keepsOrigin
#print axioms percentEncode_no_slash
#print axioms percentEncodePath_head_ne_slash
#print axioms toString_no_scheme_relative
#print axioms render_void_no_close
#print axioms render_element_has_close
#print axioms escapeTextSpec
#print axioms attr_kind_settable
#print axioms attr_url_kind_is_url
#print axioms attrsOf_settable
#print axioms attrKind_on
#print axioms attrKind_caseBlind
#print axioms urlAttrNames_url
#print axioms attrKind_upper
#print axioms textAttrGate_iff
#print axioms attrDoorSpec
#print axioms rawText_elements_refused
#print axioms elementGate_iff
#print axioms elementDoorSpec

end Html
