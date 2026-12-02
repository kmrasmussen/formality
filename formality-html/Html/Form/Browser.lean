-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Core

public section
@[expose] section

/-!
# `Html.Form.Browser` — what a browser submits from a document: the entry list

WHATWG HTML §4.10.21.4, "constructing the entry list": when a form is
submitted, the browser walks the form's controls in tree order and produces a
list of `(name, value)` pairs, which it then serialises as
`application/x-www-form-urlencoded` (or a query string, for `method=get`).
`walk` is that algorithm, over `Html` — the value the renderer produces, not a
string — for the controls this tree can express:

| control | contributes |
|---|---|
| `<input>` text-like (`text`, unknown types) | `(name, value)`, newlines stripped (the value sanitisation of §4.10.5.1.2) |
| `<input type=number>` | `(name, value)`, `""` unless a valid floating-point number (§4.10.5.1.12) |
| `<input type=hidden>` | `(name, value)` as written; a user cannot edit it |
| `<input type=checkbox/radio>` | `(name, value)` if checked; a radio group checks at most one |
| `<input type=submit>`, `<button>` (default `submit`) | `(name, value)` iff it is the submitter |
| `<textarea>` | `(name, value)`; the parser drops ONE leading newline of its content (§13.2.6.4.7) |
| `<select>` (single) | `(name, v)` for the selected option: the user's, else the LAST `selected`, else the first enabled |

A control without a non-empty `name`, a `disabled` one, one inside a disabled
`<fieldset>` or a `<template>`, or one with a `form` attribute (associated
with some OTHER form; the forms here carry no `id`) contributes nothing.
Element and attribute names compare ASCII case-insensitively; of two
attributes with one name the FIRST counts, as the HTML parser keeps it.

What the user did is an `Interaction`: what they typed into each text-like
control, what they chose in each select, radio group or checkbox group (by
name), and which submit button activated the submission.

## What this model is NOT (the stated residue)

* **It walks `Html`, not the DOM a browser parses from `render h`.** That the
  parse of the rendered bytes has the same controls, names and values is the
  HTML-parser residue `Html.Theory` already states (there is no parser model);
  the one place the parse is KNOWN to change a value — a `<textarea>`'s
  leading newline — is modelled, and the renderer prefixes one so content
  survives.
* **Serialisation is not here.** The urlencoded serialiser normalises every
  newline in names and values to CRLF and percent-encodes; the server parses
  with `Url.parseFormBody`. That the pair list survives the trip is
  `percentDecode ∘ percentEncode = id`, which formality-parse checks on a
  corpus but has not proved (`Url.Query`, "Not proved: the
  round-trip law itself").
* **Constraint validation is not modelled.** `required`, `min`, `maxlength`
  and `pattern` only ever PREVENT a submission; a law that holds without them
  holds with them, and a client may bypass them (`curl`, `novalidate`).
* Not modelled at all: file inputs, image buttons (coordinates), `select
  multiple`, `dirname`, `formaction`/`formmethod` on buttons, form-associated
  custom elements, script.
-/

namespace Html.Form

open Html

/-! ## Names, case-insensitively -/

/-- ASCII-lowercased characters: how HTML compares element and attribute
names and `type` keywords. `Html.asciiLower`, the one spelling, which
`Html.Core` classifies names by. -/
def lc (s : String) : List Char := asciiLower s

/-- Whether the attribute appears in the rendered document at all:
`Attr.bool n false` renders nothing. -/
def _root_.Html.Attr.present : Attr → Bool
  | .bool _ on => on
  | _ => true

/-- The attribute's value, as the parser reads it. -/
def _root_.Html.Attr.valueStr : Attr → String
  | .str _ v => v
  | .url _ u => u.toString
  | .bool _ _ => ""

/-- The value of the FIRST present attribute named `n`. -/
def attr? (n : String) (as : List Attr) : Option String :=
  (as.find? fun a => a.present && lc a.name == lc n).map Attr.valueStr

/-- Is an attribute named `n` present? -/
def hasAttr (n : String) (as : List Attr) : Bool := (attr? n as).isSome

/-- Is this element named `n`? -/
def isTag (t : ElementTag) (n : String) : Bool := lc t.tag.name == lc n

/-! ## Value sanitisation -/

/-- A text input's value cannot hold a line break (§4.10.5.1.2). -/
def stripNewlines (s : String) : String :=
  String.ofList (s.toList.filter fun c => c != '\n' && c != '\r')

/-- One or more ASCII digits, and what follows them. -/
def digitRun : List Char → Option (List Char)
  | c :: cs => if '0' ≤ c && c ≤ '9' then some ((cs.dropWhile fun d => '0' ≤ d && d ≤ '9')) else none
  | [] => none

/-- After the mantissa: nothing, or `e`/`E`, an optional sign, digits. -/
def validExponent : List Char → Bool
  | [] => true
  | c :: cs =>
    if c = 'e' || c = 'E' then
      let cs := match cs with | '+' :: r | '-' :: r => r | r => r
      digitRun cs == some []
    else false

/-- The mantissa without its sign: digits, digits `.` digits, or `.` digits. -/
def validUnsigned (cs : List Char) : Bool :=
  match digitRun cs with
  | some ('.' :: r) => match digitRun r with | some r' => validExponent r' | none => false
  | some r => validExponent r
  | none => match cs with
    | '.' :: r => match digitRun r with | some r' => validExponent r' | none => false
    | _ => false

/-- WHATWG §2.3.4.3 "valid floating-point number". -/
def validFloat (s : String) : Bool :=
  match s.toList with
  | '-' :: r => validUnsigned r
  | r => validUnsigned r

/-- A number input's value is `""` unless it is a valid floating-point number
(§4.10.5.1.12, value sanitisation). -/
def sanitizeNumber (s : String) : String := if validFloat s then s else ""

/-- The HTML parser drops one newline directly after `<textarea>`. -/
def stripLeadingLF (s : String) : String :=
  match s.toList with
  | '\n' :: r => String.ofList r
  | _ => s

/-! ## What the user did -/

/-- **A user's interaction with a page**, by control name. `none` everywhere is
"submitted as rendered". -/
structure Interaction where
  /-- The text now in each text-like control (input or textarea). -/
  typed : String → Option String := fun _ => none
  /-- The values now chosen in each select, radio group or checkbox group. -/
  chosen : String → Option (List String) := fun _ => none
  /-- The submit button that activated the submission: its name and value.
  Implicit submission (Enter in a text field) activates the form's DEFAULT
  button — its first submit button — which is one of these. -/
  submitter : Option (String × String) := none

/-- Nothing touched, submitted with `submitter`. -/
def Interaction.untouched (submitter : Option (String × String) := none) : Interaction :=
  { submitter }

/-! ## The algorithm -/

/-- A checkbox or radio button: checked by the user, else as rendered. A radio
group is exclusive: the user's choice is ONE value. -/
def checkedNow (u : Interaction) (radio : Bool) (n v : String) (rendered : Bool) : Bool :=
  match u.chosen n with
  | some vs => if radio then vs.head? == some v else vs.contains v
  | none => rendered

/-- Which option a single `<select>` submits: the user's choice, else the LAST
option rendered `selected` (§4.10.7, selectedness setting), else the first. -/
def pickOption (chosen : Option (List String)) (os : List (String × Bool)) : List String :=
  match chosen.bind (fun vs => os.find? fun o => vs.contains o.1) with
  | some o => [o.1]
  | none =>
    match os.reverse.find? (·.2) with
    | some o => [o.1]
    | none => match os.head? with
      | some o => [o.1]
      | none => []

/-- An `<input>`'s contribution. -/
def inputEntries (u : Interaction) (as : List Attr) : List (String × String) :=
  match attr? "name" as with
  | none => []
  | some n =>
    if n = "" || hasAttr "disabled" as || hasAttr "form" as then [] else
    let ty := lc ((attr? "type" as).getD "text")
    let v := attr? "value" as
    if ty == lc "checkbox" || ty == lc "radio" then
      let val := v.getD "on"
      if checkedNow u (ty == lc "radio") n val (hasAttr "checked" as) then [(n, val)] else []
    else if ty == lc "submit" then
      if u.submitter == some (n, v.getD "") then [(n, v.getD "")] else []
    else if ty == lc "image" || ty == lc "button" || ty == lc "reset" || ty == lc "file" then []
    else if ty == lc "hidden" then [(n, v.getD "")]
    else if ty == lc "number" then [(n, sanitizeNumber ((u.typed n).getD (v.getD "")))]
    else [(n, stripNewlines ((u.typed n).getD (v.getD "")))]

/-- A `<button>`'s contribution: only as the submitter. -/
def buttonEntries (u : Interaction) (as : List Attr) : List (String × String) :=
  match attr? "name" as with
  | none => []
  | some n =>
    if n = "" || hasAttr "disabled" as || hasAttr "form" as then [] else
    if lc ((attr? "type" as).getD "submit") == lc "submit" then
      let v := (attr? "value" as).getD ""
      if u.submitter == some (n, v) then [(n, v)] else []
    else []

mutual
/-- The text content of a node (text children only; an element inside a
`<textarea>` is not something the DSL builds). -/
def textOf : Html → String
  | .text s => s
  | .seq ns => textOfList ns
  | _ => ""

def textOfList : List Html → String
  | [] => ""
  | h :: hs => textOf h ++ textOfList hs
end

mutual
/-- A select's options, in tree order, with whether each was rendered
`selected`. Disabled options and option groups are not selectable. -/
def optionsOf : Html → List (String × Bool)
  | .element t as cs _ _ =>
    if isTag t "option" then
      if hasAttr "disabled" as then [] else [((attr? "value" as).getD (textOfList cs), hasAttr "selected" as)]
    else if isTag t "optgroup" then
      if hasAttr "disabled" as then [] else optionsOfList cs
    else []
  | .seq ns => optionsOfList ns
  | _ => []

def optionsOfList : List Html → List (String × Bool)
  | [] => []
  | h :: hs => optionsOf h ++ optionsOfList hs
end

/-- A `<select>`'s contribution. -/
def selectEntries (u : Interaction) (as : List Attr) (os : List (String × Bool)) : List (String × String) :=
  match attr? "name" as with
  | none => []
  | some n =>
    if n = "" || hasAttr "disabled" as || hasAttr "form" as then []
    else (pickOption (u.chosen n) os).map (n, ·)

/-- A `<textarea>`'s contribution. -/
def textareaEntries (u : Interaction) (as : List Attr) (text : String) : List (String × String) :=
  match attr? "name" as with
  | none => []
  | some n =>
    if n = "" || hasAttr "disabled" as || hasAttr "form" as then []
    else [(n, (u.typed n).getD (stripLeadingLF text))]

mutual
/-- **The entry list** a submission of this content produces, in tree order. -/
def walk (u : Interaction) : Html → List (String × String)
  | .text _ => []
  | .void t as _ => if isTag t "input" then inputEntries u as else []
  | .rawText _ => []
  | .element t as cs _ _ =>
    if isTag t "input" then inputEntries u as ++ walkList u cs
    else if isTag t "select" then selectEntries u as (optionsOfList cs)
    else if isTag t "textarea" then textareaEntries u as (textOfList cs)
    else if isTag t "button" then buttonEntries u as
    else if isTag t "template" then []
    else if isTag t "fieldset" && hasAttr "disabled" as then []
    else walkList u cs
  | .seq ns => walkList u ns

def walkList (u : Interaction) : List Html → List (String × String)
  | [] => []
  | h :: hs => walk u h ++ walkList u hs
end

/-! ## A page's controls, one by one

`walk` is a fold over the document, and everything it reads of a control is
in that control's own element: its attributes, a select's options, a
textarea's text. `occurrences` lists those, in tree order, and
`walk_occurrences` says the entry list is theirs, concatenated — so a page is
judged by WHICH controls it places, wherever and in whatever markup it places
them. That is what lets a developer lay a page out freely
(`Html.Form.Core`, handles) while the law stays about the real page. -/

deriving instance DecidableEq for Attr

/-- **One control in a page**: exactly what `walk` reads of it. -/
inductive Occ where
  | input (as : List Attr)
  | textarea (as : List Attr) (text : String)
  | select (as : List Attr) (opts : List (String × Bool))
  | button (as : List Attr)
  deriving DecidableEq

/-- What one control contributes. -/
def Occ.entries (u : Interaction) : Occ → List (String × String)
  | .input as => inputEntries u as
  | .textarea as t => textareaEntries u as t
  | .select as os => selectEntries u as os
  | .button as => buttonEntries u as

/-- The control's attributes. -/
def Occ.attrs : Occ → List Attr
  | .input as | .textarea as _ | .select as _ | .button as => as

mutual
/-- **The controls of a page**, in tree order, as `walk` sees them. -/
def occurrences : Html → List Occ
  | .text _ => []
  | .void t as _ => if isTag t "input" then [.input as] else []
  | .rawText _ => []
  | .element t as cs _ _ =>
    if isTag t "input" then .input as :: occurrencesList cs
    else if isTag t "select" then [.select as (optionsOfList cs)]
    else if isTag t "textarea" then [.textarea as (textOfList cs)]
    else if isTag t "button" then [.button as]
    else if isTag t "template" then []
    else if isTag t "fieldset" && hasAttr "disabled" as then []
    else occurrencesList cs
  | .seq ns => occurrencesList ns

def occurrencesList : List Html → List Occ
  | [] => []
  | h :: hs => occurrences h ++ occurrencesList hs
end

mutual
/-- **The entry list is the controls' entries, in order.** -/
theorem walk_occurrences (u : Interaction) : ∀ (h : Html), walk u h = (occurrences h).flatMap (Occ.entries u)
  | .text _ => by simp [walk, occurrences]
  | .void t as _ => by
    unfold walk occurrences
    split <;> simp [Occ.entries]
  | .rawText _ => by simp [walk, occurrences]
  | .element t as cs _ _ => by
    unfold walk occurrences
    split
    · simp [Occ.entries, walkList_occurrences u cs]
    split
    · simp [Occ.entries]
    split
    · simp [Occ.entries]
    split
    · simp [Occ.entries]
    split
    · simp
    split
    · simp
    · exact walkList_occurrences u cs
  | .seq ns => by simpa [walk, occurrences] using walkList_occurrences u ns

theorem walkList_occurrences (u : Interaction) : ∀ (hs : List Html),
    walkList u hs = (occurrencesList hs).flatMap (Occ.entries u)
  | [] => rfl
  | h :: hs => by simp [walkList, occurrencesList, walk_occurrences u h, walkList_occurrences u hs]
end

/-! ## Attributes that do not change a submission -/

/-- Attributes a page may put on a control that do not change what it
submits. Not `name`, `type`, `value`, `checked`, `selected`, `disabled`,
`form`, `dirname` or `formaction`: those ARE the submission. -/
def presentationalNames : List String :=
  [ "class", "id", "placeholder", "rows", "cols", "maxlength", "minlength", "min", "max", "step"
  , "pattern", "required", "autocomplete", "autofocus", "inputmode", "spellcheck", "title"
  , "size", "lang" ]

/-- A string or boolean attribute named in `presentationalNames`. -/
def presentational : Attr → Bool
  | .str n _ | .bool n _ => presentationalNames.any fun s => lc n.name == lc s
  | _ => false

/-- A control without its presentational attributes: the part a submission
depends on (`Occ.entries_strip`). -/
def Occ.strip : Occ → Occ
  | .input as => .input (as.filter (!presentational ·))
  | .textarea as t => .textarea (as.filter (!presentational ·)) t
  | .select as os => .select (as.filter (!presentational ·)) os
  | .button as => .button (as.filter (!presentational ·))

/-- Does the control have a non-empty name? A control without one contributes
nothing (`Occ.entries_unnamed`), so a page may hold any number of them — the
unnamed submit button, a search box with no name. -/
def Occ.named (o : Occ) : Bool := match attr? "name" o.attrs with
  | some n => n != ""
  | none => false

/-- The names a submission reads, none of them presentational. -/
def readNames : List String := ["name", "type", "value", "checked", "selected", "disabled", "form"]

theorem readNames_not_presentational : ∀ n ∈ readNames, ∀ s ∈ presentationalNames, lc n ≠ lc s := by
  decide

theorem attr?_strip {n : String} (hn : n ∈ readNames) (as : List Attr) :
    attr? n (as.filter (!presentational ·)) = attr? n as := by
  unfold attr?
  congr 1
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases hp : presentational a = true
    · have hne : (a.present && lc a.name == lc n) = false := by
        cases a with
        | str m v | bool m v =>
          simp only [presentational, List.any_eq_true, beq_iff_eq] at hp
          obtain ⟨s, hs, he⟩ := hp
          have := readNames_not_presentational n hn s hs
          simp only [Html.Attr.name, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          right; rw [he]; exact fun h => this h.symm
        | url m v => simp [presentational] at hp
      simp [hp, hne, ih]
    · simp only [Bool.not_eq_true] at hp
      simp [hp, List.find?_cons, ih]

theorem hasAttr_strip {n : String} (hn : n ∈ readNames) (as : List Attr) :
    hasAttr n (as.filter (!presentational ·)) = hasAttr n as := by
  simp [hasAttr, attr?_strip hn]

/-- **Presentational attributes do not change a submission.** -/
theorem Occ.entries_strip (u : Interaction) (o : Occ) : (o.strip).entries u = o.entries u := by
  have hname : "name" ∈ readNames := by decide
  have htype : "type" ∈ readNames := by decide
  have hval : "value" ∈ readNames := by decide
  have hchk : "checked" ∈ readNames := by decide
  have hdis : "disabled" ∈ readNames := by decide
  have hform : "form" ∈ readNames := by decide
  cases o <;>
    simp only [Occ.strip, Occ.entries, inputEntries, buttonEntries, selectEntries, textareaEntries,
      attr?_strip hname, attr?_strip htype, attr?_strip hval, hasAttr_strip hchk, hasAttr_strip hdis,
      hasAttr_strip hform]

theorem Occ.named_strip (o : Occ) : (o.strip).named = o.named := by
  have hname : "name" ∈ readNames := by decide
  cases o <;> simp [Occ.strip, Occ.named, Occ.attrs, attr?_strip hname]

/-- **An unnamed control contributes nothing.** -/
theorem Occ.entries_unnamed (u : Interaction) (o : Occ) (h : o.named = false) : o.entries u = [] := by
  cases o <;> simp only [Occ.named, Occ.attrs] at h <;>
    simp only [Occ.entries, inputEntries, buttonEntries, selectEntries, textareaEntries] <;>
    split <;> simp_all

/-! ## Content with no controls -/

/-- The elements that are, or hold, something a submission reads. -/
def controlTags : List String := ["input", "select", "textarea", "button", "form", "option", "optgroup"]

mutual
/-- **No form control anywhere in this content** — presentation only. -/
def controlFree : Html → Bool
  | .text _ => true
  | .void t _ _ => !controlTags.any (isTag t ·)
  | .rawText _ => true
  | .element t _ cs _ _ => !controlTags.any (isTag t ·) && controlFreeList cs
  | .seq ns => controlFreeList ns

def controlFreeList : List Html → Bool
  | [] => true
  | h :: hs => controlFree h && controlFreeList hs
end

mutual
theorem walk_controlFree (u : Interaction) : ∀ (h : Html), controlFree h = true → walk u h = []
  | .text _, _ => by simp [walk]
  | .void t _ _, hc => by
    simp only [controlFree, Bool.not_eq_true', List.any_eq_false] at hc
    have : isTag t "input" = false := by
      cases h : isTag t "input"
      · rfl
      · exact absurd h (by simpa using hc "input" (by simp [controlTags]))
    simp [walk, this]
  | .rawText _, _ => by simp [walk]
  | .element t as cs _ _, hc => by
    simp only [controlFree, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
    have hn : ∀ s ∈ controlTags, isTag t s = false := fun s hs => by
      cases h : isTag t s
      · rfl
      · exact absurd h (by simpa using hc.1 s hs)
    have hi := hn "input" (by simp [controlTags])
    have hs := hn "select" (by simp [controlTags])
    have hta := hn "textarea" (by simp [controlTags])
    have hb := hn "button" (by simp [controlTags])
    simp only [walk, hi, hs, hta, hb, Bool.false_eq_true, ite_false]
    split
    · rfl
    · split
      · rfl
      · exact walkList_controlFree u cs hc.2
  | .seq ns, hc => by simpa [walk, controlFree] using walkList_controlFree u ns hc

theorem walkList_controlFree (u : Interaction) : ∀ (hs : List Html), controlFreeList hs = true → walkList u hs = []
  | [], _ => rfl
  | h :: hs, hc => by
    simp only [controlFreeList, Bool.and_eq_true] at hc
    simp [walkList, walk_controlFree u h hc.1, walkList_controlFree u hs hc.2]
end

end Html.Form
