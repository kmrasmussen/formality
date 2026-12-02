-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Dsl
public import Html.Form.Path
public import Html.Form.Browser

public section
@[expose] section

/-!
# `Html.Form.Core` — how a browser constructs a route's typed input

## The defect class

A page's `<form>` and the handler it posts to were two independent facts that
merely happened to agree: the page wrote `name_ "max_messages"` under some
condition, the handler's input type required `max_messages`, and nothing
related the two. On 2026-10-22 they stopped agreeing — a consent page rendered
no narrowing field (its registry had nothing to narrow) while the route
required one — and every approval failed with `schema_violation`. It compiled
because nothing could have stopped it.

## A form is how the browser constructs the route's input

A route's input is a Lean structure `In`. A form for it is a value with ONE
SLOT PER FIELD of `In` (`Slot ε τ n`: the field named `n`, of type `τ`), each
holding how the browser produces that field: a typed control
(`Control ε τ`: a text line, a number box, a select over a typed
enumeration, a checkbox, a hidden constant, submit buttons, …), nothing at all
(`absent`, for an `Option` field the page does not offer), one part per element
(`many`, for a list), or a part someone else contributes (a registry's). The
record of slots is a structure too (`Html.Form.Derive`: `derive_form_for In`
writes it from `In`'s declaration), so a missing field is Lean's own "fields
missing" error and a control of the wrong type is a type mismatch — the form
cannot be written incomplete or disagreeing.

The record turns into a `Form ε In` (`FormFor.toForm`), the one value both
sides are functions of:

* the page places each slot's control wherever it likes (`Slot.html`,
  `Slot.choices`): the controls are `Html` values, the markup around them is
  the developer's, and the name, type, options and current value of each
  control come from the slot;
* the route decodes the submission with `decode`, refusing duplicate keys,
  unknown keys and values the control cannot produce.

**The law** (`Html.Form.Theory`): what a page built from the controls submits
— the WHATWG entry list (`Html.Form.Browser.walk`), for any interaction a user
can have with it — decodes; untouched, it decodes back to exactly the value
the controls were filled with (`decode ∘ submit = id`); and nothing is
accepted that such a page could not have sent.

## Conditional and repeated fields are types

A field that is present or not is an `Option` field whose slot is `absent` or
`present`; a repeated one is a `List` field whose slot is `many`. When which
it is depends on a value — the consent form has one narrowing per
`authorization_details` entry, and none for a scope-only request — the INPUT
TYPE is computed from that value, and a slot only exists where the type has a
field. A route
decodes its static part first and the dependent part after its lookup
(`rest`, `Html.Form.Theory.decode_plug`).

## Names

A control's `name` is `Path.wire` of its path: the field names from the input
type, joined by `.`, an index for a repeated part (`narrowing.0.maxMessages`).
Paths are structured and must be non-empty and prefix-free (`Form.wf`).
-/

namespace Html.Form

open Html Html.H

/-! ## Controls -/

/-- One choice of a select, radio group, checkbox group or set of submit
buttons: the value it submits and the label the user reads. -/
structure Opt where
  value : String
  label : String
  deriving DecidableEq, Repr

/-- **What kind of control it is, as the browser sees it** — the untyped half;
`Control ε τ` adds the type. -/
inductive Kind where
  /-- `<input type=text>`: one line. -/
  | line
  /-- `<textarea>`. -/
  | area
  /-- `<input type=number>`. -/
  | number
  /-- `<input type=hidden>`: carried, not edited. -/
  | hidden
  /-- `<select>`: exactly one of the options. -/
  | select (opts : List Opt)
  /-- Radio buttons: at most one of the options. -/
  | radio (opts : List Opt)
  /-- One checkbox: its value, or nothing. -/
  | checkbox (value : String)
  /-- Checkboxes: any of the options. -/
  | checkboxes (opts : List Opt)
  /-- Submit buttons: the one that was activated. -/
  | submit (opts : List Opt)
  deriving DecidableEq, Repr

/-- No line break (what a text line can hold). -/
def noNewline (s : String) : Bool := s.toList.all fun c => c != '\n' && c != '\r'

/-- **What a control can submit** under its name, whatever the user does —
for a checkbox group, in the order of its options (`Kind.canon` puts
submitted values in that order first). The decoder refuses anything else
(`Refusal.inadmissible`): the converse half of the law. -/
def Kind.admits : Kind → List String → Bool
  | .line, [v] => noNewline v
  | .area, [_] => true
  | .number, [v] => v == "" || validFloat v
  | .hidden, [_] => true
  | .select os, [v] => os.any (·.value == v)
  | .radio _, [] => true
  | .radio os, [v] => os.any (·.value == v)
  | .checkbox _, [] => true
  | .checkbox w, [v] => v == w
  | .checkboxes os, vs => vs.isSublist (os.map (·.value))
  | .submit os, [v] => os.any (·.value == v)
  | _, _ => false

/-- The submitted values of a control in its own order: a checkbox group's in
the order of its options (a page may lay the boxes out in any order, and the
browser sends them in the page's); every other control submits at most one. -/
def Kind.canon : Kind → List String → List String
  | .checkboxes os, vs => (os.map (·.value)).filter vs.contains
  | _, vs => vs

/-- A control's own well-formedness: options with distinct values, and a
select or set of submit buttons that has at least one. -/
def Kind.wf : Kind → Bool
  | .select os | .submit os => !os.isEmpty && decide (os.map (·.value)).Nodup
  | .radio os | .checkboxes os => decide (os.map (·.value)).Nodup
  | _ => true

/-- **What a control submits** under name `w`, holding `cur` as rendered,
after the user's interaction `u` — the control's part of `walk`, stated
without HTML (`Html.Form.Theory.entries_elements`). -/
def Kind.emit (u : Interaction) (w : String) (cur : List String) : Kind → List String
  | .line => [stripNewlines ((u.typed w).getD (cur.head?.getD ""))]
  | .area => [(u.typed w).getD (cur.head?.getD "")]
  | .number => [sanitizeNumber ((u.typed w).getD (cur.head?.getD ""))]
  | .hidden => [cur.head?.getD ""]
  | .select os => pickOption (u.chosen w) (os.map fun o => (o.value, some o.value == cur.head?))
  | .radio os => os.filterMap fun o =>
      if checkedNow u true w o.value (some o.value == cur.head?) then some o.value else none
  | .checkbox v => if checkedNow u false w v (cur.contains v) then [v] else []
  | .checkboxes os => os.filterMap fun o =>
      if checkedNow u false w o.value (cur.contains o.value) then some o.value else none
  | .submit os => os.filterMap fun o => if u.submitter == some (w, o.value) then some o.value else none

/-- One option's element of a radio group, checkbox group or set of submit
buttons. -/
def Kind.choiceHtml (w : String) (cur : List String) (xs : List Attr) (o : Opt) : Kind → Html
  | .radio _ => H.input ([type_ "radio", name_ w, value_ o.value, flag "checked" (some o.value == cur.head?)] ++ xs)
  | .checkboxes _ => H.input ([type_ "checkbox", name_ w, value_ o.value, flag "checked" (cur.contains o.value)] ++ xs)
  | .submit _ => H.button ([type_ "submit", name_ w, value_ o.value] ++ xs) [txt o.label]
  | _ => .seq []

/-- The options a control lays out one by one. -/
def Kind.choiceOpts : Kind → List Opt
  | .radio os | .checkboxes os | .submit os => os
  | _ => []

/-- **A control's element(s)**, bare: no label, no wrapper — that is the
page's. A textarea's content is prefixed with a newline, which the HTML parser
drops (`stripLeadingLF`), so content that itself starts with one survives. -/
def Kind.elements (w : String) (cur : List String) (xs : List Attr) : Kind → List Html
  | .line => [H.input ([type_ "text", name_ w, value_ (cur.head?.getD "")] ++ xs)]
  | .area => [H.textarea ([name_ w] ++ xs) ("\n" ++ cur.head?.getD "")]
  | .number => [H.input ([type_ "number", name_ w, value_ (cur.head?.getD "")] ++ xs)]
  | .hidden => [H.input ([type_ "hidden", name_ w, value_ (cur.head?.getD "")] ++ xs)]
  | .select os => [H.select ([name_ w] ++ xs) (os.map fun o =>
      H.option [value_ o.value, flag "selected" (some o.value == cur.head?)] [txt o.label])]
  | .checkbox v => [H.input ([type_ "checkbox", name_ w, value_ v, flag "checked" (cur.contains v)] ++ xs)]
  | .radio os => os.map fun o => (Kind.radio os).choiceHtml w cur xs o
  | .checkboxes os => os.map fun o => (Kind.checkboxes os).choiceHtml w cur xs o
  | .submit os => os.map fun o => (Kind.submit os).choiceHtml w cur xs o

/-! ## Typed controls -/

/-- **A typed control**: a kind of control, and how what it submits becomes a
`τ`.

`read` is called only on what the control admits, so it never handles a shape
the browser cannot produce; it fails only for a user's input it cannot accept
(`ε`, shown beside the control when the page is shown again). `toValues`
writes a value into the control; `read_toValues` says it is read back
unchanged — the per-control half of `decode ∘ submit = id`. -/
structure Control (ε τ : Type) where
  kind : Kind
  read : (vs : List String) → kind.admits vs = true → Except ε τ
  toValues : τ → List String
  toValues_admits : ∀ a, kind.admits (toValues a) = true
  /-- What the control submits for a value is already in its own order. -/
  toValues_canon : ∀ a, kind.canon (toValues a) = toValues a
  read_toValues : ∀ a, read (toValues a) (toValues_admits a) = .ok a

/-- A form's current contents, by path: what each control holds when the page
is rendered — a prefill, or what the user sent last time. -/
abbrev Raw := Path → List String

/-- Nothing filled in. -/
def Raw.empty : Raw := fun _ => []

/-- **What a page is rendered from**: the contents, and the field errors to
show. -/
structure View (ε : Type) where
  raw : Raw := Raw.empty
  errs : List (Path × ε) := []

/-! ## Forms -/

/-- **A form**: how the browser constructs an `α`, as controls at paths. No
layout. -/
inductive Form (ε : Type) : Type → Type 1 where
  /-- A control, at the current path. -/
  | here {τ : Type} (c : Control ε τ) : Form ε τ
  /-- No controls: a `Unit`. -/
  | unit : Form ε Unit
  /-- No controls: the empty list (the end of a repeated group). -/
  | nil {α : Type} : Form ε (List α)
  | pair {α β : Type} (x : Form ε α) (y : Form ε β) : Form ε (α × β)
  /-- `x`, seen as a `β`: `to` builds the `β`, `of` takes a `β` apart where
  `x` can denote it (a structure's projections; `none` for a list of another
  length). -/
  | conv {α β : Type} (to : α → β) (of : β → Option α) (law : ∀ a b, of b = some a → to a = b)
      (x : Form ε α) : Form ε β
  /-- `x`'s controls under one more segment. -/
  | scope {α : Type} (s : Seg) (x : Form ε α) : Form ε α
  /-- An `Option` field the page does not offer. -/
  | absent {α : Type} : Form ε (Option α)
  /-- An `Option` field the page offers. -/
  | present {α : Type} (x : Form ε α) : Form ε (Option α)
  /-- Every entry under the current path, undecoded: a part whose shape the
  handler learns only after a lookup (`Html.Form.Theory.decode_plug`). -/
  | rest : Form ε (List (Path × String))

namespace Form
variable {ε : Type}

/-- A control named `k`. -/
def field {τ : Type} (k : Ident) (c : Control ε τ) : Form ε τ := scope (.name k) (here c)

/-- A part that is offered or not, decided when the page is built. -/
def opt {α : Type} : Option (Form ε α) → Form ε (Option α)
  | none => absent
  | some x => present x

/-- Cons and uncons, for a repeated group. -/
def consTo {α : Type} (p : α × List α) : List α := p.1 :: p.2
def consOf {α : Type} : List α → Option (α × List α)
  | [] => none
  | a :: as => some (a, as)

theorem cons_law {α : Type} (a : α × List α) (b : List α) (h : consOf b = some a) : consTo a = b := by
  cases b with
  | nil => cases h
  | cons x xs => cases h; rfl

/-- Parts `i, i+1, …`, each under its index. -/
def manyFrom {α : Type} : Nat → List (Form ε α) → Form ε (List α)
  | _, [] => nil
  | i, x :: xs => conv consTo consOf cons_law (pair (scope (.index i) x) (manyFrom (i + 1) xs))

/-- **A repeated group**: one part per element, part `i` under index `i`. The
parts may differ (one per `authorization_details` entry, each of its own
registry type). -/
def many {α : Type} (xs : List (Form ε α)) : Form ε (List α) := manyFrom 0 xs

/-- What the form claims: each control's path, and each `rest` part's prefix. -/
structure Claim where
  path : Path
  isPrefix : Bool
  deriving DecidableEq, Repr

/-- Does this claim cover a submitted path? -/
def Claim.owns (c : Claim) (q : Path) : Bool := if c.isPrefix then c.path.isPrefixOf q else c.path == q

def claims {α : Type} : Path → Form ε α → List Claim
  | pre, .here _ => [⟨pre, false⟩]
  | pre, .pair x y => claims pre x ++ claims pre y
  | pre, .conv _ _ _ x | pre, .present x => claims pre x
  | pre, .scope s x => claims (pre ++ [s]) x
  | pre, .rest => [⟨pre, true⟩]
  | _, .unit | _, .nil | _, .absent => []

/-- Each control's path and kind, in the form's order. -/
def controls {α : Type} : Path → Form ε α → List (Path × Kind)
  | pre, .here c => [(pre, c.kind)]
  | pre, .pair x y => controls pre x ++ controls pre y
  | pre, .conv _ _ _ x | pre, .present x => controls pre x
  | pre, .scope s x => controls (pre ++ [s]) x
  | _, _ => []

/-- Is this a set of submit buttons? -/
def isSubmit : Kind → Bool
  | .submit _ => true
  | _ => false

/-- **A well-formed form**: every claimed path non-empty, none a prefix of
another (so no two controls share a name, and no control sits inside a `rest`
part), every control well formed, at most one set of submit buttons (a
submission has one submitter). -/
def wf {α : Type} (F : Form ε α) : Bool :=
  (F.claims []).all (!·.path.isEmpty)
    && decide (((F.claims []).map (·.path)).Pairwise fun a b => a.isPrefixOf b = false ∧ b.isPrefixOf a = false)
    && (F.controls []).all (·.2.wf)
    && decide (((F.controls []).filter (isSubmit ·.2)).length ≤ 1)

/-- Has no `rest` part: the whole shape is known. A page is of such a form. -/
def closed {α : Type} : Form ε α → Bool
  | .rest => false
  | .pair x y => x.closed && y.closed
  | .conv _ _ _ x | .present x | .scope _ x => x.closed
  | _ => true

/-- **What the controls submit for a value** — the entries of a page filled
with `a` and sent untouched; `none` where the form cannot denote `a` (an
`absent` part for `some`, a list of another length). -/
def write {α : Type} : Path → Form ε α → α → Option (List (Path × String))
  | pre, .here c, a => some ((c.toValues a).map (pre, ·))
  | _, .unit, _ => some []
  | _, .nil, l => if l.isEmpty then some [] else none
  | pre, .pair x y, (a, b) => do
    let ea ← write pre x a
    let eb ← write pre y b
    pure (ea ++ eb)
  | pre, .conv _ of _ x, b => (of b).bind (write pre x)
  | pre, .scope s x, a => write (pre ++ [s]) x a
  | _, .absent, none => some []
  | _, .absent, some _ => none
  | pre, .present x, some a => write pre x a
  | _, .present _, none => none
  | _, .rest, _ => none

/-- **The view of a page filled with `a`**: each control holding what it
submits for its part of `a`. -/
def fill {α : Type} (F : Form ε α) (a : α) : Option (View ε) :=
  (F.write [] a).map fun es => { raw := fun p => (es.filter (·.1 == p)).map (·.2) }

/-! ## What a page sends, stated without HTML -/

/-- **The entries a page of this form produces** under interaction `u`, in
the form's order, keyed by path. -/
def emits {α : Type} (raw : Raw) (u : Interaction) : Path → Form ε α → List (Path × String)
  | pre, .here c => (c.kind.emit u (Path.wire pre) (raw pre)).map (pre, ·)
  | pre, .pair x y => emits raw u pre x ++ emits raw u pre y
  | pre, .conv _ _ _ x | pre, .present x => emits raw u pre x
  | pre, .scope s x => emits raw u (pre ++ [s]) x
  | _, _ => []

/-- The submit controls: where the submitter must come from. -/
def submitFields {α : Type} (F : Form ε α) : List (Path × List Opt) :=
  (F.controls []).filterMap fun (p, c) => match c with
    | .submit os => some (p, os)
    | _ => none

/-- **The submission was activated by one of the form's submit buttons** — by
a click, or by implicit submission, which activates the first. A form without
submit controls is sent by an unnamed button the page writes, and any
interaction does. -/
def Activates {α : Type} (F : Form ε α) (u : Interaction) : Prop :=
  ∀ p os, (p, os) ∈ F.submitFields → ∃ o ∈ os, u.submitter = some (Path.wire p, o.value)

/-! ## Placing controls in a page -/

/-- The elements of every control under `pre` whose path starts with `pre ++ q`,
holding the view's contents, with the page's attributes `xs`. -/
def elementsAt {α : Type} (F : Form ε α) (v : View ε) (pre q : Path) (xs : List Attr) : List Html :=
  (F.controls pre).flatMap fun (p, k) =>
    if (pre ++ q).isPrefixOf p then k.elements (Path.wire p) (v.raw p) xs else []

/-- **The controls of a part placed at `pre`** whose paths start with
`pre ++ q` — for a page laying out a part someone else contributed (a
registry's narrowing, one entry of a repeated group at `q = [.index i]`). -/
def html {α : Type} (F : Form ε α) (v : View ε) (pre : Path) (q : Path := []) (xs : List Attr := []) : Html :=
  .seq (F.elementsAt v pre q xs)

/-- **The controls a page of this form contains**, as `walk` sees them,
without presentational attributes. -/
def expected {α : Type} (F : Form ε α) (v : View ε) : List Occ :=
  (F.controls []).flatMap fun (p, k) =>
    ((k.elements (Path.wire p) (v.raw p) []).flatMap occurrences).map Occ.strip

/-- **The page contains exactly the form's controls** — each once, none
unknown, none altered but for presentational attributes — in any order, in
any markup. Unnamed controls (an unnamed submit button) contribute nothing and
are not counted. This is the bridge from the form to a page laid out by hand:
the law is stated for every page that has it. -/
def Conforms {α : Type} (F : Form ε α) (v : View ε) (h : Html) : Bool :=
  (((occurrences h).filter Occ.named).map Occ.strip).isPerm (F.expected v)

end Form

/-! ## Slots: one per field of the input type -/

/-- **How the browser constructs the field `n` of type `τ`** — one slot of a
form for an input structure. `n` is in the TYPE, so a slot knows its name and
a record of slots is checked field by field by Lean. -/
structure Slot (ε τ : Type) (n : Ident) where
  form : Form ε τ

namespace Slot
variable {ε τ : Type} {n : Ident}

/-- The slot's path: its field's name (under `pre`). A slot with one control
has that control here; an error a handler finds in the field is reported at it. -/
def path (_ : Slot ε τ n) (pre : Path := []) : Path := pre ++ [.name n]

/-- The slot as a part of the input's form: under its name. -/
def part (s : Slot ε τ n) : Form ε τ := .scope (.name n) s.form

/-- A slot with one control. -/
def control (c : Control ε τ) : Slot ε τ n := ⟨.here c⟩

/-- **The slot's control(s), to place in a page**: holding the view's
contents, with the page's (presentational) attributes. `pre` is where the
input sits in a larger form (`[]` at the top). -/
def html (s : Slot ε τ n) (v : View ε) (xs : List Attr := []) (pre : Path := []) : Html :=
  .seq (s.part.elementsAt v pre [] xs)

/-- The controls of part `q` of the slot (`[.index i]` for part `i` of a
repeated field). -/
def htmlAt (s : Slot ε τ n) (v : View ε) (q : Path) (xs : List Attr := []) (pre : Path := []) : Html :=
  .seq (s.part.elementsAt v pre (Seg.name n :: q) xs)

/-- For a slot that is one radio group, checkbox group or set of submit
buttons: each option with its element, to place one by one. -/
def choices (s : Slot ε τ n) (v : View ε) (pre : Path := []) : List (Opt × (List Attr → Html)) :=
  (s.part.controls pre).flatMap fun (p, k) =>
    k.choiceOpts.map fun o => (o, fun xs => k.choiceHtml (Path.wire p) (v.raw p) xs o)

/-- **The element for one value of a slot that is a radio group, checkbox
group or set of submit buttons**, with the page's attributes and — for a
submit button — the page's own content (a button's content is not part of
what it submits). `.seq []` for a value that is not one of the options. -/
def choiceOf (s : Slot ε τ n) (v : View ε) (a : τ) (xs : List Attr := []) (content : Option (List Html) := none)
    (pre : Path := []) : Html :=
  match s.form with
  | .here c =>
    let p := pre ++ [Seg.name n]
    match (c.toValues a).head?.bind (fun w => c.kind.choiceOpts.find? (·.value == w)) with
    | some o =>
      match c.kind, content with
      | .submit _, some cs => H.button ([type_ "submit", name_ (Path.wire p), value_ o.value] ++ xs) cs
      | k, _ => k.choiceHtml (Path.wire p) (v.raw p) xs o
    | none => .seq []
  | _ => .seq []

/-- **Fill the slot with a value**: the view, with the slot's controls holding
what they send for `a` (`Form.write`). -/
def fill (s : Slot ε τ n) (v : View ε) (a : τ) (pre : Path := []) : View ε :=
  match s.part.write pre a with
  | some es => { v with raw := fun p => if es.any (·.1 == p) then (es.filter (·.1 == p)).map (·.2) else v.raw p }
  | none => v

/-- The errors to show beside the slot's control(s). -/
def errors (s : Slot ε τ n) (v : View ε) (pre : Path := []) : List ε :=
  let _ := s
  (v.errs.filter fun e => (pre ++ [Seg.name n]).isPrefixOf e.1).map (·.2)

end Slot

/-! ## Decoding -/

/-- Why a submission is not one the form's page could have produced. -/
inductive Refusal where
  /-- A key that is not a path's canonical spelling. -/
  | notAKey (key : String)
  /-- A path the form does not have. -/
  | unclaimed (p : Path)
  /-- Values a control cannot submit: missing, repeated, not an option, a
  newline in a text line. -/
  | inadmissible (p : Path)
  deriving DecidableEq, Repr

/-- **The refusal as a sentence, for the client** — the text a framework puts
in its `400`. Stable and human-readable: it
names the field by its one spelling (`Path.wire`) and is never a `Repr` of the
type, which is an internal representation that changes with any refactor
(until 2026-11-11 the wire carried
`Html.Form.Refusal.unclaimed [Html.Form.Seg.name { val := "owner_id", ok := _ }]`).
Pinned word for word by `describe_owner_id` and its neighbours in
`Html.Form.Spec`.

Nothing of the request's own bytes reaches it but a parsed path's canonical
spelling — `[a-z][A-Za-z0-9_]*` and digits, joined by `.`
(`Refusal.describe_chars`). A key that is NOT a field name is therefore not
echoed: it is whatever the client sent, and a refusal text is no place for it
(`describeSpec`'s counter is the version that echoes it). -/
def Refusal.describe : Refusal → String
  | .notAKey _ => "a key that is not a field name"
  | .unclaimed p => "field '" ++ p.wire ++ "' is not part of this form"
  | .inadmissible p =>
    "field '" ++ p.wire ++ "' is missing, repeated, or has a value its control cannot send"

/-- **What decoding a submission gives.** -/
inductive Outcome (ε α : Type) where
  /-- Not something the form's page can produce (`Html.Form.Theory`): a
  request from somewhere else. The framework answers 400. -/
  | refused (r : Refusal)
  /-- The page's submission, but some controls do not read (`Control.read`):
  the page is shown again with the input kept (`View.again`). -/
  | invalid (errs : List (Path × ε))
  /-- The value. -/
  | ok (a : α)

namespace Outcome
variable {ε α β : Type}

def map (f : α → β) : Outcome ε α → Outcome ε β
  | .refused r => .refused r
  | .invalid e => .invalid e
  | .ok a => .ok (f a)

/-- Both parts: a refusal wins; otherwise every field error is reported. -/
def both : Outcome ε α → Outcome ε β → Outcome ε (α × β)
  | .refused r, _ => .refused r
  | _, .refused r => .refused r
  | .invalid e, .invalid e' => .invalid (e ++ e')
  | .invalid e, .ok _ => .invalid e
  | .ok _, .invalid e => .invalid e
  | .ok a, .ok b => .ok (a, b)

/-- Was it refused? -/
def isRefused : Outcome ε α → Bool
  | .refused _ => true
  | _ => false

end Outcome

/-- The values submitted at one path, in order. -/
def valuesAt (es : List (Path × String)) (p : Path) : List String := (es.filter (·.1 == p)).map (·.2)

/-- The entries under `pfx` (full paths kept, so a second stage reports
errors and refusals at the paths the page used). -/
def under (pfx : Path) (es : List (Path × String)) : List (Path × String) :=
  es.filter fun e => pfx.isPrefixOf e.1

/-- What one control reads from the values submitted under its path: put in
the control's order, checked against what the control can submit, read. -/
def Control.readAt {ε τ : Type} (c : Control ε τ) (p : Path) (vs : List String) : Outcome ε τ :=
  let cv := c.kind.canon vs
  if h : c.kind.admits cv = true ∧ vs.isPerm cv = true then
    match c.read cv h.1 with
    | .ok a => .ok a
    | .error e => .invalid [(p, e)]
  else .refused (.inadmissible p)

namespace Form
variable {ε : Type}

/-- **Read a form** from what was submitted at each path (`look`) and the
entries (for `rest` parts). -/
def read {α : Type} (look : Path → List String) (es : List (Path × String)) : Path → Form ε α → Outcome ε α
  | pre, .here c => c.readAt pre (look pre)
  | _, .unit => .ok ()
  | _, .nil => .ok []
  | pre, .pair x y => (read look es pre x).both (read look es pre y)
  | pre, .conv to _ _ x => (read look es pre x).map to
  | pre, .scope s x => read look es (pre ++ [s]) x
  | _, .absent => .ok none
  | pre, .present x => (read look es pre x).map some
  | pre, .rest => .ok (under pre es)

/-- Decode path-keyed entries for a form placed at `pre`: every path must be
claimed, then each control reads its values. -/
def decodeAt {α : Type} (pre : Path) (F : Form ε α) (es : List (Path × String)) : Outcome ε α :=
  match es.find? (fun e => !(F.claims pre).any (·.owns e.1)) with
  | some e => .refused (.unclaimed e.1)
  | none => F.read (valuesAt es) es pre

/-- **A form with a part decided later**: `S`, and every entry under `k`
undecoded. The route decodes this; the handler decodes the part with
`decodeAt [.name k]` once it has looked up what decides its shape. -/
def withPart {α : Type} (S : Form ε α) (k : Ident) : Form ε (α × List (Path × String)) :=
  .pair S (.scope (.name k) .rest)

/-- **The page's form**: `S`, and the part `G` under `k`. `decode_plug`: the
route's two stages decode exactly what this does. -/
def plug {α β : Type} (S : Form ε α) (k : Ident) (G : Form ε β) : Form ε (α × β) :=
  .pair S (.scope (.name k) G)

/-- Decode path-keyed entries: every path must be claimed, then each control
reads its values. -/
def decodeEntries {α : Type} (F : Form ε α) (es : List (Path × String)) : Outcome ε α :=
  F.decodeAt [] es

end Form

/-- Read submitted keys back to paths; a key that is not a canonical,
non-empty path is refused. -/
def parseKeys (es : List (String × String)) : Except Refusal (List (Path × String)) :=
  es.mapM fun (k, v) => match Path.parse? k with
    | some (s :: p) => .ok (s :: p, v)
    | _ => .error (.notAKey k)

/-- **Decode a submission** — the `(name, value)` pairs of an
`application/x-www-form-urlencoded` body or a query string, percent-decoded,
in order, duplicates kept (and refused where a control submits one value). -/
def decode {ε α : Type} (F : Form ε α) (es : List (String × String)) : Outcome ε α :=
  match parseKeys es with
  | .error r => .refused r
  | .ok ps => F.decodeEntries ps

/-- **The view to show a page again** after `invalid`: what the user sent, and
the errors beside their controls. -/
def View.again {ε : Type} (es : List (Path × String)) (errs : List (Path × ε)) : View ε :=
  { raw := valuesAt es, errs }

end Html.Form
