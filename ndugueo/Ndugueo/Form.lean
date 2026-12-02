-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import Html.Form.Core

public section
@[expose] section

/-!
# `Ndugueo.Form` — a route whose input a browser constructs with an HTML form

`FormBody F` is a route input type computed from a VALUE: the form `F`
(`Html.Form.Form`, usually `In.FormFor.toForm` of a record of slots). A route
declared with `In := FormBody F` and `bodyFormat := .form` (or a bodyless
method, for a `GET` form: the query string is the same encoding) is decoded by
`F` itself (`ApiType.fromForm?`):

* what the page cannot have produced — an unknown key, a key twice where the
  control sends one, a value that is not one of a select's options, a missing
  control — is a 400 before the handler runs (`Html.Form.Refusal`);
* what the page produced but does not read (`Html.Form.Outcome.invalid`) reaches
  the handler as `Submitted.invalid`, with what was sent, so the page can be
  shown again with the input kept (`Html.Form.View.again`);
* otherwise the handler gets the value.

The schema and the OpenAPI entry come from the same `F`: one property per
control, named by its wire name, an `enum` for a select, radio group or set of
submit buttons, required where the control always sends one value.

`Html.Form.Theory.decode_page` is what makes this the page's input: what a page
containing `F`'s controls submits decodes, and decodes to what the user
entered; `decode_producible`, that nothing else is accepted.
-/

namespace Ndugueo

open Html.Form
open Rfc8259 (JsonValue)

/-- What the handler of a form route receives. -/
inductive Submitted (ε α : Type) where
  /-- The value, and the entries it was read from. -/
  | ok (a : α) (entries : List (Html.Form.Path × String))
  /-- The page's submission, with field errors: show the page again with
  `View.again entries errs`. -/
  | invalid (errs : List (Html.Form.Path × ε)) (entries : List (Html.Form.Path × String))

/-- **A route input decoded by the form `F`.** -/
structure FormBody {ε α : Type} (F : Form ε α) where
  submitted : Submitted ε α

namespace FormBody
variable {ε α : Type} (F : Form ε α)

/-- **The text of a form refusal's `400`**: the refusal as a sentence
(`Html.Form.Refusal.describe`, pinned word for word in `Html.Form.Spec`), never
its `repr` — until 2026-11-11 the client read
`Html.Form.Refusal.unclaimed [Html.Form.Seg.name { val := "owner_id", ok := _ }]`
. One definition, read at both of `decodePairs`' refusals. -/
def refusalText (r : Html.Form.Refusal) : String :=
  "not a submission of this form: " ++ r.describe

/-- Decode the submitted pairs with `F`. A refusal is the framework's 400. -/
def decodePairs (ps : List (String × String)) : Except FrameworkError (FormBody F) :=
  match parseKeys ps with
  | .error r => .error (.badForm (refusalText r))
  | .ok es =>
    match F.decodeEntries es with
    | .refused r => .error (.badForm (refusalText r))
    | .invalid errs => .ok ⟨.invalid errs es⟩
    | .ok a => .ok ⟨.ok a es⟩

/-- **A key that is not a field name is answered with `refusalText`.** -/
theorem decodePairs_notAKey (ps : List (String × String)) (r : Html.Form.Refusal)
    (h : parseKeys ps = .error r) : decodePairs F ps = .error (.badForm (refusalText r)) := by
  simp [decodePairs, h]

/-- **A submission the form refuses is answered with `refusalText`.** -/
theorem decodePairs_refused (ps : List (String × String)) (es : List (Html.Form.Path × String))
    (r : Html.Form.Refusal) (h : parseKeys ps = .ok es) (hr : F.decodeEntries es = .refused r) :
    decodePairs F ps = .error (.badForm (refusalText r)) := by
  simp [decodePairs, h, hr]

/-- **The wire text of a site's injected `owner_id`, word for word**
(regression theorem): the field named, no Lean syntax. -/
theorem refusalText_owner_id :
    refusalText (Html.Form.Refusal.unclaimed [.name (Ident.ofLit "owner_id")])
      = "not a submission of this form: field 'owner_id' is not part of this form" := by
  decide

/-- **The body a page of `F` sends for `a`**, untouched — what a typed client
or a load test sends (`Html.Form.decode_write`: it decodes to `a`). `none`
where `F` cannot denote `a`. -/
def ofValue (a : α) : Option (FormBody F) :=
  (F.write [] a).map fun es => ⟨.ok a es⟩

/-- The entries a body carries. -/
def entries : FormBody F → List (Html.Form.Path × String)
  | ⟨.ok _ es⟩ | ⟨.invalid _ es⟩ => es

/-- **The value a submission produced**, when every control read it. `none` for
a submission a control refused (`Submitted.invalid`) — a page the handler can
show again with the input kept (`Html.Form.View.again`), which is not a value
the request can be acted on with. -/
def value? : FormBody F → Option α
  | ⟨.ok a _⟩ => some a
  | ⟨.invalid _ _⟩ => none

/-- The schema of one control's value. -/
def kindSchema : Html.Form.Kind → Json.Schema
  | .select os | .submit os => Json.Schema.string (enum := some (os.map (·.value)))
  | .radio os => Json.Schema.string (enum := some (os.map (·.value)))
  | .checkboxes os => Json.Schema.array (Json.Schema.string (enum := some (os.map (·.value))))
  | _ => Json.Schema.string

/-- Does the control always send exactly one value? -/
def kindRequired : Html.Form.Kind → Bool
  | .line | .area | .number | .hidden | .select _ | .submit _ => true
  | _ => false

/-- **The schema `F` publishes**: one property per control. A form with a
deferred part (`rest`) is published open-world (`additionalProperties: true`):
what the part holds is decided by the handler's lookup. -/
def schema : Json.Schema :=
  let cs := F.controls []
  let props := cs.map fun (p, k) => (Html.Form.Path.wire p, kindSchema k)
  let req := (cs.filter (kindRequired ·.2)).map (Html.Form.Path.wire ·.1)
  if F.closed then Json.Schema.object props req else Json.Schema.openObject props req

/-- The pairs a JSON object carries: strings, or arrays of strings. A name
given twice is refused (`json-unique-names`), as every decoder of the stack's
JSON refuses it. -/
def pairsOfJson (j : JsonValue) : Except String (List (String × String)) := do
  let ms ← match j with
    | .obj ms => pure ms
    | _ => throw "a form body as JSON is an object"
  if let some k := Parse.firstRepeated (ms.map (·.1)) then
    throw s!"form field `{k}`: given twice"
  ms.flatMapM fun (k, v) => match v with
    | .str s => pure [(k, s)]
    | .arr vs => vs.mapM fun
        | .str s => pure (k, s)
        | _ => throw s!"form field `{k}`: not a string"
    | _ => throw s!"form field `{k}`: not a string"

/-- The entries grouped by wire name, in first-occurrence order: one value is
a string, several an array of strings — the shape `kindSchema` gives a control
that sends one value and a set of checkboxes. Until the entries went
through `Lean.Json.mkObj`, which kept the LAST of a repeated name, so a set of
checkboxes was written as its last box alone. -/
def groupedJson (es : List (Html.Form.Path × String)) : JsonValue :=
  let keys := es.foldl (fun acc (p, _) =>
    let k := Html.Form.Path.wire p
    if acc.contains k then acc else acc ++ [k]) []
  .obj (keys.map fun k =>
    match (es.filter (Html.Form.Path.wire ·.1 == k)).map (·.2) with
    | [v] => (k, .str v)
    | vs => (k, .arr (vs.map .str)))

/-- **The form decodes the route's input.** Its JSON form (`groupedJson`) is
what a typed client or a load test writes; the schema is `F`'s. A form body is
an input only, so it proves no `Conforms` (`ApiType`, and `Route.outConforms`
for why outputs do). -/
instance : ApiType (FormBody F) where
  encode b := groupedJson (entries F b)
  decode j := match pairsOfJson j with
    | .error e => .error (.here (.other e))
    | .ok ps => match decodePairs F ps with
      | .ok b => .ok b
      | .error _ => .error (.here (.other "not a submission of this form"))
  schema := schema F
  fromForm? := some (decodePairs F)

/-- **Every `FormBody F` is a form** (`FormDecoded`): its decoder is `F`, so a
route whose input is a `FormBody` can declare `bodyFormat := .form`, and one
whose input is anything else cannot. -/
instance : FormDecoded (FormBody F) where
  decodes := rfl

end FormBody

end Ndugueo
