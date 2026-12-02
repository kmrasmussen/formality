-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9396.Envelope
public import Oauth.Extension
public import Oauth.Rfc.Rfc8707
import Rfc8259.ValueRoundTrip

public section
@[expose] section

/-!
# `Rfc9396.Oauth` — `authorization_details` on the OAuth base, with typed entries

The first binding of RFC 9396 to the base's extension slot (D-10a;
`formality-oauth/EXTENSIONS-DESIGN.md` §3). Until 2026-11-29 the base's
`PendingAuthorization` carried `authorizationDetails : Option String` itself and
sent the string verbatim: `[{}]` — an entry with no `type`, which RFC 9396 §2
makes REQUIRED — went out as it was. The name has left the base's keys
(`PendingAuthorization.authorization_details_not_base`), so this package owns it
through `PendingAuthorization.extra` and `Ext.fresh` has nothing to refuse.

## What is typed

`Entry` is one authorization details object, its `type` a field of the type
(§2) and its other members kept as the document had them, in order, with no
second `type` (`rest_no_type`). `Details` is the parameter: a non-empty list of
entries (§2, "a JSON array of objects"; an empty request is not a RAR request)
whose JSON is within the printer's depth bound, so that it **can be written**
(`Details.text` does not lie).

A client does not know the AS's registry, so the entries here are the envelope,
not a registered type's members: what this module owns is §2's *shape*. The AS
side decides `type`s against its `Registry` (`Registry.decodeRequestJson`).

## What is proved

| | |
|---|---|
| `Details.decode_toJson` | decoding what a value writes returns the value |
| `Details.parseText_text` | …through the printed text and the proved JSON parser |
| `typeRequiredSpec` | every accepted document has a `type` in every entry; counter: the old stringly field |
| `parameter_render` | the extension sends exactly one `authorization_details`, the printed text, percent-encoded by the base |
-/

namespace Rfc9396.Oauth

open Jose (JsonValue)

/-! ## One entry: `type` is a field -/

/-- **One authorization details object** (RFC 9396 §2): its `type`, and every
other member in document order. `type` cannot be among the others: it is said
once, here. -/
structure Entry where
  /-- §2: REQUIRED. "Determines the allowable contents of the object." -/
  type : String
  /-- The other members, as the document had them. -/
  rest : List (String × JsonValue)
  rest_no_type : ∀ kv ∈ rest, (kv.1 == "type") = false

/-- The entry as JSON: `type` first, then the other members in order. -/
def Entry.toJson (e : Entry) : JsonValue := .obj (("type", .str e.type) :: e.rest)

/-- **Read one entry.** An object with exactly one `type`, a string. Anything
else is refused as RFC 9396 §5 says (`invalid_authorization_details`): not an
object, no `type`, a `type` that is not a string, a `type` repeated. -/
def Entry.decode : JsonValue → Except RarError Entry
  | .obj fields =>
    match fields.filter (·.1 == "type") with
    | [] => .error .missingType
    | [(_, .str t)] =>
      .ok ⟨t, fields.filter (·.1 != "type"), by
        intro kv hkv; have := (List.mem_filter.mp hkv).2; simpa using this⟩
    | [_] => .error (.badValue "type")
    | _ => .error (.repeatedMember "type")
  | _ => .error .notObject

theorem Entry.decode_toJson (e : Entry) : Entry.decode e.toJson = .ok e := by
  obtain ⟨t, rest, h⟩ := e
  have hf : rest.filter (·.1 == "type") = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
  have hn : rest.filter (·.1 != "type") = rest := List.filter_eq_self.mpr (by simpa using h)
  simp [Entry.decode, Entry.toJson, hf, hn]

/-! ## The parameter: a non-empty list of entries, writable -/

/-- **The `authorization_details` parameter, typed.** Non-empty (§2), and
nested within the printer's bound (`deep`), so its text exists. -/
structure Details where
  entries : List Entry
  nonempty : entries ≠ []
  deep : Rfc8259.JsonValue.depth (.arr (entries.map Entry.toJson)) ≤ Rfc8259.defaultMaxDepth

/-- The parameter as JSON (§2): the array of its entries. -/
def Details.toJson (d : Details) : JsonValue := .arr (d.entries.map Entry.toJson)

/-- **The text sent**: the JSON, printed by the proved printer. -/
def Details.text (d : Details) : String := Rfc8259.JsonValue.printD d.toJson

/-- **Read the parameter** from its JSON: a non-empty array of entries
(`Entry.decode` each; one bad entry refuses all), within the depth bound. -/
def Details.decode : JsonValue → Except RarError Details
  | .arr items =>
    match items.mapM Entry.decode with
    | .error e => .error e
    | .ok entries =>
      if hne : entries = [] then .error .empty
      else if hd : Rfc8259.JsonValue.depth (.arr (entries.map Entry.toJson))
                ≤ Rfc8259.defaultMaxDepth then .ok ⟨entries, hne, hd⟩
      else .error (.badValue "authorization_details")
  | _ => .error .notArray

/-- **Read the parameter** from the text a client was given (a command line, a
configuration file): parsed by the proved JSON parser, then `decode`. -/
def Details.parseText (s : String) : Except RarError Details :=
  match Rfc8259.JsonValue.parse s with
  | .ok v => Details.decode v
  | .error _ => .error .notJson

theorem mapM_decode_toJson : ∀ (es : List Entry),
    (es.map Entry.toJson).mapM Entry.decode = .ok es
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, List.mapM_cons, Entry.decode_toJson, bind, Except.bind]
    rw [mapM_decode_toJson es]; rfl

/-- **The round trip**: reading what a `Details` writes returns it. -/
theorem Details.decode_toJson (d : Details) : Details.decode d.toJson = .ok d := by
  obtain ⟨es, hne, hd⟩ := d
  simp only [Details.toJson, Details.decode, mapM_decode_toJson]
  simp [hne, hd]

/-- **…through the printed text**: `parse (text d)` is `d`'s JSON (the printer's
round trip, `Rfc8259.JsonValue.parse_print`), so `parseText (text d) = d`. -/
theorem Details.parseText_text (d : Details) : Details.parseText d.text = .ok d := by
  have hs := Rfc8259.JsonValue.print_eq_some_printD d.deep
  have hp := Rfc8259.JsonValue.parse_print hs
  simp only [Details.parseText, Details.text, Details.toJson]
  rw [hp]
  exact Details.decode_toJson d

/-! ## Type-required, with teeth -/

/-- RFC 9396 §2 on a document: a non-empty array whose every item is an
object that begins with a `type` string. -/
def TypeRequired (w : JsonValue) : Prop :=
  ∃ items, w = .arr items ∧ items ≠ [] ∧
    ∀ i ∈ items, ∃ t rest, i = .obj (("type", .str t) :: rest)

theorem Details.toJson_typeRequired (d : Details) : TypeRequired d.toJson :=
  ⟨_, rfl, by simpa [Details.toJson] using d.nonempty, by
    intro i hi
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨e.type, e.rest, rfl⟩⟩

/-- A reader of the parameter's document: what it accepted, as JSON. -/
abbrev Acceptor := JsonValue → Except RarError JsonValue

/-- **The old field, as a reader**: `authorizationDetails : Option String`
accepted whatever it was given and sent it. Here: any array, handed back as it
came — the plausible shortcut ("it is the server's job to refuse"). It accepts
`[{}]`. -/
def stringlyAcceptor : Acceptor
  | v@(.arr _) => .ok v
  | _ => .error .notArray

/-- **RFC 9396 §2's `type` is REQUIRED, with teeth**: every document the typed
reader accepts has the shape `TypeRequired`; the stringly field accepts `[{}]`,
which does not. -/
def typeRequiredSpec : Formality.Spec Acceptor where
  prop a := ∀ v w, a v = .ok w → TypeRequired w
  impl v := (Details.decode v).map Details.toJson
  satisfies := by
    intro v w h
    cases hd : Details.decode v with
    | error e => simp [hd, Except.map] at h
    | ok d =>
      simp only [hd, Except.map] at h
      cases h
      exact d.toJson_typeRequired
  counter := stringlyAcceptor
  rejects := by
    intro h
    obtain ⟨items, hw, _, hall⟩ := h (.arr [.obj []]) (.arr [.obj []]) rfl
    cases hw
    obtain ⟨t, rest, he⟩ := hall (.obj []) (by simp)
    cases he

/-! ## The slot -/

/-- The name RFC 9396 §2 gives the parameter, as a name an extension may own. -/
def paramName : _root_.Oauth.ParamName :=
  ⟨"authorization_details", by decide, by decide⟩

/-- **The extension**: one parameter, `authorization_details`, whose value is the
printed text of `d`. The base encodes it (`Ext.render`, the only encoder) and
refuses an endpoint query that names it (`sentNames` includes `owned`). Not a
base name: `PendingAuthorization.authorization_details_not_base`. -/
def parameter (d : Details) : _root_.Oauth.Ext _root_.Oauth.PendingAuthorization.keys where
  owned := [paramName]
  owned_nodup := by simp
  fresh := by decide
  values := [("authorization_details", d.text)]
  values_owned := by simp [paramName]
  values_nodup := by simp

/-- **One parameter, the printed text, encoded by the base.** -/
theorem parameter_render (d : Details) :
    (parameter d).render = [("authorization_details", _root_.Oauth.percentEncode d.text)] := rfl

/-- The parameter names exactly `authorization_details`. -/
theorem parameter_owned (d : Details) :
    (parameter d).owned.map (·.wire) = ["authorization_details"] := rfl

end Rfc9396.Oauth
