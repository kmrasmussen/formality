-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# Metadata members — "claims with zero elements MUST be omitted", once

RFC 8414 §3.2: "Claims with zero elements MUST be omitted from the response."
RFC 9728 §3.2: "Parameters with zero values MUST be omitted from the response."
(OpenID Connect Discovery 1.0 §4.2 has RFC 8414's sentence word for word.)

A publisher in this tree does not write a metadata document as JSON. It writes
the **table** of its members — wire name, kind, the record field — and
`document` turns the table into the object. The kinds are what the documents
have:

| `Member` | published when | as |
|---|---|---|
| `str n v` | always | `"n": "v"` |
| `flag n b` | always | `"n": b` |
| `opt n v` | `v = some s` | `"n": "s"` |
| `strs n l` | `l ≠ []` | `"n": [...]` |

So the empty array has **no inhabitant** in a document built here: the only
way to publish an array is `strs`, and `Member.emit` omits it when empty
(`emit_ne_emptyArray`). Before 2026-11-07 both renderers wrote their array
members as JSON directly, each remembering (or not) to test for empty: three
of eight array members in RFC 8414's renderer and one of four in RFC 9728's
did, and `"authorization_details_types_supported":[]` went live on both
published documents.

## What a reader of the document sees

`Faithful members render` is the statement a renderer is held to: for every
record and every key, what a reader's `lookup` finds in `render a` is exactly
`published (members a)` — the present members' values, and nothing else.
`document_faithful` proves it of `document` for **every** table: the
document's members are the table's emissions, in the table's order, so a
first-wins reader and `List.lookup` read one list. (Until 2026-11-11 the
document was a `Lean.Json.mkObj`, a tree, and the statement went through
formality-parse's `MkObj` lemmas and needed the wire names distinct; over a
member list it needs nothing. Each publisher still `decide`s its names
distinct and sorted — the wire order, below.) `Faithful.omitsEmpty` derives
§3.2 from it, for any renderer.

## The wire order is the table's

`document` writes the members in the order the table lists them, and every
publisher's table lists them **sorted by name** — the order `Lean.Json.mkObj`
wrote them in until 2026-11-11, when the documents were trees. So the bytes
served did not change when the value did (`Oauth.LeanJsonBytes`, where it is
proved against the old renderer). A table out of order would still be a
faithful document, and a different byte string on a live endpoint; each
publisher's `names_sorted` refuses it.

TheoDD-comment-required: made unrepresentable — the bug (an empty array member
published) has no inhabitant among `document`'s outputs, and each
renderer's `Faithful` is a `Formality.Spec` whose counter is the renderer as it
stood (`Oauth.asMetadataSpec`, `Oauth.resourceMetadataSpec`).

## What this does not cover

* A string member is published whatever the string, `""` included. RFC 8414
  says "zero elements" — arrays; RFC 9728 says "zero values", and its only
  multi-valued parameters are arrays, so that is read as the same rule. An
  empty issuer or endpoint is a configuration error that a type should refuse
  (RFC 8414 M3, the https identifier type), not something to omit silently.
* A REQUIRED array (`response_types_supported`) is omitted when the record's
  list is empty — which is then a missing REQUIRED member. The record's
  `List String` admits it; only the publisher's own value (an authorization server's published document:
  `["code"]`, by `rfl`) rules it out. The reader now refuses a document without
  the member (`Oauth.AsMetadata.ofLookup_refuses_absent`).
-/

namespace Oauth.Metadata

open Jose (JsonValue)

/-- One member of a metadata document, as the publishing record supplies it. -/
inductive Member where
  /-- Always published: an identifier or endpoint. -/
  | str (name : String) (value : String)
  /-- Always published: a boolean capability. -/
  | flag (name : String) (value : Bool)
  /-- Published when there is a value. -/
  | opt (name : String) (value : Option String)
  /-- Published when non-empty (RFC 8414 / RFC 9728 §3.2). -/
  | strs (name : String) (values : List String)
  deriving Repr, DecidableEq

/-- The member's wire name. -/
def Member.name : Member → String
  | .str n _ | .flag n _ | .opt n _ | .strs n _ => n

/-- A JSON array of strings. -/
def strArray (l : List String) : JsonValue := .arr (l.map .str)

/-- **The member as it is published, or `none` for omitted.** The one place an
array member's emptiness is tested. -/
def Member.emit : Member → Option (String × JsonValue)
  | .str n v => some (n, .str v)
  | .flag n b => some (n, .bool b)
  | .opt n v => v.map fun s => (n, .str s)
  | .strs _ [] => none
  | .strs n (x :: xs) => some (n, strArray (x :: xs))

/-- **The document**: the object of the members that are published, in the
table's order. -/
def document (ms : List Member) : JsonValue := .obj (ms.filterMap Member.emit)

/-- What a reader of `document ms` finds at `k`: the published value, if any. -/
def published (ms : List Member) (k : String) : Option JsonValue :=
  (ms.filterMap Member.emit).lookup k

/-- RFC 8414 / RFC 9728 §3.2, over the served object: no member a reader can
find is an empty array. -/
def OmitsEmpty (j : JsonValue) : Prop :=
  ∀ k v, j.lookup k = some v → v ≠ .arr []

/-- **A renderer publishes exactly its members' table**: for every record and
every key, the reader finds exactly `published (members a) k`. -/
def Faithful {α : Type} (members : α → List Member) (render : α → JsonValue) : Prop :=
  ∀ a k, (render a).lookup k = published (members a) k

/-- The wire names in strictly increasing order — the order `document`
writes them in, and the order `Lean.Json.mkObj` wrote them in until 2026-11-11.
Decidable; each publisher `decide`s it of its table. -/
def Sorted (names : List String) : Prop :=
  names.Pairwise (fun a b => compare a b = .lt)

instance (names : List String) : Decidable (Sorted names) :=
  inferInstanceAs (Decidable (names.Pairwise _))

/-! ## The member, one at a time -/

theorem Member.emit_name {m : Member} {k : String} {v : JsonValue} (h : m.emit = some (k, v)) :
    k = m.name := by
  cases m with
  | str n s => cases h; rfl
  | flag n b => cases h; rfl
  | opt n o => cases o <;> simp [Member.emit] at h; exact h.1.symm
  | strs n l => cases l <;> simp [Member.emit] at h; exact h.1.symm

/-- **No member is published as an empty array** — the defect has no inhabitant. -/
theorem Member.emit_ne_emptyArray {m : Member} {k : String} {v : JsonValue}
    (h : m.emit = some (k, v)) : v ≠ .arr [] := by
  cases m with
  | str n s => cases h; simp
  | flag n b => cases h; simp
  | opt n o => cases o <;> simp [Member.emit] at h; rw [← h.2]; simp
  | strs n l =>
    cases l with
    | nil => cases h
    | cons x xs =>
      simp only [Member.emit, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp [strArray]

/-- An array member is published exactly when it is non-empty, with its values. -/
theorem Member.emit_strs (n : String) (l : List String) :
    (Member.strs n l).emit = if l = [] then none else some (n, strArray l) := by
  cases l <;> rfl

theorem Member.emit_opt (n : String) (o : Option String) :
    (Member.opt n o).emit = o.map fun s => (n, .str s) := rfl

/-! ## The document -/

private theorem keys_sublist (ms : List Member) :
    List.Sublist ((ms.filterMap Member.emit).map Prod.fst) (ms.map Member.name) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.filterMap_cons, List.map_cons]
    cases e : m.emit with
    | none => exact ih.cons _
    | some kv =>
      obtain ⟨k, v⟩ := kv
      rw [List.map_cons, Member.emit_name e]
      exact ih.cons_cons _

private theorem keys_nodup {ms : List Member} (hd : (ms.map Member.name).Nodup) :
    ((ms.filterMap Member.emit).map Prod.fst).Nodup :=
  hd.sublist (keys_sublist ms)

/-- **The published names keep the table's order** — so a sorted table
publishes a sorted document, whatever it omits. -/
theorem document_sorted {ms : List Member} (hs : Sorted (ms.map Member.name)) :
    Sorted ((ms.filterMap Member.emit).map Prod.fst) :=
  hs.sublist (keys_sublist ms)

private theorem lookup_of_mem {l : List (String × JsonValue)} {k : String} {v : JsonValue}
    (hd : (l.map Prod.fst).Nodup) (h : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases h
  | cons kv l ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp h with e | h
    · cases e; simp [List.lookup]
    · have hk : (k == k') = false := by
        simpa using fun e : k = k' => hd.1 (e ▸ List.mem_map.mpr ⟨(k, v), h, rfl⟩)
      simp [List.lookup, hk, ih hd.2 h]

private theorem lookup_none {l : List (String × JsonValue)} {k : String}
    (h : k ∉ l.map Prod.fst) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == k') = false := by simpa using h.1
    simp [List.lookup, this, ih h.2]

/-- JOSE's first-wins reader is `List.lookup` on the member list (through
`Jose.JsonValue.lookup`'s laws: its body is hidden). -/
theorem lookup_obj_eq (k : String) :
    ∀ l : List (String × JsonValue), (JsonValue.obj l).lookup k = l.lookup k
  | [] => rfl
  | (k', v) :: l => by
    simp only [JsonValue.lookup_obj_cons, List.lookup, lookup_obj_eq k l]
    by_cases e : k = k'
    · subst e; simp
    · have h1 : (k' == k) = false := by simpa using Ne.symm e
      have h2 : (k == k') = false := by simpa using e
      rw [h1, h2]; rfl

/-- **`document` is faithful to its table** — for every table: the reader
reads the list `published` reads. -/
theorem document_faithful (ms : List Member) (k : String) :
    (document ms).lookup k = published ms k := by
  unfold document published
  exact lookup_obj_eq k _

/-- What `published` finds is some member's emission. -/
theorem published_emit {ms : List Member} {k : String} {v : JsonValue}
    (h : published ms k = some v) : ∃ m ∈ ms, m.emit = some (k, v) := by
  unfold published at h
  induction ms with
  | nil => cases h
  | cons m ms ih =>
    rw [List.filterMap_cons] at h
    cases e : m.emit with
    | none => rw [e] at h; obtain ⟨m', hm, he⟩ := ih h; exact ⟨m', List.mem_cons_of_mem _ hm, he⟩
    | some kv =>
      obtain ⟨k', v'⟩ := kv
      rw [e] at h
      simp only [List.lookup] at h
      by_cases hk : k = k'
      · subst hk; simp at h; subst h; exact ⟨m, List.mem_cons_self, e⟩
      · have : (k == k') = false := by simpa using hk
        rw [this] at h
        obtain ⟨m', hm, he⟩ := ih h; exact ⟨m', List.mem_cons_of_mem _ hm, he⟩

/-- **§3.2, for any faithful renderer**: nothing a reader finds is an empty array. -/
theorem Faithful.omitsEmpty {α : Type} {members : α → List Member} {render : α → JsonValue}
    (h : Faithful members render) (a : α) : OmitsEmpty (render a) := by
  intro k v hv
  have := h a k
  rw [hv] at this
  obtain ⟨m, _, he⟩ := published_emit this.symm
  exact Member.emit_ne_emptyArray he

/-- Distinct names: a name picks out one member. -/
private theorem name_unique {ms : List Member} (hd : (ms.map Member.name).Nodup) {m m' : Member}
    (hm : m ∈ ms) (hm' : m' ∈ ms) (h : m.name = m'.name) : m = m' := by
  induction ms with
  | nil => cases hm
  | cons a ms ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hm with e | t <;> rcases List.mem_cons.mp hm' with e' | t'
    · exact e.trans e'.symm
    · subst e; exact absurd (h ▸ List.mem_map.mpr ⟨m', t', rfl⟩) hd.1
    · subst e'; exact absurd (h.symm ▸ List.mem_map.mpr ⟨m, t, rfl⟩) hd.1
    · exact ih hd.2 t t'

/-- A member in the table is found with its emission. -/
theorem published_member {ms : List Member} (hd : (ms.map Member.name).Nodup) {m : Member}
    (hm : m ∈ ms) : published ms m.name = m.emit.map Prod.snd := by
  unfold published
  cases e : m.emit with
  | none =>
    apply lookup_none
    intro hk
    obtain ⟨⟨k, v⟩, hkv, hk⟩ := List.mem_map.mp hk
    simp only at hk; subst hk
    obtain ⟨m', hm', he'⟩ := List.mem_filterMap.mp hkv
    have hname := Member.emit_name he'
    -- two members with one name are the same member
    have : m' = m := name_unique hd hm' hm hname.symm
    subst this; rw [e] at he'; cases he'
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [← Member.emit_name e]
    exact lookup_of_mem (keys_nodup hd) (List.mem_filterMap.mpr ⟨m, hm, e⟩)

/-- A key no member has is not published. -/
theorem published_not_name {ms : List Member} {k : String} (h : k ∉ ms.map Member.name) :
    published ms k = none :=
  lookup_none fun hk => h ((keys_sublist ms).subset hk)

/-! ## The extension slot: members an extension adds

RFC 6749 §8.2 lets an extension add protocol parameters; RFC 8414 §3.2 and
RFC 9728 §3.2 make what a document may carry a table, and `Member.emit` is what
keeps an empty array out. A record offers an `Extra base` beside its own table: the members
an extension adds, given the base document's names.

`fresh` is the field that makes *an extension redefining a base member*
unrepresentable — the same rule `Oauth.Ext.fresh` states for request
parameters. So a base member is published exactly as the base's record says,
for every extension (`Extra.published_base`), which is the theorem the bytes of
a live document rest on.

**Appended, not merged.** The design's sketch says `mergeSorted`; this appends.
The base's members keep their positions and their bytes, and an extension's
follow in the extension's own order — so adding a member cannot move what a
deployment already serves, which a name-merge would (it inserts before later
base members). Nothing requires the combined list to be globally sorted: the
document is read by `lookup` (`document_faithful`), and each table is checked
sorted where it is written (`AsMetadata.names_sorted`). -/

/-- **The members an extension adds to a published document**, given the base
document's member names. -/
structure Extra (base : List String) where
  /-- The members, in the extension's own order. -/
  members : List Member
  /-- **The freshness rule**: no member the extension adds is a base member. -/
  fresh : ∀ m ∈ members, m.name ∉ base
  /-- The extension names its members once. -/
  nodup : (members.map Member.name).Nodup

/-- An extension that adds nothing — the default of every record that offers
the slot, and byte-identical to the document before the slot existed. -/
def Extra.none (base : List String) : Extra base := ⟨[], by simp, by simp⟩

/-- One member, for an extension that adds a single RFC member. -/
def Extra.singleton {base : List String} (m : Member) (h : m.name ∉ base) : Extra base :=
  ⟨[m], by simpa using h, by simp⟩

/-- Two extension tables are equal when their members are: the rest are
proofs (proof irrelevance), so a `DecidableEq` on the data field suffices —
which is what a record that derives `DecidableEq` needs. -/
instance {base : List String} : DecidableEq (Extra base) := fun a b =>
  match decEq a.members b.members with
  | isTrue h => isTrue (by cases a; cases b; simp_all)
  | isFalse h => isFalse fun e => h (congrArg Extra.members e)

instance {base : List String} : Repr (Extra base) := ⟨fun e _ => repr e.members⟩

/-- The document's members: the base's table, then the extension's. -/
def Extra.append {base : List String} (e : Extra base) (ms : List Member) : List Member :=
  ms ++ e.members

theorem Extra.append_none {base : List String} (ms : List Member) :
    (Extra.none base).append ms = ms := by
  simp [Extra.append, Extra.none]

theorem Extra.mem_append {base : List String} (e : Extra base) {ms : List Member} {m : Member} :
    m ∈ e.append ms ↔ m ∈ ms ∨ m ∈ e.members := by
  simp [Extra.append]

theorem Extra.names_append {base : List String} (e : Extra base) (ms : List Member) :
    (e.append ms).map Member.name = ms.map Member.name ++ e.members.map Member.name := by
  simp [Extra.append]

/-- **The appended names are distinct** — the base's are, and `fresh` keeps the
extension's out of them. -/
theorem Extra.append_nodup {base : List String} (e : Extra base) {ms : List Member}
    (hms : (ms.map Member.name).Nodup) (hsub : ∀ m ∈ ms, m.name ∈ base) :
    ((e.append ms).map Member.name).Nodup := by
  rw [Extra.names_append, List.nodup_append]
  refine ⟨hms, e.nodup, ?_⟩
  intro a ha b hb hab
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hb
  exact e.fresh m' hm' (hab ▸ hsub m hm)

/-- **An extension cannot redefine a base member**: what a reader of the
document finds under a base member's name is the base's own emission, for every
extension. -/
theorem Extra.published_base {base : List String} (e : Extra base) {ms : List Member}
    (hms : (ms.map Member.name).Nodup) (hsub : ∀ m ∈ ms, m.name ∈ base) {m : Member}
    (hm : m ∈ ms) : published (e.append ms) m.name = m.emit.map Prod.snd :=
  published_member (e.append_nodup hms hsub) (by rw [Extra.append]; exact List.mem_append_left _ hm)

/-- An extension's own member is published as its emission. -/
theorem Extra.published_extra {base : List String} (e : Extra base) {ms : List Member}
    (hms : (ms.map Member.name).Nodup) (hsub : ∀ m ∈ ms, m.name ∈ base) {m : Member}
    (hm : m ∈ e.members) : published (e.append ms) m.name = m.emit.map Prod.snd :=
  published_member (e.append_nodup hms hsub) (by rw [Extra.append]; exact List.mem_append_right _ hm)

/-- Nothing outside the base's names and the extension's is published. -/
theorem Extra.published_none {base : List String} (e : Extra base) {ms : List Member}
    {k : String} (hk : k ∉ ms.map Member.name) (he : k ∉ e.members.map Member.name) :
    published (e.append ms) k = Option.none := by
  apply Metadata.published_not_name
  rw [Extra.names_append, List.mem_append, not_or]
  exact ⟨hk, he⟩

end Oauth.Metadata
