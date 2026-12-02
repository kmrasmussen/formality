-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Tool
public import Rfc8259.Value
public import Rfc8259.Bounded
-- The published postcondition (`Doc.post`) is a fragment, on the wire by its codec.
public import EffectsDoc.Fragment
import Rfc8259.Depth

public section

/-! **Exposed bodies**: `Doc.toJson`, `Doc.ofFootprint`, `Safety.spelling`. The JSON
a listing publishes is a wire format, and a client (a web framework's
OpenAPI document, an MCP listing) proves its bytes unchanged by `rfl` on these
bodies. -/

/-!
# `Effects.Doc` — what a listing says a handler or tool may do

Ndugueo publishes it under `x-formality-effects` on an OpenAPI operation; an MCP
server publishes it under `_meta` on a tool. Both say the same thing, so both are
written by the one function here (`Doc.toJson`), from the one value.

## Why here

`EffectsDoc` was born in `Ndugueo.OpenApi` (2026-11), where a second client
could not reach it without naming the framework. It cannot live in
formality-effects either: that package has no JSON (its wire is CBOR) and must
keep a Lean-free closure for a Worker. So this package sits above both
formality-effects and formality-rfc8259.

## What is in it

`Doc` has four fields. `footprint` is the kinds by name. The other three are
OPTIONAL and omitted from the JSON when absent, so that a client which knows
less says less: Ndugueo's published `{footprint, exemption?}` is exactly the
document with the last two absent (`toJson_httpShape`).

* `exemption` — the section a method-safety exemption cites (RFC 9110 §9.2.1;
  an HTTP notion, absent for MCP).
* `classes` — each kind's `Safety` (`observe | sink | mutate`).
* `reachesOut` — some kind talks beyond the host.

`Doc.ofFootprint C ε` fills `footprint`, `classes` and `reachesOut` from an
`Effects.Classified` and a footprint, so the published words are the ones the
classification gave, never typed again.

## What is proved

* `toJson_httpShape` — with `classes` and `reachesOut` absent, `toJson` is the
  object Ndugueo published before the move, member for member. The byte-identity
  guard for `x-formality-effects`.
* `ofFootprint_footprint`, `mem_classes_ofFootprint_iff` — the document lists
  exactly the kinds of the footprint, each with its own classification.
* `Doc.depth_toJson` — every document is at most seven levels deep (three without a postcondition)
  (object → array/object → string), so `Doc.toBounded` carries it into any
  depth-indexed channel (MCP's `_meta` is `BoundedObject 508`) with the proof
  and no run-time check.
* `ofFootprint_noMutate_iff`, `ofFootprint_reachesOut` — what the document
  says agrees with `Footprint.hints`: "no class is `mutate`" is `NoMutate`, and
  `reachesOut` is the hints' `openWorld`. A document cannot say read-only for a
  footprint whose hints do not.

## The honest wall

* **Names are the kinds' spellings, and a spelling may not be injective.** If
  two kinds of a footprint share a name, the document has two members of one
  name (`JsonValue.obj` keeps repeats) rather than choosing. `classes` is a list
  of pairs, not a map, for that reason; a reader that wants a map must meet the
  repeat first.
* **It is the server's word.** A document published over a wire proves nothing
  to a client that does not trust the server's build; the proof is of the
  function, not of the peer.
-/

namespace Effects

open Rfc8259 (JsonValue)

/-- The spelling of a safety class in a published document. -/
@[expose] def Safety.spelling : Safety → String
  | .observe => "observe" | .sink => "sink" | .mutate => "mutate"

/-- **The effects document.** Optional parts are `none` when the publisher does
not know them, and are then omitted from the JSON. -/
structure Doc where
  /-- The kinds a handler or tool may perform, by published name. -/
  footprint : List String
  /-- The section an exemption cites (HTTP: a safe method that mutates). -/
  exemption : Option String := none
  /-- Each kind of the footprint with its classification, in footprint order. -/
  classes : Option (List (String × Safety)) := none
  /-- Some kind of the footprint talks beyond the host. -/
  reachesOut : Option Bool := none
  /-- **A tool's published postcondition** (decisions/0002 §6): what one call
  may do, as a `Mandate.Fragment` over the kinds' published names, normal form.
  `none` for a document that states no specification (an HTTP route). -/
  post : Option (Mandate.Fragment String) := none

/-- One member of `classes`: the kind's name, its class spelled. Named so that
a proof about the classes object (`Doc.depth_toJson`) and `toJson` name the
same function. -/
@[expose] def Doc.classMember : String × Safety → String × JsonValue :=
  fun (n, s) => (n, .str s.spelling)

/-- **The JSON a listing publishes.** Members, in order: `footprint`,
`exemption`, `classes`, `reachesOut`, `post`; an absent optional part is omitted.
`post` is `Mandate.Fragment.toJson`: one flat `and` of atoms. -/
@[expose] def Doc.toJson (e : Doc) : JsonValue :=
  .obj ([("footprint", .arr (e.footprint.map .str))] ++
    (match e.exemption with
     | some c => [("exemption", .str c)]
     | none => []) ++
    (match e.classes with
     | some cs => [("classes", .obj (cs.map Doc.classMember))]
     | none => []) ++
    (match e.reachesOut with
     | some b => [("reachesOut", .bool b)]
     | none => []) ++
    (match e.post with
     | some f => [("post", f.toJson id)]
     | none => []))

/-- **The document of a footprint, from its classification.** The names, the
classes and the reach come from `C`; nothing is typed again. -/
@[expose] def Doc.ofFootprint (C : Classified) (ε : Footprint C.sig.Kind)
    (exemption : Option String := none) : Doc where
  footprint := ε.map C.name
  exemption := exemption
  classes := some (ε.map fun k => (C.name k, C.safety k))
  reachesOut := some (ε.any C.reachesOut)

/-- **The document Ndugueo published before this package existed**, member for
member: `footprint`, then `exemption` when present. The statement that moving
the type changed no byte of `x-formality-effects`. -/
theorem Doc.toJson_httpShape (footprint : List String) (exemption : Option String) :
    ({ footprint, exemption } : Doc).toJson =
      .obj ([("footprint", .arr (footprint.map .str))] ++
        match exemption with
        | some c => [("exemption", .str c)]
        | none => []) := by
  cases exemption <;> simp [Doc.toJson]

theorem Doc.ofFootprint_footprint (C : Classified) (ε : Footprint C.sig.Kind)
    (x : Option String) : (Doc.ofFootprint C ε x).footprint = ε.map C.name := (rfl)

/-- **The document lists exactly the footprint's kinds, each with its own
class**: a pair is in `classes` iff some kind of the footprint has that name and
that safety. -/
theorem Doc.mem_classes_ofFootprint_iff (C : Classified) (ε : Footprint C.sig.Kind)
    (x : Option String) (n : String) (s : Safety) :
    (n, s) ∈ ((Doc.ofFootprint C ε x).classes.getD []) ↔
      ∃ k ∈ ε, C.name k = n ∧ C.safety k = s := by
  simp [Doc.ofFootprint, List.mem_map]

/-- **"No class is `mutate`" is `NoMutate`**: the document says read-only for a
footprint exactly when `Footprint.hints` does. -/
theorem Doc.ofFootprint_noMutate_iff (C : Classified) (ε : Footprint C.sig.Kind)
    (x : Option String) :
    (∀ p ∈ (Doc.ofFootprint C ε x).classes.getD [], p.2 ≠ Safety.mutate) ↔
      NoMutate C.safety ε := by
  simp only [Doc.ofFootprint, Option.getD_some, List.mem_map, NoMutate]
  constructor
  · intro h k hk; exact h _ ⟨k, hk, rfl⟩
  · rintro h _ ⟨k, hk, rfl⟩; exact h k hk

/-- **`reachesOut` is the hints' `openWorld`.** -/
theorem Doc.ofFootprint_reachesOut (C : Classified) (ε : Footprint C.sig.Kind)
    (x : Option String) :
    (Doc.ofFootprint C ε x).reachesOut = some (Footprint.hints C ε).openWorld := (rfl)

/-! ## The depth of a document

A channel that carries JSON by depth index (MCP's `_meta` is a
`BoundedObject 508`) needs the document's depth as a proof, not a run-time
check whose `none` someone would have to answer. Every document is an object of
arrays/objects of strings and booleans (three levels), plus the postcondition (six, under one member). -/

open Rfc8259.JsonValue in
private theorem depthItems_strs (xs : List String) : depthItems (xs.map JsonValue.str) ≤ 1 :=
  depthItems_le_of (by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    simp [depth])

open Rfc8259.JsonValue in
private theorem depthMembers_classes (cs : List (String × Safety)) :
    depthMembers (cs.map Doc.classMember) ≤ 1 :=
  depthMembers_le_of (by
    intro kv hkv
    obtain ⟨⟨n, s⟩, _, rfl⟩ := List.mem_map.mp hkv
    simp [Doc.classMember, depth])

open Rfc8259.JsonValue in
/-- **A document is at most seven levels deep**: three without a
postcondition, and the postcondition is at most six
(`Mandate.Fragment.toJson_depth_le`). -/
theorem Doc.depth_toJson (e : Doc) : e.toJson.depth ≤ 7 := by
  rcases e with ⟨fp, ex, cl, ro, po⟩
  have hf := depthItems_strs fp
  cases cl with
  | none =>
    cases po with
    | none =>
      cases ex <;> cases ro <;>
        (simp only [Doc.toJson, List.nil_append, List.append_nil, List.cons_append,
            depth, depthMembers]; omega)
    | some f =>
      have hp := Mandate.Fragment.toJson_depth_le id f
      cases ex <;> cases ro <;>
        (simp only [Doc.toJson, List.nil_append, List.append_nil, List.cons_append,
            depth, depthMembers]; omega)
  | some cs =>
    have hc := depthMembers_classes cs
    cases po with
    | none =>
      cases ex <;> cases ro <;>
        (simp only [Doc.toJson, List.nil_append, List.append_nil, List.cons_append,
            depth, depthMembers]; omega)
    | some f =>
      have hp := Mandate.Fragment.toJson_depth_le id f
      cases ex <;> cases ro <;>
        (simp only [Doc.toJson, List.nil_append, List.append_nil, List.cons_append,
            depth, depthMembers]; omega)

/-- **The document as a depth-indexed value**: its JSON, with the depth proved.
`@[expose]`d: `toBounded e` IS `e.toJson` (`toBounded_val`, `rfl`), so a channel
that carries it publishes the document's bytes unchanged. -/
@[expose] def Doc.toBounded (e : Doc) : Rfc8259.JsonValue.Bounded 7 := ⟨e.toJson, e.depth_toJson⟩

@[simp] theorem Doc.toBounded_val (e : Doc) : e.toBounded.val = e.toJson := rfl

end Effects
