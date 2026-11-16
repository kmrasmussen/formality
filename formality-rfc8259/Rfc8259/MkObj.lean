-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.Data.Json.Basic
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF
import all Lean.Data.Json.Basic

public section

/-!
# What `Lean.Json.mkObj` builds — the members a reader sees

`Json.mkObj` is how every JSON document in this tree is assembled from an
association list, and `Json.getObjVal?` is how a reader looks a member up. The
two meet in a `Std.TreeMap.Raw`, whose shape depends on insertion order, so a
statement about *which members a published document has* cannot be read off the
list it was built from without a lemma. These are those lemmas.

For a list whose keys are distinct — every publisher in this tree, and each
says so with a `decide`d `Nodup` — a reader finds a key exactly when the list
has it, with exactly the list's value. With duplicate keys `ofList` keeps the
last; the lemmas say nothing about that case, and no publisher needs it.

They are statements about Lean core (`Lean.Json`) and Std (`TreeMap.Raw`), and
they belong upstream; until then this is the lowest layer of the tree that owns
`Lean.Json` (it is `Rfc8259`'s value type). Written for RFC 8414 / 9728's
"claims with zero elements MUST be omitted" (an authorization server's
published metadata), which is a statement about the published object, not
the list.
-/

namespace Rfc8259

open Lean

/-- Distinct keys are distinct under `compare` — the form `TreeMap.Raw`'s
`ofList` lemmas take. -/
theorem pairwise_compare_of_nodup {l : List (String × Json)} (hd : (l.map Prod.fst).Nodup) :
    l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  rw [List.Nodup, List.pairwise_map] at hd
  exact hd.imp fun h e => h (Std.LawfulEqCmp.eq_of_compare e)

/-- **A member of the list is a member of the object**, with its value. -/
theorem getObjVal?_mkObj_of_mem {l : List (String × Json)} {k : String} {v : Json}
    (hd : (l.map Prod.fst).Nodup) (h : (k, v) ∈ l) :
    (Json.mkObj l).getObjVal? k = .ok v := by
  have : (Std.TreeMap.Raw.ofList l compare)[k]? = some v :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self
      (pairwise_compare_of_nodup hd) h
  simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?, this]
  rfl

/-- **A key the list does not have, the object does not have** — for any list. -/
theorem getObjVal?_mkObj_of_not_mem {l : List (String × Json)} {k : String}
    (h : k ∉ l.map Prod.fst) : ((Json.mkObj l).getObjVal? k).toOption = none := by
  have : (Std.TreeMap.Raw.ofList l compare)[k]? = none :=
    Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using h)
  simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?, this]
  rfl

/-- **Every member a reader finds was in the list.** -/
theorem mem_of_getObjVal?_mkObj {l : List (String × Json)} {k : String} {v : Json}
    (hd : (l.map Prod.fst).Nodup) (h : (Json.mkObj l).getObjVal? k = .ok v) : (k, v) ∈ l := by
  by_cases hk : k ∈ l.map Prod.fst
  · obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp hk
    rw [getObjVal?_mkObj_of_mem hd hm] at h
    cases h; exact hm
  · have := getObjVal?_mkObj_of_not_mem hk
    rw [h] at this; cases this

/-- **The object has a key exactly when the list does.** -/
theorem getObjVal?_mkObj_isSome {l : List (String × Json)} {k : String}
    (hd : (l.map Prod.fst).Nodup) :
    ((Json.mkObj l).getObjVal? k).toOption.isSome ↔ k ∈ l.map Prod.fst := by
  constructor
  · intro h
    cases e : (Json.mkObj l).getObjVal? k with
    | error _ => rw [e] at h; cases h
    | ok v => exact List.mem_map.mpr ⟨(k, v), mem_of_getObjVal?_mkObj hd e, rfl⟩
  · intro hk
    obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp hk
    rw [getObjVal?_mkObj_of_mem hd hm]; rfl

/-- `mkObj` is `ofList`, for modules that do not see its body. -/
theorem mkObj_eq_obj (l : List (String × Json)) :
    Json.mkObj l = .obj (Std.TreeMap.Raw.ofList l compare) := by
  unfold Json.mkObj; rfl

/-- **A list sorted by name is read back as itself.** `ofList` of a list whose
names strictly increase under `compare` lists exactly that list — order and
all — so `Json.mkObj` of a sorted list prints the list in its own order.
(Written for a JWS header's proof that two printers agree: the Lean-free
printer writes a header's members in order, `Lean.Json`'s printer in sorted
order, and for a sorted header they are one string.) -/
theorem toList_ofList_of_sorted {l : List (String × Json)}
    (hk : (l.map Prod.fst).Pairwise (fun a b => compare a b = .lt)) :
    (Std.TreeMap.Raw.ofList l compare).toList = l := by
  have hs : l.Pairwise (fun a b => compare a.1 b.1 = .lt) := List.pairwise_map.mp hk
  have hne : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    hs.imp fun h e => by rw [h] at e; cases e
  have hd : (l.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hne.imp fun h e => h (by rw [e]; exact Std.ReflCmp.compare_self)
  have wf : (Std.TreeMap.Raw.ofList l compare).WF := Std.TreeMap.Raw.WF.ofList
  have hsorted := Std.TreeMap.Raw.ordered_keys_toList wf
  have hnd1 : (Std.TreeMap.Raw.ofList l compare).toList.Nodup :=
    hsorted.imp fun h e => by
      subst e; rw [Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering))] at h
      cases h
  have hnd2 : l.Nodup := hs.imp fun h e => by
    subst e; rw [Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering))] at h
    cases h
  have hmem : ∀ x, x ∈ (Std.TreeMap.Raw.ofList l compare).toList ↔ x ∈ l := by
    rintro ⟨k, v⟩
    rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf]
    constructor
    · intro h
      by_cases hk : k ∈ l.map Prod.fst
      · obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp hk
        rw [Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self hne hm] at h
        cases h; exact hm
      · rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using hk)] at h
        cases h
    · intro h
      exact Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self hne h
  refine List.Perm.eq_of_pairwise (le := fun a b => compare a.1 b.1 = .lt) ?_ hsorted hs
    ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem)
  intro a b _ _ hab hba
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a.1)] at hab
  rw [hba] at hab; cases hab

end Rfc8259
