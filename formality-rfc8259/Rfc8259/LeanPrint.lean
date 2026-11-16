-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.LeanBridge
public import Rfc8259.MkObj
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.LeanBridge
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.ListJson
import all Rfc8259.MkObj
import all Rfc8259.Value
import all Rfc8259.ValueFast
import all Rfc8259.ValueFastEq

public section

/-!
# The two printers write one string — for a value whose objects are sorted

**Transitional, like the rest of the `Lean.Json` view, and imported by no
run-time module.** The stack's emitters are moving from `Lean.Json` (built
with `Json.mkObj`, printed by `printD`) to `JsonValue` (printed by
`JsonValue.print`), so that executables need no libLean at run time. An
emitter whose bytes are pinned —
a token, a published metadata document — must show the move did not change
them. These are the lemmas that statement is made of.

The two printers share their token printers (`printString`, `printNumber`,
`Lexical.lean`) and differ only in the container walk: `JsonValue.print?`
writes an object's members **in the order the value holds them**, the
`Lean.Json` printer **in `TreeMap` order** — sorted by name, repeats
collapsed. So for a value every one of whose objects lists its members with
strictly increasing names (`JsonValue.canonical`), the two agree:

* `print?_toLean` — `print? d (toLean v) = JsonValue.print? d v` for every
  canonical `v`, at every depth;
* `toList_ofList_of_mem_iff` — a `Json.mkObj` lists exactly the sorted list
  with the same members, whatever order it was built in (the old emitters
  listed members in their own order; the tree sorted them);
* `printD_mkObj` — the composite an emitter's byte-identity theorem is: an
  object built by `Json.mkObj l` prints as the canonical `JsonValue.obj ms`
  whose members, lowered by `toLean`, are `l`'s.

What they do not say: anything about `Lean.Json.compress` or `pretty`
(`partial def`s, with no equations to state a theorem about). An emitter
served through `compress` (a web framework's response body) is covered by
`toList_toLean_obj`: the tree it serves is the one `Json.mkObj` built, member
for member, so any walk of it in order sees the same members.
-/

namespace Rfc8259
open Parse

open Lean (Json)

/-! ## Trees listed by their members -/

/-- **A well-formed tree lists exactly a sorted list with its members.** The
engine of every lemma below: a `TreeMap.Raw` lists its members in strictly
increasing key order, so two sorted lists with the same members are one list. -/
theorem toList_eq_of_getElem? {t : Std.TreeMap.Raw String Json compare} (wf : t.WF)
    {l : List (String × Json)} (hs : (l.map Prod.fst).Pairwise (fun a b => compare a b = .lt))
    (hm : ∀ k v, t[k]? = some v ↔ (k, v) ∈ l) : t.toList = l := by
  have hs' : l.Pairwise (fun a b => compare a.1 b.1 = .lt) := List.pairwise_map.mp hs
  have hsorted := Std.TreeMap.Raw.ordered_keys_toList wf
  have irr : ∀ {p : List (String × Json)}, p.Pairwise (fun a b => compare a.1 b.1 = .lt) → p.Nodup :=
    fun h => h.imp fun h e => by
      subst e; rw [Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering))] at h
      cases h
  have hmem : ∀ x, x ∈ t.toList ↔ x ∈ l := by
    rintro ⟨k, v⟩
    rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf]
    exact hm k v
  refine List.Perm.eq_of_pairwise (le := fun a b => compare a.1 b.1 = .lt) ?_ hsorted hs'
    ((List.perm_ext_iff_of_nodup (irr hsorted) (irr hs')).mpr hmem)
  intro a b _ _ hab hba
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a.1)] at hab
  rw [hba] at hab; cases hab

/-- A sorted list's keys are distinct. -/
theorem nodup_of_sorted {l : List (String × Json)}
    (hs : (l.map Prod.fst).Pairwise (fun a b => compare a b = .lt)) : (l.map Prod.fst).Nodup :=
  hs.imp fun h e => by
    subst e; rw [Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering))] at h
    cases h

/-- What a reader finds in an association list with distinct keys. -/
private theorem lookup_iff_mem {l : List (String × Json)} (hd : (l.map Prod.fst).Nodup) (k : String)
    (v : Json) : l.lookup k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup]
  | cons kv l ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hd
    by_cases e : k = k'
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro h; exact .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map.mpr ⟨(k, v), h, rfl⟩) hd.1
    · have : (k == k') = false := by simpa using e
      simp only [List.lookup, this, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      exact ih hd.2

/-- **`Json.mkObj` of any list with distinct names lists the sorted list with
the same members**, whatever order it was built in. (Generalizes
`toList_ofList_of_sorted`, where the list is already sorted.) -/
theorem toList_ofList_of_mem_iff {l l' : List (String × Json)} (hd : (l.map Prod.fst).Nodup)
    (hs : (l'.map Prod.fst).Pairwise (fun a b => compare a b = .lt))
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : (Std.TreeMap.Raw.ofList l compare).toList = l' := by
  refine toList_eq_of_getElem? Std.TreeMap.Raw.WF.ofList hs fun k v => ?_
  rw [← hm]
  constructor
  · intro h
    by_cases hk : k ∈ l.map Prod.fst
    · obtain ⟨⟨k', v'⟩, hm', rfl⟩ := List.mem_map.mp hk
      rw [Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self
        (pairwise_compare_of_nodup hd) hm'] at h
      cases h; exact hm'
    · rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using hk)] at h
      cases h
  · intro h
    exact Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self
      (pairwise_compare_of_nodup hd) h

/-- Folding `insert` over a list: a key the list has is found with the list's
value (its last, which for distinct keys is its only one); any other key, as
before. -/
private theorem getElem?_foldl_insert {l : List (String × Json)} (hd : (l.map Prod.fst).Nodup) :
    ∀ (t : Std.TreeMap.Raw String Json compare), t.WF → ∀ k,
      (l.foldl (fun m (kv : String × Json) => m.insert kv.1 kv.2) t)[k]?
        = (l.lookup k).or t[k]? := by
  induction l with
  | nil => intro t _ k; simp [List.lookup]
  | cons kv l ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hd
    intro t wf k
    simp only [List.foldl_cons]
    rw [ih hd.2 _ (Std.TreeMap.Raw.WF.insert wf) k, Std.TreeMap.Raw.getElem?_insert wf]
    by_cases e : k = k'
    · subst e
      have hn : l.lookup k = none := by
        cases h : l.lookup k with
        | none => rfl
        | some w =>
          have := (lookup_iff_mem hd.2 k w).mp h
          exact absurd (List.mem_map.mpr ⟨(k, w), this, rfl⟩) hd.1
      simp [List.lookup, hn, Std.ReflCmp.compare_self]
    · have hne : compare k' k ≠ .eq := fun h => e (Std.LawfulEqCmp.eq_of_compare h).symm
      have : (k == k') = false := by simpa using e
      simp [List.lookup, this, hne]

/-- **The tree `toLean` builds for a sorted object lists its members in
order.** `toLean` folds `insert` in document order; for strictly increasing
names that tree's in-order listing is the member list itself, lowered. -/
theorem toList_foldl_insert_of_sorted {l : List (String × Json)}
    (hs : (l.map Prod.fst).Pairwise (fun a b => compare a b = .lt)) :
    (l.foldl (fun m (kv : String × Json) => m.insert kv.1 kv.2)
      (∅ : Std.TreeMap.Raw String Json compare)).toList = l := by
  have hd := nodup_of_sorted hs
  have wf : (l.foldl (fun m (kv : String × Json) => m.insert kv.1 kv.2)
      (∅ : Std.TreeMap.Raw String Json compare)).WF := by
    have : ∀ (l : List (String × Json)) (t : Std.TreeMap.Raw String Json compare), t.WF →
        (l.foldl (fun m (kv : String × Json) => m.insert kv.1 kv.2) t).WF := by
      intro l
      induction l with
      | nil => intro t h; exact h
      | cons kv l ih => intro t h; exact ih _ (Std.TreeMap.Raw.WF.insert h)
    exact this l _ Std.TreeMap.Raw.WF.emptyc
  refine toList_eq_of_getElem? wf hs fun k v => ?_
  rw [getElem?_foldl_insert hd _ Std.TreeMap.Raw.WF.emptyc k, Std.TreeMap.Raw.getElem?_emptyc,
    Option.or_none]
  exact lookup_iff_mem hd k v

/-- A natural number lowers to the `Lean.JsonNumber` `(n : Json)` writes. -/
@[simp] theorem Decimal.toLean_ofNat (n : Nat) : (Decimal.ofNat n).toLean = Lean.JsonNumber.fromNat n := (rfl)

/-! ## Canonical values -/

namespace JsonValue

/-- Names strictly increasing under `compare`. `@[expose]`d with `canonical`,
which is stated through it. -/
@[expose] def namesSorted : List String → Bool
  | [] | [_] => true
  | a :: b :: rest => compare a b == .lt && namesSorted (b :: rest)

theorem namesSorted_pairwise : ∀ {l : List String}, namesSorted l = true →
    l.Pairwise (fun a b => compare a b = .lt)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [namesSorted, Bool.and_eq_true, beq_iff_eq] at h
    have ih := namesSorted_pairwise h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Std.TransCmp.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem namesSorted_of_pairwise : ∀ {l : List String}, l.Pairwise (fun a b => compare a b = .lt) →
    namesSorted l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [namesSorted, Bool.and_eq_true, beq_iff_eq]
    exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self), namesSorted_of_pairwise h.of_cons⟩

theorem namesSorted_iff {l : List String} :
    namesSorted l = true ↔ l.Pairwise (fun a b => compare a b = .lt) :=
  ⟨namesSorted_pairwise, namesSorted_of_pairwise⟩

mutual
/-- **Every object in the value lists its members with strictly increasing
names** — sorted, no repeats: exactly the values `Lean.Json`'s printer
writes in the value's own order.
`@[expose]`d: a decidable specification — `PrintsAs` and the printers'
agreement are stated through it, so its body is its meaning. -/
@[expose] def canonical : JsonValue → Bool
  | .arr items => canonicalItems items
  | .obj ms => namesSorted (ms.map (·.1)) && canonicalMembers ms
  | _ => true

/-- `canonical` on each item. `@[expose]`d with `canonical`. -/
@[expose] def canonicalItems : List JsonValue → Bool
  | [] => true
  | x :: xs => canonical x && canonicalItems xs

/-- `canonical` on each member's value. `@[expose]`d with `canonical`. -/
@[expose] def canonicalMembers : List (String × JsonValue) → Bool
  | [] => true
  | (_, v) :: ms => canonical v && canonicalMembers ms
end

/-- An array of strings is canonical: it has no object in it. -/
@[simp] theorem canonicalItems_map_str (l : List String) :
    canonicalItems (l.map JsonValue.str) = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, canonicalItems, canonical, ih, Bool.and_self]

/-- An array of strings lowers to the `Lean.Json` array of the same strings. -/
@[simp] theorem toLeanItems_map_str (l : List String) :
    toLeanItems (l.map JsonValue.str) = l.map Json.str := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, toLeanItems, toLean, ih]

theorem toLeanMembers_keys : ∀ ms : List (String × JsonValue),
    (toLeanMembers ms).map Prod.fst = ms.map Prod.fst
  | [] => rfl
  | (k, v) :: ms => by simp only [toLeanMembers, List.map_cons, toLeanMembers_keys ms]

theorem toLeanItems_eq_map : ∀ items : List JsonValue, toLeanItems items = items.map toLean
  | [] => rfl
  | x :: xs => by simp only [toLeanItems, List.map_cons, toLeanItems_eq_map xs]

theorem toLeanMembers_eq_map : ∀ ms : List (String × JsonValue),
    toLeanMembers ms = ms.map fun kv => (kv.1, toLean kv.2)
  | [] => rfl
  | (k, v) :: ms => by simp only [toLeanMembers, List.map_cons, toLeanMembers_eq_map ms]

/-- **The two printers agree on a canonical value**, at every depth. -/
theorem print?_toLean : ∀ (d : Nat) (v : JsonValue), v.canonical = true →
    Rfc8259.print? d (toLean v) = JsonValue.print? d v
  | 0, _, _ => rfl
  | _ + 1, .null, _ => rfl
  | _ + 1, .bool true, _ => rfl
  | _ + 1, .bool false, _ => rfl
  | _ + 1, .num _, _ => rfl
  | _ + 1, .str _, _ => rfl
  | d + 1, .arr items, h => by
    simp only [toLean, Rfc8259.print?, JsonValue.print?]
    have : (toLeanItems items).mapM (Rfc8259.print? d) = items.mapM (JsonValue.print? d) := by
      induction items with
      | nil => rfl
      | cons x xs ih =>
        simp only [canonical, canonicalItems, Bool.and_eq_true] at h
        simp only [toLeanItems, List.mapM_cons, print?_toLean d x h.1,
          ih (by simp only [canonical]; exact h.2)]
    rw [this]
  | d + 1, .obj ms, h => by
    simp only [canonical, Bool.and_eq_true] at h
    have hs : ((toLeanMembers ms).map Prod.fst).Pairwise (fun a b => compare a b = .lt) := by
      rw [toLeanMembers_keys]; exact namesSorted_pairwise h.1
    simp only [toLean, Rfc8259.print?, JsonValue.print?]
    rw [toList_foldl_insert_of_sorted hs]
    have : (toLeanMembers ms).mapM (fun kv => do
          let v ← Rfc8259.print? d kv.2
          some (printString kv.1 ++ ":" ++ v))
        = ms.mapM (fun kv => do
          let v ← JsonValue.print? d kv.2
          some (printString kv.1 ++ ":" ++ v)) := by
      have hc := h.2
      clear hs h
      induction ms with
      | nil => rfl
      | cons kv ms ih =>
        obtain ⟨k, v⟩ := kv
        simp only [canonicalMembers, Bool.and_eq_true] at hc
        simp only [toLeanMembers, List.mapM_cons, print?_toLean d v hc.1, ih hc.2]
    rw [this]

/-- `printD` of the lowered value is the value printed. -/
theorem printD_toLean {v : JsonValue} (h : v.canonical = true) :
    Rfc8259.printD (toLean v) = v.printD := by
  simp only [Rfc8259.printD, Rfc8259.print, JsonValue.printD, JsonValue.print, print?_toLean _ v h]

/-- **The tree a response body serves is the one `Json.mkObj` built.**
For a canonical object, `toLean`'s tree lists exactly the lowered members, in
order — the listing `Json.mkObj` of the same members has too
(`toList_ofList_of_mem_iff`). `compress` walks that listing; it is a
`partial def`, so this is as far as a theorem reaches. -/
theorem toList_toLean_obj {ms : List (String × JsonValue)}
    (hs : namesSorted (ms.map (·.1)) = true) :
    ∃ t, toLean (.obj ms) = .obj t ∧ t.toList = toLeanMembers ms := by
  refine ⟨_, rfl, toList_foldl_insert_of_sorted ?_⟩
  rw [toLeanMembers_keys]; exact namesSorted_pairwise hs

end JsonValue

/-- **An object `Json.mkObj` built prints as the canonical `JsonValue` with
its members** — the byte-identity statement of an emitter that moved from
`Json.mkObj l` to `JsonValue.obj ms`. Hypotheses, each decided per emitter:
`l`'s names are distinct; `ms` is canonical; and `l` has exactly `ms`'s
members, lowered (in any order — `mkObj` sorted them). -/
theorem printD_mkObj {l : List (String × Json)} {ms : List (String × JsonValue)}
    (hd : (l.map Prod.fst).Nodup) (hc : (JsonValue.obj ms).canonical = true)
    (hm : ∀ x, x ∈ l ↔ x ∈ JsonValue.toLeanMembers ms) :
    printD (Json.mkObj l) = (JsonValue.obj ms).printD := by
  rw [← JsonValue.printD_toLean hc]
  have hs : ((JsonValue.toLeanMembers ms).map Prod.fst).Pairwise (fun a b => compare a b = .lt) := by
    simp only [JsonValue.canonical, Bool.and_eq_true] at hc
    rw [JsonValue.toLeanMembers_keys]; exact JsonValue.namesSorted_pairwise hc.1
  simp only [printD, Rfc8259.print, mkObj_eq_obj, JsonValue.toLean,
    show defaultMaxDepth = 511 + 1 from rfl, Rfc8259.print?]
  rw [toList_ofList_of_mem_iff hd hs hm, toList_foldl_insert_of_sorted hs]

/-! ## `PrintsAs` — for values built with nested `Json.mkObj`

`printD_mkObj` needs the old members to be the new ones lowered by `toLean`,
which a nested `Json.mkObj` is not (a different tree with the same listing).
`PrintsAs j v` says the two printers write one string from `j` and `v` at
every depth, and it composes: leaves, arrays, and `Json.mkObj` objects whose
members print as a sorted member list's do. -/

/-- **`j` and `v` print as one string, at every depth budget.**
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def PrintsAs (j : Json) (v : JsonValue) : Prop := ∀ d, Rfc8259.print? d j = JsonValue.print? d v

/-- What the relation is for: one string at the default depth. -/
theorem PrintsAs.printD {j : Json} {v : JsonValue} (h : PrintsAs j v) :
    Rfc8259.printD j = v.printD := by
  simp only [Rfc8259.printD, Rfc8259.print, JsonValue.printD, JsonValue.print, h _]

theorem printsAs_toLean {v : JsonValue} (h : v.canonical = true) : PrintsAs (JsonValue.toLean v) v :=
  fun d => JsonValue.print?_toLean d v h

@[simp] theorem printsAs_null : PrintsAs .null .null := fun d => by cases d <;> rfl
@[simp] theorem printsAs_str (s : String) : PrintsAs (.str s) (.str s) := fun d => by cases d <;> rfl
@[simp] theorem printsAs_bool (b : Bool) : PrintsAs (.bool b) (.bool b) := fun d => by
  cases d <;> cases b <;> rfl
/-- `(n : Json)` and `.num (.ofNat n)` print as `Nat.repr n`'s digits, both. -/
@[simp] theorem printsAs_nat (n : Nat) :
    PrintsAs (.num (Lean.JsonNumber.fromNat n)) (.num (Decimal.ofNat n)) := fun d => by cases d <;> rfl

/-- Arrays print alike when their items do: `xs` mapped by the old item
emitter and by the new one. -/
theorem printsAs_arr {α : Type} {xs : List α} {f : α → Json} {g : α → JsonValue}
    (h : ∀ x ∈ xs, PrintsAs (f x) (g x)) :
    PrintsAs (.arr (xs.map f).toArray) (.arr (xs.map g)) := by
  intro d
  cases d with
  | zero => rfl
  | succ d =>
    simp only [Rfc8259.print?, JsonValue.print?]
    have : (xs.map f).mapM (Rfc8259.print? d) = (xs.map g).mapM (JsonValue.print? d) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, h x List.mem_cons_self d,
          ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rw [this]

/-- An array of strings, either way. -/
@[simp] theorem printsAs_strs (l : List String) :
    PrintsAs (.arr (l.map Json.str).toArray) (.arr (l.map JsonValue.str)) :=
  printsAs_arr fun x _ => printsAs_str x

private theorem lookup_iff_mem' {l : List (String × Json)} (hd : (l.map Prod.fst).Nodup) (k : String)
    (v : Json) : l.lookup k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup]
  | cons kv l ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hd
    by_cases e : k = k'
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro h; exact .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map.mpr ⟨(k, v), h, rfl⟩) hd.1
    · have : (k == k') = false := by simpa using e
      simp only [List.lookup, this, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      exact ih hd.2

/-- **An object `Json.mkObj` built prints as a sorted member list whose values
its members print as.** `l` in any order, names distinct; `ms` sorted, with
the same names; each of `ms`'s values printed as `l`'s value of that name. -/
theorem printsAs_mkObj {l : List (String × Json)} {ms : List (String × JsonValue)}
    (hd : (l.map Prod.fst).Nodup) (hs : (ms.map Prod.fst).Pairwise (fun a b => compare a b = .lt))
    (hk : ∀ k, k ∈ l.map Prod.fst ↔ k ∈ ms.map Prod.fst)
    (hv : ∀ kv ∈ ms, PrintsAs ((l.lookup kv.1).getD .null) kv.2) :
    PrintsAs (Json.mkObj l) (.obj ms) := by
  let f : String × JsonValue → String × Json := fun kv => (kv.1, (l.lookup kv.1).getD .null)
  have hkeys : (ms.map f).map Prod.fst = ms.map Prod.fst := by
    simp only [List.map_map]; rfl
  have hls : (Std.TreeMap.Raw.ofList l compare).toList = ms.map f := by
    refine toList_ofList_of_mem_iff hd (by rw [hkeys]; exact hs) ?_
    rintro ⟨k, j⟩
    constructor
    · intro h
      obtain ⟨⟨k', v⟩, hm, hk'⟩ := List.mem_map.mp ((hk k).mp (List.mem_map.mpr ⟨(k, j), h, rfl⟩))
      simp only at hk'; subst hk'
      refine List.mem_map.mpr ⟨(k', v), hm, ?_⟩
      simp only [f, (lookup_iff_mem' hd k' j).mpr h, Option.getD_some]
    · intro h
      obtain ⟨⟨k', v⟩, hm, he⟩ := List.mem_map.mp h
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨⟨k'', j'⟩, hm', hk''⟩ :=
        List.mem_map.mp ((hk k').mpr (List.mem_map.mpr ⟨(k', v), hm, rfl⟩))
      simp only at hk''; subst hk''
      rw [(lookup_iff_mem' hd k'' j').mpr hm', Option.getD_some]
      exact hm'
  intro d
  cases d with
  | zero => rfl
  | succ d =>
    simp only [mkObj_eq_obj, Rfc8259.print?, JsonValue.print?]
    rw [hls]
    have : (ms.map f).mapM (fun kv => do
          let v ← Rfc8259.print? d kv.2
          some (printString kv.1 ++ ":" ++ v))
        = ms.mapM (fun kv => do
          let v ← JsonValue.print? d kv.2
          some (printString kv.1 ++ ":" ++ v)) := by
      clear hs hk hkeys hls
      induction ms with
      | nil => rfl
      | cons kv ms ih =>
        simp only [List.map_cons, List.mapM_cons]
        rw [hv kv List.mem_cons_self d, ih fun kv' h => hv kv' (List.mem_cons_of_mem _ h)]
    rw [this]

end Rfc8259
