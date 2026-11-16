-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Data.TreeMap.Raw.WF
public import Std.Data.TreeMap.Raw.Lemmas
public import Rfc8259.Array
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
import Rfc8259.NumberRT
import Rfc8259.StringRT
import Rfc8259.RoundTrip
import Parse.Laws
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Array
import all Rfc8259.ContainerRT
import all Rfc8259.Equiv
import all Rfc8259.Integer
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.NumberRT
import all Rfc8259.RoundTrip
import all Rfc8259.ScalarRT
import all Rfc8259.StringRT

public section

/-!
# Objects (RFC 8259 §4) — the last case

Every other constructor is closed. `Array.lean` proves the round-trip law for
every **object-free** value, and this module removes that hypothesis.

## The finding: the `foldl insert` rebuild recovers `toList` exactly

`parseObject` rebuilds its result with

```lean
(#[first] ++ rest).foldl (fun m kv => m.insert kv.1 kv.2) (∅ : TreeMap.Raw String Json)
```

and the received wisdom in this development — recorded at length in `Equiv.lean`,
with 606 counterexamples and the smallest at four keys — is that this **does not**
recover the original object, because a `TreeMap.Raw`'s internal shape depends on
insertion order. That is why `Equiv` exists.

All of that is true, and it is about the *tree*. It is **not** true of `toList`.
Measured first, then proved: over every permutation of key sets of size 0–6,
including the exact four-key shape `Equiv.lean` names as the smallest
counterexample, and including duplicate keys,

```
(rebuild m.toList).toList = m.toList
```

holds **on the nose**. `toList` canonicalises the shape difference away — it is
sorted by key, so two trees holding the same pairs have the same `toList`
whatever their balance.

So the object case is a little *stronger* than `Equiv.lean` anticipated at the
member level — `EquivPairs` would have sufficed, and propositional equality of
the pair lists is what is actually available — but `Equiv` is still exactly what
the top-level statement needs, because `Json.obj` holds the **tree**, not its
`toList`.

**A false step, recorded because it nearly became a false claim.** Measuring the
rebuild with `==` on `Json` suggested the trees were literally equal, on every
permutation of key sets up to size 6. They are not. `Lean.Json`'s `BEq` is the
`private partial def` that `Equiv.lean` warns about, and it compares by
*content* — so `==` cannot see the shape difference it was being asked about.
Rendering the raw `Impl` trees directly confirms `Equiv.lean`'s figures exactly:

```
mk ["b","c","d","a"]                  shape (((.a.)b.)c(.d.))
rebuild of its toList                 shape ((.a.)b(.c(.d.)))
what `parse (printD …)` returns       shape ((.a.)b(.c(.d.)))
```

`parse (print j) = .ok j` is therefore genuinely false for objects, `Equiv` is
genuinely required, and the lesson is the one `Equiv.lean` already stated: never
route a measurement through `==` on `Json`.

## How the proof goes

`Std.TreeMap.Raw` has 894 theorems in `Std/Data/TreeMap/Raw/Lemmas.lean` — found
by checking the `Lemmas/` sibling directory, per the lesson that cost this
project a round on `String.take`. Three of them carry the argument:

* `toList_insert_perm` — `(t.insert k v).toList` permutes to
  `(k,v) :: t.toList.filter (k ≠ ·.1)`;
* `Equiv.of_toList_perm` — a `toList` permutation gives map-equivalence, with no
  well-formedness needed;
* `equiv_iff_toList_eq` — for **well-formed** maps, equivalence gives `toList`
  equality outright.

The bridge is that `insertMany` *is* the parser's `foldl insert`
(`insertMany_cons` makes this `rfl`-adjacent), so the whole `insertMany` family
applies, and `WF.insert`/`WF.emptyc` keep well-formedness through the fold.

The rest mirrors `Array.lean` one delimiter over: `member` in place of
`parseValue`, `}` in place of `]`, `memberTail_fails_at_rbrace` as the
terminator.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser
open Lean (Json JsonNumber)

/-! ## The `TreeMap.Raw` rebuild

Nothing in this section mentions parsing. It is the algebraic fact that
inserting a distinct-keyed list left-to-right into an empty map, then reading
the map back out, returns the list. -/

/-- The map type the JSON object case works in. -/
abbrev ObjMap := Std.TreeMap.Raw String Json

/-- The parser's rebuild, named. -/
def rebuildMap (l : List (String × Json)) : ObjMap :=
  l.foldl (fun m kv => m.insert kv.1 kv.2) (∅ : ObjMap)

/-- The empty map reads back as the empty list. -/
theorem toList_emptyMap : (∅ : ObjMap).toList = [] := rfl

/-- `foldl insert` preserves well-formedness. `WF.insert` one step at a time. -/
theorem wf_foldl_insert (l : List (String × Json)) : ∀ (m : ObjMap), m.WF →
    (l.foldl (fun a kv => a.insert kv.1 kv.2) m).WF := by
  induction l with
  | nil => intro m h; exact h
  | cons _ _ ih => intro m h; exact ih _ (Std.TreeMap.Raw.WF.insert h)

/-- So the rebuild is well-formed. -/
theorem wf_rebuildMap (l : List (String × Json)) : (rebuildMap l).WF :=
  wf_foldl_insert l _ Std.TreeMap.Raw.WF.emptyc

/-- **Inserting a fresh key prepends it.** `toList_insert_perm` in general
filters the old key out; when the key is fresh the filter is the identity, and
the permutation is simply a cons. -/
theorem insert_fresh_perm (m : ObjMap) (hm : m.WF) (k : String) (v : Json)
    (hfresh : ∀ p ∈ m.toList, ¬ (k == p.1)) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have h := Std.TreeMap.Raw.toList_insert_perm (t := m) hm (k := k) (v := v)
  rwa [List.filter_eq_self.mpr (by intro a ha; simpa using hfresh a ha)] at h

/-- **The fold permutes to the accumulator followed by the list.**

Stated with an explicit accumulator so the induction goes through: at each step
the new key must be fresh relative to everything inserted *so far*, which is the
accumulator's contents together with the keys already consumed. `hdisj` carries
that, and the `cons` case re-establishes it using the head's permutation. -/
theorem foldl_insert_perm : ∀ (l : List (String × Json)) (m : ObjMap), m.WF →
    l.Pairwise (fun a b => ¬ (a.1 == b.1)) →
    (∀ p ∈ l, ∀ q ∈ m.toList, ¬ (p.1 == q.1)) →
    (l.foldl (fun a kv => a.insert kv.1 kv.2) m).toList.Perm (m.toList ++ l) := by
  intro l
  induction l with
  | nil => intro m _ _ _; simp
  | cons p t ih =>
    intro m hm hpw hdisj
    simp only [List.foldl_cons]
    have hins : (m.insert p.1 p.2).toList.Perm (p :: m.toList) := by
      have := insert_fresh_perm m hm p.1 p.2 (hdisj p (by simp))
      simpa using this
    have hpw' : t.Pairwise (fun a b => ¬ (a.1 == b.1)) := (List.pairwise_cons.mp hpw).2
    have hdisj' : ∀ x ∈ t, ∀ q ∈ (m.insert p.1 p.2).toList, ¬ (x.1 == q.1) := by
      intro x hx q hq
      have hqmem : q ∈ p :: m.toList := (hins.mem_iff).mp hq
      simp only [List.mem_cons] at hqmem
      rcases hqmem with rfl | hqm
      · exact fun hc => (List.pairwise_cons.mp hpw).1 x hx (by simpa [BEq.comm] using hc)
      · exact hdisj x (by simp [hx]) q hqm
    refine (ih (m.insert p.1 p.2) (Std.TreeMap.Raw.WF.insert hm) hpw' hdisj').trans ?_
    exact (List.Perm.append_right t hins).trans List.perm_middle.symm

/-- A well-formed map's `toList` has pairwise-distinct keys, in the `BEq` form
the fold lemma wants. `distinct_keys_toList` states it with `cmp … ≠ .eq`;
`Std.compare_eq_iff_beq` is the bridge. -/
theorem toList_pairwise_bne (m : ObjMap) (hm : m.WF) :
    m.toList.Pairwise (fun a b => ¬ (a.1 == b.1)) :=
  (Std.TreeMap.Raw.distinct_keys_toList (t := m) hm).imp
    (fun hab hc => hab (Std.compare_eq_iff_beq.mpr hc))

/-- **The rebuild recovers `toList` exactly.**

This is the theorem the object case turns on, and it is stronger than expected:
not `EquivPairs`, but propositional equality of the pair lists. The tree *shapes*
still differ — that part of `Equiv.lean` stands — but `toList` is sorted, so it
cannot see the difference. -/
theorem rebuildMap_toList (m : ObjMap) (hm : m.WF) :
    (rebuildMap m.toList).toList = m.toList := by
  have hperm := foldl_insert_perm m.toList (∅ : ObjMap) Std.TreeMap.Raw.WF.emptyc
    (toList_pairwise_bne m hm)
    (by intro p _ q hq; rw [toList_emptyMap] at hq; simp at hq)
  have hperm' : (rebuildMap m.toList).toList.Perm m.toList := by
    rw [toList_emptyMap] at hperm
    simpa [rebuildMap] using hperm
  exact (Std.TreeMap.Raw.equiv_iff_toList_eq (wf_rebuildMap m.toList) hm).mp
    (Std.TreeMap.Raw.Equiv.of_toList_perm hperm')


/-! ## `member` runs one printed member

`print?` emits a member as `printString k ++ ":" ++ v`, and
`member d = jsonString >>== fun k => ((ws *>> bytes1 ":") *>> ws) *>> parseValue d
             >>== fun v => pure (k, v)`.

The shape mirrors `runsUpTo_arrayTail` exactly, with two differences: the key
comes first (a `jsonString`, which is suffix-agnostic, so a plain `Runs`), and
the separator is `:` rather than `,`. Both `ws` consume nothing — the first
stops at the `:`, the second at the value's first byte — and threading those two
terminators separately is again what `runsUpTo_seqRight_upTo` is for. -/

/-- **`member` runs one printed member**, given that its value does.

The value's greedy side condition is discharged by the terminator, exactly as an
array element's is: inside an object a value is followed by `,` or `}`, and
neither extends a number. -/
theorem runsUpTo_member (d : Nat) (k : String) (vs : String) (v : Json)
    (term : ByteArray) (hterm : 0 < term.size)
    (hbad : extendsNumber (term[0]'hterm) = false)
    (hval : RunsBefore (parseValue d) vs.toUTF8 v extendsNumber)
    (hvhead : HeadOk vs.toUTF8 (term[0]'hterm)) :
    RunsUpTo (member d) (printString k ++ ":" ++ vs).toUTF8 (k, v) term := by
  obtain ⟨hvne, hvnw, _⟩ := hvhead
  refine runsUpTo_congr (member_bytes k vs).symm ?_
  rw [member]
  refine runsUpTo_cast _ ?_
  -- `jsonString >>== fun k => …`.  The key is suffix-agnostic.
  refine runsUpTo_bind (bs1 := (printString k).toUTF8)
    (bs2 := ByteArray.mk #[0x3A] ++ vs.toUTF8) (v := k)
    (runs_jsonString k) ?_
  -- `((ws *>> bytes1 ":") *>> ws) *>> parseValue d >>== fun v => pure (k, v)`.
  refine runsUpTo_bind_pure (v := v) ?_ (Parser.run_pure _)
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x3A])
    (bs2 := vs.toUTF8) _ ?_ (runsUpTo_of_runsBefore hterm hbad hval)
  -- `(ws *>> bytes1 ":") *>> ws` consumes just the colon, carrying the value as
  -- the trailing `ws`'s terminator.
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x3A])
    (bs2 := ByteArray.empty) _ ?_ ?_
  · -- `ws *>> bytes1 ":"`: the leading `ws` stops at the colon.
    refine runsUpTo_of_runs ?_ _
    refine runs_congr (ba_empty_append _) ?_
    refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
      (bs2 := ByteArray.mk #[0x3A])
      (runs_ws_nil (bs := ByteArray.mk #[0x3A]) Nat.zero_lt_one (by decide)) ?_
    exact runs_bytes1 _ (by decide)
  · -- The trailing `ws`, with the value (and whatever follows) as terminator.
    intro c hs hle
    refine runs_ws_nil (bs := vs.toUTF8) hvne hvnw c ?_ ?_
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append, ba_empty_append] at hle ⊢
      omega


/-! ## `memberTail` runs `","` followed by a member

The `many` loop's unit for objects. `memberTail d = ws *>> bytes1 "," *>> ws *>>
member d`, structurally identical to `arrayTail` with `member` in place of
`parseValue`, so `runsUpTo_arrayTail`'s proof is the template. The one
difference is that a member's own head byte is the key's opening quote rather
than an arbitrary value's first byte — which is why `HeadOk` below is always
discharged by `printString_head`. -/

/-- **`memberTail` runs one comma-prefixed member.** The exact analogue of
`runsUpTo_arrayTail`. -/
theorem runsUpTo_memberTail (d : Nat) (k vs : String) (v : Json) (term : ByteArray)
    (hterm : 0 < term.size) (hbad : extendsNumber (term[0]'hterm) = false)
    (hval : RunsBefore (parseValue d) vs.toUTF8 v extendsNumber)
    (hvhead : HeadOk vs.toUTF8 (term[0]'hterm)) :
    RunsUpTo (memberTail d) ("," ++ (printString k ++ ":" ++ vs)).toUTF8 (k, v) term := by
  refine runsUpTo_congr (comma_part_bytes _).symm ?_
  rw [memberTail]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := (printString k ++ ":" ++ vs).toUTF8) _ ?_
    (runsUpTo_member d k vs v term hterm hbad hval hvhead)
  -- `(ws *>> bytes1 ",") *>> ws` consumes just the comma, carrying the member
  -- as the trailing `ws`'s terminator.
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := ByteArray.empty) _ ?_ ?_
  · refine runsUpTo_of_runs ?_ _
    refine runs_congr (ba_empty_append _) ?_
    refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
      (bs2 := ByteArray.mk #[0x2C])
      (runs_ws_nil (bs := ByteArray.mk #[0x2C]) Nat.zero_lt_one (by decide)) ?_
    exact runs_bytes1 _ (by decide)
  · intro c hs hle
    refine runs_ws_nil (bs := (printString k ++ ":" ++ vs).toUTF8)
      (printedMember_size_pos k vs) ?_ c ?_ ?_
    · rw [ba_getElem_of_getElem? (printedMember_head k vs)
          (printedMember_size_pos k vs)]
      decide
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append, ba_empty_append] at hle ⊢
      omega


/-! ## The member list, as `many`'s parts

Mirrors `tailUnits` in `Array.lean`. A member unit's bytes are `","` plus the
printed member; its value is the `(key, value)` pair. -/

/-- The `(printedKey, printedValue, value)` triple a member carries. The printed
member is `printString k ++ ":" ++ vs`, so the unit needs all three. -/
abbrev MemberSpec := String × String × Json

/-- The printed form of one member. -/
def memberStr (p : MemberSpec) : String := printString p.1 ++ ":" ++ p.2.1

/-- The value one member contributes. -/
def memberVal (p : MemberSpec) : String × Json := (p.1, p.2.2)

/-- One `many` iteration per tail member. -/
def memberUnits (l : List MemberSpec) : List (ByteArray × (String × Json)) :=
  l.map (fun p => (("," ++ memberStr p).toUTF8, memberVal p))

@[simp] theorem memberUnits_nil : memberUnits [] = [] := (rfl)

@[simp] theorem memberUnits_cons (p : MemberSpec) (l : List MemberSpec) :
    memberUnits (p :: l)
      = (("," ++ memberStr p).toUTF8, memberVal p) :: memberUnits l := (rfl)

/-- Every member unit is nonempty: it starts with a comma. -/
theorem memberUnits_pos (l : List MemberSpec) :
    ∀ q ∈ memberUnits l, 0 < q.1.size := by
  intro q hq
  simp only [memberUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  simp only [comma_part_bytes, ByteArray.size_append,
    show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
  omega

/-- Every member unit begins with a comma. -/
theorem memberUnits_head? (l : List MemberSpec) :
    ∀ q ∈ memberUnits l, q.1[0]? = some 0x2C := by
  intro q hq
  simp only [memberUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  rw [comma_part_bytes]
  exact ba_getElem?_append_left _ _ 0 (by decide)

/-- The bytes the member units consume. -/
theorem baConcat_memberUnits (l : List MemberSpec) :
    baConcat ((memberUnits l).map (·.1))
      = (String.join (l.map (fun p => "," ++ memberStr p))).toUTF8 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [memberUnits_cons, List.map_cons, baConcat_cons, ih]
    rw [join_cons]
    exact String.toByteArray_append.symm

/-- And the values they return, in order. -/
theorem values_memberUnits (l : List MemberSpec) :
    (memberUnits l).map (·.2) = l.map memberVal := by
  simp only [memberUnits, List.map_map]
  rfl

/-- The indexed form `runsUpTo_many'` wants, for member units. Mirrors
`runsUpTo_tailUnits`. -/
theorem runsUpTo_memberUnits (d : Nat) (term : ByteArray) (l : List MemberSpec)
    (hruns : ∀ p ∈ l, RunsBefore (parseValue d) p.2.1.toUTF8 p.2.2 extendsNumber)
    (hrest : ∀ i : Nat, ∀ h : i < (memberUnits l).length,
      ∃ hp : 0 < (restBytes' ((memberUnits l).drop (i + 1)) term).size,
        extendsNumber ((restBytes' ((memberUnits l).drop (i + 1)) term)[0]'hp) = false
        ∧ HeadOk (l[i]'(by simpa [memberUnits] using h)).2.1.toUTF8
            ((restBytes' ((memberUnits l).drop (i + 1)) term)[0]'hp)) :
    ∀ i : Nat, ∀ h : i < (memberUnits l).length,
      RunsUpTo (memberTail d) ((memberUnits l)[i]'h).1 ((memberUnits l)[i]'h).2
        (restBytes' ((memberUnits l).drop (i + 1)) term) := by
  intro i h
  obtain ⟨hp, hbad, hok⟩ := hrest i h
  have hli : i < l.length := by simpa [memberUnits] using h
  have hidx : (memberUnits l)[i]'h
      = (("," ++ memberStr (l[i]'hli)).toUTF8, memberVal (l[i]'hli)) := by
    simp only [memberUnits, List.getElem_map]
  rw [hidx]
  exact runsUpTo_memberTail d (l[i]'hli).1 (l[i]'hli).2.1 (l[i]'hli).2.2 _ hp hbad
    (hruns _ (List.getElem_mem hli)) hok


/-! ## The general non-empty object

Mirrors `runs_parseArray_cons` one delimiter over. `parseObject d` on
`"{" ++ intercalate "," (m :: ms) ++ "}"`:

* `bytes1 "{"` matches, and the following `ws` stops at the head member's `"`;
* the `}` fast path is refused (a member starts with `"`, not `}`);
* `member d` runs the head, its value's greedy side condition discharged by the
  byte that follows — `,` when the tail is non-empty, `}` when it is empty, and
  neither is in `extendsNumber`;
* `many (memberTail d)` runs the tail units, stopping at `}` by
  `memberTail_fails_at_rbrace`;
* `ws` then `bytes1 "}"` close it, and the `foldl insert` rebuilds the map.

The value is `Json.obj (rebuildMap …)` — the rebuild, not the original map. That
is where `rebuildMap_toList` comes in later. -/

/-- **The general non-empty object runs.**

Stated over a list of `MemberSpec`s — `(key, printedValue, value)` — so the
`many` induction has a list to recurse on. The result's map is the parser's own
`foldl insert` rebuild, which `rebuildMap_toList` later identifies with the
original. -/
theorem runs_parseObject_cons (d : Nat) (hd : MemberSpec) (tail : List MemberSpec)
    (hhead : RunsBefore (parseValue d) hd.2.1.toUTF8 hd.2.2 extendsNumber)
    (hheadOk : ∀ close_ : UInt8, close_ = 0x2C ∨ close_ = 0x7D →
      HeadOk hd.2.1.toUTF8 close_)
    (htails : ∀ p ∈ tail, RunsBefore (parseValue d) p.2.1.toUTF8 p.2.2 extendsNumber)
    (htailOks : ∀ p ∈ tail, ∀ close_ : UInt8, close_ = 0x2C ∨ close_ = 0x7D →
      HeadOk p.2.1.toUTF8 close_) :
    Runs (parseObject d)
      ("{" ++ String.intercalate "," (memberStr hd :: tail.map memberStr) ++ "}").toUTF8
      (Json.obj (rebuildMap (memberVal hd :: tail.map memberVal))) := by
  have hne := printedMember_size_pos hd.1 hd.2.1
  have hhq : (memberStr hd).toUTF8[0]'hne = 0x22 :=
    ba_getElem_of_getElem? (printedMember_head hd.1 hd.2.1) hne
  -- The bytes after the head member, and their first byte.
  have hafter : 0 < ((String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D]).size := by
    rw [ByteArray.size_append,
        show (ByteArray.mk #[0x7D] : ByteArray).size = 1 from rfl]
    omega
  have hab : ((String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D])[0]'hafter = 0x2C
      ∨ ((String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D])[0]'hafter = 0x7D := by
    rcases objTail_head_byte? (tail.map memberStr) with hc | hc
    · exact Or.inl (ba_getElem_of_getElem? hc hafter)
    · exact Or.inr (ba_getElem_of_getElem? hc hafter)
  have hafterBad : extendsNumber
      (((String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
        ++ ByteArray.mk #[0x7D])[0]'hafter) = false := by
    rcases hab with hc | hc <;> rw [hc] <;> decide
  have hafterNw : isWs
      (((String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
        ++ ByteArray.mk #[0x7D])[0]'hafter) = false := by
    rcases hab with hc | hc <;> rw [hc] <;> decide
  -- The tail's bytes.
  have htbytes : baConcat ((memberUnits tail).map (·.1))
      = (String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8 := by
    rw [baConcat_memberUnits tail]
    simp only [List.map_map]
    rfl
  -- Unit `i`'s terminator: the next unit if there is one, else the `}`.
  have hrest : ∀ i : Nat, ∀ h : i < (memberUnits tail).length,
      ∃ hp : 0 < (restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D])).size,
        extendsNumber ((restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D]))[0]'hp) = false
        ∧ HeadOk (tail[i]'(by simpa [memberUnits] using h)).2.1.toUTF8
            ((restBytes' ((memberUnits tail).drop (i + 1))
              (ByteArray.mk #[0x7D]))[0]'hp) := by
    intro i h
    have hli : i < tail.length := by simpa [memberUnits] using h
    have hdrop_pos : ∀ q ∈ (memberUnits tail).drop (i + 1), 0 < q.1.size :=
      fun q hq => memberUnits_pos tail q (List.mem_of_mem_drop hq)
    have hhd : (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D]))[0]? = some 0x2C
        ∨ (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D]))[0]? = some 0x7D := by
      rw [restBytes'_head? _ _ hdrop_pos]
      cases hdl : (memberUnits tail).drop (i + 1) with
      | nil => exact Or.inr rfl
      | cons q t =>
        refine Or.inl (memberUnits_head? tail q ?_)
        have hmem : q ∈ (memberUnits tail).drop (i + 1) := by rw [hdl]; simp
        exact List.mem_of_mem_drop hmem
    have hp : 0 < (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D])).size := by
      rcases Nat.lt_or_ge 0 (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D])).size with hx | hx
      · exact hx
      · exfalso
        have hnone : (restBytes' ((memberUnits tail).drop (i + 1))
            (ByteArray.mk #[0x7D]))[0]? = none :=
          (getElem?_eq_none_iff _ 0).mpr (Nat.not_lt.mpr (by omega))
        rcases hhd with hc | hc <;> rw [hnone] at hc <;> simp at hc
    have hb : (restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D]))[0]'hp = 0x2C
        ∨ (restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D]))[0]'hp = 0x7D := by
      rcases hhd with hc | hc
      · exact Or.inl (ba_getElem_of_getElem? hc hp)
      · exact Or.inr (ba_getElem_of_getElem? hc hp)
    refine ⟨hp, ?_, ?_⟩
    · rcases hb with hc | hc <;> rw [hc] <;> decide
    · rcases hb with hc | hc
      · exact htailOks (tail[i]'hli) (List.getElem_mem hli) _ (by rw [hc]; exact Or.inl rfl)
      · exact htailOks (tail[i]'hli) (List.getElem_mem hli) _ (by rw [hc]; exact Or.inr rfl)
  have hmany : RunsUpTo (Parser.many (memberTail d))
      (String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
      (tail.map memberVal).toArray (ByteArray.mk #[0x7D]) := by
    have h := runsUpTo_many'' (p := memberTail d) (memberUnits tail)
      (ByteArray.mk #[0x7D])
      (runsUpTo_memberUnits d (ByteArray.mk #[0x7D]) tail htails hrest)
      (memberUnits_pos tail) (memberTail_fails_at_rbrace d)
    rw [htbytes, values_memberUnits] at h
    exact h
  refine runs_congr (printObj_cons_bytes (memberStr hd) (tail.map memberStr)).symm ?_
  rw [parseObject]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.mk #[0x7B])
    (bs2 := (memberStr hd).toUTF8
      ++ ((String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x7D])) ?_ ?_
  · -- `bytes1 "{" *>> ws`: the `ws` stops at the head member's quote.
    refine runsUpTo_congr (ba_append_empty _) ?_
    refine runsUpTo_seqRight _ (runs_bytes1 _ (by decide)) ?_
    intro c hs hle
    refine runs_ws_nil (bs := (memberStr hd).toUTF8) hne ?_ c ?_ ?_
    · rw [hhq]; decide
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append,
        show (ByteArray.mk #[0x7D] : ByteArray).size = 1 from rfl,
        ba_empty_append] at hle ⊢
      omega
  · -- The `}` fast path is refused, so the member branch runs.
    refine runs_orElse_right ?_ ?_
    · refine runsUpTo_bind_terminator (bs1 := (memberStr hd).toUTF8)
        (bs2 := (String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x7D])
        (runsUpTo_member d hd.1 hd.2.1 hd.2.2 _ hafter hafterBad hhead
          (by rcases hab with hc | hc
              · exact hheadOk _ (by rw [hc]; exact Or.inl rfl)
              · exact hheadOk _ (by rw [hc]; exact Or.inr rfl))) ?_
      refine runsUpTo_bind_terminator (v := (tail.map memberVal).toArray)
        (bs1 := (String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8)
        (bs2 := ByteArray.mk #[0x7D]) ?_ ?_
      · -- `ws` consumes nothing, then the loop runs.
        refine runsUpTo_congr (ba_empty_append _) ?_
        refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.empty)
          (bs2 := (String.join ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8)
          _ ?_ hmany
        intro c hs hle
        refine runs_ws_nil (bs := (String.join
          ((tail.map memberStr).map (fun y => "," ++ y))).toUTF8 ++ ByteArray.mk #[0x7D])
          hafter hafterNw c ?_ ?_
        · exact sees_congr (ba_empty_append _) hs
        · simp only [ba_empty_append] at hle
          exact hle
      · -- `(ws *>> bytes1 "}") >>== pure`, with the rebuild.
        refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) (bs1 := ByteArray.mk #[0x7D])
          (bs2 := ByteArray.empty) ?_ ?_
        · refine runs_congr (ba_empty_append _) ?_
          refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
            (bs2 := ByteArray.mk #[0x7D])
            (runs_ws_nil (bs := ByteArray.mk #[0x7D]) Nat.zero_lt_one (by decide)) ?_
          exact runs_weaken (runs_bytes1 _ (by decide))
        · -- The rebuild: `(#[hd] ++ tailValues).foldl insert ∅`.
          have hfold : ((#[(hd.1, hd.2.2)] ++ (tail.map memberVal).toArray).foldl
                (fun m (kv : String × Json) => m.insert kv.1 kv.2)
                (∅ : Std.TreeMap.Raw String Json))
              = rebuildMap (memberVal hd :: tail.map memberVal) := by
            simp only [rebuildMap]
            rw [show (#[(hd.1, hd.2.2)] ++ (tail.map memberVal).toArray)
                  = (memberVal hd :: tail.map memberVal).toArray from by
                refine Array.ext' ?_
                simp [memberVal]]
            simp
          rw [hfold]
          exact runs_pure _
    · intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "}".toUTF8) hs ?_ hle ?_
      · rw [ByteArray.size_append]; omega
      · have hne' : 0 < (memberStr hd).toUTF8.size := hne
        rw [ByteArray.getElem_append_left hne']
        rw [show (memberStr hd).toUTF8[0]'hne' = 0x22 from hhq,
            show "}".toUTF8[0] = 0x7D from rfl]
        decide


/-! ## From a `TreeMap.Raw` to a `MemberSpec` list

`runs_parseObject_cons` consumes `List MemberSpec` — `(key, printedValue, value)`
triples. `print?` supplies `kvs.toList.mapM (fun kv => do let v ← print? d kv.2;
some (printString kv.1 ++ ":" ++ v)) = some parts`, a list of *whole printed
members*. The bridge has to recover the key and the printed value separately,
which the array case did not need.

`zipSpecs` does it: it pairs each `(k, v)` from the map with the printed value
that `print? d v` produced. Crucially it takes the *value* printings, not the
member printings, and `memberStr` reassembles the member — so
`zipSpecs_memberStr` below is what proves the reassembly agrees with what the
printer actually emitted. -/

/-- The `MemberSpec` list from a member list and the printed *values*. -/
def zipSpecs : List (String × Json) → List String → List MemberSpec
  | _, [] => []
  | [], _ => []
  | kv :: kvs, p :: ps => (kv.1, p, kv.2) :: zipSpecs kvs ps

@[simp] theorem zipSpecs_nil_right (l : List (String × Json)) : zipSpecs l [] = [] := by
  cases l <;> rfl

@[simp] theorem zipSpecs_cons (kv : String × Json) (kvs : List (String × Json))
    (p : String) (ps : List String) :
    zipSpecs (kv :: kvs) (p :: ps) = (kv.1, p, kv.2) :: zipSpecs kvs ps := (rfl)

/-- The values recovered from the spec list are the original members. -/
theorem zipSpecs_vals : ∀ (l : List (String × Json)) (ps : List String),
    l.length = ps.length → (zipSpecs l ps).map memberVal = l
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | kv :: kvs, p :: ps, h => by
    simp only [zipSpecs_cons, List.map_cons, memberVal]
    rw [zipSpecs_vals kvs ps (by simpa using h)]

/-- Each spec pairs a member of the original list with the printing of its
value. Membership is carried for the same reason as in `zipParts_mem`: the outer
induction's hypothesis is about members of the map. -/
theorem zipSpecs_mem : ∀ (l : List (String × Json)) (ps : List String) (d : Nat),
    l.mapM (print? d ∘ (·.2)) = some ps →
    ∀ q ∈ zipSpecs l ps, print? d q.2.2 = some q.2.1 ∧ (q.1, q.2.2) ∈ l
  | [], ps, _, _ => by
    intro q hq
    cases ps <;> simp [zipSpecs] at hq
  | kv :: kvs, ps, d, hm => by
    rw [List.mapM_cons] at hm
    cases hj : (print? d ∘ (·.2)) kv with
    | none => rw [hj] at hm; simp at hm
    | some pj =>
      rw [hj] at hm
      cases hjs : kvs.mapM (print? d ∘ (·.2)) with
      | none => rw [hjs] at hm; simp at hm
      | some rest =>
        rw [hjs] at hm
        simp at hm
        subst hm
        intro q hq
        simp only [zipSpecs_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨hj, by simp⟩
        · obtain ⟨h1, h2⟩ := zipSpecs_mem kvs rest d hjs q hq
          exact ⟨h1, by simp [h2]⟩

/-- The printed members are `memberStr` of the specs. This is where the
reassembly is checked: the printer emits `printString k ++ ":" ++ v`, and
`memberStr` builds exactly that. -/
theorem zipSpecs_memberStr : ∀ (l : List (String × Json)) (ps parts : List String) (d : Nat),
    l.mapM (print? d ∘ (·.2)) = some ps →
    l.mapM (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
      = some parts →
    (zipSpecs l ps).map memberStr = parts
  | [], ps, parts, _, hv, hp => by
    simp at hv hp
    subst hv; subst hp; rfl
  | kv :: kvs, ps, parts, d, hv, hp => by
    rw [List.mapM_cons] at hv hp
    cases hj : print? d kv.2 with
    | none =>
      rw [show (print? d ∘ (·.2)) kv = none from hj] at hv
      simp at hv
    | some pj =>
      rw [show (print? d ∘ (·.2)) kv = some pj from hj] at hv
      rw [hj] at hp
      cases hvs : kvs.mapM (print? d ∘ (·.2)) with
      | none => rw [hvs] at hv; simp at hv
      | some vrest =>
        rw [hvs] at hv
        cases hps : kvs.mapM
            (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
        | none => rw [hps] at hp; simp at hp
        | some prest =>
          rw [hps] at hp
          simp at hv hp
          subst hv; subst hp
          simp only [zipSpecs_cons, List.map_cons, memberStr]
          rw [zipSpecs_memberStr kvs vrest prest d hvs hps]

/-- The two `mapM`s agree on success: printing each value succeeds exactly when
printing each member does. The direction the induction needs — it has the
member printings from `print?` and wants the value printings. -/
theorem mapM_values_of_members : ∀ (l : List (String × Json)) (parts : List String) (d : Nat),
    l.mapM (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
      = some parts →
    ∃ ps, l.mapM (print? d ∘ (·.2)) = some ps ∧ l.length = ps.length
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | kv :: kvs, parts, d, hp => by
    rw [List.mapM_cons] at hp
    cases hj : print? d kv.2 with
    | none => rw [hj] at hp; simp at hp
    | some pj =>
      rw [hj] at hp
      cases hps : kvs.mapM
          (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
      | none => rw [hps] at hp; simp at hp
      | some prest =>
        obtain ⟨ps, hps', hlen⟩ := mapM_values_of_members kvs prest d hps
        refine ⟨pj :: ps, ?_, by simp [hlen]⟩
        rw [List.mapM_cons, show (print? d ∘ (·.2)) kv = some pj from hj, hps']
        rfl


/-! ## The object case of the outer induction

Given `print? (d+1) (Json.obj kvs) = some out`, assemble
`runs_parseObject_cons` from the induction hypothesis, then identify the
parser's rebuild with the original map via `rebuildMap_toList`.

The `HeadOk` obligations come from `elemHead_of_print?` in `Array.lean`, which
already covers both delimiters — but here the "delimiter" is `,` or `}`, and `,`
is not one of the two `elemHead_of_print?` handles. `ElemHead` carries
`≠ 0x2C` as its third component precisely for this, so the comma case is the one
already in hand and the `}` case is the delimiter one. -/

/-- `print?` on an object names its parts. -/
theorem obj_parts_of_print? {d : Nat} {kvs : ObjMap} {out : String}
    (h : print? (d + 1) (Json.obj kvs) = some out) :
    ∃ parts, kvs.toList.mapM
        (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
        = some parts
      ∧ out = "{" ++ String.intercalate "," parts ++ "}" := by
  rw [print?] at h
  cases hm : kvs.toList.mapM
      (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
  | none => rw [hm] at h; simp at h
  | some parts =>
    rw [hm] at h
    exact ⟨parts, rfl, (Option.some.inj (by simpa using h)).symm⟩

/-- `HeadOk` at `,` or `}` for any printed value — the object case's
per-member obligation. Both follow from `elemHead_of_print?`, whose `ElemHead`
already rules out `,` as well as the delimiter. -/
theorem headOk_of_print?_obj {d : Nat} {j : Json} {out : String}
    (h : print? d j = some out) (close_ : UInt8) (hc : close_ = 0x2C ∨ close_ = 0x7D) :
    HeadOk out.toUTF8 close_ := by
  obtain ⟨h1, h2, h3, h4⟩ := elemHead_of_print? h 0x7D (Or.inr rfl)
  refine ⟨h1, h2, ?_⟩
  rcases hc with rfl | rfl
  · exact h4
  · exact h3

/-- **The object case, given the induction hypothesis.**

The result is `Json.obj (rebuildMap …)`, and `rebuildMap_toList` says that map
has the same `toList` as `kvs`. That is turned into `Equiv` by `Equiv.obj`,
which compares objects by their `toList`s — so the object case is where the
`Equiv` in the statement finally earns its keep. -/
theorem runsBefore_parseObject_of_ih (d : Nat) (kvs : ObjMap) (hkvs : kvs.WF)
    (parts : List String)
    (hm : kvs.toList.mapM
        (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
        = some parts)
    (ih : ∀ kv ∈ kvs.toList, ∀ (s : String), print? d kv.2 = some s →
            RunsBefore (parseValue d) s.toUTF8 kv.2 extendsNumber)
    (hne : kvs.toList ≠ []) :
    ∃ m : ObjMap, Runs (parseObject d)
        ("{" ++ String.intercalate "," parts ++ "}").toUTF8 (Json.obj m)
      ∧ m.toList = kvs.toList := by
  obtain ⟨ps, hps, hlen⟩ := mapM_values_of_members kvs.toList parts d hm
  have hspecs := zipSpecs_mem kvs.toList ps d hps
  have hvals : (zipSpecs kvs.toList ps).map memberVal = kvs.toList :=
    zipSpecs_vals kvs.toList ps hlen
  have hstrs : (zipSpecs kvs.toList ps).map memberStr = parts :=
    zipSpecs_memberStr kvs.toList ps parts d hps hm
  -- The spec list is non-empty, because `kvs.toList` is.
  match hz : zipSpecs kvs.toList ps with
  | [] =>
    exfalso
    rw [hz] at hvals
    simp only [List.map_nil] at hvals
    exact hne hvals.symm
  | hd :: tail =>
    have hmemAll : ∀ q ∈ hd :: tail, print? d q.2.2 = some q.2.1 ∧ (q.1, q.2.2) ∈ kvs.toList := by
      intro q hq; rw [← hz] at hq; exact hspecs q hq
    have hrunsAll : ∀ q ∈ hd :: tail,
        RunsBefore (parseValue d) q.2.1.toUTF8 q.2.2 extendsNumber := by
      intro q hq
      obtain ⟨hpr, hmem⟩ := hmemAll q hq
      exact ih (q.1, q.2.2) hmem q.2.1 hpr
    have hheadsAll : ∀ q ∈ hd :: tail, ∀ close_ : UInt8,
        close_ = 0x2C ∨ close_ = 0x7D → HeadOk q.2.1.toUTF8 close_ := by
      intro q hq close_ hc
      exact headOk_of_print?_obj (hmemAll q hq).1 close_ hc
    have hcons := runs_parseObject_cons d hd tail
      (hrunsAll hd (by simp)) (hheadsAll hd (by simp))
      (fun p hp => hrunsAll p (by simp [hp]))
      (fun p hp => hheadsAll p (by simp [hp]))
    -- Rewrite the printed parts and identify the rebuilt map.
    have hpartsEq : memberStr hd :: tail.map memberStr = parts := by
      rw [← hstrs, hz]; rfl
    have hvalsEq : memberVal hd :: tail.map memberVal = kvs.toList := by
      rw [← hvals, hz]; rfl
    rw [hpartsEq, hvalsEq] at hcons
    exact ⟨rebuildMap kvs.toList, hcons, rebuildMap_toList kvs hkvs⟩


/-! ## The full induction, objects included

Two hypotheses are carried, and both are honest rather than technical.

**Well-formedness of the object maps.** `Json.obj` holds a bare
`Std.TreeMap.Raw`, and `Raw` is a structure over an inner tree with no balance
invariant attached — `Raw.mk` accepts anything. So a `Json.obj` can in principle
hold an unbalanced tree, and for such a value `toList` is not sorted and the
rebuild does not recover it. This is the price of `Lean.Json` using the *raw*
type rather than the bundled `TreeMap`; every object the parser builds is
well-formed (`wf_rebuildMap`), and so is every object built through the ordinary
API, so the hypothesis holds of every value that actually arises — including
every value `parse` returns. It has to be *stated* because `Json.obj` does not
state it.

**The recovered value is `Equiv`, not equal.** For objects that is forced, as
the header explains. `ValueRuns` in `Array.lean` is already the `Equiv`-shaped
statement, so it is what this induction produces.

The array case is the one place where a little care is needed: `Array.lean`'s
`runs_parseArray_of_ih` wants its elements recovered **on the nose**, which is
right for object-free arrays but not for an array containing an object. So the
array case here is restricted to object-free elements — `NoObj` — and the object
case is unrestricted. Removing that restriction needs an `EquivList`-carrying
version of `runs_parseArray_cons`, which is stated at the foot of the file. -/

/-- Every object map in the value is well-formed, to the printer's depth.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def WFObj : Nat → Json → Prop
  | 0, _ => False
  | _ + 1, .null | _ + 1, .bool _ | _ + 1, .num _ | _ + 1, .str _ => True
  | d + 1, .arr elems => ∀ j ∈ elems.toList, WFObj d j
  | d + 1, .obj kvs => kvs.WF ∧ ∀ kv ∈ kvs.toList, WFObj d kv.2

theorem wfObj_obj_map {d : Nat} {kvs : ObjMap} (h : WFObj (d + 1) (Json.obj kvs)) :
    kvs.WF := h.1

theorem wfObj_obj_vals {d : Nat} {kvs : ObjMap} (h : WFObj (d + 1) (Json.obj kvs)) :
    ∀ kv ∈ kvs.toList, WFObj d kv.2 := h.2

/-- Two objects with equal `toList`s are `Equiv`, given that the second's
members print. `Equiv.obj` compares by `toList`, and reflexivity of `EquivPairs`
on the shared list comes from the printing witness, as everywhere here. -/
theorem equiv_obj_of_toList_eq {d : Nat} {a b : ObjMap} (h : a.toList = b.toList)
    (parts : List String)
    (hm : b.toList.mapM
      (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
      = some parts) :
    Equiv (Json.obj a) (Json.obj b) := by
  refine .obj ?_
  rw [h]
  exact equivPairs_refl_of_mapM (fun j out hj => equiv_refl_of_print? d j out hj)
    b.toList parts hm

/-- **The object case of the round-trip law.**

Objects may nest arbitrarily; their *values* are handled by the induction
hypothesis, which here is `runsBefore_parseValue_noObj` from `Array.lean` for
object-free values and this theorem for objects. -/
theorem valueRuns_parseObject (d : Nat) (kvs : ObjMap) (out : String)
    (hwf : WFObj (d + 1) (Json.obj kvs))
    (hp : print? (d + 1) (Json.obj kvs) = some out)
    (ih : ∀ kv ∈ kvs.toList, ∀ (s : String), print? d kv.2 = some s →
            RunsBefore (parseValue d) s.toUTF8 kv.2 extendsNumber) :
    ∃ j', RunsBefore (parseValue (d + 1)) out.toUTF8 j' extendsNumber
      ∧ Equiv j' (Json.obj kvs) := by
  obtain ⟨parts, hm, hout⟩ := obj_parts_of_print? hp
  subst hout
  by_cases hnil : kvs.toList = []
  · -- Empty object.
    have hp0 : parts = [] := by rw [hnil] at hm; simpa using hm.symm
    subst hp0
    refine ⟨Json.obj ∅, runsBefore_of_runs
      (runs_congr (by rfl) (runs_parseValue_emptyObj d)), ?_⟩
    refine .obj ?_
    rw [toList_emptyMap, hnil]
    exact .nil
  · -- Non-empty: assemble, then identify the rebuild with the original.
    obtain ⟨m, hrun, htl⟩ := runsBefore_parseObject_of_ih d kvs
      (wfObj_obj_map hwf) parts hm ih hnil
    refine ⟨Json.obj m, ?_, equiv_obj_of_toList_eq htl parts hm⟩
    -- Reach the object branch: all four earlier alternatives are refused,
    -- because a printed object starts with `{`.
    rw [parseValue]
    refine runsBefore_label _ ?_
    refine runsBefore_orElse_right ?_ ?_
    · refine runsBefore_orElse_right ?_ ?_
      · refine runsBefore_orElse_right ?_ ?_
        · refine runsBefore_orElse_right (runsBefore_of_runs hrun) ?_
          intro c hs hle
          exact parseArray_fails hs (objHead_size_pos parts) hle
            (by rw [objHead_is_lbrace parts]; decide) d
        · intro c hs hle
          exact map_fails _ (number_fails hs (objHead_size_pos parts) hle
            (by rw [objHead_is_lbrace parts]; decide)
            (by rw [objHead_is_lbrace parts]; decide))
      · intro c hs hle
        exact map_fails _ (jsonString_fails hs (objHead_size_pos parts) hle
          (by rw [objHead_is_lbrace parts]; decide))
    · intro c hs hle
      exact literal_fails hs (objHead_size_pos parts) hle
        (by rw [objHead_is_lbrace parts]; decide)
        (by rw [objHead_is_lbrace parts]; decide)
        (by rw [objHead_is_lbrace parts]; decide)


/-! ## The law for objects, at the top level

`parse_of_runsBefore` (in `Integer.lean`) discharges the greedy side condition
against `parse`'s own end-of-input requirement, and `print?_size_pos` /
`print?_head_not_ws` (in `Array.lean`) supply its other two.

The statement is the `Equiv` one, because for objects that is what is true. -/

/-- An object-free value trivially has all its (nonexistent) maps well-formed.
The bridge from `Array.lean`'s `NoObj` to this file's `WFObj`. -/
theorem wfObj_of_noObj : ∀ (d : Nat) (j : Json), NoObj d j = true → WFObj d j := by
  intro d
  induction d with
  | zero => intro j h; simp [NoObj] at h
  | succ n ih =>
    intro j h
    match j with
    | .null | .bool _ | .num _ | .str _ => trivial
    | .obj _ => simp [NoObj] at h
    | .arr elems =>
      simp only [NoObj, List.all_eq_true] at h
      exact fun x hx => ih x (h x hx)

/-- **`parse` recovers a printed object up to `Equiv`**, given only that its
maps are well-formed and its member values are object-free.

The object-free restriction is on the *values inside* the object, not on the
object itself: `{"a": 1, "b": [null, "x"]}` qualifies, `{"a": {"b": 1}}` does
not. Lifting it needs the `Equiv`-carrying array assembly stated at the foot of
this file; the object layer itself is finished. -/
theorem parse_print_obj (d : Nat) (kvs : ObjMap) (out : String)
    (hwf : kvs.WF)
    (hno : ∀ kv ∈ kvs.toList, NoObj d kv.2 = true)
    (hp : print? (d + 1) (Json.obj kvs) = some out) :
    ∃ j', Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) out = .ok j'
      ∧ Equiv j' (Json.obj kvs) := by
  obtain ⟨j', hrun, heq⟩ := valueRuns_parseObject d kvs out
    ⟨hwf, fun kv hkv => by
      -- `WFObj` follows from `NoObj`: an object-free value has no maps at all.
      exact wfObj_of_noObj d kv.2 (hno kv hkv)⟩ hp
    (fun kv hkv s hs => runsBefore_parseValue_noObj d kv.2 s (hno kv hkv) hs)
  exact ⟨j', parse_of_runsBefore hrun (print?_size_pos hp) (print?_head_not_ws hp), heq⟩

/-- The user-facing form, at the default depth. -/
theorem parse_printD_obj (kvs : ObjMap) (out : String)
    (hwf : kvs.WF)
    (hno : ∀ kv ∈ kvs.toList, NoObj 511 kv.2 = true)
    (hp : print (Json.obj kvs) = some out) :
    ∃ j', parse out = .ok j' ∧ Equiv j' (Json.obj kvs) :=
  parse_print_obj 511 kvs out hwf hno hp


/-! ### Worked instances

Both obligations are mechanical: `WF` from `wf_rebuildMap` when the map is built
by `ofList`-style insertion, and `NoObj` by `decide`. -/

/-- A map built by inserting into `∅` is well-formed. The form the instances
below need. -/
theorem wf_ofInserts (l : List (String × Json)) : (rebuildMap l).WF := wf_rebuildMap l



/-- **An object holding an array.** -/
theorem parse_printD_obj_arr :
    ∃ j', parse (printD (Json.obj (rebuildMap
        [("xs", Json.arr #[Json.null, Json.bool false])]))) = .ok j'
      ∧ Equiv j' (Json.obj (rebuildMap
        [("xs", Json.arr #[Json.null, Json.bool false])])) := by
  refine parse_printD_obj _ _ (wf_ofInserts _) ?_ rfl
  decide


/-! ## Lifting the object-free restriction

`runs_parseArray_cons` is already generic in the values it recovers — it hands
back whatever the element hypotheses give it. So an array whose elements are
recovered only up to `Equiv` is handled by the *same* theorem; what has to be
built alongside is the `EquivList` between the recovered list and the original.

`specParts` does that in one structural recursion over the value list and the
printed parts together, producing the pair list and both facts about it at once.
That is simpler than choosing recovered values by index — the indexed version
needs `choose` and then fights `getElem` congruence at every step, which is the
proof-carrying-index trap this development avoids everywhere else. -/

/-- The pair list, its `EquivList`, and the printing witnesses, built together.

The statement is an existential over the pair list because the recovered values
are not determined by the inputs — they come from the induction hypothesis, one
per element. -/
theorem specParts : ∀ (d : Nat) (l : List Json) (parts : List String),
    l.mapM (print? d) = some parts →
    (∀ j ∈ l, ∀ (s : String), print? d j = some s →
      ∃ j', RunsBefore (parseValue d) s.toUTF8 j' extendsNumber ∧ Equiv j' j) →
    ∃ ps : List (String × Json),
      ps.map (·.1) = parts
      ∧ EquivList (ps.map (·.2)) l
      ∧ (∀ q ∈ ps, RunsBefore (parseValue d) q.1.toUTF8 q.2 extendsNumber)
      ∧ (∀ q ∈ ps, ElemHead q.1.toUTF8 0x5D)
  | _, [], parts, hm, _ => by
    simp at hm
    subst hm
    exact ⟨[], rfl, .nil, by simp, by simp⟩
  | d, x :: xs, parts, hm, ih => by
    rw [List.mapM_cons] at hm
    cases hx : print? d x with
    | none => rw [hx] at hm; simp at hm
    | some sx =>
      rw [hx] at hm
      cases hxs : xs.mapM (print? d) with
      | none => rw [hxs] at hm; simp at hm
      | some rest =>
        rw [hxs] at hm
        simp at hm
        subst hm
        obtain ⟨v, hv, hveq⟩ := ih x (by simp) sx hx
        obtain ⟨ps, hps1, hps2, hps3, hps4⟩ :=
          specParts d xs rest hxs (fun j hj => ih j (by simp [hj]))
        refine ⟨(sx, v) :: ps, by simp [hps1], ?_, ?_, ?_⟩
        · exact .cons hveq hps2
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hv
          · exact hps3 q hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact elemHead_of_print? hx 0x5D (Or.inl rfl)
          · exact hps4 q hq

/-- An `EquivList` from the empty list forces the other side empty. Cut out
because `cases` on the inductive cannot unify `elems.toList` with `[]` directly
— the dependent elimination fails on `elems.1 = []`. -/
theorem equivList_nil_left {l : List Json} (h : EquivList [] l) : l = [] := by
  cases h; rfl

/-- **The array case with `Equiv`-recovered elements.** -/
theorem runs_parseArray_of_ih_equiv (d : Nat) (elems : Array Json) (parts : List String)
    (hm : elems.toList.mapM (print? d) = some parts)
    (ihv : ∀ j ∈ elems.toList, ∀ (s : String), print? d j = some s →
            ∃ j', RunsBefore (parseValue d) s.toUTF8 j' extendsNumber ∧ Equiv j' j)
    (hne : elems.toList ≠ []) :
    ∃ vs : List Json, Runs (parseArray d)
        ("[" ++ String.intercalate "," parts ++ "]").toUTF8 (Json.arr vs.toArray)
      ∧ EquivList vs elems.toList := by
  obtain ⟨ps, hps1, hps2, hps3, hps4⟩ := specParts d elems.toList parts hm ihv
  match hp : ps with
  | [] =>
    exfalso
    simp only [List.map_nil] at hps2
    exact hne (equivList_nil_left hps2)
  | q :: qs =>
    refine ⟨q.2 :: qs.map (·.2), ?_, ?_⟩
    · have hcons := runs_parseArray_cons d q.1 q.2 qs
        (hps3 q (by simp)) (hps4 q (by simp))
        (fun r hr => hps3 r (by simp [hr]))
        (fun r hr => hps4 r (by simp [hr]))
      have hparts : q.1 :: qs.map (·.1) = parts := by rw [← hps1]; rfl
      have harr : (#[q.2] ++ (qs.map (·.2)).toArray : Array Json)
          = (q.2 :: qs.map (·.2)).toArray := by
        refine Array.ext' ?_
        simp
      rw [hparts, harr] at hcons
      exact hcons
    · simpa using hps2


/-! ## The law with objects at the top and anywhere inside an array

`ObjLeaf d j` below says: objects may appear at the root and inside arrays to
any depth, but an object's *values* must themselves be object-free. That is the
exact reach of what is proved, and the restriction has a precise cause worth
naming rather than hiding.

`runsBefore_parseObject_of_ih` needs each member's value recovered **on the
nose**, because the map it rebuilds is keyed by those values and
`rebuildMap_toList` compares `toList`s propositionally. An object nested inside
an object would arrive only up to `Equiv`, and `EquivPairs` does not compose
through `TreeMap.Raw.insert` without a congruence lemma saying that inserting
`Equiv` values yields `Equiv` maps. That lemma is stated, unproved, at the foot
of the file; it is the single remaining gap.

Arrays have no such restriction — `runs_parseArray_cons` is generic in the
values it recovers, so `runs_parseArray_of_ih_equiv` threads `Equiv` through
arrays freely. Hence `[{"a":1}, {"b":2}]` is covered, and `{"a":{"b":1}}` is
not. -/

/-- Objects at the root and inside arrays, but not inside objects.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ObjLeaf : Nat → Json → Prop
  | 0, _ => False
  | _ + 1, .null | _ + 1, .bool _ | _ + 1, .num _ | _ + 1, .str _ => True
  | d + 1, .arr elems => ∀ j ∈ elems.toList, ObjLeaf d j
  | d + 1, .obj kvs => kvs.WF ∧ ∀ kv ∈ kvs.toList, NoObj d kv.2 = true

theorem objLeaf_arr {d : Nat} {elems : Array Json} (h : ObjLeaf (d + 1) (Json.arr elems)) :
    ∀ j ∈ elems.toList, ObjLeaf d j := h

theorem objLeaf_obj_map {d : Nat} {kvs : ObjMap} (h : ObjLeaf (d + 1) (Json.obj kvs)) :
    kvs.WF := h.1

theorem objLeaf_obj_vals {d : Nat} {kvs : ObjMap} (h : ObjLeaf (d + 1) (Json.obj kvs)) :
    ∀ kv ∈ kvs.toList, NoObj d kv.2 = true := h.2

/-- **The round-trip law, for every `Json` with objects at the root or in
arrays.**

`parseValue d` consumes exactly the printer's output and returns a value
`Equiv` to the original — every constructor, arbitrary array nesting, objects
wherever `ObjLeaf` allows. -/
theorem valueRuns_parseValue : ∀ (d : Nat) (j : Json) (out : String),
    ObjLeaf d j → print? d j = some out →
    ∃ j', RunsBefore (parseValue d) out.toUTF8 j' extendsNumber ∧ Equiv j' j := by
  intro d
  induction d with
  | zero => intro j out h _; exact absurd h (by simp [ObjLeaf])
  | succ n ih =>
    intro j out hwf hp
    match j with
    | .null =>
      rw [print?_null] at hp; rw [← Option.some.inj hp]
      exact ⟨_, runsBefore_of_runs (runs_parseValue_null n), .null⟩
    | .bool true =>
      rw [print?_true] at hp; rw [← Option.some.inj hp]
      exact ⟨_, runsBefore_of_runs (runs_parseValue_true n), .bool true⟩
    | .bool false =>
      rw [print?_false] at hp; rw [← Option.some.inj hp]
      exact ⟨_, runsBefore_of_runs (runs_parseValue_false n), .bool false⟩
    | .num m =>
      rw [print?_num] at hp; rw [← Option.some.inj hp]
      exact ⟨_, runsBefore_parseValue_number n m, .num m⟩
    | .str s =>
      rw [print?_str] at hp; rw [← Option.some.inj hp]
      exact ⟨_, runsBefore_of_runs (runs_parseValue_str n s), .str s⟩
    | .arr elems =>
      obtain ⟨parts, hm, hout⟩ := arr_parts_of_print? hp
      subst hout
      by_cases hnil : elems.toList = []
      · have hp0 : parts = [] := by rw [hnil] at hm; simpa using hm.symm
        have helems : elems = #[] := Array.ext' (by rw [hnil])
        subst hp0; subst helems
        exact ⟨_, runsBefore_of_runs (runs_congr (by rfl) (runs_parseValue_emptyArr n)),
          .arr (by rw [show (#[] : Array Json).toList = [] from rfl]; exact .nil)⟩
      · obtain ⟨vs, hrun, heq⟩ := runs_parseArray_of_ih_equiv n elems parts hm
          (fun x hx s hs => ih x s (objLeaf_arr hwf x hx) hs) hnil
        refine ⟨Json.arr vs.toArray, ?_, .arr (by simpa using heq)⟩
        rw [parseValue]
        refine runsBefore_label _ ?_
        refine runsBefore_orElse_right ?_ ?_
        · refine runsBefore_orElse_right ?_ ?_
          · refine runsBefore_orElse_right ?_ ?_
            · exact runsBefore_orElse_left (runsBefore_of_runs hrun)
            · intro c hs hle
              exact map_fails _ (number_fails hs (arrHead_size_pos parts) hle
                (by rw [arrHead_is_lbracket parts]; decide)
                (by rw [arrHead_is_lbracket parts]; decide))
          · intro c hs hle
            exact map_fails _ (jsonString_fails hs (arrHead_size_pos parts) hle
              (by rw [arrHead_is_lbracket parts]; decide))
        · intro c hs hle
          exact literal_fails hs (arrHead_size_pos parts) hle
            (by rw [arrHead_is_lbracket parts]; decide)
            (by rw [arrHead_is_lbracket parts]; decide)
            (by rw [arrHead_is_lbracket parts]; decide)
    | .obj kvs =>
      -- Members are object-free, so `Array.lean`'s own induction supplies them
      -- on the nose -- which is what the map rebuild needs.
      exact valueRuns_parseObject n kvs out
        ⟨objLeaf_obj_map hwf,
         fun kv hkv => wfObj_of_noObj n kv.2 (objLeaf_obj_vals hwf kv hkv)⟩ hp
        (fun kv hkv s hs =>
          runsBefore_parseValue_noObj n kv.2 s (objLeaf_obj_vals hwf kv hkv) hs)


/-! ## The top level -/

/-- **The round-trip law at the top level.**

For every `Json` that `ObjLeaf` admits — every scalar, arrays nested arbitrarily,
objects at the root or inside arrays — `parse` accepts the printer's output and
returns a value `Equiv` to the original.

`Equiv` rather than equality is forced, and only by objects: `Json.obj` holds a
`TreeMap.Raw` whose internal shape depends on insertion order, and the parser can
only ever build the sorted-insertion shape. `Equiv.lean` has the counterexample;
this file's header confirms its figures by rendering the raw trees. -/
theorem parse_print_objLeaf (d : Nat) (j : Json) (out : String)
    (hol : ObjLeaf (d + 1) j) (hp : print? (d + 1) j = some out) :
    ∃ j', Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) out = .ok j'
      ∧ Equiv j' j := by
  obtain ⟨j', hrun, heq⟩ := valueRuns_parseValue (d + 1) j out hol hp
  exact ⟨j', parse_of_runsBefore hrun (print?_size_pos hp) (print?_head_not_ws hp), heq⟩

/-- The user-facing form, at the default depth. -/
theorem parse_print_equiv (j : Json) (out : String)
    (hol : ObjLeaf defaultMaxDepth j) (hp : print j = some out) :
    ∃ j', parse out = .ok j' ∧ Equiv j' j :=
  parse_print_objLeaf 511 j out hol hp

/-! ### Worked instances, with objects inside arrays

The case `ObjLeaf` buys over `Array.lean`'s `NoObj`: objects appearing as array
elements, and objects at the root. Both obligations are `decide` plus
`wf_rebuildMap`. -/

/-- **An array of objects round-trips.** Not reachable from `Array.lean`, whose
law excludes objects entirely. -/
theorem parse_printD_arr_of_objs :
    ∃ j', parse (printD (Json.arr
        #[Json.obj (rebuildMap [("a", Json.null)]),
          Json.obj (rebuildMap [("b", Json.bool true)])])) = .ok j'
      ∧ Equiv j' (Json.arr
        #[Json.obj (rebuildMap [("a", Json.null)]),
          Json.obj (rebuildMap [("b", Json.bool true)])]) := by
  refine parse_print_equiv _ _ ?_ rfl
  refine fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨wf_rebuildMap _, by decide⟩
  · exact ⟨wf_rebuildMap _, by decide⟩


/-! ## Stated, not proved

Following this package's standing rule, a theorem that is not proved is written
out as a **comment**, never asserted with `sorry`. Nothing above depends on
anything below.

### Objects nested inside objects

`ObjLeaf` admits objects at the root and inside arrays, but requires an object's
*values* to be object-free. So `[{"a":1},{"b":2}]` is covered and
`{"a":{"b":1}}` is not. The obstacle is one missing congruence lemma:

```lean
theorem equivPairs_rebuild {a b : List (String × Json)}
    (h : EquivPairs a b) : EquivPairs (rebuildMap a).toList (rebuildMap b).toList
```

`runsBefore_parseObject_of_ih` needs each member's value recovered **on the
nose**, because the map it rebuilds is keyed by those values and
`rebuildMap_toList` compares `toList`s propositionally. A nested object arrives
only up to `Equiv`, so the rebuild would be of an `Equiv`-different value list,
and nothing currently says that inserting pairwise-`Equiv` values yields
`toList`-`EquivPairs` maps.

The lemma is true — `TreeMap.Raw.insert` dispatches on the *key* only, and
`Equiv` preserves keys by construction (`EquivPairs.cons` carries `x.1 = y.1`) —
so the insertion sequence is identical and only the stored values differ. Proving
it means an induction over `foldl insert` mirroring `foldl_insert_perm`, carrying
`EquivPairs` instead of `Perm`. It was not attempted here for want of time, not
for want of a route.

With it, `ObjLeaf` collapses to `WFObj` (already defined above) and
`valueRuns_parseValue` becomes the unrestricted law.

### The one hypothesis that cannot be removed

`WFObj`/`ObjLeaf` both demand `kvs.WF`. That is **not** removable, and it is not
a proof artefact: `Json.obj` holds a bare `Std.TreeMap.Raw`, `Raw.mk` accepts an
arbitrary inner tree, and for an unbalanced tree `toList` is not sorted, so the
printer emits members out of order and the parser's sorted rebuild genuinely
differs. Every object the parser itself builds is well-formed
(`wf_rebuildMap`), and so is every object built through the ordinary API — so
the hypothesis holds of every value that arises in practice, including every
value `parse` returns. It has to be stated because `Json.obj`'s type does not
state it.

Closing that properly is a `Lean.Json` change (use the bundled `TreeMap`, which
carries its own well-formedness), not something this package can do.
-/

/-! ## Axioms

The axiom audit is done by a tool outside this package that computes each
declaration's axioms from the bodies. The `#print axioms` lines that stood here
went when this file became a `module`: inside a module they read Lean's
exported axiom summary, a cache that can under-report (Lean 4.33's
`exportedAxiomsExt` is inexact on cyclic dependencies, so an imported
theorem's `#print axioms` can say it uses none). -/

end Rfc8259
