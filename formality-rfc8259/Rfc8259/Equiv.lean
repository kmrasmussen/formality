-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.LeanJson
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
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.LeanJson
import all Rfc8259.Lexical

public section

/-!
# Content equality on `Json` (RFC 8259 §4)

## Why this module exists

The round-trip law one *wants* to state is

```lean
theorem parse_print (j : Json) (out : String) (h : print j = some out) :
    parse out = .ok j
```

and it is **false**. Not hard — false. The reason is worth writing down, because
it is a fact about the data model rather than a gap in the proof.

`Json.obj` holds a `Std.TreeMap.Raw String Json`. A `TreeMap.Raw` is a balanced
search tree, and its *internal shape* is a function of the order keys were
inserted, not of the set of pairs it holds. The parser reads members
left-to-right out of printed text, and the printer emits them in `toList` order,
which is sorted. So the parser can only ever construct the shape that sorted
insertion produces, while a `Json.obj` handed to the printer may have been built
in any order at all.

A concrete counterexample, found by exhaustive search over permutations of key
sets of size 3-6 (606 of them fail; the smallest failure is at size 4):

```
j = Json.obj (empty |>.insert "b" .. |>.insert "c" .. |>.insert "d" ..
                    |>.insert "a" ..)

print j  = {"a":null,"b":null,"c":null,"d":null}    -- correct, and sorted
parse it = the same four pairs                       -- semantically right

  shape of j's tree:      (((.a.)b.)c(.d.))
  shape of the reparse:   ((.a.)b(.c(.d.)))          -- different
```

Both trees contain exactly the pairs `a,b,c,d` mapped to `null`. They are the
same JSON object under any reading of RFC 8259 §4, which describes an object as
an *unordered collection of name/value pairs* and says nothing about balance.
The inequality is an artefact of the representation.

So the honest law is round-trip **up to content equality**, and this module
supplies the equality it is stated with.

## Why not `==`

`Lean.Json` has a `BEq` instance that does compare by content, so
`parse (print j) == j` evaluates to `true` on the counterexample above. It is
useless here: the instance is `private partial def beq'`, and a `partial def`
compiles to an opaque constant whose defining equations are never given to the
kernel. Nothing can be proved about it — the same wall that made this package
re-derive the parser and printer in the first place.

`Rfc8259.eqJ'` (in `KernelChecked.lean`) is a fuelled decidable version, used for
`decide`-checked round trips on concrete values. Being a `Bool` carrying a fuel
parameter makes it awkward to do induction over.

`Equiv` below is the third form and the one general theorems are stated with: a
`Prop`, defined as an ordinary inductive, so it comes with a structural
recursor.
-/

namespace Rfc8259
open Parse

open Lean (Json JsonNumber)

/-! ## The relation

Arrays are compared elementwise and in order — order *is* semantic for a JSON
array (§5). Objects are compared as their `toList`s, which are sorted by key, so
two objects are equivalent when they carry the same keys in the same sorted
order with equivalent values. That is the right notion: §4 calls an object an
unordered collection, and sorting canonicalises the order away.

The list-level relations sit in the same `mutual` block rather than being
expressed through a `Forall₂` combinator: `List.Forall₂` is not in core Lean,
and spelling the pointwise lifting out as its own inductive keeps every
occurrence of `Equiv` strictly positive, while giving the induction principle
the recursive cases the round-trip proof needs.
-/

mutual

/-- Content equality on `Json`, ignoring `TreeMap.Raw` balance. -/
inductive Equiv : Json → Json → Prop where
  | null : Equiv .null .null
  | bool (b : Bool) : Equiv (.bool b) (.bool b)
  | num (n : JsonNumber) : Equiv (.num n) (.num n)
  | str (s : String) : Equiv (.str s) (.str s)
  | arr {a b : Array Json} (h : EquivList a.toList b.toList) :
      Equiv (.arr a) (.arr b)
  | obj {a b : Std.TreeMap.Raw String Json} (h : EquivPairs a.toList b.toList) :
      Equiv (.obj a) (.obj b)

/-- Pointwise `Equiv` on lists of values: same length, equivalent elementwise. -/
inductive EquivList : List Json → List Json → Prop where
  | nil : EquivList [] []
  | cons {x y : Json} {xs ys : List Json}
      (hd : Equiv x y) (tl : EquivList xs ys) : EquivList (x :: xs) (y :: ys)

/-- Pointwise on lists of members: keys equal on the nose, values equivalent. -/
inductive EquivPairs : List (String × Json) → List (String × Json) → Prop where
  | nil : EquivPairs [] []
  | cons {x y : String × Json} {xs ys : List (String × Json)}
      (hk : x.1 = y.1) (hv : Equiv x.2 y.2) (tl : EquivPairs xs ys) :
      EquivPairs (x :: xs) (y :: ys)

end

/-! ## Reflexivity

`refl` is what the round-trip proof leans on: the scalar cases of the induction
produce a value that is literally the one printed, and reflexivity is how that
discharges the goal.

Getting it needs care, for exactly the reason `print?` does. `Json.arr` holds an
`Array Json` and `Json.obj` a `TreeMap.Raw`; neither `a.toList` nor `m.toList`
is a constructor argument the structural checker can see as smaller than the
value containing it, so a direct recursion over `Json` is rejected with "could
not find a decreasing measure".

The way through is to recurse on the *printer's own budget* instead. The
round-trip theorem always has `print? d j = some out` in hand, and that
hypothesis already witnesses that `d` levels suffice for `j`. So reflexivity is
proved in the form actually needed — "if the printer got this far, the value is
equivalent to itself" — by induction on `d`, with `print?`'s equations supplying
the recursive structure. -/

/-- Pointwise reflexivity for a list of values, given that each one printed.
Cut out as its own lemma because `induction a.toList` inside the main proof
cannot generalise the `a.toList` occurrences in the hypothesis. -/
theorem equivList_refl_of_mapM {d : Nat}
    (ih : ∀ (j : Json) (out : String), print? d j = some out → Equiv j j) :
    ∀ (l : List Json) (parts : List String),
      l.mapM (print? d) = some parts → EquivList l l
  | [], _, _ => .nil
  | x :: xs, parts, hm => by
    rw [List.mapM_cons] at hm
    cases hx : print? d x with
    | none => rw [hx] at hm; simp at hm
    | some sx =>
      rw [hx] at hm
      cases hxs : xs.mapM (print? d) with
      | none => rw [hxs] at hm; simp at hm
      | some rest =>
        exact .cons (ih x sx hx) (equivList_refl_of_mapM ih xs rest hxs)

/-- The member counterpart of `equivList_refl_of_mapM`. -/
theorem equivPairs_refl_of_mapM {d : Nat}
    (ih : ∀ (j : Json) (out : String), print? d j = some out → Equiv j j) :
    ∀ (l : List (String × Json)) (parts : List String),
      l.mapM (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
        = some parts → EquivPairs l l
  | [], _, _ => .nil
  | x :: xs, parts, hm => by
    rw [List.mapM_cons] at hm
    cases hx : print? d x.2 with
    | none => simp [hx] at hm
    | some sx =>
      simp only [hx] at hm
      cases hxs : xs.mapM
          (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
      | none => rw [hxs] at hm; simp at hm
      | some rest =>
        exact .cons rfl (ih x.2 sx hx) (equivPairs_refl_of_mapM ih xs rest hxs)

theorem equiv_refl_of_print? : ∀ (d : Nat) (j : Json) (out : String),
    print? d j = some out → Equiv j j := by
  intro d
  induction d with
  | zero => intro j out h; simp [print?] at h
  | succ d ih =>
    intro j out h
    cases j with
    | null => exact .null
    | bool b => exact .bool b
    | num n => exact .num n
    | str s => exact .str s
    | arr a =>
      refine .arr ?_
      rw [print?] at h
      cases hm : a.toList.mapM (print? d) with
      | none => rw [hm] at h; simp at h
      | some parts => exact equivList_refl_of_mapM ih a.toList parts hm
    | obj m =>
      refine .obj ?_
      rw [print?] at h
      cases hm : m.toList.mapM
          (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
      | none => rw [hm] at h; simp at h
      | some parts => exact equivPairs_refl_of_mapM ih m.toList parts hm

end Rfc8259
