-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.ValueRoundTrip
public import Rfc8259.ListJson
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Lexical
import all Rfc8259.ListJson
import all Rfc8259.Number
import all Rfc8259.RoundTrip
import all Rfc8259.StringRT
import all Rfc8259.Value
import all Rfc8259.ValueRoundTrip

public section

/-!
# What the member-list reader returns for a printed document

`JsonValue.parse_print` (`ValueRoundTrip.lean`) is the round trip for the
stack's value: `print j = some out → JsonValue.parse out = .ok j`. A JOSE
relying party does not read with `JsonValue.parse`, though: it reads with
`ListJson.parse` (through `Jose.Json.parse`), which also keeps each number's
*spelling*. This file states what that reader returns for a printed document:

* `ListJson.parse_print` — for **every** value: the reader accepts the text,
  and what it returns forgets to `j` (`toValue`). So every document the
  printer writes is read, members in order, repeats kept, every string and
  every number's value as written.
* `ListJson.parse_print_numFree` — for every value **with no number in it**
  (objects of strings, the JOSE header among them): the reader returns exactly
  `ofValue j`, the value constructor for constructor. Nothing is left to the
  spelling, because there is none.

Both are corollaries of the `JsonValue` round trip and the simulation
`JsonValue.parse_eq_listJson`; neither is a second proof about the parser.

**What is not stated: the spelling of a printed number.** For a value with
numbers, the reader's spellings are those the printer wrote (`printNumber n`),
but saying so needs the round trip redone for `ListJson`'s group (its
`capture` of the number's bytes), and no consumer needs it yet: JOSE reads
its numbers (`exp`, `iat`) by spelling from documents *it did not print*.
`ofValue` writes `printNumber n` as the spelling, so the day it is proved, the
statement is `parse_print_numFree` without its hypothesis.

Imports no `Lean*` module (FP-ed7jsfqn, goal FP-vpemghft).
-/

namespace Rfc8259
open Parse

namespace JsonValue

mutual
/-- **No number anywhere in the value** — objects and arrays of strings,
booleans and `null`. -/
def numFree : JsonValue → Bool
  | .null => true
  | .bool _ => true
  | .num _ => false
  | .str _ => true
  | .arr items => numFreeItems items
  | .obj ms => numFreeMembers ms

/-- `numFree` of every item. -/
def numFreeItems : List JsonValue → Bool
  | [] => true
  | x :: xs => numFree x && numFreeItems xs

/-- `numFree` of every member's value. -/
def numFreeMembers : List (String × JsonValue) → Bool
  | [] => true
  | (_, v) :: ms => numFree v && numFreeMembers ms
end

end JsonValue

namespace ListJson

mutual
/-- **A `JsonValue` as written by the printer**: the same shape, constructor
for constructor, each number spelled as `printNumber` writes it. -/
def ofValue : JsonValue → ListJson
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n (printNumber n)
  | .str s => .str s
  | .arr items => .arr (ofValueItems items)
  | .obj ms => .obj (ofValueMembers ms)

/-- `ofValue` on each item. -/
def ofValueItems : List JsonValue → List ListJson
  | [] => []
  | x :: xs => ofValue x :: ofValueItems xs

/-- `ofValue` on each member's value; names and order unchanged. -/
def ofValueMembers : List (String × JsonValue) → List (String × ListJson)
  | [] => []
  | (k, v) :: ms => (k, ofValue v) :: ofValueMembers ms
end

mutual
/-- `ofValue` is a right inverse of `toValue`. -/
theorem toValue_ofValue : ∀ j : JsonValue, toValue (ofValue j) = j
  | .null => rfl
  | .bool _ => rfl
  | .num _ => rfl
  | .str _ => rfl
  | .arr items => by
      simp only [ofValue, toValue]; rw [toValueItems_ofValueItems items]
  | .obj ms => by
      simp only [ofValue, toValue]; rw [toValueMembers_ofValueMembers ms]

theorem toValueItems_ofValueItems : ∀ items : List JsonValue,
    toValueItems (ofValueItems items) = items
  | [] => rfl
  | x :: xs => by
      simp only [ofValueItems, toValueItems]
      rw [toValue_ofValue x, toValueItems_ofValueItems xs]

theorem toValueMembers_ofValueMembers : ∀ ms : List (String × JsonValue),
    toValueMembers (ofValueMembers ms) = ms
  | [] => rfl
  | (k, v) :: ms => by
      simp only [ofValueMembers, toValueMembers]
      rw [toValue_ofValue v, toValueMembers_ofValueMembers ms]
end

mutual
/-- **Without numbers, a value as written is determined by the value it
stands for**: `toValue` forgets only spellings, and a number-free value has
none. -/
theorem eq_ofValue_of_numFree : ∀ l : ListJson, l.toValue.numFree = true → l = ofValue l.toValue
  | .null, _ => rfl
  | .bool _, _ => rfl
  | .num _ _, h => by simp [toValue, JsonValue.numFree] at h
  | .str _, _ => rfl
  | .arr items, h => by
      simp only [toValue, JsonValue.numFree, ofValue] at h ⊢
      rw [← eq_ofValueItems_of_numFree items h]
  | .obj ms, h => by
      simp only [toValue, JsonValue.numFree, ofValue] at h ⊢
      rw [← eq_ofValueMembers_of_numFree ms h]

theorem eq_ofValueItems_of_numFree : ∀ items : List ListJson,
    JsonValue.numFreeItems (toValueItems items) = true → items = ofValueItems (toValueItems items)
  | [], _ => rfl
  | x :: xs, h => by
      simp only [toValueItems, JsonValue.numFreeItems, Bool.and_eq_true] at h
      simp only [toValueItems, ofValueItems]
      rw [← eq_ofValue_of_numFree x h.1, ← eq_ofValueItems_of_numFree xs h.2]

theorem eq_ofValueMembers_of_numFree : ∀ ms : List (String × ListJson),
    JsonValue.numFreeMembers (toValueMembers ms) = true → ms = ofValueMembers (toValueMembers ms)
  | [], _ => rfl
  | (k, v) :: ms, h => by
      simp only [toValueMembers, JsonValue.numFreeMembers, Bool.and_eq_true] at h
      simp only [toValueMembers, ofValueMembers]
      rw [← eq_ofValue_of_numFree v h.1, ← eq_ofValueMembers_of_numFree ms h.2]
end

/-- **The member-list reader accepts every printed document, and reads it
back to the value printed** (up to spelling): for every `JsonValue` `j`,
objects in objects and repeated names included. From `JsonValue.parse_print`
across `JsonValue.parse_eq_listJson`. -/
theorem parse_print {j : JsonValue} {out : String} (h : JsonValue.print j = some out) :
    ∃ l, parse out = .ok l ∧ l.toValue = j := by
  have hp := JsonValue.parse_print h
  rw [JsonValue.parse_eq_listJson] at hp
  cases hl : parse out with
  | ok l => rw [hl] at hp; exact ⟨l, rfl, by injection hp⟩
  | error e => rw [hl] at hp; cases hp

/-- **For a printed document with no number in it, the member-list reader
returns exactly the value printed** — `ofValue j`, constructor for
constructor: every member, in order, repeats kept, every string as printed.
The documents a JOSE producer prints (its protected header, an object of
strings) are of this kind; `Jose.Jws.headerReadsBack` is this theorem read
through `Jose.Json.parse`. -/
theorem parse_print_numFree {j : JsonValue} {out : String} (h : JsonValue.print j = some out)
    (hj : j.numFree = true) : parse out = .ok (ofValue j) := by
  obtain ⟨l, hl, rfl⟩ := parse_print h
  rw [hl, ← eq_ofValue_of_numFree l hj]

end ListJson

end Rfc8259
