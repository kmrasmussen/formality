-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section

/-!
# The repeat detector: one, for every list of names in the tree

Three standards in this package's reach say a list of names must not repeat,
and each once had its own detector:

* RFC 8259 §4 ("The names within an object SHOULD be unique") and RFC 7515
  §4 / RFC 7517 §4 / RFC 7519 §4 (a reader may refuse a repeated member
  name) — `Rfc8259.ListJson.duplicateName?`;
* RFC 9110 §5.3 ("A sender MUST NOT generate multiple field lines with the
  same name in a message") — `Rfc9112.Request.repeatedName?` here, and
  `formality-tls`'s `Http.firstRepeat?` (2026-11-10), which can adopt this one.

`firstRepeated` names the first element that occurs again later, and is `none`
**exactly** when the list has no repeats (`firstRepeated_eq_none_iff`) — the
theorem a caller needs to turn "the check passed" into `List.Nodup`. What it
names is really repeated (`firstRepeated_some`).

The plausible wrong version, which `ListJson.detectorSpec` rejects, compares
neighbours only — correct on a sorted list, which is what a name list read
out of a tree map is.
-/

namespace Parse

/-- The first element of `ns` that occurs again later in it, if any.
`@[expose]`d PENDING (value computation, not interface): formality-json's suite
evaluates a closed decode through it by `rfl` (`JsonTest.decode_escalation`);
`firstRepeated_eq_none_iff` and `firstRepeated_some` are its specification. -/
@[expose] def firstRepeated {α : Type} [BEq α] : List α → Option α
  | [] => none
  | n :: rest => if rest.contains n then some n else firstRepeated rest

/-- **`firstRepeated` finds a repeat exactly when there is one.** -/
theorem firstRepeated_eq_none_iff {α : Type} [BEq α] [LawfulBEq α] (ns : List α) :
    firstRepeated ns = none ↔ ns.Nodup := by
  induction ns with
  | nil => simp [firstRepeated]
  | cons n rest ih =>
    simp only [firstRepeated, List.nodup_cons]
    by_cases h : rest.contains n = true
    · simp only [h, ite_true, reduceCtorEq, false_iff, not_and]
      intro hn; exact absurd (List.contains_iff_mem.mp h) hn
    · simp only [h, Bool.false_eq_true, ite_false, ih]
      have : n ∉ rest := fun hm => h (List.contains_iff_mem.mpr hm)
      simp [this]

/-- What `firstRepeated` names really is repeated. -/
theorem firstRepeated_some {α : Type} [BEq α] [LawfulBEq α] {ns : List α} {n : α}
    (h : firstRepeated ns = some n) : 2 ≤ ns.count n := by
  induction ns with
  | nil => simp [firstRepeated] at h
  | cons m rest ih =>
    simp only [firstRepeated] at h
    split at h
    · rename_i hc
      cases h
      have := List.count_pos_iff.mpr (List.contains_iff_mem.mp hc)
      rw [List.count_cons_self]; omega
    · have := ih h
      rw [List.count_cons]; split <;> omega

end Parse
