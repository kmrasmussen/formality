-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.LocalPath
public import Html.Url
import Html.Theory

public section
@[expose] section

/-!
# Every `Url.path` is a `LocalPath`

`Html.Url.path` is the constructor a site uses for its own links and redirects.
`toString_no_scheme_relative` (in `Html.Theory`) already says its render never
begins `//`. That is one of the two things a same-origin redirect target needs;
the other is that no character in it is one a browser rewrites (`\`, tab, CR,
LF). This module states both at once, against the grammar the rest of the tree
uses for "a path on this site": `Url.isLocalPath`.

So a site whose redirect type renders through `Url.path` hands every redirect
it makes a `LocalPath` *for free* — and RFC 9700's open-redirect clause, stated
over `Location` strings, is discharged for it by this theorem rather than route
by route.
-/

-- formality-url's namespace, opened from the root: inside `namespace Html`,
-- `Url` is this package's own `Html.Url` (the link type), which shadows it.
open Url

namespace Html

private theorem isUnreserved_ascii (c : Char) (h : isUnreserved c = true) : c.toNat < 128 := by
  unfold isUnreserved at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h) | h) | h) | h) <;>
    (try subst h) <;> (try decide) <;>
    (simp only [Char.le_def, UInt32.le_iff_toNat_le] at h1 h2; simp at h2; omega)

private theorem isUnreserved_table :
    ∀ n < 128, isUnreserved (Char.ofNat n) = true → isUnreservedChar (Char.ofNat n) = true := by
  decide

/-- `Html.isUnreserved` admits only RFC 3986 unreserved characters. -/
theorem isUnreserved_rfc3986 (c : Char) (h : isUnreserved c = true) :
    isUnreservedChar c = true := by
  have := isUnreserved_table c.toNat (isUnreserved_ascii c h) (by rwa [Char.ofNat_toNat])
  rwa [Char.ofNat_toNat] at this

private theorem mem_intercalate1 {s c : Char} :
    ∀ {ls : List (List Char)}, c ∈ [s].intercalate ls → c = s ∨ ∃ l ∈ ls, c ∈ l
  | [], h => by simp at h
  | [l], h => by rw [List.intercalate_singleton] at h; exact Or.inr ⟨l, by simp, h⟩
  | l :: l' :: rest, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨l, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate1 h with h | ⟨m, hm, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hc⟩

private theorem joinSlash_chars :
    ∀ (segs : List String) (c : Char), c ∈ (joinSlash segs).toList → c = '/' ∨ ∃ s ∈ segs, c ∈ s.toList
  | [], c, h => by simp [joinSlash] at h
  | [s], c, h => by simp only [joinSlash] at h; exact Or.inr ⟨s, by simp, h⟩
  | s :: t :: rest, c, h => by
    simp only [joinSlash, String.toList_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨s, by simp, h⟩
    · simp at h; exact Or.inl h
    · rcases joinSlash_chars (t :: rest) c h with h | ⟨m, hm, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hc⟩

/-- An encoded character is in the path/query alphabet. -/
private theorem encoded_ok (c : Char) (h : isUnreserved c = true ∨ c = '%') :
    isPathQueryChar c = true := by
  unfold isPathQueryChar
  rcases h with h | h
  · simp [isUnreserved_rfc3986 c h]
  · subst h; decide

private theorem percentEncodePath_chars (p : String) :
    ∀ c ∈ (percentEncodePath p).toList, isPathQueryChar c = true := by
  intro c hc
  unfold percentEncodePath at hc
  rcases joinSlash_chars _ c hc with h | ⟨s, hs, hcs⟩
  · subst h; decide
  · have hs' := (List.mem_filter.mp hs).1
    simp only [List.mem_map] at hs'
    obtain ⟨seg, _, rfl⟩ := hs'
    exact encoded_ok c (percentEncode_chars seg c hcs)

private theorem renderQuery_chars (q : List (String × String)) :
    ∀ c ∈ (renderQuery q).toList, isPathQueryChar c = true := by
  intro c hc
  unfold renderQuery at hc
  rw [String.toList_intercalate] at hc
  rcases mem_intercalate1 hc with h | ⟨l, hl, hcl⟩
  · subst h; decide
  · simp only [List.mem_map] at hl
    obtain ⟨s, ⟨⟨k, v⟩, _, rfl⟩, rfl⟩ := hl
    simp only [String.toList_append, List.mem_append] at hcl
    rcases hcl with (h | h) | h
    · exact encoded_ok c (percentEncode_chars k c h)
    · simp at h; subst h; decide
    · exact encoded_ok c (percentEncode_chars v c h)

/-- **Every `Url.path` renders as a `LocalPath`.** For every path and query:
one leading `/`, never a second (`toString_no_scheme_relative`), and every
other character percent-encoded or one of `/ ? & =`. -/
theorem path_isLocalPath (p : String) (q : List (String × String)) :
    isLocalPath (Url.path p q).toString = true := by
  have hshape : ∃ rest, (Url.path p q).toString.toList = '/' :: rest
      ∧ ∀ c ∈ rest, isPathQueryChar c = true := by
    cases q with
    | nil =>
      refine ⟨(percentEncodePath p).toList, ?_, percentEncodePath_chars p⟩
      simp [Url.toString, withQuery, String.toList_append]
    | cons a as =>
      refine ⟨(percentEncodePath p).toList ++ '?' :: (renderQuery (a :: as)).toList, ?_, ?_⟩
      · simp [Url.toString, withQuery, String.toList_append]
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with h | h | h
        · exact percentEncodePath_chars p c h
        · subst h; decide
        · exact renderQuery_chars _ c h
  obtain ⟨rest, hs, hall⟩ := hshape
  unfold isLocalPath
  rw [hs]
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, hall⟩
  have h2 := toString_no_scheme_relative p q
  rw [hs] at h2
  cases rest with
  | nil => rfl
  | cons d ds =>
    have : d ≠ '/' := h2 d (by simp)
    cases d <;> simp_all

/-- The same, as a value. -/
def Url.pathLocal (p : String) (q : List (String × String) := []) : LocalPath :=
  ⟨(Url.path p q).toString, path_isLocalPath p q⟩

end Html
