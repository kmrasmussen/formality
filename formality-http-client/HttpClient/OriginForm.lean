-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9112.Request
public import Rfc3986.Classes

public section

/-!
# `HttpClient.OriginForm` — an `origin-form` target is RFC 3986's path and query

RFC 9112 §3.2.1: `origin-form = absolute-path [ "?" query ]`, with
`absolute-path` (RFC 9110 §4.1) `1*( "/" segment )` and `query` RFC 3986's.
formality-parse checks a `RequestTarget` by a character recognizer
(`Rfc9112.isOriginForm`: a `/`, then `isOriginChar`s and `pct-encoded`
triplets); this module proves that recognizer agrees with RFC 3986's grammar
on what it admits: a target, split at its first `?`, is a `path-abempty` and a
`query` (`RequestTarget.pathAbempty_path`, `RequestTarget.query_query`), and
the two recompose to the target (`RequestTarget.toChars_split`).

It is what lets `HttpClient.Endpoint.uri` build an `Rfc3986.Uri` from an
endpoint's parts with its validity proof, rather than concatenating strings —
and so lets `Rfc3986.Uri.parse?_toString` do the parse in the round trip.

The bridge belongs with `RequestTarget` (formality-parse), which already
requires formality-rfc3986; it is here until that move is made, because this
package is where the round trip is proved.
-/

namespace HttpClient.OriginForm

open Rfc9112 Rfc3986 Rfc3986.Grammar Rfc3986.Abnf




/-- **RFC 9112's origin characters are RFC 3986's query characters** — on the
128 ASCII characters, by `decide`; nothing else is a `VCHAR`. -/
theorem isQueryChar_of_origin {c : Char} (h : isOriginChar c = true) : isQueryChar c = true := by
  have hascii : c.toNat < 128 := by
    simp only [isOriginChar, isTargetChar, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ascii_of_le h.1.2 (by decide)
  have key : ∀ n, n < 128 → isOriginChar (Char.ofNat n) = true → isQueryChar (Char.ofNat n) = true := by
    decide
  rw [← Char.ofNat_toNat c] at h ⊢
  exact key _ hascii h

theorem isHexDigit_of_hex {c : Char} (h : isHexChar c = true) : isHexDigitChar c = true := h

/-- **What follows an `origin-form`'s `/` is a `query`** (RFC 3986 §3.4) — the
`?`s and `/`s included; `pathAbempty_path` splits it. -/
theorem originRest_query (r : List Char) (h : originRest r = true) : query.Lang r := by
  fun_induction originRest r with
  | case1 => exact query_nil
  | case2 a b r ih =>
    simp only [Bool.and_eq_true] at h
    exact query_cons_pct (isHexDigit_of_hex h.1.1) (isHexDigit_of_hex h.1.2) (ih h.2)
  | case3 c r _ ih =>
    simp only [Bool.and_eq_true] at h
    exact query_cons_char (isQueryChar_of_origin h.1) (ih h.2)

end HttpClient.OriginForm

namespace Rfc9112.RequestTarget

open Rfc3986 Rfc3986.Grammar HttpClient.OriginForm

/-- The target's path: everything before its first `?` (RFC 3986 §3.3). -/
@[expose] def pathChars (t : RequestTarget) : List Char := (cut '?' t.value.toList).1

/-- The target's query: everything after its first `?`, when there is one
(RFC 3986 §3.4). -/
@[expose] def queryChars? (t : RequestTarget) : Option (List Char) := (cut '?' t.value.toList).2

/-- **The path and query recompose to the target** (RFC 3986 §5.3's
`path [ "?" query ]`). -/
theorem toChars_split (t : RequestTarget) :
    t.pathChars ++ delimited '?' (t.queryChars?.map String.ofList) = t.value.toList := by
  rw [pathChars, queryChars?]
  cases h : cut '?' t.value.toList with
  | mk x o =>
    cases o with
    | none => simp [delimited, cut_none h]
    | some y => simp [delimited, String.toList_ofList, cut_some h]

private theorem shape (t : RequestTarget) : ∃ r, t.value.toList = '/' :: r ∧ originRest r = true := by
  have h := t.valid
  revert h
  cases t.value.toList with
  | nil => intro h; simp [isOriginForm] at h
  | cons c r =>
    intro h
    simp only [isOriginForm, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨r, by rw [h.1], h.2⟩

private theorem cut_slash (r : List Char) : cut '?' ('/' :: r) = ('/' :: (cut '?' r).1, (cut '?' r).2) := by
  simp [cut]

/-- **The path of an `origin-form` target is a `path-abempty`** — a `/`, then
path characters (RFC 3986 §3.3). -/
theorem pathAbempty_path (t : RequestTarget) : pathAbempty.Lang t.pathChars := by
  obtain ⟨r, hr, ho⟩ := shape t
  have hq := originRest_query r ho
  rw [pathChars, hr, cut_slash]
  apply pathAbempty_slash
  have hn := cut_fst_not_mem '?' r
  cases hc : (cut '?' r) with
  | mk x o =>
    rw [hc] at hn
    cases o with
    | none =>
      rw [cut_none hc] at hq
      exact PathOK.of_query hq hn
    | some y =>
      rw [cut_some hc] at hq
      exact PathOK.of_query (query_split_question hq).1 hn

/-- **The query of an `origin-form` target is a `query`** (RFC 3986 §3.4). -/
theorem query_query (t : RequestTarget) : OptLang query (t.queryChars?.map String.ofList) := by
  obtain ⟨r, hr, ho⟩ := shape t
  have hq := originRest_query r ho
  rw [queryChars?, hr, cut_slash]
  cases hc : (cut '?' r) with
  | mk x o =>
    cases o with
    | none => trivial
    | some y =>
      rw [cut_some hc] at hq
      simpa [OptLang, String.toList_ofList] using (query_split_question hq).2

/-- **The path is not empty**: it begins with the target's `/`. -/
theorem pathChars_head (t : RequestTarget) : ∃ x, t.pathChars = '/' :: x := by
  obtain ⟨r, hr, -⟩ := shape t
  exact ⟨_, by rw [pathChars, hr, cut_slash]⟩

end Rfc9112.RequestTarget
