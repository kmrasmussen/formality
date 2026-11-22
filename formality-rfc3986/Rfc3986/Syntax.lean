-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Components
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Components

/-!
# `Rfc3986.Syntax` — the split inverts the recomposition, and both are the grammar

The three facts every typed URI value rests on:

* `Components.split_toChars` — splitting the recomposition of valid
  components gives them back (`parse ∘ render = id`);
* `Components.toChars_split` — whatever `Components.split` returns recomposes to the
  string it was given (`render ∘ parse = id`, on what parses);
* `Components.Valid.lang` and `Components.exists_of_lang` — a string is in
  the language of Appendix A's `URI-reference` **exactly** when it is the
  recomposition of valid components (one direction each; likewise
  `Components.exists_of_lang_URI`, `Components.exists_of_lang_absoluteURI`
  and `Components.exists_of_lang_relativeRef` for the other three rules). With the two
  above: the parser accepts exactly the grammar's language
  (`Rfc3986.Reference`).

The proofs are the reasons Appendix B's regular expression works, made
explicit: a scheme contains none of `: / ? #`, no component before the
fragment contains `#`, none before the query contains `?`, an authority
contains no `/`, a relative reference's first `:` comes after a `/`, and a
path without an authority never starts with `//` (each a `mayContain`
fact the kernel decides about a rule).
-/

public section

namespace Rfc3986

open Grammar Abnf

/-! ## Reading the grammar's operators -/

namespace Abnf

theorem lang_seq {a b : Abnf} {s : List Char} :
    (Abnf.seq a b).Lang s ↔ ∃ x y, s = x ++ y ∧ a.Lang x ∧ b.Lang y := Iff.rfl

theorem lang_alt {a b : Abnf} {s : List Char} :
    (Abnf.alt a b).Lang s ↔ a.Lang s ∨ b.Lang s := Iff.rfl

theorem lang_seq_of {a b : Abnf} {x y : List Char} (ha : a.Lang x) (hb : b.Lang y) :
    (Abnf.seq a b).Lang (x ++ y) := ⟨x, y, rfl, ha, hb⟩

theorem lang_ch {c : Char} (hc : Plain c) {s : List Char} : (ch c).Lang s ↔ s = [c] := by
  simp only [ch, Lang]
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_cons, List.length_nil] at hl
    match s, hl, h with
    | [d], _, h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      rw [fold_eq_iff hc] at h; rw [h]
  · intro h; subst h; rfl

theorem lang_str_of (s : String) : (str s).Lang s.toList := by
  simp [str, Lang]

theorem lang_opt {a : Abnf} {s : List Char} : (opt a).Lang s ↔ s = [] ∨ a.Lang s := by
  simp only [opt, Lang]
  constructor
  · rintro ⟨parts, rfl, -, hhi, hall⟩
    have := hhi 1 rfl
    match parts, this with
    | [], _ => exact Or.inl rfl
    | [p], _ => exact Or.inr (by simpa using hall p (by simp))
  · rintro (rfl | h)
    · exact ⟨[], rfl, by simp, by simp, by simp⟩
    · exact ⟨[s], by simp, by simp, by simp, by simpa using h⟩

theorem lang_opt_nil {a : Abnf} : (opt a).Lang [] := lang_opt.mpr (Or.inl rfl)

theorem lang_opt_of {a : Abnf} {s : List Char} (h : a.Lang s) : (opt a).Lang s :=
  lang_opt.mpr (Or.inr h)

theorem lang_star_nil {a : Abnf} : (star a).Lang [] := ⟨[], rfl, by simp, by simp, by simp⟩

/-- A non-nullable rule matches only non-empty strings. -/
theorem ne_nil_of_lang {a : Abnf} {s : List Char} (h : a.Lang s) (hn : a.nullable = false) :
    s ≠ [] := by
  rintro rfl; simp [lang_nil h] at hn

/-- A string of `*( "/" … )` is empty or starts with `/`. -/
theorem star_slash {a : Abnf} {s : List Char} (h : (star (ch '/' ⊹ a)).Lang s) :
    s = [] ∨ ∃ t, s = '/' :: t := by
  obtain ⟨parts, rfl, -, -, hall⟩ := h
  match parts, hall with
  | [], _ => exact Or.inl rfl
  | p :: ps, hall =>
    obtain ⟨x, y, rfl, hx, -⟩ := hall p (by simp)
    rw [(lang_ch (by decide)).mp hx]
    exact Or.inr ⟨_, rfl⟩

/-- The first character of a non-nullable match is one the rule can contain. -/
theorem head_mayContain {a : Abnf} {c : Char} {t : List Char} (h : a.Lang (c :: t)) :
    a.mayContain c = true := Lang.mayContain h c (by simp)

end Abnf

/-! ## `cut` -/

/-- Undo a `cut`. -/
def uncut (d : Char) (p : List Char × Option (List Char)) : List Char :=
  p.1 ++ p.2.elim [] (d :: ·)

theorem uncut_cut (d : Char) : ∀ s, uncut d (cut d s) = s
  | [] => rfl
  | c :: s => by
      unfold cut
      split
      · rename_i h; subst h; rfl
      · have := uncut_cut d s
        simp only [uncut] at this ⊢
        rw [List.cons_append, this]

theorem cut_append_left {d : Char} : ∀ {x : List Char} (y : List Char), d ∉ x →
    cut d (x ++ y) = (x ++ (cut d y).1, (cut d y).2)
  | [], y, _ => by simp
  | c :: x, y, h => by
      simp only [List.mem_cons, not_or] at h
      have ih := cut_append_left (x := x) y h.2
      simp only [List.cons_append, cut, Ne.symm h.1, ite_false, ih]

theorem cut_cons_self (d : Char) (y : List Char) : cut d (d :: y) = ([], some y) := by
  simp [cut]

theorem cut_nil (d : Char) : cut d [] = ([], none) := (rfl)

theorem cut_fst_not_mem (d : Char) : ∀ s, d ∉ (cut d s).1
  | [] => by simp [cut]
  | c :: s => by
      unfold cut
      split
      · simp
      · rename_i h
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm h, cut_fst_not_mem d s⟩

theorem cut_some {d : Char} {s pre post : List Char} (h : cut d s = (pre, some post)) :
    s = pre ++ d :: post := by
  have := uncut_cut d s
  rw [h] at this
  simpa [uncut] using this.symm

theorem cut_none {d : Char} {s pre : List Char} (h : cut d s = (pre, none)) : s = pre := by
  have := uncut_cut d s
  rw [h] at this
  simpa [uncut] using this.symm

/-! ## What each component cannot contain (decided by the kernel) -/

theorem scheme_excludes : ∀ c ∈ [':', '/', '?', '#'], Grammar.scheme.mayContain c = false := by decide
theorem userinfo_excludes : ∀ c ∈ ['@', '/', '?', '#'], Grammar.userinfo.mayContain c = false := by decide
theorem host_excludes : ∀ c ∈ ['@', '/', '?', '#'], Grammar.host.mayContain c = false := by decide
theorem port_excludes : ∀ c ∈ ['@', ':', '/', '?', '#', '['], Grammar.port.mayContain c = false := by decide
theorem pathRule_excludes : ∀ s a, ∀ c ∈ ['?', '#'], (pathRule s a).mayContain c = false := by decide
theorem query_excludes : Grammar.query.mayContain '#' = false := by decide
/-- **RFC 3986 §4.3's `absolute-URI` can contain no `#`**: the fragment
delimiter has no place in the grammar, so every string of it — every
`AbsoluteUri`'s (`AbsoluteUri.lang_toString`) — is without one. What makes "no
fragment" a fact about an absolute URI rather than a check on a string. -/
theorem absoluteURI_excludes : Grammar.absoluteURI.mayContain '#' = false := by decide
theorem ipInner_excludes : (IPv6address ⫽ IPvFuture).mayContain ']' = false := by decide
theorem ipv4_regName_excludes : ∀ c ∈ [':', '['], (IPv4address ⫽ regName).mayContain c = false := by decide
theorem segmentNzNc_colon : segmentNzNc.mayContain ':' = false := by decide
theorem pchar_slash : pchar.mayContain '/' = false := by decide
theorem segmentNzNc_slash : segmentNzNc.mayContain '/' = false := by decide

theorem OptLang.not_mem {a : Abnf} {o : Option String} (h : OptLang a o) {c : Char}
    (hc : a.mayContain c = false) : ∀ s, o = some s → c ∉ s.toList := by
  rintro s rfl
  exact Lang.not_mem h hc

theorem not_mem_delimited {a : Abnf} {o : Option String} (h : OptLang a o) {c d : Char}
    (hcd : c ≠ d) (hc : a.mayContain c = false) : c ∉ delimited d o := by
  cases o with
  | none => simp [delimited]
  | some s =>
    simp only [delimited, List.mem_cons, not_or]
    exact ⟨hcd, Lang.not_mem h hc⟩

theorem Authority.Valid.not_mem {a : Authority} (h : a.Valid) {c : Char} (h1 : c ≠ '@') (h2 : c ≠ ':')
    (hu : Grammar.userinfo.mayContain c = false) (hh : Grammar.host.mayContain c = false)
    (hp : Grammar.port.mayContain c = false) : c ∉ a.toChars := by
  simp only [Authority.toChars, List.mem_append, not_or]
  refine ⟨⟨?_, Lang.not_mem h.host hh⟩, not_mem_delimited h.port h2 hp⟩
  cases hu' : a.userinfo with
  | none => simp
  | some u =>
    have := h.userinfo
    rw [hu'] at this
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨Lang.not_mem this hu, h1⟩

/-! ## The shape of a host -/

/-- A host is an IP-literal — `[`, a body without `]`, `]` — or contains
neither `:` nor `[` (an IPv4 address or a reg-name). -/
theorem host_shape {h : List Char} (hh : Grammar.host.Lang h) :
    (∃ inner, h = '[' :: (inner ++ [']']) ∧ ']' ∉ inner) ∨ (':' ∉ h ∧ '[' ∉ h) := by
  rcases hh with hl | hr
  · obtain ⟨x, y, rfl, hx, z, w, rfl, hz, hw⟩ := hl
    rw [(lang_ch (by decide)).mp hx, (lang_ch (by decide)).mp hw]
    exact Or.inl ⟨z, rfl, Lang.not_mem hz ipInner_excludes⟩
  · exact Or.inr ⟨Lang.not_mem hr (ipv4_regName_excludes ':' (by simp)),
      Lang.not_mem hr (ipv4_regName_excludes '[' (by simp))⟩

theorem splitHostPort_plain {hp : List Char} (h : ∀ t, hp ≠ '[' :: t) :
    splitHostPort hp = some ((cut ':' hp).1, (cut ':' hp).2) := by
  match hp, h with
  | [], _ => rfl
  | c :: t, h =>
    have hc : c ≠ '[' := fun e => h t (by rw [e])
    unfold splitHostPort
    split
    · rename_i t' e; simp only [List.cons.injEq] at e; exact absurd e.1 hc
    · rfl

theorem Authority.split_toChars {a : Authority} (h : a.Valid) : Authority.split a.toChars = some a := by
  have hhost := host_shape h.host
  -- the host and port, after the userinfo
  have hpm : '@' ∉ a.host.toList ++ delimited ':' a.port := by
    simp only [List.mem_append, not_or]
    exact ⟨Lang.not_mem h.host (host_excludes '@' (by simp)),
      not_mem_delimited h.port (by decide) (port_excludes '@' (by simp))⟩
  have hhp : splitHostPort (a.host.toList ++ delimited ':' a.port) =
      some (a.host.toList, a.port.map String.toList) := by
    rcases hhost with ⟨inner, hi, hin⟩ | ⟨hcolon, hbr⟩
    · rw [hi]
      have : ('[' :: (inner ++ [']'])) ++ delimited ':' a.port = '[' :: (inner ++ ']' :: delimited ':' a.port) := by simp
      rw [this]
      simp only [splitHostPort, cut_append_left _ hin, cut_cons_self, List.append_nil]
      cases hp : a.port with
      | none => simp [delimited]
      | some p => simp [delimited]
    · have hnot : ∀ t, a.host.toList ++ delimited ':' a.port ≠ '[' :: t := by
        intro t e
        cases hh : a.host.toList with
        | nil =>
          rw [hh] at e
          cases hp : a.port <;> simp [hp, delimited] at e
        | cons c u =>
          rw [hh] at e hbr
          simp only [List.cons_append, List.cons.injEq] at e
          exact hbr (by simp [e.1])
      rw [splitHostPort_plain hnot, cut_append_left _ hcolon]
      cases hp : a.port with
      | none => simp [delimited, cut_nil]
      | some p => simp [delimited, cut_cons_self]
  unfold Authority.split Authority.toChars
  cases hu : a.userinfo with
  | none =>
    simp only [List.nil_append]
    have hc : cut '@' (a.host.toList ++ delimited ':' a.port) = (a.host.toList ++ delimited ':' a.port, none) := by
      have := cut_append_left (d := '@') (x := a.host.toList ++ delimited ':' a.port) [] hpm
      simpa [cut_nil] using this
    simp only [hc, hhp, Option.map_some, Option.map_map]
    cases a; simp_all [Function.comp_def, String.ofList_toList]
  | some u =>
    have huv := h.userinfo
    rw [hu] at huv
    have hu' : '@' ∉ u.toList := Lang.not_mem huv (userinfo_excludes '@' (by simp))
    have hc : cut '@' (u.toList ++ ['@'] ++ a.host.toList ++ delimited ':' a.port) =
        (u.toList, some (a.host.toList ++ delimited ':' a.port)) := by
      rw [List.append_assoc, List.append_assoc, cut_append_left _ hu']
      simp [cut_cons_self]
    simp only [hc, hhp, Option.map_some, Option.map_map]
    cases a; simp_all [Function.comp_def, String.ofList_toList]

/-! ## The scheme and the hierarchical part -/

theorem splitScheme_some {sch rest : List Char} (h1 : ':' ∉ sch) (h2 : '/' ∉ sch) :
    splitScheme (sch ++ ':' :: rest) = (some sch, rest) := by
  simp [splitScheme, cut_append_left _ h1, cut_cons_self, h2]

/-- With no scheme, the first `:` (if any) comes after a `/`. `@[expose]`d: a
specification, a `Prop` whose body is its meaning (§4.2's rule for a
relative reference's first segment). -/
@[expose] def ColonAfterSlash (x : List Char) : Prop := ∀ pre post, cut ':' x = (pre, some post) → '/' ∈ pre

theorem splitScheme_none {x : List Char} (h : ColonAfterSlash x) : splitScheme x = (none, x) := by
  unfold splitScheme
  split
  · rename_i pre post e
    simp [h pre post e]
  · rfl

theorem colonAfterSlash_slash (t : List Char) : ColonAfterSlash ('/' :: t) := by
  intro pre post e
  simp only [cut] at e
  have := (Prod.mk.inj e).1
  rw [← this]; simp

theorem colonAfterSlash_nil : ColonAfterSlash [] := by
  intro pre post e; simp [cut] at e

theorem colonAfterSlash_noscheme {p : List Char} (h : pathNoscheme.Lang p) : ColonAfterSlash p := by
  obtain ⟨x, y, rfl, hx, hy⟩ := h
  intro pre post e
  rw [cut_append_left _ (Lang.not_mem hx segmentNzNc_colon)] at e
  have := (Prod.mk.inj e)
  rcases star_slash hy with rfl | ⟨t, rfl⟩
  · simp [cut] at this
  · rw [← this.1]; simp [cut]

/-- A path that follows no authority never starts with `//` (it would be
read as one). -/
theorem not_double_slash {s : Bool} {p : List Char} (h : (pathRule s false).Lang p) :
    ∀ t, p ≠ '/' :: '/' :: t := by
  intro t e
  subst e
  have hpchar := pchar_slash
  have key : ∀ (a : Abnf) (b : Abnf) (x : List Char), (a ⊹ b).Lang x → a.nullable = false →
      a.mayContain '/' = false → ∀ u, x ≠ '/' :: u := by
    intro a b x hx hn hm u hu
    obtain ⟨x1, x2, rfl, h1, -⟩ := hx
    cases x1 with
    | nil => exact absurd rfl (ne_nil_of_lang h1 hn)
    | cons c v =>
      simp only [List.cons_append, List.cons.injEq] at hu
      rw [hu.1] at h1
      simp [head_mayContain h1] at hm
  have habs : pathAbsolute.Lang ('/' :: '/' :: t) → False := by
    intro ha
    obtain ⟨x, y, hxy, hx, hy⟩ := ha
    rw [(lang_ch (by decide)).mp hx] at hxy
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hxy
    rcases lang_opt.mp hy with rfl | hy
    · simp at hxy
    · exact key _ _ _ hy (by decide) (by decide) t hxy.symm
  unfold pathRule at h
  cases s with
  | true =>
    simp only [Bool.false_eq_true, ite_false, ite_true] at h
    rcases h with h | h | h
    · exact habs h
    · exact key _ _ _ h (by decide) (by decide) _ rfl
    · obtain ⟨parts, hp, -, hhi, -⟩ := h
      have := hhi 0 rfl
      simp at this; subst this; simp at hp
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h with h | h | h
    · exact habs h
    · exact key _ _ _ h (by decide) segmentNzNc_slash _ rfl
    · obtain ⟨parts, hp, -, hhi, -⟩ := h
      have := hhi 0 rfl
      simp at this; subst this; simp at hp

theorem splitHier_plain {p : List Char} (h : ∀ t, p ≠ '/' :: '/' :: t) : splitHier p = some (none, p) := by
  unfold splitHier
  split
  · rename_i ap; exact absurd rfl (h ap)
  · rfl

theorem splitHier_authority {a : Authority} {p : List Char} (ha : a.Valid)
    (hp : p = [] ∨ ∃ t, p = '/' :: t) :
    splitHier ('/' :: '/' :: (a.toChars ++ p)) = some (some a, p) := by
  have hs : '/' ∉ a.toChars := ha.not_mem (by decide) (by decide)
    (userinfo_excludes '/' (by simp)) (host_excludes '/' (by simp)) (port_excludes '/' (by simp))
  simp only [splitHier, cut_append_left _ hs]
  rcases hp with rfl | ⟨t, rfl⟩
  · simp [cut_nil, Authority.split_toChars ha]
  · simp [cut_cons_self, Authority.split_toChars ha]

/-! ## `Components.split` inverts the recomposition -/

theorem cut_delimited {d : Char} (o : Option String) :
    cut d (delimited d o) = ([], o.map String.toList) := by
  cases o <;> simp [delimited, cut_nil, cut_cons_self]

/-- **Splitting the recomposition of valid components gives them back.** -/
theorem Components.split_toChars {r : Components} (h : r.Valid) : Components.split r.toChars = some r := by
  have hauth : ∀ c ∈ ['?', '#'], c ∉ authorityPart r.authority := by
    intro c hc
    cases ha : r.authority with
    | none => simp [authorityPart]
    | some a =>
      have hv := h.authority a ha
      simp only [authorityPart, List.mem_cons, not_or]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      refine ⟨?_, ?_, hv.not_mem ?_ ?_ (userinfo_excludes c ?_) (host_excludes c ?_) (port_excludes c ?_)⟩ <;>
        rcases hc with rfl | rfl <;> decide
  have hsch : ∀ c ∈ [':', '/', '?', '#'], c ∉ schemePart r.scheme ∨ c = ':' := by
    intro c hc
    cases hs : r.scheme with
    | none => simp [schemePart]
    | some sc =>
      have hv := h.scheme; rw [hs] at hv
      by_cases e : c = ':'
      · exact Or.inr e
      · left
        simp only [schemePart, List.mem_append, List.mem_singleton, not_or]
        exact ⟨Lang.not_mem hv (scheme_excludes c hc), e⟩
  have hpath : ∀ c ∈ ['?', '#'], c ∉ r.path.toList := fun c hc =>
    Lang.not_mem h.path (pathRule_excludes _ _ c hc)
  -- the fragment
  have hpre : '#' ∉ schemePart r.scheme ++ authorityPart r.authority ++ r.path.toList ++ delimited '?' r.query := by
    simp only [List.mem_append, not_or]
    refine ⟨⟨⟨(hsch '#' (by simp)).resolve_right (by decide), hauth '#' (by simp)⟩, hpath '#' (by simp)⟩,
      not_mem_delimited h.query (by decide) query_excludes⟩
  have hpre2 : '?' ∉ schemePart r.scheme ++ authorityPart r.authority ++ r.path.toList := by
    simp only [List.mem_append, not_or]
    exact ⟨⟨(hsch '?' (by simp)).resolve_right (by decide), hauth '?' (by simp)⟩, hpath '?' (by simp)⟩
  unfold Components.split Components.toChars
  rw [cut_append_left _ hpre, cut_delimited]
  simp only [List.append_nil]
  rw [cut_append_left _ hpre2, cut_delimited]
  simp only [List.append_nil]
  -- the scheme
  have hrest : splitScheme (schemePart r.scheme ++ authorityPart r.authority ++ r.path.toList) =
      (r.scheme.map String.toList, authorityPart r.authority ++ r.path.toList) := by
    cases hs : r.scheme with
    | some sc =>
      have hv := h.scheme; rw [hs] at hv
      simp only [schemePart, List.append_assoc, List.singleton_append, Option.map_some]
      exact splitScheme_some (Lang.not_mem hv (scheme_excludes ':' (by simp)))
        (Lang.not_mem hv (scheme_excludes '/' (by simp)))
    | none =>
      simp only [schemePart, List.nil_append, Option.map_none]
      apply splitScheme_none
      cases ha : r.authority with
      | some a => exact colonAfterSlash_slash _
      | none =>
        have hp := h.path
        rw [hs, ha] at hp
        simp only [authorityPart, List.nil_append]
        simp only [pathRule, Option.isSome_none, Bool.false_eq_true, ite_false] at hp
        rcases hp with hp | hp | hp
        · obtain ⟨x, y, hxy, hx, -⟩ := hp
          rw [(lang_ch (by decide)).mp hx] at hxy
          rw [hxy]; exact colonAfterSlash_slash _
        · exact colonAfterSlash_noscheme hp
        · obtain ⟨parts, hpp, -, hhi, -⟩ := hp
          have := hhi 0 rfl
          simp at this; subst this; simp at hpp; rw [hpp]; exact colonAfterSlash_nil
  rw [hrest]
  -- the authority and the path
  have hhier : splitHier (authorityPart r.authority ++ r.path.toList) = some (r.authority, r.path.toList) := by
    cases ha : r.authority with
    | some a =>
      have hp := h.path
      rw [ha] at hp
      simp only [pathRule, Option.isSome_some, ite_true] at hp
      simp only [authorityPart, List.cons_append]
      exact splitHier_authority (h.authority a ha) (star_slash hp)
    | none =>
      have hp := h.path
      rw [ha] at hp
      simp only [authorityPart, List.nil_append]
      exact splitHier_plain (not_double_slash hp)
  simp only [hhier, Option.map_some, Option.map_map]
  cases r
  simp [Function.comp_def, String.ofList_toList]

/-! ## What `Components.split` returns recomposes to its input -/

theorem splitHostPort_spec {hp h : List Char} {p : Option (List Char)}
    (e : splitHostPort hp = some (h, p)) : h ++ p.elim [] (':' :: ·) = hp := by
  unfold splitHostPort at e
  split at e
  · rename_i t
    split at e
    · rename_i inner e'
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := cut_some e'
      simp [this]
    · rename_i inner p' e'
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := cut_some e'
      simp [this]
    · simp at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have := uncut_cut ':' hp
    simpa [uncut] using this

theorem Authority.toChars_split {s : List Char} {a : Authority} (e : Authority.split s = some a) :
    a.toChars = s := by
  unfold Authority.split at e
  split at e
  rename_i ui hp e'
  cases hsp : splitHostPort hp with
  | none => rw [hsp] at e; simp at e
  | some hpp =>
    obtain ⟨h, p⟩ := hpp
    rw [hsp] at e
    simp only [Option.map_some, Option.some.injEq] at e
    subst e
    have hh := splitHostPort_spec hsp
    have hdelim : delimited ':' (p.map String.ofList) = p.elim [] (':' :: ·) := by
      cases p <;> simp [delimited, String.toList_ofList]
    simp only [Authority.toChars, String.toList_ofList, hdelim, List.append_assoc, hh]
    split at e'
    · rename_i u h' e2
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      simp [String.toList_ofList, cut_some e2]
    · rename_i h' e2
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      simp [cut_none e2]

theorem splitScheme_spec (s : List Char) :
    schemePart ((splitScheme s).1.map String.ofList) ++ (splitScheme s).2 = s := by
  unfold splitScheme
  split
  · rename_i pre post e
    split
    · rfl
    · simp [schemePart, String.toList_ofList, cut_some e]
  · rfl

theorem splitHier_spec {rest : List Char} {auth : Option Authority} {path : List Char}
    (e : splitHier rest = some (auth, path)) : authorityPart auth ++ path = rest := by
  unfold splitHier at e
  split at e
  · rename_i ap
    cases ha : Authority.split (cut '/' ap).1 with
    | none => simp [ha] at e
    | some a =>
      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have h1 := Authority.toChars_split ha
      have h2 := uncut_cut '/' ap
      simp only [uncut] at h2
      simp only [authorityPart, List.cons_append, h1]
      cases h3 : (cut '/' ap).2 <;> simp_all
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl

/-- **Whatever `split` returns recomposes to the string it was given.** -/
theorem Components.toChars_split {s : List Char} {r : Components} (e : Components.split s = some r) :
    r.toChars = s := by
  unfold Components.split at e
  cases hh : splitHier (splitScheme (cut '?' (cut '#' s).1).1).2 with
  | none => simp [hh] at e
  | some ap =>
    obtain ⟨auth, path⟩ := ap
    simp only [hh, Option.map_some, Option.some.injEq] at e
    subst e
    have h1 := uncut_cut '#' s
    have h2 := uncut_cut '?' (cut '#' s).1
    have h3 := splitScheme_spec (cut '?' (cut '#' s).1).1
    have h4 := splitHier_spec hh
    have hd : ∀ d (o : Option (List Char)), delimited d (o.map String.ofList) = o.elim [] (d :: ·) := by
      intro d o; cases o <;> simp [delimited, String.toList_ofList]
    simp only [uncut] at h1 h2
    simp only [Components.toChars, String.toList_ofList, hd, List.append_assoc]
    rw [← List.append_assoc (authorityPart auth), h4, ← List.append_assoc (schemePart _), h3,
      ← List.append_assoc, h2, h1]

/-! ## The grammar's language is the recomposition of valid components -/

/-- `hier-part` (with a scheme) or `relative-part` (without). -/
def hierRule (hasScheme : Bool) : Abnf := if hasScheme then hierPart else relativePart

theorem hierRule_eq (b : Bool) :
    hierRule b = ((str "//" ⊹ Grammar.authority ⊹ pathAbempty) ⫽ pathRule b false) := by
  cases b <;> rfl

theorem lang_delimited {a : Abnf} {c : Char} (hc : Plain c) {o : Option String} (h : OptLang a o) :
    (opt (ch c ⊹ a)).Lang (delimited c o) := by
  cases o with
  | none => exact lang_opt_nil
  | some s => exact lang_opt_of ⟨[c], s.toList, rfl, (lang_ch hc).mpr rfl, h⟩

theorem lang_delimited_inv {a : Abnf} {c : Char} (hc : Plain c) {x : List Char}
    (h : (opt (ch c ⊹ a)).Lang x) : ∃ o, OptLang a o ∧ delimited c o = x := by
  rcases lang_opt.mp h with rfl | ⟨y, z, rfl, hy, hz⟩
  · exact ⟨none, trivial, rfl⟩
  · rw [(lang_ch hc).mp hy]
    exact ⟨some (String.ofList z), by simpa [OptLang, String.toList_ofList] using hz,
      by simp [delimited, String.toList_ofList]⟩

theorem Authority.Valid.lang {a : Authority} (h : a.Valid) : Grammar.authority.Lang a.toChars := by
  unfold Authority.toChars
  rw [List.append_assoc]
  refine ⟨_, _, rfl, ?_, a.host.toList, _, rfl, h.host, lang_delimited (by decide) h.port⟩
  cases hu : a.userinfo with
  | none => exact lang_opt_nil
  | some u =>
    have := h.userinfo; rw [hu] at this
    exact lang_opt_of ⟨u.toList, ['@'], rfl, this, (lang_ch (by decide)).mpr rfl⟩

theorem Authority.exists_of_lang {x : List Char} (h : Grammar.authority.Lang x) :
    ∃ a : Authority, a.Valid ∧ a.toChars = x := by
  obtain ⟨ui, hp, rfl, hui, ho, po, rfl, hho, hpo⟩ := h
  obtain ⟨port, hport, rfl⟩ := lang_delimited_inv (by decide) hpo
  rcases lang_opt.mp hui with rfl | ⟨u, at_, rfl, hu, hat⟩
  · exact ⟨{ userinfo := none, host := String.ofList ho, port },
      ⟨trivial, by simpa [String.toList_ofList] using hho, hport⟩,
      by simp [Authority.toChars, String.toList_ofList]⟩
  · rw [(lang_ch (by decide)).mp hat]
    exact ⟨{ userinfo := some (String.ofList u), host := String.ofList ho, port },
      ⟨by simpa [OptLang, String.toList_ofList] using hu, by simpa [String.toList_ofList] using hho, hport⟩,
      by simp [Authority.toChars, String.toList_ofList]⟩

theorem lang_hierRule {r : Components} (h : r.Valid) :
    (hierRule r.scheme.isSome).Lang (authorityPart r.authority ++ r.path.toList) := by
  rw [hierRule_eq]
  have hp := h.path
  cases ha : r.authority with
  | none =>
    rw [ha] at hp
    exact Or.inr (by simpa [authorityPart] using hp)
  | some a =>
    rw [ha] at hp
    simp only [pathRule, Option.isSome_some, ite_true] at hp
    refine Or.inl ⟨['/', '/'], a.toChars ++ r.path.toList, by simp [authorityPart], ?_,
      a.toChars, r.path.toList, rfl, (h.authority a ha).lang, hp⟩
    simpa [str] using lang_str_of "//"

theorem lang_lit_plain : ∀ {p x : List Char}, (∀ c ∈ p, Plain c) → ((Abnf.lit p).Lang x ↔ x = p)
  | [], x, _ => by simp [Lang]
  | c :: p, x, hp => by
      have ih := @lang_lit_plain p
      simp only [Lang] at ih ⊢
      constructor
      · intro h
        match x, h with
        | [], h => simp at h
        | d :: x', h =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [(fold_eq_iff (hp c (by simp))).mp h.1,
            (ih (fun c hc => hp c (by simp [hc]))).mp h.2]
      · intro h; subst h; rfl

theorem lang_slashes {x : List Char} : (str "//").Lang x ↔ x = ['/', '/'] :=
  lang_lit_plain (p := "//".toList) (by decide)

theorem exists_of_lang_hierRule {b : Bool} {x : List Char} (h : (hierRule b).Lang x) :
    ∃ auth p, (∀ a, auth = some a → a.Valid) ∧ (pathRule b auth.isSome).Lang p ∧
      authorityPart auth ++ p = x := by
  rw [hierRule_eq] at h
  rcases h with ⟨sl, ap, rfl, hsl, ax, p, rfl, hax, hp⟩ | h
  · rw [lang_slashes.mp hsl]
    obtain ⟨a, ha, rfl⟩ := Authority.exists_of_lang hax
    exact ⟨some a, p, by simp [ha], by simpa [pathRule] using hp, by simp [authorityPart]⟩
  · exact ⟨none, x, by simp, by simpa using h, by simp [authorityPart]⟩

theorem Components.Valid.lang_hier {r : Components} (h : r.Valid) :
    (hierRule r.scheme.isSome ⊹ opt (ch '?' ⊹ Grammar.query) ⊹ opt (ch '#' ⊹ Grammar.fragment)).Lang
      (authorityPart r.authority ++ r.path.toList ++ delimited '?' r.query ++ delimited '#' r.fragment) := by
  rw [List.append_assoc, List.append_assoc]
  exact ⟨_, _, by simp, lang_hierRule h, _, _, rfl, lang_delimited (by decide) h.query,
    lang_delimited (by decide) h.fragment⟩

theorem relativeRef_eq :
    relativeRef = (relativePart ⊹ opt (ch '?' ⊹ Grammar.query) ⊹ opt (ch '#' ⊹ Grammar.fragment)) := rfl

theorem URI_eq : URI = (Grammar.scheme ⊹ ch ':' ⊹ hierPart ⊹ opt (ch '?' ⊹ Grammar.query) ⊹
    opt (ch '#' ⊹ Grammar.fragment)) := rfl

theorem absoluteURI_eq : absoluteURI = (Grammar.scheme ⊹ ch ':' ⊹ hierPart ⊹
    opt (ch '?' ⊹ Grammar.query)) := rfl

/-- Valid components with a scheme recompose into the language of `URI`. -/
theorem Components.Valid.lang_URI {r : Components} (h : r.Valid) (hs : r.scheme.isSome) :
    URI.Lang r.toChars := by
  unfold Components.toChars
  have hh := h.lang_hier
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hs
  rw [hsc] at hh
  have hsv := h.scheme; rw [hsc] at hsv
  rw [hsc]
  exact ⟨sc.toList, ':' :: (authorityPart r.authority ++ r.path.toList ++ delimited '?' r.query ++ delimited '#' r.fragment),
    by simp [schemePart, List.append_assoc], hsv, [':'], _, rfl, (lang_ch (by decide)).mpr rfl,
    by simpa [hierRule] using hh⟩

/-- Valid components without a scheme recompose into the language of
`relative-ref`. -/
theorem Components.Valid.lang_relativeRef {r : Components} (h : r.Valid) (hs : r.scheme = none) :
    relativeRef.Lang r.toChars := by
  unfold Components.toChars
  have hh := h.lang_hier
  rw [hs] at hh
  rw [hs, relativeRef_eq]
  simpa [schemePart, hierRule, List.append_assoc] using hh

/-- Valid components with a scheme and no fragment recompose into the
language of `absolute-URI`. -/
theorem Components.Valid.lang_absoluteURI {r : Components} (h : r.Valid) (hs : r.scheme.isSome)
    (hf : r.fragment = none) : absoluteURI.Lang r.toChars := by
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hs
  have hsv := h.scheme; rw [hsc] at hsv
  have hl := lang_hierRule h
  rw [hsc] at hl
  unfold Components.toChars
  rw [hsc, hf, absoluteURI_eq]
  refine ⟨sc.toList, ':' :: (authorityPart r.authority ++ r.path.toList ++ delimited '?' r.query),
    by simp [schemePart, delimited, List.append_assoc], hsv, [':'], _, rfl, (lang_ch (by decide)).mpr rfl,
    authorityPart r.authority ++ r.path.toList, delimited '?' r.query, rfl, by simpa [hierRule] using hl,
    lang_delimited (by decide) h.query⟩

/-- **Valid components recompose into the language of `URI-reference`.** -/
theorem Components.Valid.lang {r : Components} (h : r.Valid) : URIreference.Lang r.toChars := by
  cases hs : r.scheme with
  | none => exact Or.inr (h.lang_relativeRef hs)
  | some _ => exact Or.inl (h.lang_URI (by simp [hs]))

theorem exists_of_lang_tail {b : Bool} {y : List Char}
    (hy : (hierRule b ⊹ opt (ch '?' ⊹ Grammar.query) ⊹ opt (ch '#' ⊹ Grammar.fragment)).Lang y) :
    ∃ auth p q f, (∀ a, auth = some a → a.Valid) ∧ (pathRule b auth.isSome).Lang p ∧
      OptLang Grammar.query q ∧ OptLang Grammar.fragment f ∧
      authorityPart auth ++ p ++ delimited '?' q ++ delimited '#' f = y := by
  obtain ⟨hp, qf, rfl, hhp, qs, fs, rfl, hq, hf⟩ := hy
  obtain ⟨auth, p, ha, hpath, rfl⟩ := exists_of_lang_hierRule hhp
  obtain ⟨q, hq', rfl⟩ := lang_delimited_inv (by decide) hq
  obtain ⟨f, hf', rfl⟩ := lang_delimited_inv (by decide) hf
  exact ⟨auth, p, q, f, ha, hpath, hq', hf', by simp [List.append_assoc]⟩

/-- Every string of `URI` is the recomposition of valid components with a
scheme. -/
theorem Components.exists_of_lang_URI {x : List Char} (h : URI.Lang x) :
    ∃ r : Components, r.Valid ∧ r.scheme.isSome ∧ r.toChars = x := by
  obtain ⟨sc, rest, rfl, hsc, col, y, rfl, hcol, hy⟩ := h
  rw [(lang_ch (by decide)).mp hcol]
  obtain ⟨auth, p, q, f, ha, hp, hq, hf, rfl⟩ := exists_of_lang_tail (b := true) (by simpa [hierRule] using hy)
  refine ⟨⟨some (String.ofList sc), auth, String.ofList p, q, f⟩, ⟨by simpa [OptLang, String.toList_ofList] using hsc,
    ha, by simpa [String.toList_ofList] using hp, hq, hf⟩, rfl, ?_⟩
  simp [Components.toChars, schemePart, String.toList_ofList, List.append_assoc]

/-- Every string of `relative-ref` is the recomposition of valid components
without a scheme. -/
theorem Components.exists_of_lang_relativeRef {x : List Char} (h : relativeRef.Lang x) :
    ∃ r : Components, r.Valid ∧ r.scheme = none ∧ r.toChars = x := by
  rw [relativeRef_eq] at h
  obtain ⟨auth, p, q, f, ha, hp, hq, hf, rfl⟩ := exists_of_lang_tail (b := false) (by simpa [hierRule] using h)
  refine ⟨⟨none, auth, String.ofList p, q, f⟩, ⟨trivial, ha, by simpa [String.toList_ofList] using hp, hq, hf⟩,
    rfl, ?_⟩
  simp [Components.toChars, schemePart, String.toList_ofList, List.append_assoc]

/-- Every string of `absolute-URI` is the recomposition of valid components
with a scheme and no fragment. -/
theorem Components.exists_of_lang_absoluteURI {x : List Char} (h : absoluteURI.Lang x) :
    ∃ r : Components, r.Valid ∧ r.scheme.isSome ∧ r.fragment = none ∧ r.toChars = x := by
  rw [absoluteURI_eq] at h
  obtain ⟨sc, rest, rfl, hsc, col, y, rfl, hcol, hp, hq', rfl, hhp, hq⟩ := h
  rw [(lang_ch (by decide)).mp hcol]
  obtain ⟨auth, p, ha, hpath, rfl⟩ := exists_of_lang_hierRule (b := true) (by simpa [hierRule] using hhp)
  obtain ⟨q, hqv, rfl⟩ := lang_delimited_inv (by decide) hq
  refine ⟨⟨some (String.ofList sc), auth, String.ofList p, q, none⟩, ⟨by simpa [OptLang, String.toList_ofList] using hsc,
    ha, by simpa [String.toList_ofList] using hpath, hqv, trivial⟩, rfl, rfl, ?_⟩
  simp [Components.toChars, schemePart, delimited, String.toList_ofList, List.append_assoc]

/-- **Every string in the language of `URI-reference` is the recomposition
of valid components.** -/
theorem Components.exists_of_lang {x : List Char} (h : URIreference.Lang x) :
    ∃ r : Components, r.Valid ∧ r.toChars = x := by
  rcases h with h | h
  · obtain ⟨r, hv, -, e⟩ := Components.exists_of_lang_URI h; exact ⟨r, hv, e⟩
  · obtain ⟨r, hv, -, e⟩ := Components.exists_of_lang_relativeRef h; exact ⟨r, hv, e⟩

end Rfc3986
