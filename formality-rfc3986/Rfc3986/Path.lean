-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Syntax
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Rfc3986.Syntax

/-!
# `Rfc3986.Path` — the path rules of §3.3, as one alphabet and a beginning

Appendix A has five path rules (`path-abempty`, `path-absolute`,
`path-noscheme`, `path-rootless`, `path-empty`). They share one alphabet —
`*( pchar / "/" )`, here `pathChars`, its strings `PathOK` — and differ in
how they begin. This module proves that, so that an operation on paths
(remove_dot_segments, merge, normalization) is proved to produce a valid
path in two steps: it keeps the alphabet, and it produces the right
beginning.

* `PathOK.of_pathRule` — every valid path is `PathOK`;
* `pathAbempty_of` — `PathOK` and empty or `/`-initial is `path-abempty`;
* `hierPath_of` — `PathOK` and not `//`-initial is `path-absolute /
  path-rootless / path-empty` (what may follow a scheme without an
  authority);
* `PathOK.split_slash` — a `/` in a path is always a whole character of the
  alphabet (no percent-encoding spans it), so both sides of it are paths:
  the fact every buffer operation of §5.2.4 rests on.
-/

public section

namespace Rfc3986

open Grammar Abnf

/-! ## Repetition -/

namespace Abnf

theorem lang_star {a : Abnf} {s : List Char} :
    (star a).Lang s ↔ ∃ parts : List (List Char), s = parts.flatten ∧ ∀ p ∈ parts, a.Lang p := by
  simp only [star, Lang]
  constructor
  · rintro ⟨parts, h1, -, -, h4⟩; exact ⟨parts, h1, h4⟩
  · rintro ⟨parts, h1, h4⟩; exact ⟨parts, h1, by simp, by simp, h4⟩

theorem star_append {a : Abnf} {x y : List Char} (hx : (star a).Lang x) (hy : (star a).Lang y) :
    (star a).Lang (x ++ y) := by
  obtain ⟨px, rfl, hpx⟩ := lang_star.mp hx
  obtain ⟨py, rfl, hpy⟩ := lang_star.mp hy
  exact lang_star.mpr ⟨px ++ py, by simp, fun p hp => by
    rcases List.mem_append.mp hp with h | h
    · exact hpx p h
    · exact hpy p h⟩

theorem star_of {a : Abnf} {x : List Char} (h : a.Lang x) : (star a).Lang x :=
  lang_star.mpr ⟨[x], by simp, by simpa using h⟩

/-- `*a` is in `*b` when `a`'s strings are `b`'s. -/
theorem star_mono {a b : Abnf} (hab : ∀ x, a.Lang x → b.Lang x) {s : List Char}
    (h : (star a).Lang s) : (star b).Lang s := by
  obtain ⟨parts, rfl, hp⟩ := lang_star.mp h
  exact lang_star.mpr ⟨parts, rfl, fun p hpp => hab p (hp p hpp)⟩

/-- Every repetition of `a` is in `*b` when `a`'s strings are in `*b`. -/
theorem rep_sub_star {lo : Nat} {hi : Option Nat} {a b : Abnf}
    (hab : ∀ x, a.Lang x → (star b).Lang x) {s : List Char}
    (h : (Abnf.rep lo hi a).Lang s) : (star b).Lang s := by
  obtain ⟨parts, rfl, -, -, hp⟩ := h
  induction parts with
  | nil => exact lang_star_nil
  | cons p ps ih =>
    simp only [List.flatten_cons]
    exact star_append (hab p (hp p (by simp))) (ih (fun q hq => hp q (by simp [hq])))

/-- A non-empty string of `*a` is in `1*a`. -/
theorem atLeast1_of {a : Abnf} {s : List Char} (h : (star a).Lang s) (hs : s ≠ []) :
    (atLeast 1 a).Lang s := by
  obtain ⟨parts, rfl, hp⟩ := lang_star.mp h
  refine ⟨parts, rfl, ?_, by simp, hp⟩
  cases parts with
  | nil => simp at hs
  | cons _ _ => simp

end Abnf

/-! ## The alphabet of paths -/

/-- `*( pchar / "/" )`: every path rule's strings are among these.
`@[expose]`d: RFC data, a rule of the grammar built from Appendix A's, like
the rules in `Grammar`. -/
@[expose] def pathChars : Abnf := star (pchar ⫽ ch '/')

/-- `p` is made of path characters (`pchar` and `/`). `@[expose]`d: a
specification (its body is its meaning; the path theorems are stated in it). -/
@[expose] def PathOK (p : List Char) : Prop := pathChars.Lang p

theorem PathOK.nil : PathOK [] := lang_star_nil

theorem PathOK.append {x y : List Char} (hx : PathOK x) (hy : PathOK y) : PathOK (x ++ y) :=
  star_append hx hy

theorem PathOK.slash {y : List Char} (h : PathOK y) : PathOK ('/' :: y) :=
  star_append (x := ['/']) (star_of (Or.inr ((lang_ch (by decide)).mpr rfl))) h

theorem PathOK.of_pchar {x : List Char} (h : pchar.Lang x) : PathOK x :=
  star_of (a := pchar ⫽ ch '/') (Or.inl h)

theorem PathOK.of_segment {x : List Char} (h : segment.Lang x) : PathOK x :=
  rep_sub_star (fun _ hx => PathOK.of_pchar hx) h

theorem split_slash_aux : ∀ (parts : List (List Char)) {x y : List Char},
    (∀ p ∈ parts, (pchar ⫽ ch '/').Lang p) → parts.flatten = x ++ '/' :: y → PathOK x ∧ PathOK y
  | [], x, y, _, hp => by simp at hp
  | q :: qs, x, y, hall, hp => by
    simp only [List.flatten_cons] at hp
    have hq := hall q (by simp)
    have hqs : ∀ p ∈ qs, (pchar ⫽ ch '/').Lang p := fun p hp => hall p (by simp [hp])
    rcases List.append_eq_append_iff.mp hp with ⟨a', hx, ha'⟩ | ⟨c', hq', hc'⟩
    · -- the `/` is after `q`
      obtain ⟨h1, h2⟩ := split_slash_aux qs hqs ha'
      rw [hx]
      exact ⟨star_append (star_of hq) h1, h2⟩
    · -- `q` ends just before the `/`, or the `/` is in `q`
      cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hq' hc'
        subst hq'
        exact ⟨star_of hq, (split_slash_aux qs (x := []) hqs hc'.symm).2⟩
      | cons c c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        rcases hq with hq | hq
        · exact absurd (by rw [hq']; simp) (Lang.not_mem hq pchar_slash)
        · rw [(lang_ch (by decide)).mp hq] at hq'
          have hx' : x = [] := by
            cases x with
            | nil => rfl
            | cons _ _ => simp at hq'
          subst hx'
          simp only [List.nil_append, List.cons.injEq] at hq'
          obtain ⟨-, rfl⟩ := hq'
          exact ⟨PathOK.nil, lang_star.mpr ⟨qs, by simp, hqs⟩⟩

/-- **A `/` is a whole path character**, so both sides of it are paths. -/
theorem PathOK.split_slash {x y : List Char} (h : PathOK (x ++ '/' :: y)) : PathOK x ∧ PathOK y := by
  obtain ⟨parts, hp, hall⟩ := lang_star.mp h
  exact split_slash_aux parts hall hp.symm

/-- A path with no `/` is a segment. -/
theorem segment_of {x : List Char} (h : PathOK x) (hs : '/' ∉ x) : segment.Lang x := by
  obtain ⟨parts, rfl, hp⟩ := lang_star.mp h
  refine lang_star.mpr ⟨parts, rfl, fun p hpp => ?_⟩
  rcases hp p hpp with h1 | h1
  · exact h1
  · exfalso; apply hs
    rw [(lang_ch (by decide)).mp h1] at hpp
    exact List.mem_flatten.mpr ⟨['/'], hpp, by simp⟩

/-! ## Segments of a buffer -/

theorem dropWhile_slash : ∀ (r : List Char),
    r.dropWhile (· ≠ '/') = [] ∨ ∃ t, r.dropWhile (· ≠ '/') = '/' :: t
  | [] => Or.inl rfl
  | c :: r => by
      by_cases hc : c = '/'
      · subst hc; exact Or.inr ⟨r, by simp⟩
      · simp only [List.dropWhile_cons, ne_eq, hc, not_false_eq_true, decide_true, ite_true]
        exact dropWhile_slash r

theorem takeWhile_no_slash : ∀ (r : List Char), '/' ∉ r.takeWhile (· ≠ '/')
  | [] => by simp
  | c :: r => by
      by_cases hc : c = '/'
      · subst hc; simp
      · simp only [List.takeWhile_cons, ne_eq, hc, not_false_eq_true, decide_true, ite_true,
          List.mem_cons, not_or]
        exact ⟨Ne.symm hc, takeWhile_no_slash r⟩

/-! ## Properties that survive §5.2.4's buffer operations

remove_dot_segments only ever cuts a buffer at a `/`, joins two buffers, and
moves or drops whole segments. A property of strings that holds of `""` and
`"/"`, survives joining, and survives cutting at a `/` therefore survives
the whole algorithm (`rdsLoop_preserves`). Two are used: being made of path
characters (`PathOK`), and being in percent-encoding normal form
(`Rfc3986.Normalize`). -/

/-- Closed under the cuts and joins of §5.2.4. -/
structure SlashClosed (Q : List Char → Prop) : Prop where
  nil : Q []
  slash : Q ['/']
  append : ∀ {x y : List Char}, Q x → Q y → Q (x ++ y)
  split : ∀ {x y : List Char}, Q (x ++ '/' :: y) → Q x ∧ Q y

theorem PathOK.slashClosed : SlashClosed PathOK :=
  ⟨PathOK.nil, PathOK.nil.slash, PathOK.append, PathOK.split_slash⟩

namespace SlashClosed

variable {Q : List Char → Prop} (hQ : SlashClosed Q)
include hQ

theorem cons_slash {y : List Char} (h : Q y) : Q ('/' :: y) := hQ.append (x := ['/']) hQ.slash h

/-- The first segment of a buffer and what follows it. -/
theorem take_drop {r : List Char} (h : Q r) :
    Q (r.takeWhile (· ≠ '/')) ∧ Q (r.dropWhile (· ≠ '/')) := by
  have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r)
  rcases dropWhile_slash r with hd | ⟨t, hd⟩
  · rw [hd, List.append_nil] at e
    rw [hd, e]; exact ⟨h, hQ.nil⟩
  · rw [hd] at e ⊢
    rw [← e] at h
    obtain ⟨h1, h2⟩ := hQ.split h
    exact ⟨h1, hQ.cons_slash h2⟩

end SlashClosed

theorem PathOK.take_drop {r : List Char} (h : PathOK r) :
    PathOK (r.takeWhile (· ≠ '/')) ∧ PathOK (r.dropWhile (· ≠ '/')) :=
  PathOK.slashClosed.take_drop h

/-- Everything up to and including the right-most `/`; nothing if there is
no `/`.

`@[expose]`d with `dropLastSegment`: part of §5.2.4's remove_dot_segments, an
RFC procedure whose reference implementation this is (`Resolve` has the
account): `formality-oauth`'s `Oauth.Rfc.Rfc9449.Specs` and
`ndugueo-project`'s `Ndugueo.PathNorm` evaluate path normalization through it
`by kernel_decide`. -/
@[expose] def upToLastSlash (p : List Char) : List Char := (p.reverse.dropWhile (· ≠ '/')).reverse

/-- §5.2.4 rule C's *"remove the last segment and its preceding "/" (if any)
from the output buffer"*. -/
@[expose] def dropLastSegment (out : List Char) : List Char := (upToLastSlash out).dropLast

/-- Everything up to and including the last `/`, and what follows, when
there is a `/`. -/
theorem upToLastSlash_spec (p : List Char) :
    ('/' ∉ p ∧ upToLastSlash p = []) ∨
      ∃ pre suf, p = pre ++ '/' :: suf ∧ '/' ∉ suf ∧ upToLastSlash p = pre ++ ['/'] := by
  have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := p.reverse)
  rcases dropWhile_slash p.reverse with hd | ⟨t, hd⟩
  · left
    rw [hd, List.append_nil] at e
    refine ⟨fun hm => ?_, by unfold upToLastSlash; rw [hd]; rfl⟩
    have : '/' ∈ p.reverse := by simpa using hm
    rw [← e] at this
    exact takeWhile_no_slash _ this
  · right
    refine ⟨t.reverse, (p.reverse.takeWhile (· ≠ '/')).reverse, ?_, ?_, by unfold upToLastSlash; rw [hd]; simp⟩
    · rw [hd] at e
      have := congrArg List.reverse e
      simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons] at this
      simpa [List.append_assoc] using this.symm
    · exact fun hm => takeWhile_no_slash p.reverse (List.mem_reverse.mp hm)

theorem SlashClosed.upToLastSlash {Q : List Char → Prop} (hQ : SlashClosed Q) {p : List Char}
    (h : Q p) : Q (upToLastSlash p) := by
  rcases upToLastSlash_spec p with ⟨-, e⟩ | ⟨pre, suf, rfl, -, e⟩
  · rw [e]; exact hQ.nil
  · rw [e]
    exact hQ.append (hQ.split h).1 hQ.slash

theorem SlashClosed.dropLastSegment {Q : List Char → Prop} (hQ : SlashClosed Q) {p : List Char}
    (h : Q p) : Q (dropLastSegment p) := by
  unfold Rfc3986.dropLastSegment
  rcases upToLastSlash_spec p with ⟨-, e⟩ | ⟨pre, suf, rfl, -, e⟩
  · rw [e]; exact hQ.nil
  · rw [e, List.dropLast_concat]
    exact (hQ.split h).1

theorem PathOK.upToLastSlash {p : List Char} (h : PathOK p) : PathOK (upToLastSlash p) :=
  PathOK.slashClosed.upToLastSlash h

theorem PathOK.dropLastSegment {p : List Char} (h : PathOK p) : PathOK (dropLastSegment p) :=
  PathOK.slashClosed.dropLastSegment h

/-! ## Every valid path is made of path characters -/

theorem PathOK.of_slash_segment {x : List Char} (h : (ch '/' ⊹ segment).Lang x) : PathOK x := by
  obtain ⟨s, t, rfl, hs, ht⟩ := h
  rw [(lang_ch (by decide)).mp hs]
  exact (PathOK.of_segment ht).slash

theorem PathOK.of_pathAbempty {x : List Char} (h : pathAbempty.Lang x) : PathOK x :=
  rep_sub_star (fun _ hy => PathOK.of_slash_segment hy) h

theorem PathOK.of_segmentNz {x : List Char} (h : segmentNz.Lang x) : PathOK x :=
  rep_sub_star (fun _ hy => PathOK.of_pchar hy) h

theorem PathOK.of_segmentNzNc {x : List Char} (h : segmentNzNc.Lang x) : PathOK x := by
  refine rep_sub_star (fun y hy => PathOK.of_pchar ?_) h
  -- unreserved / pct-encoded / sub-delims / "@" is part of pchar
  rcases hy with hy | hy | hy | hy
  · exact Or.inl hy
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr (Or.inl hy))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hy)))

theorem PathOK.of_rootless {x : List Char} (h : pathRootless.Lang x) : PathOK x := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  exact (PathOK.of_segmentNz ha).append (PathOK.of_pathAbempty hb)

theorem PathOK.of_noscheme {x : List Char} (h : pathNoscheme.Lang x) : PathOK x := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  exact (PathOK.of_segmentNzNc ha).append (PathOK.of_pathAbempty hb)

theorem PathOK.of_absolute {x : List Char} (h : pathAbsolute.Lang x) : PathOK x := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [(lang_ch (by decide)).mp ha]
  rcases lang_opt.mp hb with rfl | hb
  · exact PathOK.nil.slash
  · exact (PathOK.of_rootless hb).slash

theorem PathOK.of_empty {x : List Char} (h : pathEmpty.Lang x) : x = [] := by
  obtain ⟨parts, rfl, -, hhi, -⟩ := h
  have := hhi 0 rfl
  simp at this; subst this; rfl

theorem PathOK.of_pathRule {s a : Bool} {x : List Char} (h : (pathRule s a).Lang x) : PathOK x := by
  unfold pathRule at h
  split at h
  · exact PathOK.of_pathAbempty h
  · split at h
    · rcases h with h | h | h
      · exact PathOK.of_absolute h
      · exact PathOK.of_rootless h
      · rw [PathOK.of_empty h]; exact PathOK.nil
    · rcases h with h | h | h
      · exact PathOK.of_absolute h
      · exact PathOK.of_noscheme h
      · rw [PathOK.of_empty h]; exact PathOK.nil

/-! ## …and the alphabet with the right beginning is a valid path -/

/-- Empty, or beginning with `/`. `@[expose]`d: a specification, the shape
`path-abempty` requires of a path's start. -/
@[expose] def AbsOrEmpty (p : List Char) : Prop := p = [] ∨ ∃ t, p = '/' :: t

theorem pathAbempty_of : ∀ (n : Nat) {p : List Char}, p.length < n → PathOK p → AbsOrEmpty p →
    pathAbempty.Lang p
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, p, hn, hp, ha => by
      rcases ha with rfl | ⟨t, rfl⟩
      · exact lang_star_nil
      · have ht : PathOK t := (PathOK.split_slash (x := []) hp).2
        have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := t)
        obtain ⟨h1, h2⟩ := ht.take_drop
        have hrest : pathAbempty.Lang (t.dropWhile (· ≠ '/')) := by
          apply pathAbempty_of n _ h2 (dropWhile_slash t)
          have := congrArg List.length e
          simp only [List.length_append] at this
          simp only [List.length_cons] at hn
          omega
        rw [← e, ← List.cons_append]
        exact star_append (star_of ⟨['/'], _, rfl, (lang_ch (by decide)).mpr rfl,
          segment_of h1 (takeWhile_no_slash t)⟩) hrest

theorem pathAbempty_iff {p : List Char} : pathAbempty.Lang p ↔ PathOK p ∧ AbsOrEmpty p :=
  ⟨fun h => ⟨PathOK.of_pathAbempty h, star_slash h⟩,
   fun ⟨h1, h2⟩ => pathAbempty_of (p.length + 1) (Nat.lt_succ_self _) h1 h2⟩

/-- A path beginning with a character other than `/` is `path-rootless`. -/
theorem pathRootless_of {c : Char} {t : List Char} (hp : PathOK (c :: t)) (hc : c ≠ '/') :
    pathRootless.Lang (c :: t) := by
  have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := c :: t)
  obtain ⟨h1, h2⟩ := hp.take_drop
  rw [← e]
  refine ⟨_, _, rfl, ?_, pathAbempty_iff.mpr ⟨h2, dropWhile_slash _⟩⟩
  apply atLeast1_of (segment_of h1 (takeWhile_no_slash _))
  simp [hc]

/-- **What may follow a scheme without an authority**: any path that does
not begin with `//`. -/
theorem hierPath_of {p : List Char} (hp : PathOK p) (h : ∀ t, p ≠ '/' :: '/' :: t) :
    (pathRule true false).Lang p := by
  simp only [pathRule, Bool.false_eq_true, ite_false, ite_true]
  rcases p with _ | ⟨c, t⟩
  · exact Or.inr (Or.inr ⟨[], rfl, by simp, by simp, by simp⟩)
  · by_cases hc : c = '/'
    · subst hc
      rcases t with _ | ⟨d, u⟩
      · exact Or.inl ⟨['/'], [], rfl, (lang_ch (by decide)).mpr rfl, lang_opt_nil⟩
      · have hd : d ≠ '/' := fun e => h u (by rw [e])
        have ht := (PathOK.split_slash (x := []) hp).2
        exact Or.inl ⟨['/'], d :: u, rfl, (lang_ch (by decide)).mpr rfl, lang_opt_of (pathRootless_of ht hd)⟩
    · exact Or.inr (Or.inl (pathRootless_of hp hc))

end Rfc3986
