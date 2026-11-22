-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Path
public import Rfc3986.Reference
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Reference
import all Rfc3986.Path

/-!
# `Rfc3986.Resolve` — §5.2 Relative Resolution, transcribed

> This algorithm provides definitive results that can be used to test the
> output of other implementations. (§5.2)

So this module does not implement *an* algorithm with the same results: it
transcribes §5.2's, step for step, in the RFC's own order and with its
names, so that "our resolution is §5.2's" is a matter of reading two texts
side by side, and the §5.4 examples (`Rfc3986.Examples`) are evaluated on
the transcription itself.

* `removeDotSegments` — §5.2.4, the two-buffer loop with rules A–E in order
  (each `match` arm is one rule; the RFC's "otherwise" is the arm order);
* `merge` — §5.2.3, both bullets;
* `Components.resolve` — §5.2.2's pseudocode, **strict**: a reference's
  scheme is never ignored (the RFC's "A non-strict parser may ignore a
  scheme in the reference if it is identical to the base URI's scheme" is
  declined; §5.4.2: `"http:g" = "http:g" ; for strict parsers`);
* `AbsoluteUri.resolve` — the typed entry point: a base must be an
  absolute URI (§5.2.1: *"A base URI must conform to the <absolute-URI>
  syntax rule (Section 4.3)"*), and the target is a `Uri`.

## The target is not always a URI — and when it is not

§5.2's output, recomposed by §5.3, is a URI in every case but one: the
target has no authority and its path begins with `//`. Then the
recomposition `scheme ":" "//" …` reads back as an authority. It happens:
base `s:/a/b`, reference `..//c` — merge gives `/a/..//c`, and
remove_dot_segments gives `//c` (rule C removes `a`, rule E moves the empty
segment). `Components.resolve_valid_iff` says exactly when; every other
target is a valid URI. The entry point `AbsoluteUri.resolve` writes such a
target with a `/.` prefix (`s:/.//c`), a declared choice (U2, "The `/.`
guard" below), and is total.
-/

public section

namespace Rfc3986

/-! ## §5.2.4 Remove Dot Segments

**Exposed: an RFC procedure, its reference implementation.**
§5.2.4 is pseudo-code; `rdsLoop` is its step 2 rule for rule (A–E), and
`removeDotSegments` its initialisation. There is no faster version to hide.
They are exposed because clients evaluate path normalization in the kernel:
a server dispatching on the normalized path (its examples, and the
counter-implementation its specification refutes) and DPoP's `"htu"`
comparison (RFC 9449 §4.3, through `Normalize.normPath`). Measured by hiding
them and rebuilding the dependents.

Hidden in this file (no client needs their bodies; measured): §5.2.2
resolution — `merge`, `Components.resolve`, `AbsoluteUri.resolve`, `AbsoluteUri.resolve?`,
`resolveString?` — and `rdsString`, `isDotSegment`. -/

/-- The loop of §5.2.4 step 2, on the input buffer and the output buffer.
The fuel bounds the iterations (each consumes input: `removeDotSegments` gives
one more than the input's length). -/
@[expose] def rdsLoop : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  -- A. "../" or "./" prefix: remove it
  | n + 1, '.' :: '.' :: '/' :: r, out => rdsLoop n r out
  | n + 1, '.' :: '/' :: r, out => rdsLoop n r out
  -- B. "/./" or "/." (complete segment): replace with "/"
  | n + 1, '/' :: '.' :: '/' :: r, out => rdsLoop n ('/' :: r) out
  | n + 1, ['/', '.'], out => rdsLoop n ['/'] out
  -- C. "/../" or "/.." (complete segment): replace with "/", drop the output's last segment
  | n + 1, '/' :: '.' :: '.' :: '/' :: r, out => rdsLoop n ('/' :: r) (dropLastSegment out)
  | n + 1, ['/', '.', '.'], out => rdsLoop n ['/'] (dropLastSegment out)
  -- D. only "." or "..": remove it
  | n + 1, ['.'], out => rdsLoop n [] out
  | n + 1, ['.', '.'], out => rdsLoop n [] out
  -- E. move the first segment (with its initial "/", if any) to the output
  | n + 1, '/' :: r, out => rdsLoop n (r.dropWhile (· ≠ '/')) (out ++ '/' :: r.takeWhile (· ≠ '/'))
  | n + 1, c :: r, out => rdsLoop n (r.dropWhile (· ≠ '/')) (out ++ c :: r.takeWhile (· ≠ '/'))

/-- §5.2.4: *"The input buffer is initialized with the now-appended path
components and the output buffer is initialized to the empty string"*; the
output buffer is the result. -/
@[expose] def removeDotSegments (p : List Char) : List Char := rdsLoop (p.length + 1) p []

/-! ## §5.2.3 Merge Paths -/

/-- §5.2.3: with a defined authority and an empty path, `"/"` and the
reference's path; otherwise the reference's path appended to all but the
last segment of the base path. -/
def merge (base : Components) (refPath : List Char) : List Char :=
  if base.authority.isSome && base.path.toList.isEmpty then '/' :: refPath
  else upToLastSlash base.path.toList ++ refPath

/-! ## §5.2.2 Transform References -/

/-- The path as a string, after remove_dot_segments. -/
def rdsString (p : List Char) : String := String.ofList (removeDotSegments p)

/-- §5.2.2, strict. `R` is the reference, `Base` the base; the result is
the RFC's T. -/
def Components.resolve (Base R : Components) : Components :=
  if R.scheme.isSome then
    { scheme := R.scheme, authority := R.authority, path := rdsString R.path.toList,
      query := R.query, fragment := R.fragment }
  else if R.authority.isSome then
    { scheme := Base.scheme, authority := R.authority, path := rdsString R.path.toList,
      query := R.query, fragment := R.fragment }
  else if R.path.toList.isEmpty then
    { scheme := Base.scheme, authority := Base.authority, path := Base.path,
      query := if R.query.isSome then R.query else Base.query, fragment := R.fragment }
  else if R.path.toList.head? = some '/' then
    { scheme := Base.scheme, authority := Base.authority, path := rdsString R.path.toList,
      query := R.query, fragment := R.fragment }
  else
    { scheme := Base.scheme, authority := Base.authority,
      path := rdsString (merge Base R.path.toList), query := R.query, fragment := R.fragment }

/-! ## The `/.` guard — a declared choice where RFC 3986 is silent (U2)

§5.2's target, and §6.2.2's normal form, can be an authority-less path that
begins with `//` (`s:/a/b` + `..//c` gives `//c`; `a:/.//` normalizes to
`//`). Recomposed (§5.3), `s://c` reads back with the authority `c`: a
*different* URI. RFC 3986 says nothing about this case.

**Declared choice (Kasper, 2026-11-17; finding U2, from the
differential farm).** Such a path is written with a `/.` prefix: `s:/.//c`.
This is the WHATWG URL Standard's rule (its URL serializer: *"If url's host is
null, url does not have an opaque path, url's path's size is greater than 1,
and url's path[0] is the empty string, then append U+002F (/) followed by
U+002E (.) to output"*), and uriparser's. It is the only change: every other
target and normal form is the RFC's, untouched (`dotGuard_eq_self`).

Why it is a refinement, not a departure: the prefix is a single `.` segment,
which remove_dot_segments takes away again — the guarded path *means* the
RFC's path (`removeDotSegments_dotGuardPath`) — and the result is always a URI
that parses back as itself, authority-less (`Components.resolve_dotGuard_valid`,
`AbsoluteUri.parse_resolve`). What it replaces: until 2026-11-17 resolution
and normalization answered `none` here, so a valid URI could not be
normalized and a valid reference could not be resolved.

`Components.resolve` stays the transcription of §5.2.2; the guard is applied
by the entry points (`AbsoluteUri.resolve`, `Uri.normalize?`). -/

/-- The guard on a path: `/.` in front of an authority-less path that begins
with `//`; every other path unchanged. -/
@[expose] def dotGuardPath (a : Option Authority) (p : List Char) : List Char :=
  if a.isNone && p.take 2 == ['/', '/'] then '/' :: '.' :: p else p

/-- The guard on components: only the path, and only in the one case. -/
@[expose] def Components.dotGuard (T : Components) : Components :=
  { T with path := String.ofList (dotGuardPath T.authority T.path.toList) }

/-! ## The target is a URI -/

section Theory
open Grammar Abnf

/-- **Every slash-closed property of the buffers survives remove_dot_segments.** -/
theorem rdsLoop_preserves {Q : List Char → Prop} (hQ : SlashClosed Q) {n : Nat} {inp out : List Char}
    (hi : Q inp) (ho : Q out) : Q (rdsLoop n inp out) := by
  fun_induction rdsLoop n inp out
  case case1 => exact ho
  case case2 => exact ho
  case case3 n r out ih => exact ih (hQ.split (x := ['.', '.']) hi).2 ho
  case case4 n r out ih => exact ih (hQ.split (x := ['.']) hi).2 ho
  case case5 n r out ih => exact ih (hQ.cons_slash (hQ.split (x := ['/', '.']) hi).2) ho
  case case6 n out ih => exact ih hQ.slash ho
  case case7 n r out ih =>
    exact ih (hQ.cons_slash (hQ.split (x := ['/', '.', '.']) hi).2) (hQ.dropLastSegment ho)
  case case8 n out ih => exact ih hQ.slash (hQ.dropLastSegment ho)
  case case9 n out ih => exact ih hQ.nil ho
  case case10 n out ih => exact ih hQ.nil ho
  case case11 n r out _ _ _ _ ih =>
    obtain ⟨h1, h2⟩ := hQ.take_drop (hQ.split (x := []) hi).2
    exact ih h2 (hQ.append ho (hQ.cons_slash h1))
  case case12 n c r out _ _ _ _ _ _ _ _ hc ih =>
    obtain ⟨h1, h2⟩ := hQ.take_drop hi
    have hc' : decide (c ≠ '/') = true := by simpa using hc
    simp only [List.takeWhile_cons, List.dropWhile_cons, hc', ite_true] at h1 h2
    exact ih h2 (hQ.append ho h1)

theorem rdsLoop_pathOK {n : Nat} {inp out : List Char} (hi : PathOK inp) (ho : PathOK out) :
    PathOK (rdsLoop n inp out) := rdsLoop_preserves PathOK.slashClosed hi ho

theorem AbsOrEmpty.dropLastSegment {out : List Char} (h : AbsOrEmpty out) :
    AbsOrEmpty (dropLastSegment out) := by
  unfold Rfc3986.dropLastSegment
  rcases upToLastSlash_spec out with ⟨hn, e⟩ | ⟨pre, suf, rfl, -, e⟩
  · rw [e]; exact Or.inl rfl
  · rw [e, List.dropLast_concat]
    rcases h with h | ⟨t, h⟩
    · simp at h
    · cases pre with
      | nil => exact Or.inl rfl
      | cons c pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨pre, by rw [h.1]⟩

theorem AbsOrEmpty.append_slash {out seg : List Char} (h : AbsOrEmpty out) : AbsOrEmpty (out ++ '/' :: seg) := by
  rcases h with rfl | ⟨t, rfl⟩
  · exact Or.inr ⟨seg, rfl⟩
  · exact Or.inr ⟨t ++ '/' :: seg, rfl⟩

theorem rdsLoop_abs {n : Nat} {inp out : List Char} (hi : AbsOrEmpty inp) (ho : AbsOrEmpty out) :
    AbsOrEmpty (rdsLoop n inp out) := by
  fun_induction rdsLoop n inp out
  case case1 => exact ho
  case case2 => exact ho
  case case3 => rcases hi with h | ⟨t, h⟩ <;> simp at h
  case case4 => rcases hi with h | ⟨t, h⟩ <;> simp at h
  case case5 n r out ih => exact ih (Or.inr ⟨r, rfl⟩) ho
  case case6 n out ih => exact ih (Or.inr ⟨[], rfl⟩) ho
  case case7 n r out ih => exact ih (Or.inr ⟨r, rfl⟩) ho.dropLastSegment
  case case8 n out ih => exact ih (Or.inr ⟨[], rfl⟩) ho.dropLastSegment
  case case9 => rcases hi with h | ⟨t, h⟩ <;> simp at h
  case case10 => rcases hi with h | ⟨t, h⟩ <;> simp at h
  case case11 n r out _ _ _ _ ih => exact ih (dropWhile_slash r) ho.append_slash
  case case12 n c r out _ _ _ _ _ _ _ _ hc ih =>
    rcases hi with h | ⟨t, h⟩
    · simp at h
    · simp only [List.cons.injEq] at h; exact absurd h.1 hc

theorem removeDotSegments_pathOK {p : List Char} (h : PathOK p) : PathOK (removeDotSegments p) :=
  rdsLoop_pathOK h PathOK.nil

theorem removeDotSegments_abs {p : List Char} (h : AbsOrEmpty p) : AbsOrEmpty (removeDotSegments p) :=
  rdsLoop_abs h (Or.inl rfl)

theorem upToLastSlash_abs {t : List Char} : AbsOrEmpty (upToLastSlash ('/' :: t)) := by
  rcases upToLastSlash_spec ('/' :: t) with ⟨hn, -⟩ | ⟨pre, suf, h, -, e⟩
  · simp at hn
  · rw [e]
    cases pre with
    | nil => exact Or.inr ⟨[], rfl⟩
    | cons c pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨pre ++ ['/'], by rw [← h.1]; rfl⟩

theorem merge_pathOK {B : Components} {p : List Char} (hB : PathOK B.path.toList) (hp : PathOK p) :
    PathOK (merge B p) := by
  unfold merge
  split
  · exact hp.slash
  · exact hB.upToLastSlash.append hp

/-- After an authority, the merged path begins with `/`. -/
theorem merge_abs {B : Components} {p : List Char} (hB : B.Valid) (ha : B.authority.isSome) :
    AbsOrEmpty (merge B p) := by
  unfold merge
  split
  · exact Or.inr ⟨p, rfl⟩
  · rename_i hne
    have hp := hB.path
    simp only [ha, pathRule, ite_true] at hp
    rcases star_slash hp with he | ⟨t, he⟩
    · simp [ha, he] at hne
    · rw [he]
      rcases (upToLastSlash_abs (t := t)) with h | ⟨u, h⟩
      · rw [h]
        -- `upToLastSlash ('/' :: t)` holds the leading `/`
        rcases upToLastSlash_spec ('/' :: t) with ⟨hn, -⟩ | ⟨pre, suf, -, -, e⟩
        · simp at hn
        · rw [e] at h; simp at h
      · rw [h]; exact Or.inr ⟨u ++ p, rfl⟩

/-- A path is valid after a scheme when it is made of path characters, begins
with `/` (or is empty) after an authority, and does not begin with `//`
without one. -/
theorem pathRule_true_of {auth : Bool} {p : List Char} (hp : PathOK p)
    (habs : auth = true → AbsOrEmpty p) (hdd : auth = false → ∀ t, p ≠ '/' :: '/' :: t) :
    (pathRule true auth).Lang p := by
  cases auth with
  | true => exact pathAbempty_iff.mpr ⟨hp, habs rfl⟩
  | false => exact hierPath_of hp (hdd rfl)

theorem rdsString_toList (p : List Char) : (rdsString p).toList = removeDotSegments p := by
  simp [rdsString, String.toList_ofList]

/-- The target never lacks a scheme: the reference's or the base's. -/
theorem Components.resolve_scheme {B R : Components} (hBs : B.scheme.isSome) :
    (B.resolve R).scheme.isSome := by
  unfold Components.resolve
  repeat' split
  all_goals first | assumption | exact hBs

/-- **§5.2's target is a URI**, unless it has no authority and its path
begins with `//`. -/
theorem Components.resolve_valid {B R : Components} (hB : B.Valid) (hBs : B.scheme.isSome) (hR : R.Valid)
    (hT : (B.resolve R).authority = none → ∀ t, (B.resolve R).path.toList ≠ '/' :: '/' :: t) :
    (B.resolve R).Valid := by
  have hRp := PathOK.of_pathRule hR.path
  have hBp := PathOK.of_pathRule hB.path
  have hTs := Components.resolve_scheme (R := R) hBs
  -- the four components that are copied, and the path
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Components.resolve
    repeat' split
    all_goals first | exact hR.scheme | exact hB.scheme
  · unfold Components.resolve
    repeat' split
    all_goals first | exact hR.authority | exact hB.authority
  · rw [hTs]
    revert hT
    unfold Components.resolve
    split
    · rename_i hs
      intro hT
      simp only [rdsString_toList] at hT ⊢
      apply pathRule_true_of (removeDotSegments_pathOK hRp)
      · intro ha
        have hp := hR.path
        simp only [ha, pathRule, ite_true] at hp
        exact removeDotSegments_abs (star_slash hp)
      · intro ha; exact hT (by simpa using ha)
    · split
      · rename_i hs ha
        intro hT
        simp only [rdsString_toList, ha] at hT ⊢
        have hp := hR.path
        simp only [ha, pathRule, ite_true] at hp
        exact pathAbempty_iff.mpr ⟨removeDotSegments_pathOK hRp, removeDotSegments_abs (star_slash hp)⟩
      · split
        · intro _
          have hp := hB.path
          rw [hBs] at hp
          exact hp
        · split
          · rename_i _ _ _ hslash
            intro hT
            simp only [rdsString_toList] at hT ⊢
            apply pathRule_true_of (removeDotSegments_pathOK hRp)
            · intro _
              apply removeDotSegments_abs
              cases e : R.path.toList with
              | nil => exact Or.inl rfl
              | cons c t => rw [e] at hslash; simp at hslash; exact Or.inr ⟨t, by rw [hslash]⟩
            · intro ha; exact hT (by simpa using ha)
          · intro hT
            simp only [rdsString_toList] at hT ⊢
            apply pathRule_true_of (removeDotSegments_pathOK (merge_pathOK hBp hRp))
            · intro ha; exact removeDotSegments_abs (merge_abs hB ha)
            · intro ha; exact hT (by simpa using ha)
  · unfold Components.resolve
    repeat' split
    all_goals first | exact hR.query | exact hB.query
  · unfold Components.resolve
    repeat' split
    all_goals exact hR.fragment

/-- **Exactly when §5.2's target is a URI.** -/
theorem Components.resolve_valid_iff {B R : Components} (hB : B.Valid) (hBs : B.scheme.isSome) (hR : R.Valid) :
    (B.resolve R).Valid ↔ ((B.resolve R).authority = none → ∀ t, (B.resolve R).path.toList ≠ '/' :: '/' :: t) := by
  refine ⟨fun hv ha t => ?_, Components.resolve_valid hB hBs hR⟩
  have hp := hv.path
  rw [Components.resolve_scheme hBs, ha] at hp
  exact not_double_slash hp t

/-! ## remove_dot_segments is idempotent

Its output has no dot-segment left (`rdsLoop_noDots_out`), and on such a
path the loop only ever applies rule E, moving the path unchanged
(`rdsLoop_noDots`).

`DotStart`, `SegStart`, `NoDots`, `PlainSeg` and `LoopShape` are `@[expose]`d
as specifications: each is a `Prop` whose body is its meaning, and the
idempotence theorems are stated in them. -/

/-- The buffer begins with a dot-segment: `.` or `..`, alone or before a `/`. -/
@[expose] def DotStart (post : List Char) : Prop :=
  post = ['.'] ∨ post = ['.', '.'] ∨ (∃ r, post = '.' :: '/' :: r) ∨ (∃ r, post = '.' :: '.' :: '/' :: r)

/-- A position where a segment begins: the start, or just after a `/`. -/
@[expose] def SegStart (pre : List Char) : Prop := pre = [] ∨ pre.getLast? = some '/'

/-- No segment of `q` is `.` or `..`. -/
@[expose] def NoDots (q : List Char) : Prop := ∀ pre post, q = pre ++ post → SegStart pre → ¬ DotStart post

theorem dotStart_head {post : List Char} (h : DotStart post) : ∃ t, post = '.' :: t := by
  rcases h with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> exact ⟨_, rfl⟩

theorem not_dotStart_slash (t : List Char) : ¬ DotStart ('/' :: t) := fun h => by
  obtain ⟨u, hu⟩ := dotStart_head h; simp at hu

theorem not_dotStart_nil : ¬ DotStart [] := fun h => by
  obtain ⟨u, hu⟩ := dotStart_head h; simp at hu

theorem dotStart_append_slash {m y : List Char} (h : DotStart m) : DotStart (m ++ '/' :: y) := by
  rcases h with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨y, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨y, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨r ++ '/' :: y, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r ++ '/' :: y, rfl⟩))

theorem dotStart_of_append_slash {m y : List Char} (hm : m ≠ []) (h : DotStart (m ++ '/' :: y)) :
    DotStart m := by
  rcases h with h | h | ⟨r, h⟩ | ⟨r, h⟩
  · match m, h with
    | [_], h => simp at h
    | _ :: _ :: _, h => simp at h
  · match m, h with
    | [_], h => simp at h
    | [_, _], h => simp at h
    | _ :: _ :: _ :: _, h => simp at h
  · match m, h with
    | [c], h => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; rw [h.1]; exact Or.inl rfl
    | c :: d :: m', h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨m', rfl⟩))
  · match m, h with
    | [c], h => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; simp at h
    | [c, d], h =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [h.1, h.2.1]; exact Or.inr (Or.inl rfl)
    | c :: d :: e :: m', h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨m', rfl⟩))

/-- What follows a `/` (or nothing) in a dot-free path is dot-free. -/
theorem NoDots.suffix {x y : List Char} (h : NoDots (x ++ y)) (hy : AbsOrEmpty y) : NoDots y := by
  intro pre post e hs hd
  rcases hs with rfl | hl
  · simp only [List.nil_append] at e
    subst e
    rcases hy with rfl | ⟨t, rfl⟩
    · exact not_dotStart_nil hd
    · exact not_dotStart_slash t hd
  · apply h (x ++ pre) post (by rw [e, List.append_assoc]) _ hd
    right
    rw [List.getLast?_append]
    simp [hl]

/-- What precedes a `/` in a dot-free path is dot-free. -/
theorem NoDots.prefix {x y : List Char} (h : NoDots (x ++ '/' :: y)) : NoDots x := by
  intro pre post e hs hd
  apply h pre (post ++ '/' :: y) (by rw [e, List.append_assoc]) hs (dotStart_append_slash hd)

theorem NoDots.nil : NoDots [] := by
  intro pre post e _ hd
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
  exact not_dotStart_nil hd

theorem NoDots.dropLastSegment {out : List Char} (h : NoDots out) : NoDots (dropLastSegment out) := by
  unfold Rfc3986.dropLastSegment
  rcases upToLastSlash_spec out with ⟨-, e⟩ | ⟨pre, suf, rfl, -, e⟩
  · rw [e]; exact NoDots.nil
  · rw [e, List.dropLast_concat]; exact h.prefix

/-- A segment that is not a dot-segment. -/
@[expose] def PlainSeg (seg : List Char) : Prop := '/' ∉ seg ∧ seg ≠ ['.'] ∧ seg ≠ ['.', '.']

theorem not_dotStart_plain {seg : List Char} (h : PlainSeg seg) : ¬ DotStart seg := by
  obtain ⟨hs, h1, h2⟩ := h
  rintro (rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩)
  · exact h1 rfl
  · exact h2 rfl
  · exact hs (by simp)
  · exact hs (by simp)

/-- Appending `/` and a plain segment keeps a path dot-free. -/
theorem NoDots.append_seg {out seg : List Char} (h : NoDots out) (hs : PlainSeg seg) :
    NoDots (out ++ '/' :: seg) := by
  intro pre post e hst hd
  rcases List.append_eq_append_iff.mp e with ⟨a', he, hpost⟩ | ⟨c', hpre, hpost⟩
  · -- `pre` reaches into the appended segment
    cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at he hpost
      exact not_dotStart_slash seg (hpost ▸ hd)
    | cons c a'' =>
      simp only [List.cons_append, List.cons.injEq] at hpost
      obtain ⟨rfl, hseg⟩ := hpost
      -- `pre = out ++ '/' :: a''` begins a segment, so `a''` is empty
      have ha : a'' = [] := by
        rcases hst with hp | hp
        · rw [hp] at he; simp at he
        · rw [he, List.getLast?_append, List.getLast?_cons] at hp
          simp only [Option.some_or, Option.some.injEq] at hp
          cases hl : a''.getLast? with
          | none => exact List.getLast?_eq_none_iff.mp hl
          | some x =>
            rw [hl] at hp
            simp only [Option.getD_some] at hp
            subst hp
            exfalso; apply hs.1; rw [hseg]; exact List.mem_append_left _ (List.mem_of_getLast? hl)
      subst ha
      simp only [List.nil_append] at hseg
      exact not_dotStart_plain hs (hseg ▸ hd)
  · -- `pre` is within `out`
    cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hpre hpost
      exact not_dotStart_slash seg (hpost ▸ hd)
    | cons c c'' =>
      exact h pre (c :: c'') hpre hst (dotStart_of_append_slash (by simp) (hpost ▸ hd))

theorem NoDots.of_plain {seg : List Char} (hs : PlainSeg seg) : NoDots seg := by
  intro pre post e hst hd
  rcases hst with rfl | hp
  · simp only [List.nil_append] at e; subst e; exact not_dotStart_plain hs hd
  · exfalso; apply hs.1
    rw [e]; exact List.mem_append_left _ (List.mem_of_getLast? hp)

/-- During the loop, a relative input buffer goes with an empty output. -/
@[expose] def LoopShape (inp out : List Char) : Prop := AbsOrEmpty inp ∨ out = []

theorem plainSeg_of_slash {r : List Char} (h1 : ∀ r_1, r = '.' :: '/' :: r_1 → False) (h2 : r = ['.'] → False)
    (h3 : ∀ r_1, r = '.' :: '.' :: '/' :: r_1 → False) (h4 : r = ['.', '.'] → False) :
    PlainSeg (r.takeWhile (· ≠ '/')) := by
  have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r)
  refine ⟨takeWhile_no_slash r, fun ht => ?_, fun ht => ?_⟩
  · rw [ht] at e
    rcases dropWhile_slash r with hd | ⟨t, hd⟩
    · rw [hd] at e; exact h2 e.symm
    · rw [hd] at e; exact h1 t e.symm
  · rw [ht] at e
    rcases dropWhile_slash r with hd | ⟨t, hd⟩
    · rw [hd] at e; exact h4 e.symm
    · rw [hd] at e; exact h3 t e.symm

/-- The output of the loop is dot-free. -/
theorem rdsLoop_noDots_out {n : Nat} {inp out : List Char} (ho : NoDots out) (hs : LoopShape inp out) :
    NoDots (rdsLoop n inp out) := by
  fun_induction rdsLoop n inp out
  case case1 => exact ho
  case case2 => exact ho
  case case3 n r out ih =>
    rcases hs with (h | ⟨t, h⟩) | h
    · simp at h
    · simp at h
    · exact ih ho (Or.inr h)
  case case4 n r out ih =>
    rcases hs with (h | ⟨t, h⟩) | h
    · simp at h
    · simp at h
    · exact ih ho (Or.inr h)
  case case5 n r out ih => exact ih ho (Or.inl (Or.inr ⟨r, rfl⟩))
  case case6 n out ih => exact ih ho (Or.inl (Or.inr ⟨[], rfl⟩))
  case case7 n r out ih => exact ih ho.dropLastSegment (Or.inl (Or.inr ⟨r, rfl⟩))
  case case8 n out ih => exact ih ho.dropLastSegment (Or.inl (Or.inr ⟨[], rfl⟩))
  case case9 n out ih => exact ih ho (Or.inl (Or.inl rfl))
  case case10 n out ih => exact ih ho (Or.inl (Or.inl rfl))
  case case11 n r out h1 h2 h3 h4 ih =>
    exact ih (ho.append_seg (plainSeg_of_slash h1 h2 h3 h4)) (Or.inl (dropWhile_slash r))
  case case12 n c r out h1 h2 h3 h4 h5 h6 h7 h8 hc ih =>
    have hout : out = [] := by
      rcases hs with (h | ⟨t, h⟩) | h
      · simp at h
      · simp at h; exact absurd h.1 hc
      · exact h
    subst hout
    apply ih _ (Or.inl (dropWhile_slash r))
    simp only [List.nil_append]
    apply NoDots.of_plain
    have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r)
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc, takeWhile_no_slash r⟩
    · intro ht
      simp only [List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      rw [ht] at e
      rcases dropWhile_slash r with hd | ⟨t, hd⟩
      · rw [hd] at e; exact h7 rfl e.symm
      · rw [hd] at e; exact h2 t rfl e.symm
    · intro ht
      simp only [List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      rw [ht] at e
      rcases dropWhile_slash r with hd | ⟨t, hd⟩
      · rw [hd] at e; exact h8 rfl e.symm
      · rw [hd] at e; exact h1 t rfl e.symm

/-- On a dot-free path the loop only moves segments: the output is the input. -/
theorem rdsLoop_noDots {n : Nat} {inp out : List Char} (hi : NoDots inp) (hn : inp.length < n) :
    rdsLoop n inp out = out ++ inp := by
  fun_induction rdsLoop n inp out
  case case1 => simp at hn
  case case2 => simp
  case case3 n r out ih => exact absurd (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))) (hi [] _ rfl (Or.inl rfl))
  case case4 n r out ih => exact absurd (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) (hi [] _ rfl (Or.inl rfl))
  case case5 n r out ih => exact absurd (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) (hi ['/'] _ rfl (Or.inr rfl))
  case case6 n out ih => exact absurd (Or.inl rfl) (hi ['/'] ['.'] rfl (Or.inr rfl))
  case case7 n r out ih => exact absurd (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))) (hi ['/'] _ rfl (Or.inr rfl))
  case case8 n out ih => exact absurd (Or.inr (Or.inl rfl)) (hi ['/'] ['.', '.'] rfl (Or.inr rfl))
  case case9 n out ih => exact absurd (Or.inl rfl) (hi [] ['.'] rfl (Or.inl rfl))
  case case10 n out ih => exact absurd (Or.inr (Or.inl rfl)) (hi [] ['.', '.'] rfl (Or.inl rfl))
  case case11 n r out _ _ _ _ ih =>
    have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r)
    rw [ih]
    · rw [List.append_assoc, List.cons_append, e]
    · apply NoDots.suffix (x := '/' :: r.takeWhile (· ≠ '/')) _ (dropWhile_slash r)
      rw [List.cons_append, e]; exact hi
    · have := congrArg List.length e
      simp only [List.length_append] at this
      simp only [List.length_cons] at hn; omega
  case case12 n c r out _ _ _ _ _ _ _ _ hc ih =>
    have e := List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r)
    rw [ih]
    · rw [List.append_assoc, List.cons_append, e]
    · apply NoDots.suffix (x := c :: r.takeWhile (· ≠ '/')) _ (dropWhile_slash r)
      rw [List.cons_append, e]; exact hi
    · have := congrArg List.length e
      simp only [List.length_append] at this
      simp only [List.length_cons] at hn; omega

theorem removeDotSegments_noDots (p : List Char) : NoDots (removeDotSegments p) :=
  rdsLoop_noDots_out NoDots.nil (Or.inr rfl)

/-- **remove_dot_segments is idempotent.** -/
theorem removeDotSegments_idem (p : List Char) :
    removeDotSegments (removeDotSegments p) = removeDotSegments p := by
  rw [show removeDotSegments (removeDotSegments p) =
    rdsLoop ((removeDotSegments p).length + 1) (removeDotSegments p) [] from rfl,
    rdsLoop_noDots (removeDotSegments_noDots p) (Nat.lt_succ_self _)]
  rfl

/-! ## Deciding `NoDots`

`NoDots` is the property the proofs use; `noDots` is the same thing as a
`Bool`, so that a server can ask it of a request path (`noDots_iff`).

`dotStart`, `noDotsFrom`, `noDots` are `@[expose]`d as the decisions of the
specifications above (`dotStart_iff`, `noDots_iff`), which a client evaluates
on a closed path: a server refusing request paths that hold an encoded
dot-segment reaches them through `Normalize.hasDotSegment`
`by kernel_decide`. -/

/-- The buffer begins with a dot-segment: decides `DotStart`. -/
@[expose] def dotStart : List Char → Bool
  | ['.'] => true
  | ['.', '.'] => true
  | '.' :: '/' :: _ => true
  | '.' :: '.' :: '/' :: _ => true
  | _ => false

theorem dotStart_iff (l : List Char) : dotStart l = true ↔ DotStart l := by
  constructor
  · intro h
    unfold dotStart at h
    split at h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · cases h
  · rintro (rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩) <;> rfl

/-- No segment beginning in `q` is `.` or `..`; `atStart`: a segment begins at
`q`'s head. -/
@[expose] def noDotsFrom : Bool → List Char → Bool
  | _, [] => true
  | atStart, c :: r => !(atStart && dotStart (c :: r)) && noDotsFrom (c == '/') r

/-- **No segment of the path is `.` or `..`** — decides `NoDots`. -/
@[expose] def noDots (q : List Char) : Bool := noDotsFrom true q

theorem noDotsFrom_iff : ∀ (q : List Char) (b : Bool), noDotsFrom b q = true ↔
    ∀ pre post, q = pre ++ post → (pre = [] ∧ b = true ∨ pre.getLast? = some '/') →
      ¬ DotStart post := by
  intro q
  induction q with
  | nil =>
    intro b
    simp only [noDotsFrom, true_iff]
    intro pre post e _ hd
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact not_dotStart_nil hd
  | cons c r ih =>
    intro b
    have step : ∀ pre : List Char, (c :: pre = [] ∧ b = true ∨ (c :: pre).getLast? = some '/') ↔
        (pre = [] ∧ (c == '/') = true ∨ pre.getLast? = some '/') := by
      intro pre
      cases pre with
      | nil => simp
      | cons d t => simp [List.getLast?_cons_cons]
    simp only [noDotsFrom, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, ih]
    constructor
    · rintro ⟨h0, h1⟩ pre post e hs hd
      cases pre with
      | nil =>
        simp only [List.nil_append] at e
        subst e
        rcases hs with ⟨-, rfl⟩ | h
        · rcases h0 with h0 | h0
          · cases h0
          · exact absurd ((dotStart_iff _).mpr hd) (by simp [h0])
        · simp at h
      | cons d t =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact h1 t post rfl ((step t).mp hs) hd
    · intro h
      refine ⟨?_, fun pre post e hs => h (c :: pre) post (by rw [e]; rfl) ((step pre).mpr hs)⟩
      cases b with
      | false => exact Or.inl rfl
      | true =>
        right
        cases hds : dotStart (c :: r) with
        | false => rfl
        | true => exact absurd ((dotStart_iff _).mp hds) (h [] (c :: r) rfl (Or.inl ⟨rfl, rfl⟩))

/-- **`noDots` decides `NoDots`.** -/
theorem noDots_iff (q : List Char) : noDots q = true ↔ NoDots q := by
  rw [noDots, noDotsFrom_iff]
  constructor
  · intro h pre post e hs
    rcases hs with hs | hs
    · exact h pre post e (Or.inl ⟨hs, rfl⟩)
    · exact h pre post e (Or.inr hs)
  · intro h pre post e hs
    rcases hs with ⟨hs, -⟩ | hs
    · exact h pre post e (Or.inl hs)
    · exact h pre post e (Or.inr hs)

/-- A segment that is a dot-segment: `.` or `..`. -/
def isDotSegment (s : List Char) : Bool := s == ['.'] || s == ['.', '.']

/-- On a segment, `dotStart` asks whether it is a dot-segment, and so it does
on a segment followed by a `/`. -/
theorem dotStart_seg {x : List Char} (hx : '/' ∉ x) (y : List Char) :
    dotStart (x ++ '/' :: y) = isDotSegment x ∧ dotStart x = isDotSegment x := by
  match x, hx with
  | [], _ => exact ⟨rfl, rfl⟩
  | [a], hx =>
    by_cases ha : a = '.'
    · subst ha; exact ⟨rfl, rfl⟩
    · constructor <;> (unfold dotStart isDotSegment; split <;> simp_all)
  | [a, b], hx =>
    by_cases ha : a = '.' <;> by_cases hb : b = '.'
    · subst ha hb; exact ⟨rfl, rfl⟩
    all_goals (constructor <;> (unfold dotStart isDotSegment; split <;> simp_all))
  | a :: b :: c :: t, hx =>
    constructor <;> (unfold dotStart isDotSegment; split <;> simp_all)

theorem noDotsFrom_seg {x : List Char} (hx : '/' ∉ x) (b : Bool) (y : List Char) :
    noDotsFrom b (x ++ '/' :: y) = (!(b && isDotSegment x) && noDots y) ∧
      noDotsFrom b x = !(b && isDotSegment x) := by
  induction x generalizing b with
  | nil => exact ⟨by cases b <;> rfl, by cases b <;> rfl⟩
  | cons c r ih =>
    have hc : c ≠ '/' := fun e => hx (e ▸ List.mem_cons_self)
    have hr : '/' ∉ r := fun m => hx (List.mem_cons_of_mem _ m)
    have hcb : (c == '/') = false := by simpa using hc
    have ⟨d1, d2⟩ := dotStart_seg hx y
    constructor
    · rw [List.cons_append, noDotsFrom, ← List.cons_append, d1, hcb, (ih hr false).1]
      simp
    · rw [noDotsFrom, d2, hcb, (ih hr false).2]
      simp

theorem exists_first_slash : ∀ {q : List Char}, '/' ∈ q → ∃ x y, '/' ∉ x ∧ q = x ++ '/' :: y
  | c :: r, h => by
    by_cases hc : c = '/'
    · exact ⟨[], r, by simp, by simp [hc]⟩
    · have hr : '/' ∈ r := by
        rcases List.mem_cons.mp h with e | m
        · exact absurd e.symm hc
        · exact m
      obtain ⟨x, y, hx, rfl⟩ := exists_first_slash hr
      refine ⟨c :: x, y, ?_, rfl⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hc e.symm, hx⟩

/-- **`noDots` asks each segment**: a path has no dot-segment exactly when
none of its `/`-separated segments is `.` or `..`. -/
theorem noDots_splitOn : ∀ (n : Nat) (q : List Char), q.length ≤ n →
    (noDots q = true ↔ ∀ s ∈ q.splitOn '/', isDotSegment s = false) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    match q, hq with
    | [], _ => simp [noDots, noDotsFrom, isDotSegment]
  | succ n ih =>
    intro q hq
    by_cases hs : '/' ∈ q
    · obtain ⟨x, y, hx, rfl⟩ := exists_first_slash hs
      have hy : y.length ≤ n := by simp at hq; omega
      rw [noDots, (noDotsFrom_seg hx true y).1, List.splitOn_append_cons_self_of_not_mem hx]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', ih y hy, List.mem_cons,
        forall_eq_or_imp]
    · rw [noDots, List.splitOn_eq_singleton hs]
      have := (noDotsFrom_seg hs true []).2
      simp [this]

/-- **On a path with no dot-segment, remove_dot_segments is the identity**:
it removes nothing, so the segments in are the segments out. -/
theorem removeDotSegments_of_noDots {p : List Char} (h : noDots p = true) :
    removeDotSegments p = p := by
  show rdsLoop (p.length + 1) p [] = p
  rw [rdsLoop_noDots ((noDots_iff p).mp h) (Nat.lt_succ_self _)]
  rfl

/-! ## remove_dot_segments never lengthens a path

Rules A–D only remove characters (or, C, an output segment); rule E moves a
segment from one buffer to the other. -/

theorem length_dropLastSegment_le (out : List Char) : (dropLastSegment out).length ≤ out.length := by
  unfold dropLastSegment
  rcases upToLastSlash_spec out with ⟨-, e⟩ | ⟨pre, suf, rfl, -, e⟩
  · rw [e]; simp
  · rw [e]; simp

theorem length_rdsLoop_le (n : Nat) (inp out : List Char) :
    (rdsLoop n inp out).length ≤ inp.length + out.length := by
  have tw : ∀ r : List Char,
      (r.dropWhile (· ≠ '/')).length + (r.takeWhile (· ≠ '/')).length = r.length := by
    intro r
    have := congrArg List.length (List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r))
    simp only [List.length_append] at this
    omega
  fun_induction rdsLoop n inp out
  all_goals first
    | (simp only [List.length_cons, List.length_nil, List.length_append] at *; omega)
    | skip
  case case7 n r out ih =>
    have := length_dropLastSegment_le out
    simp only [List.length_cons] at *; omega
  case case8 n out ih =>
    have := length_dropLastSegment_le out
    simp only [List.length_cons, List.length_nil] at *; omega
  case case11 n r out _ _ _ _ ih =>
    have := tw r
    simp only [List.length_cons, List.length_append] at *; omega
  case case12 n c r out _ _ _ _ _ _ _ _ _ ih =>
    have := tw r
    simp only [List.length_cons, List.length_append] at *; omega

/-- **remove_dot_segments never lengthens a path.** -/
theorem length_removeDotSegments_le (p : List Char) : (removeDotSegments p).length ≤ p.length := by
  have := length_rdsLoop_le (p.length + 1) p []
  simpa [removeDotSegments] using this

/-! ## The guarded target is always a URI (U2) -/

theorem length_dropWhile_slash_le (r : List Char) : (r.dropWhile (· ≠ '/')).length ≤ r.length := by
  have := congrArg List.length (List.takeWhile_append_dropWhile (p := fun c => decide (c ≠ '/')) (l := r))
  simp only [List.length_append] at this
  omega

/-- remove_dot_segments' loop needs only more fuel than input: any two such
fuels agree. -/
theorem rdsLoop_fuel {n : Nat} {inp out : List Char} (hn : inp.length < n) :
    ∀ m, inp.length < m → rdsLoop n inp out = rdsLoop m inp out := by
  fun_induction rdsLoop n inp out <;> intro m hm <;>
    (obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm hn ⊢ <;> omega⟩)
  all_goals first
    | (simp at hn; done)
    | (rfl; done)
    | (simp only [rdsLoop]; apply_assumption <;> simp at hn hm ⊢ <;> omega)
    | skip
  case case11 n r out h1 h2 h3 h4 ih =>
    rw [rdsLoop.eq_11 out m r h1 h2 h3 h4]
    exact ih (by have := length_dropWhile_slash_le r; simp only [List.length_cons] at hn; omega) m
      (by have := length_dropWhile_slash_le r; simp only [List.length_cons] at hm; omega)
  case case12 n c r out h1 h2 h3 h4 h5 h6 h7 h8 hc ih =>
    rw [rdsLoop.eq_12 out m c r h1 h2 h3 h4 h5 h6 h7 h8 hc]
    exact ih (by have := length_dropWhile_slash_le r; simp only [List.length_cons] at hn; omega) m
      (by have := length_dropWhile_slash_le r; simp only [List.length_cons] at hm; omega)

/-- The guard's test: the path begins with `//`. -/
theorem take_two_slash_iff (p : List Char) :
    (p.take 2 == ['/', '/']) = true ↔ ∃ t, p = '/' :: '/' :: t := by
  match p with
  | [] => simp
  | [c] => simp
  | c :: d :: t => simp

/-- When the guard fires: no authority, and a `//`-initial path. -/
theorem dotGuardPath_cases (a : Option Authority) (p : List Char) :
    (a = none ∧ (∃ t, p = '/' :: '/' :: t) ∧ dotGuardPath a p = '/' :: '.' :: p) ∨
    (¬ (a = none ∧ ∃ t, p = '/' :: '/' :: t) ∧ dotGuardPath a p = p) := by
  unfold dotGuardPath
  by_cases h : a = none ∧ ∃ t, p = '/' :: '/' :: t
  · left
    have hc : (a.isNone && p.take 2 == ['/', '/']) = true := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, take_two_slash_iff]; exact h
    exact ⟨h.1, h.2, by rw [ite_eq_left hc]⟩
  · right
    have hc : ¬ (a.isNone && p.take 2 == ['/', '/']) = true := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, take_two_slash_iff]; exact h
    exact ⟨h, by rw [ite_eq_right hc]⟩

/-- **The guard means the RFC's path**: the `/.` it adds is a dot-segment,
and remove_dot_segments removes it. -/
theorem removeDotSegments_dotGuardPath (a : Option Authority) (p : List Char) :
    removeDotSegments (dotGuardPath a p) = removeDotSegments p := by
  rcases dotGuardPath_cases a p with ⟨-, ⟨t, rfl⟩, e⟩ | ⟨-, e⟩
  · rw [e]
    show rdsLoop (t.length + 5) ('/' :: '.' :: '/' :: '/' :: t) [] = rdsLoop (t.length + 3) _ []
    simp only [rdsLoop]
    exact rdsLoop_fuel (by simp) _ (by simp)
  · rw [e]

/-- The guard changes nothing but an authority-less `//`-initial path. -/
theorem dotGuard_eq_self {T : Components}
    (h : T.authority = none → ∀ t, T.path.toList ≠ '/' :: '/' :: t) : T.dotGuard = T := by
  rcases dotGuardPath_cases T.authority T.path.toList with ⟨ha, ⟨t, ht⟩, -⟩ | ⟨-, e⟩
  · exact absurd ht (h ha t)
  · obtain ⟨s, a, p, q, f⟩ := T
    simp only [Components.dotGuard, Components.mk.injEq, true_and, and_true] at e ⊢
    rw [e, String.ofList_toList]

/-- **The guarded path is never `//`-initial without an authority.** -/
theorem dotGuardPath_ne (p t : List Char) : dotGuardPath none p ≠ '/' :: '/' :: t := by
  rcases dotGuardPath_cases none p with ⟨-, -, e⟩ | ⟨h, e⟩
  · rw [e]; simp
  · rw [e]; intro ht; exact h ⟨rfl, t, ht⟩

theorem pchar_dot : pchar.Lang ['.'] := (Abnf.accepts_iff (by decide)).1 (by decide)

/-- The guard keeps a path made of path characters so. -/
theorem PathOK.dotGuardPath {a : Option Authority} {p : List Char} (h : PathOK p) :
    PathOK (Rfc3986.dotGuardPath a p) := by
  rcases dotGuardPath_cases a p with ⟨-, -, e⟩ | ⟨-, e⟩
  · rw [e]; exact (PathOK.append (x := ['.']) (PathOK.of_pchar pchar_dot) h).slash
  · rw [e]; exact h

/-- **Components with a scheme, valid but for the `//` rule, are a URI once
guarded.** The four components other than the path are untouched; an
authority's path is untouched (`pathRule` asks only `path-abempty` there);
without one, the guarded path is never `//`-initial. -/
theorem Components.dotGuard_valid {T : Components}
    (hs : OptLang Grammar.scheme T.scheme) (hsome : T.scheme.isSome)
    (ha : ∀ a, T.authority = some a → a.Valid)
    (hp : PathOK T.path.toList) (habs : T.authority.isSome → AbsOrEmpty T.path.toList)
    (hq : OptLang Grammar.query T.query) (hf : OptLang Grammar.fragment T.fragment) :
    T.dotGuard.Valid := by
  refine ⟨hs, ha, ?_, hq, hf⟩
  simp only [Components.dotGuard, String.toList_ofList, hsome]
  cases e : T.authority with
  | some a =>
    rcases dotGuardPath_cases (some a) T.path.toList with ⟨h, -⟩ | ⟨-, e'⟩
    · cases h
    · simp only [Option.isSome_some]
      rw [e']
      exact pathRule_true_of hp (fun _ => habs (by simp [e])) (by simp)
  | none =>
    exact pathRule_true_of hp.dotGuardPath (by simp) (fun _ t => dotGuardPath_ne _ t)

/-- The parts of §5.2's target that do not depend on the `//` rule. -/
theorem Components.resolve_parts {B R : Components} (hB : B.Valid) (hBs : B.scheme.isSome)
    (hR : R.Valid) :
    OptLang Grammar.scheme (B.resolve R).scheme ∧
    (∀ a, (B.resolve R).authority = some a → a.Valid) ∧
    PathOK (B.resolve R).path.toList ∧
    ((B.resolve R).authority.isSome → AbsOrEmpty (B.resolve R).path.toList) ∧
    OptLang Grammar.query (B.resolve R).query ∧ OptLang Grammar.fragment (B.resolve R).fragment := by
  by_cases hT : (B.resolve R).authority = none → ∀ t, (B.resolve R).path.toList ≠ '/' :: '/' :: t
  · have hv := Components.resolve_valid hB hBs hR hT
    have hp := hv.path
    rw [Components.resolve_scheme hBs] at hp
    refine ⟨hv.scheme, hv.authority, PathOK.of_pathRule hp, fun ha => ?_, hv.query, hv.fragment⟩
    rw [ha] at hp
    exact (pathAbempty_iff.mp hp).2
  · -- the `//` case: no authority, so the path's only obligation is `PathOK`
    have hna : (B.resolve R).authority = none :=
      Classical.byContradiction fun h => hT (fun h' => absurd h' h)
    have hRp := PathOK.of_pathRule hR.path
    have hBp := PathOK.of_pathRule hB.path
    refine ⟨?_, by simp [hna], ?_, by simp [hna], ?_, ?_⟩
    · unfold Components.resolve
      repeat' split
      all_goals first | exact hR.scheme | exact hB.scheme
    · unfold Components.resolve
      repeat' split
      all_goals first
        | (simp only [rdsString_toList]; exact removeDotSegments_pathOK hRp)
        | exact hBp
        | (simp only [rdsString_toList]; exact removeDotSegments_pathOK (merge_pathOK hBp hRp))
    · unfold Components.resolve
      repeat' split
      all_goals first | exact hR.query | exact hB.query
    · unfold Components.resolve
      repeat' split
      all_goals exact hR.fragment

/-- **§5.2's target, guarded, is always a URI.** -/
theorem Components.resolve_dotGuard_valid {B R : Components} (hB : B.Valid) (hBs : B.scheme.isSome)
    (hR : R.Valid) : (B.resolve R).dotGuard.Valid := by
  obtain ⟨hs, ha, hp, habs, hq, hf⟩ := Components.resolve_parts hB hBs hR
  exact Components.dotGuard_valid hs (Components.resolve_scheme hBs) ha hp habs hq hf

/-- **Resolve a reference against a base URI** (§5.2), total: §5.2's target,
with the `/.` guard (the section above) where §5.3 would otherwise write an
authority. -/
def AbsoluteUri.resolve (base : AbsoluteUri) (r : UriReference) : Uri :=
  ⟨⟨(base.toComponents.resolve r.toComponents).dotGuard,
    Components.resolve_dotGuard_valid base.valid base.scheme_isSome r.valid⟩,
   by simpa [Components.dotGuard] using Components.resolve_scheme (R := r.toComponents) base.scheme_isSome⟩

/-- The target's components: §5.2's, guarded. -/
theorem AbsoluteUri.resolve_components (base : AbsoluteUri) (r : UriReference) :
    (base.resolve r).toComponents = (base.toComponents.resolve r.toComponents).dotGuard := by
  unfold AbsoluteUri.resolve; rfl

/-- **Where §5.2's target is a URI, the target is exactly it.** -/
theorem AbsoluteUri.resolve_eq_rfc {base : AbsoluteUri} {r : UriReference}
    (h : (base.toComponents.resolve r.toComponents).Valid) :
    (base.resolve r).toComponents = base.toComponents.resolve r.toComponents := by
  rw [resolve_components, dotGuard_eq_self]
  intro ha t ht
  have hp := h.path
  rw [Components.resolve_scheme base.scheme_isSome, ha, ht] at hp
  exact not_double_slash hp t rfl

/-- **The target's path means §5.2's**: removing dot-segments from it gives
what removing them from §5.2's path gives. -/
theorem AbsoluteUri.resolve_path (base : AbsoluteUri) (r : UriReference) :
    removeDotSegments (base.resolve r).path.toList =
      removeDotSegments (base.toComponents.resolve r.toComponents).path.toList := by
  show removeDotSegments (String.ofList _).toList = _
  rw [String.toList_ofList, removeDotSegments_dotGuardPath]

/-- **Regression theorem (U2): the target parses back as
itself.** Written out and read again, the resolved URI is the same value —
in particular with the same authority, so an authority-less target never
reads back with one (`s:/a/b` + `..//c` is `s:/.//c`, not `s://c`). -/
theorem AbsoluteUri.parse_resolve (base : AbsoluteUri) (r : UriReference) :
    Uri.parse? (base.resolve r).toString = some (base.resolve r) :=
  Uri.parse?_toString _

/-- Resolve, as an `Option` — always `some` since U2. Kept for the callers of
the partial version. -/
def AbsoluteUri.resolve? (base : AbsoluteUri) (r : UriReference) : Option Uri :=
  some (base.resolve r)

/-- The partial form's result: §5.2's components, guarded. -/
theorem AbsoluteUri.resolve?_components {base : AbsoluteUri} {r : UriReference} {t : Uri}
    (h : base.resolve? r = some t) :
    t.toComponents = (base.toComponents.resolve r.toComponents).dotGuard := by
  unfold AbsoluteUri.resolve? at h
  cases h
  exact AbsoluteUri.resolve_components base r

/-- **Resolution never fails** (U2): every reference resolves against every
base. -/
theorem AbsoluteUri.resolve?_isSome (base : AbsoluteUri) (r : UriReference) :
    (base.resolve? r).isSome := by
  unfold AbsoluteUri.resolve?; rfl

/-- §5.4's form: a base and a reference as strings, the target as a string. -/
def resolveString? (base ref : String) : Option String := do
  let b ← AbsoluteUri.parse? base
  let r ← UriReference.parse? ref
  pure (b.resolve r).toString

end Theory

end Rfc3986
