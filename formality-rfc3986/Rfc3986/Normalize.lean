-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Resolve
public import Rfc3986.Percent
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Resolve
import all Rfc3986.Percent

/-!
# `Rfc3986.Normalize` — §6.2.2 syntax-based normalization, idempotent

> Syntax-based normalization includes such techniques as case
> normalization, percent-encoding normalization, and removal of
> dot-segments. (§6.2.2)

`Uri.normalize?` applies all three, in that order, to a URI:

* **case** (§6.2.2.1) — the scheme and the host lower case; every
  percent-encoding triplet's hex digits upper case;
* **percent-encoding** (§6.2.2.2) — a triplet that encodes an unreserved
  character is replaced by the character (in the host, lower-cased);
* **dot-segments** (§6.2.2.3) — the path through `removeDotSegments`.

`pctNorm` does the first two in one pass over a component. The port is left
as written (an empty or default port is §6.2.3's, scheme-based).

Proved: **`Uri.normalize?_idem`** — normalizing a normal form gives it back.
Its ingredients: `pctNorm_idem` (on a component whose every `%` begins a
triplet, which every valid component is: `pctWF_of_lang`), and
`removeDotSegments_idem` with the fact that remove_dot_segments keeps a path
in percent-encoding normal form (`Normal` is slash-closed). The §6.2.2
example and the §6.2.2.1 example are kernel-checked
(`Examples.normalize_6_2_2_a`, `Examples.normalize_6_2_2_b`,
`Examples.normalize_6_2_2_1`).

`Uri.normalize?` is `none` exactly when the normalized components are not a
URI. An authority-less path that remove_dot_segments turns `//`-initial
(`a:/..//`) used to be that case; since 2026-11-17 it gets the `/.` guard
(`Rfc3986.Resolve`, a declared choice: U2) and normalizes to `a:/.//`. That
nothing else makes it `none` — percent-normalization keeping every
component in its grammar — is not proved here.

For a reader that must agree with one that does not normalise (a server
behind a proxy matching raw bytes), the path-level predicates:
`hasDotSegment` (`hasDotSegment_iff`), `hasEncodedUnreserved`
(`hasEncodedUnreserved_iff`: exactly when §6.2.2.2 shortens the path),
`pctCase` (§6.2.2.1 alone; `pctCase_upToHexCase`), and their conjunction
**`normalUpToCase`**, which holds exactly when §6.2.2 changes the path by
nothing but hex case (`normalUpToCase_iff`). `encodeText` never writes an
encoded unreserved character (`hasEncodedUnreserved_encodeText`).
-/

public section

namespace Rfc3986

open Grammar Abnf

namespace Normalize

/-! ## What this file exposes, and why

§6.2.2 is a set of rules on characters, each one a function here; nothing
is computed twice, so there is no fast version to hide, only the procedure
or not. A body is exposed for one of three reasons, each measured by hiding
it and rebuilding the dependents:

* **The decision procedure for a literal.** `lower`, `lowIf`, `pctNorm`,
  `lowerString`, `normString`: `Authority.hostValue` normalizes a reg-name
  through them, and a client classifies a literal's host by kernel evaluation
  (a redirect URI admitted at compile time; see `Abnf`'s recognizer).
* **Clients evaluate normalization in the kernel.** `Normalize.normPath`,
  `hasDotSegment`, `hasEncodedUnreserved`, `pctCase`, `normalUpToCase`: a
  web server that dispatches on the normalized path decides its examples, and
  the counter-implementations its specifications refute, with them, and
  unfolds `normalUpToCase` (`simp [normalUpToCase]`; `normalUpToCase_iff`
  would do). `normPort`, `Authority.normalize`, `Components.normalize`,
  `Components.schemeNormal`: a DPoP proof's `"htu"` claim (RFC 9449 §4.3) is
  compared with the request's URI through them `by kernel_decide`.
  `Components.lowerSchemeHost`, `AbsoluteUri.lowerSchemeHost`: a client's
  identifier type reasons through them
  (`show … recompose a.components.lowerSchemeHost`) and evaluates them on
  literals.
* **Specifications**: `Normal`, `SameUpToHexCase` — a `Prop` whose body is
  its meaning.

Hidden (no client needs the body; measured): `pctWF`, `Uri.normalize?`,
`normalizeString?`, `Uri.normalizeScheme?`, `normalizeSchemeString?`, and
the internal `pctSafe`, `lowerSafe`. -/

/-! ## Case -/

/-- An ASCII upper-case letter as lower case; any other character as is. -/
@[expose] def lower (c : Char) : Char := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

/-- `lower` if `low`. -/
@[expose] def lowIf (low : Bool) (c : Char) : Char := if low then lower c else c

theorem lower_ascii : ∀ n : Fin 128,
    lower (lower (Char.ofNat n.val)) = lower (Char.ofNat n.val) ∧
      (Char.ofNat n.val ≠ '%' → lower (Char.ofNat n.val) ≠ '%') := by decide

theorem lower_big {c : Char} (h : ¬ c.toNat < 128) : lower c = c := by
  simp only [lower]
  split
  · omega
  · rfl

theorem lower_idem (c : Char) : lower (lower c) = lower c := by
  by_cases h : c.toNat < 128
  · have := (lower_ascii ⟨_, h⟩).1; rwa [Char.ofNat_toNat] at this
  · rw [lower_big h, lower_big h]

theorem lower_ne_pct {c : Char} (hc : c ≠ '%') : lower c ≠ '%' := by
  by_cases h : c.toNat < 128
  · have := (lower_ascii ⟨_, h⟩).2; rw [Char.ofNat_toNat] at this; exact this hc
  · rw [lower_big h]; exact hc

theorem lowIf_idem (low : Bool) (c : Char) : lowIf low (lowIf low c) = lowIf low c := by
  cases low <;> simp [lowIf, lower_idem]

theorem lowIf_ne_pct (low : Bool) {c : Char} (hc : c ≠ '%') : lowIf low c ≠ '%' := by
  cases low <;> simp [lowIf, lower_ne_pct hc, hc]

/-! ## Percent-encoding -/

open Percent

/-- Every `%` begins a triplet. -/
def pctWF : List Char → Bool
  | [] => true
  | '%' :: h :: l :: rest => (hexVal h).isSome && (hexVal l).isSome && pctWF rest
  | '%' :: _ => false
  | _ :: rest => pctWF rest

/-- One pass of §6.2.2.1 and §6.2.2.2 over a component: a triplet's hex upper
case, or, when it encodes an unreserved character, the character; with
`low` (the host), every other ASCII letter lower case. (A `%` that begins no
triplet — never in a valid component — is kept.) -/
@[expose] def pctNorm (low : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c = '%' then
      let kept := '%' :: pctNorm low rest
      match rest with
      | h :: l :: rest' =>
        match hexVal h, hexVal l with
        | some x, some y =>
          if isUnreserved (Char.ofNat (16 * x + y)) then
            lowIf low (Char.ofNat (16 * x + y)) :: pctNorm low rest'
          else '%' :: hexDigit x :: hexDigit y :: pctNorm low rest'
        | _, _ => kept
      | _ => kept
    else lowIf low c :: pctNorm low rest

theorem hexVal_lt {c : Char} {x : Nat} (h : hexVal c = some x) : x < 16 := by
  unfold hexVal at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · split at h
      · simp only [Option.some.injEq] at h; omega
      · simp at h

theorem hexVal_hexDigit' {x : Nat} (h : x < 16) : hexVal (hexDigit x) = some x :=
  hexVal_hexDigit ⟨x, h⟩

theorem unreserved_ne_pct {c : Char} (h : isUnreserved c = true) : c ≠ '%' := by
  rintro rfl; simp [isUnreserved] at h

theorem pctNorm_plain (low : Bool) {c : Char} (rest : List Char) (hc : c ≠ '%') :
    pctNorm low (c :: rest) = lowIf low c :: pctNorm low rest := by
  rw [pctNorm.eq_2]; simp [hc]

theorem pctNorm_triplet (low : Bool) {h l : Char} {x y : Nat} (rest : List Char)
    (hx : hexVal h = some x) (hy : hexVal l = some y) :
    pctNorm low ('%' :: h :: l :: rest) =
      if isUnreserved (Char.ofNat (16 * x + y)) then
        lowIf low (Char.ofNat (16 * x + y)) :: pctNorm low rest
      else '%' :: hexDigit x :: hexDigit y :: pctNorm low rest := by
  simp [pctNorm, hx, hy]

theorem pctWF_plain {c : Char} (rest : List Char) (hc : c ≠ '%') : pctWF (c :: rest) = pctWF rest :=
  pctWF.eq_4 c rest (fun _ _ _ h _ => hc h) hc

theorem pctWF_triplet {h l : Char} (rest : List Char) :
    pctWF ('%' :: h :: l :: rest) = ((hexVal h).isSome && (hexVal l).isSome && pctWF rest) := by
  simp [pctWF]

theorem pctWF_short {r : List Char} (hr : r.length < 2) : pctWF ('%' :: r) = false := by
  match r, hr with
  | [], _ => rfl
  | [_], _ => rfl

/-- Normalizing twice is normalizing once, on a component whose every `%`
begins a triplet. -/
theorem pctNorm_idem (low : Bool) : ∀ (s : List Char), pctWF s = true →
    pctNorm low (pctNorm low s) = pctNorm low s
  | [] => fun _ => by simp [pctNorm]
  | c :: rest => fun hw => by
    by_cases hc : c = '%'
    · subst hc
      match rest, hw with
      | [], hw => simp [pctWF] at hw
      | [_], hw => simp [pctWF] at hw
      | h :: l :: rest', hw =>
        rw [pctWF_triplet] at hw
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hw
        obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hw⟩ := hw
        have ih := pctNorm_idem low rest' hw
        rw [pctNorm_triplet low rest' hx hy]
        split
        · rename_i hu
          rw [pctNorm_plain low _ (lowIf_ne_pct low (unreserved_ne_pct hu)), lowIf_idem, ih]
        · rename_i hu
          rw [pctNorm_triplet low _ (hexVal_hexDigit' (hexVal_lt hx)) (hexVal_hexDigit' (hexVal_lt hy)),
            ih]
          simp [hu]
    · rw [pctWF_plain rest hc] at hw
      rw [pctNorm_plain low rest hc, pctNorm_plain low _ (lowIf_ne_pct low hc), lowIf_idem,
        pctNorm_idem low rest hw]

theorem pctWF_pctNorm (low : Bool) : ∀ (s : List Char), pctWF s = true → pctWF (pctNorm low s) = true
  | [] => fun _ => by simp [pctNorm, pctWF]
  | c :: rest => fun hw => by
    by_cases hc : c = '%'
    · subst hc
      match rest, hw with
      | [], hw => simp [pctWF] at hw
      | [_], hw => simp [pctWF] at hw
      | h :: l :: rest', hw =>
        rw [pctWF_triplet] at hw
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hw
        obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hw⟩ := hw
        rw [pctNorm_triplet low rest' hx hy]
        split
        · rename_i hu
          rw [pctWF_plain _ (lowIf_ne_pct low (unreserved_ne_pct hu))]
          exact pctWF_pctNorm low rest' hw
        · rw [pctWF_triplet, hexVal_hexDigit' (hexVal_lt hx), hexVal_hexDigit' (hexVal_lt hy)]
          simp [pctWF_pctNorm low rest' hw]
    · rw [pctWF_plain rest hc] at hw
      rw [pctNorm_plain low rest hc, pctWF_plain _ (lowIf_ne_pct low hc)]
      exact pctWF_pctNorm low rest hw

theorem length_pctNorm_le (low : Bool) : ∀ (s : List Char), (pctNorm low s).length ≤ s.length
  | [] => by simp [pctNorm]
  | c :: rest => by
    have ih := length_pctNorm_le low rest
    by_cases hc : c = '%'
    · subst hc
      match rest, ih with
      | [], _ => simp [pctNorm]
      | [d], ih => rw [pctNorm.eq_2]; simp only [ite_true, List.length_cons]; simp only [List.length_cons] at ih; omega
      | h :: l :: rest', ih =>
        have ih2 := length_pctNorm_le low rest'
        cases hx : hexVal h with
        | none => rw [pctNorm.eq_2]; simp only [ite_true, hx, List.length_cons]; simp only [List.length_cons] at ih; omega
        | some x =>
          cases hy : hexVal l with
          | none => rw [pctNorm.eq_2]; simp only [ite_true, hx, hy, List.length_cons]; simp only [List.length_cons] at ih; omega
          | some y =>
            rw [pctNorm_triplet low rest' hx hy]
            split <;> simp only [List.length_cons] <;> omega
    · rw [pctNorm_plain low rest hc]
      simp only [List.length_cons]
      omega

theorem pctNorm_append (low : Bool) : ∀ (x y : List Char), pctWF x = true →
    pctNorm low (x ++ y) = pctNorm low x ++ pctNorm low y
  | [], y, _ => by simp [pctNorm]
  | c :: rest, y, hw => by
    by_cases hc : c = '%'
    · subst hc
      match rest, hw with
      | [], hw => simp [pctWF] at hw
      | [_], hw => simp [pctWF] at hw
      | h :: l :: rest', hw =>
        rw [pctWF_triplet] at hw
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hw
        obtain ⟨⟨⟨x, hx⟩, ⟨y', hy⟩⟩, hw⟩ := hw
        simp only [List.cons_append]
        rw [pctNorm_triplet low _ hx hy, pctNorm_triplet low _ hx hy, pctNorm_append low rest' y hw]
        split <;> simp
    · rw [pctWF_plain rest hc] at hw
      simp only [List.cons_append]
      rw [pctNorm_plain low _ hc, pctNorm_plain low _ hc, pctNorm_append low rest y hw]
      simp

theorem pctWF_append : ∀ (x y : List Char), pctWF x = true → pctWF y = true → pctWF (x ++ y) = true
  | [], y, _, hy => hy
  | c :: rest, y, hx, hy => by
    by_cases hc : c = '%'
    · subst hc
      match rest, hx with
      | [], hx => simp [pctWF] at hx
      | [_], hx => simp [pctWF] at hx
      | h :: l :: rest', hx =>
        rw [pctWF_triplet] at hx
        simp only [Bool.and_eq_true] at hx
        simp only [List.cons_append]
        rw [pctWF_triplet]
        simp [hx.1.1, hx.1.2, pctWF_append rest' y hx.2 hy]
    · rw [pctWF_plain rest hc] at hx
      simp only [List.cons_append]
      rw [pctWF_plain _ hc]
      exact pctWF_append rest y hx hy

theorem hexVal_slash : hexVal '/' = none := by decide

theorem pctWF_split : ∀ (x y : List Char), pctWF (x ++ '/' :: y) = true → pctWF x = true ∧ pctWF y = true
  | [], y, h => by
    rw [List.nil_append, pctWF_plain y (by decide)] at h
    exact ⟨rfl, h⟩
  | c :: rest, y, h => by
    by_cases hc : c = '%'
    · subst hc
      match rest, h with
      | [], h =>
        simp only [List.cons_append, List.nil_append] at h
        cases y with
        | nil => simp [pctWF] at h
        | cons y0 ys => rw [pctWF_triplet] at h; simp [hexVal_slash] at h
      | [d], h =>
        simp only [List.cons_append, List.nil_append] at h
        rw [pctWF_triplet] at h; simp [hexVal_slash] at h
      | d :: e :: rest', h =>
        simp only [List.cons_append] at h
        rw [pctWF_triplet] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := pctWF_split rest' y h.2
        refine ⟨?_, h2⟩
        rw [pctWF_triplet]
        simp [h.1.1, h.1.2, h1]
    · simp only [List.cons_append] at h
      rw [pctWF_plain _ hc] at h
      rw [pctWF_plain rest hc]
      exact pctWF_split rest y h

/-- In percent-encoding normal form (as a path: no lower-casing). -/
@[expose] def Normal (s : List Char) : Prop := pctWF s = true ∧ pctNorm false s = s

theorem Normal.slashClosed : SlashClosed Normal where
  nil := ⟨rfl, by simp [pctNorm]⟩
  slash := ⟨by decide, by decide +kernel⟩
  append := fun hx hy => ⟨pctWF_append _ _ hx.1 hy.1, by rw [pctNorm_append false _ _ hx.1, hx.2, hy.2]⟩
  split := fun {x y} h => by
    obtain ⟨hw1, hw2⟩ := pctWF_split x y h.1
    have e := h.2
    rw [pctNorm_append false _ _ hw1, pctNorm_plain false y (by decide)] at e
    simp only [lowIf, Bool.false_eq_true, ite_false] at e
    have l1 := length_pctNorm_le false x
    have l2 := length_pctNorm_le false y
    have hl : (pctNorm false x).length = x.length := by
      have := congrArg List.length e
      simp only [List.length_append, List.length_cons] at this
      omega
    obtain ⟨e1, e2⟩ := List.append_inj e hl
    exact ⟨⟨hw1, e1⟩, ⟨hw2, (List.cons.inj e2).2⟩⟩

/-! ### Every valid component is well-formed -/

theorem pctWF_of_no_pct : ∀ (s : List Char), '%' ∉ s → pctWF s = true
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.mem_cons, not_or] at h
    rw [pctWF_plain rest (Ne.symm h.1)]
    exact pctWF_of_no_pct rest h.2

/-- Rules whose every string has each `%` beginning a triplet: no `%`
outside `pct-encoded`, and `pct-encoded` itself. Decided per rule. -/
def pctSafe : Abnf → Bool
  | .range lo hi => !(decide (lo ≤ '%') && decide ('%' ≤ hi))
  | .lit p => !(p.contains '%')
  | .seq a b => (decide (a = .lit ['%']) && decide (b = (HEXDIG ⊹ HEXDIG))) || (pctSafe a && pctSafe b)
  | .alt a b => pctSafe a && pctSafe b
  | .rep _ _ a => pctSafe a

theorem char_le_iff {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]; rfl

theorem hexVal_isSome_iff (d : Char) : (hexVal d).isSome = true ↔
    (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∨ (65 ≤ d.toNat ∧ d.toNat ≤ 70) ∨ (97 ≤ d.toNat ∧ d.toNat ≤ 102) := by
  unfold hexVal
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega

theorem hexdig_hexVal {x : List Char} (h : HEXDIG.Lang x) : ∃ c, x = [c] ∧ (hexVal c).isSome = true := by
  have hlit : ∀ L : Char, L ∈ ['A', 'B', 'C', 'D', 'E', 'F'] → (ch L).Lang x →
      ∃ c, x = [c] ∧ (hexVal c).isSome = true := by
    intro L hL hx
    simp only [ch, Lang] at hx
    have hl := congrArg List.length hx
    simp only [List.length_map, List.length_cons, List.length_nil] at hl
    match x, hl, hx with
    | [d], _, hx =>
      refine ⟨d, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
      rw [hexVal_isSome_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      unfold fold at hx
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [show ∀ c : Char, c.toNat = c.val.toNat from fun _ => rfl] at hx ⊢
         split at hx <;> split at hx <;> simp_all <;> omega)
  rcases h with ⟨c, rfl, h1, h2⟩ | h | h | h | h | h | h
  · refine ⟨c, rfl, (hexVal_isSome_iff c).mpr (Or.inl ⟨?_, ?_⟩)⟩
    · have := char_le_iff.mp h1; simpa using this
    · have := char_le_iff.mp h2; simpa using this
  · exact hlit 'A' (by simp) h
  · exact hlit 'B' (by simp) h
  · exact hlit 'C' (by simp) h
  · exact hlit 'D' (by simp) h
  · exact hlit 'E' (by simp) h
  · exact hlit 'F' (by simp) h

theorem pctWF_flatten : ∀ (parts : List (List Char)), (∀ p ∈ parts, pctWF p = true) →
    pctWF parts.flatten = true
  | [], _ => rfl
  | p :: ps, h => pctWF_append _ _ (h p (by simp)) (pctWF_flatten ps (fun q hq => h q (by simp [hq])))

/-- **A pct-safe rule's strings have each `%` beginning a triplet.** -/
theorem pctWF_of_lang : ∀ (a : Abnf), pctSafe a = true → ∀ {s : List Char}, a.Lang s → pctWF s = true
  | .range lo hi, hs, s, h => by
      obtain ⟨c, rfl, h1, h2⟩ := h
      apply pctWF_of_no_pct
      simp only [List.mem_singleton]
      rintro rfl
      simp [pctSafe, h1, h2] at hs
  | .lit p, hs, s, h => by
      apply pctWF_of_no_pct
      intro hm
      simp only [Lang] at h
      have : fold '%' ∈ p.map fold := by rw [← h]; exact List.mem_map_of_mem hm
      obtain ⟨d, hd, he⟩ := List.mem_map.mp this
      rw [fold_eq_iff (by decide)] at he
      subst he
      simp [pctSafe, hd] at hs
  | .seq a b, hs, s, h => by
      simp only [pctSafe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
      · obtain ⟨x, yz, rfl, hx, y, z, rfl, hy, hz⟩ := h
        rw [(lang_ch (by decide)).mp hx]
        obtain ⟨c, rfl, hc⟩ := hexdig_hexVal hy
        obtain ⟨d, rfl, hd⟩ := hexdig_hexVal hz
        simp only [List.cons_append, List.nil_append]
        rw [pctWF_triplet]
        simp [hc, hd, pctWF]
      · obtain ⟨x, y, rfl, hx, hy⟩ := h
        exact pctWF_append _ _ (pctWF_of_lang a ha hx) (pctWF_of_lang b hb hy)
  | .alt a b, hs, s, h => by
      simp only [pctSafe, Bool.and_eq_true] at hs
      rcases h with h | h
      · exact pctWF_of_lang a hs.1 h
      · exact pctWF_of_lang b hs.2 h
  | .rep lo hi a, hs, s, h => by
      obtain ⟨parts, rfl, -, -, hp⟩ := h
      exact pctWF_flatten parts (fun p hpp => pctWF_of_lang a hs (hp p hpp))

theorem pathRule_pctSafe : ∀ s a, pctSafe (pathRule s a) = true := by decide
theorem userinfo_pctSafe : pctSafe Grammar.userinfo = true := by decide
theorem host_pctSafe : pctSafe Grammar.host = true := by decide
theorem query_pctSafe : pctSafe Grammar.query = true := by decide
theorem fragment_pctSafe : pctSafe Grammar.fragment = true := by decide

theorem pctWF_of_optLang {a : Abnf} (ha : pctSafe a = true) {o : Option String} (h : OptLang a o) :
    ∀ s, o = some s → pctWF s.toList = true := by
  rintro s rfl; exact pctWF_of_lang a ha h

/-! ## Normalizing a URI

`lowerString`, `normString` (the literal decision procedure) and
`Normalize.normPath` (evaluated by a path-dispatching server and by DPoP's
`"htu"` comparison) are exposed: the file's exposure note, at
`namespace Normalize`. -/

/-- §6.2.2.1 for the scheme: lower case. -/
@[expose] def lowerString (s : String) : String := String.ofList (s.toList.map lower)

/-- §6.2.2.1 and §6.2.2.2 for one component. -/
@[expose] def normString (low : Bool) (s : String) : String := String.ofList (pctNorm low s.toList)

/-- §6.2.2.2 then §6.2.2.3 for the path. -/
@[expose] def normPath (p : List Char) : List Char := removeDotSegments (pctNorm false p)

theorem lowerString_idem (s : String) : lowerString (lowerString s) = lowerString s := by
  simp [lowerString, String.toList_ofList, List.map_map, Function.comp_def, lower_idem]

theorem normString_idem (low : Bool) {s : String} (h : pctWF s.toList = true) :
    normString low (normString low s) = normString low s := by
  simp only [normString, String.toList_ofList, pctNorm_idem low _ h]

theorem normPath_idem {p : List Char} (h : pctWF p = true) : normPath (normPath p) = normPath p := by
  have hq : Normal (pctNorm false p) := ⟨pctWF_pctNorm false p h, pctNorm_idem false p h⟩
  have hr : Normal (removeDotSegments (pctNorm false p)) :=
    rdsLoop_preserves Normal.slashClosed hq Normal.slashClosed.nil
  unfold normPath
  rw [hr.2, removeDotSegments_idem]

/-! ## Percent normalisation works segment by segment

A triplet never spans a `/` (`/` is not a hex digit), a decoded unreserved
character is never `/`, and a triplet that encodes `/` (`%2F`, reserved)
stays a triplet. So §6.2.2.1–2 neither creates nor removes a separator
(`pctNorm_count_slash`), and it
normalises each segment on its own (`pctNorm_splitOn`). -/

theorem isUnreserved_ne_slash {c : Char} (h : isUnreserved c = true) : c ≠ '/' := by
  rintro rfl; exact absurd h (by decide)

theorem hexDigit_ne_slash {x : Nat} (hx : x < 16) : hexDigit x ≠ '/' := by
  intro e
  have := hexDigit_upper ⟨x, hx⟩
  simp only at this
  rw [e] at this
  exact absurd this (by decide)

/-- **Percent normalisation never creates or removes a `/`.** A triplet that
encodes `/` (`%2F`, reserved) stays a triplet; a decoded unreserved character
is never `/`; a hex digit is never `/`. So an encoding cannot become a
separator. -/
theorem pctNorm_count_slash : ∀ (n : Nat) (s : List Char), s.length ≤ n →
    (pctNorm false s).count '/' = s.count '/' := by
  intro n
  induction n with
  | zero =>
    intro s hs
    match s, hs with
    | [], _ => rfl
  | succ n ih =>
    intro s hs
    match s, hs with
    | [], _ => rfl
    | c :: rest, hs =>
      have hrest : rest.length ≤ n := by simp at hs; omega
      by_cases hc : c = '%'
      · subst hc
        have kept : ∀ r : List Char, pctNorm false ('%' :: r) = '%' :: pctNorm false r →
            r.length ≤ n → (pctNorm false ('%' :: r)).count '/' = ('%' :: r).count '/' := by
          intro r e hr
          rw [e, List.count_cons, ih r hr, List.count_cons]
        match rest, hrest with
        | h :: l :: rest', hrest =>
          have h3 : rest'.length ≤ n := by simp at hrest; omega
          cases hh : hexVal h with
          | none => exact kept _ (by rw [pctNorm.eq_2]; simp [hh]) hrest
          | some x =>
            cases hl : hexVal l with
            | none => exact kept _ (by rw [pctNorm.eq_2]; simp [hh, hl]) hrest
            | some y =>
              have hsl : h ≠ '/' := by rintro rfl; simp [hexVal_slash] at hh
              have hll : l ≠ '/' := by rintro rfl; simp [hexVal_slash] at hl
              have hx := hexVal_lt hh
              have hy := hexVal_lt hl
              rw [pctNorm_triplet false _ hh hl]
              split
              · next hu =>
                simp only [lowIf, Bool.false_eq_true, ite_false, List.count_cons, ih _ h3,
                  beq_iff_eq, isUnreserved_ne_slash hu, hsl, hll, ite_false]
                simp
              · simp only [List.count_cons, ih _ h3, beq_iff_eq, hexDigit_ne_slash hx,
                  hexDigit_ne_slash hy, hsl, hll, ite_false]
        | [l], hl1 => exact kept _ (by rw [pctNorm.eq_2]; simp) hl1
        | [], _ => exact kept _ (by rw [pctNorm.eq_2]; simp) (by simp)
      · rw [pctNorm_plain false rest hc, List.count_cons, List.count_cons, ih _ hrest]
        simp [lowIf]

theorem slash_not_mem_pctNorm {s : List Char} (h : '/' ∉ s) : '/' ∉ pctNorm false s := by
  rw [← List.count_eq_zero, pctNorm_count_slash s.length s (Nat.le_refl _), List.count_eq_zero]
  exact h

/-- A `%` whose next character is no hex digit begins no triplet: it is kept. -/
theorem pctNorm_pct_none₁ (low : Bool) {h : Char} (t : List Char) (hh : hexVal h = none) :
    pctNorm low ('%' :: h :: t) = '%' :: pctNorm low (h :: t) := by
  cases t <;> simp [pctNorm, hh]

/-- A `%` whose second character is no hex digit begins no triplet: it is kept. -/
theorem pctNorm_pct_none₂ (low : Bool) {h l : Char} (t : List Char) (hl : hexVal l = none) :
    pctNorm low ('%' :: h :: l :: t) = '%' :: pctNorm low (h :: l :: t) := by
  cases hh : hexVal h <;> simp [pctNorm, hh, hl]

/-- **Percent normalisation commutes with a `/`**: no triplet spans it. -/
theorem pctNorm_append_slash : ∀ (n : Nat) (x y : List Char), x.length ≤ n →
    pctNorm false (x ++ '/' :: y) = pctNorm false x ++ '/' :: pctNorm false y := by
  intro n
  induction n with
  | zero =>
    intro x y hx
    match x, hx with
    | [], _ => simp [pctNorm, lowIf]
  | succ n ih =>
    intro x y hx
    match x, hx with
    | [], _ => simp [pctNorm, lowIf]
    | c :: r, hx =>
      have hr : r.length ≤ n := by simp at hx; omega
      by_cases hc : c = '%'
      · subst hc
        match r, hr with
        | [], _ =>
          show pctNorm false ('%' :: '/' :: y) = _
          rw [pctNorm_pct_none₁ false y hexVal_slash]
          simp [pctNorm, lowIf]
        | [h], hr =>
          rw [List.cons_append, List.cons_append, List.nil_append,
            pctNorm_pct_none₂ false y hexVal_slash, ← List.nil_append ('/' :: y),
            ← List.cons_append, ih [h] y hr]
          simp [pctNorm]
        | h :: l :: r', hr =>
          have h3 : r'.length ≤ n := by simp at hr; omega
          simp only [List.cons_append]
          have ihl := ih (h :: l :: r') y hr
          simp only [List.cons_append] at ihl
          cases hh : hexVal h with
          | none =>
            rw [pctNorm_pct_none₁ false _ hh, pctNorm_pct_none₁ false _ hh, ihl, List.cons_append]
          | some x =>
            cases hl : hexVal l with
            | none =>
              rw [pctNorm_pct_none₂ false _ hl, pctNorm_pct_none₂ false _ hl, ihl, List.cons_append]
            | some y' =>
              rw [pctNorm_triplet false _ hh hl, pctNorm_triplet false _ hh hl, ih r' y h3]
              split <;> simp
      · rw [List.cons_append, pctNorm_plain false _ hc, pctNorm_plain false _ hc, ih r y hr,
          List.cons_append]

/-- **Percent normalisation works segment by segment**: the segments of the
normal form are the normal forms of the segments — as many, in order. -/
theorem pctNorm_splitOn : ∀ (n : Nat) (p : List Char), p.length ≤ n →
    (pctNorm false p).splitOn '/' = (p.splitOn '/').map (pctNorm false) := by
  intro n
  induction n with
  | zero =>
    intro p hp
    match p, hp with
    | [], _ => simp [pctNorm]
  | succ n ih =>
    intro p hp
    by_cases hs : '/' ∈ p
    · obtain ⟨x, y, rfl⟩ := List.append_of_mem hs
      have hx : x.length ≤ n := by simp at hp; omega
      have hy : y.length ≤ n := by simp at hp; omega
      rw [pctNorm_append_slash x.length x y (Nat.le_refl _), List.splitOn_append_cons_self,
        List.splitOn_append_cons_self, ih x hx, ih y hy, List.map_append]
    · rw [List.splitOn_eq_singleton hs, List.splitOn_eq_singleton (slash_not_mem_pctNorm hs)]
      rfl

/-- **"The same segments, each percent-normalised" is "the percent-normal
form"**: `List.splitOn` loses nothing (`List.intercalate_splitOn`), so a path whose
segments are `p`'s, each normalised on its own, is `pctNorm false p` and
nothing else. -/
theorem splitOn_eq_map_pctNorm_iff {p q : List Char} :
    q.splitOn '/' = (p.splitOn '/').map (pctNorm false) ↔ q = pctNorm false p := by
  rw [← pctNorm_splitOn p.length p (Nat.le_refl _)]
  constructor
  · intro h
    have := congrArg (List.intercalate ['/']) h
    simpa using this
  · rintro rfl; rfl

/-! ## Dot-segments, written plainly or percent-encoded

`hasDotSegment` here and, in the next section, `hasEncodedUnreserved`,
`pctCase`, `normalUpToCase` are exposed because a path-dispatching server
evaluates them `by kernel_decide` (the file's exposure note). -/

/-- **The path holds a dot-segment**: a segment that is `.` or `..`, written
plainly or percent-encoded in either case (`%2E`, `%2e`, `.%2E`, …). `.` is
unreserved, so §6.2.2.2 decodes `%2E` (and `%2e`) to it, and no other
triplet decodes to it: the dot-segments of the percent-normal form are
exactly the segments that *mean* `.` or `..` (`hasDotSegment_iff`). -/
@[expose] def hasDotSegment (p : List Char) : Bool := !noDots (pctNorm false p)

/-- **What `hasDotSegment` refuses, segment by segment**: a path holds a
dot-segment exactly when one of its raw `/`-separated segments,
percent-normalised on its own, is `.` or `..` — `.`, `..`, `%2E`, `%2e%2E`,
`.%2e`, and nothing else. -/
theorem hasDotSegment_iff (p : List Char) :
    hasDotSegment p = true ↔ ∃ s ∈ p.splitOn '/', isDotSegment (pctNorm false s) = true := by
  have h := noDots_splitOn _ (pctNorm false p) (Nat.le_refl _)
  rw [pctNorm_splitOn p.length p (Nat.le_refl _)] at h
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  simp only [hasDotSegment, Bool.not_eq_true', ← Bool.not_eq_true, h]
  simp

/-- **On a path with no dot-segment, §6.2.2.3 removes nothing**: its normal
form is its percent-normal form. -/
theorem normPath_of_not_hasDotSegment {p : List Char} (h : hasDotSegment p = false) :
    normPath p = pctNorm false p :=
  removeDotSegments_of_noDots (by simpa [hasDotSegment] using h)

/-- **On a path with no dot-segment, normalisation keeps the segment
structure**: the normal form has exactly the path's segments, in order, each
percent-normalised on its own. Nothing is removed, nothing joined, nothing
split — so what normalises the path and what does not agree on where every
segment begins and ends. -/
theorem normPath_splitOn {p : List Char} (h : hasDotSegment p = false) :
    (normPath p).splitOn '/' = (p.splitOn '/').map (pctNorm false) := by
  rw [normPath_of_not_hasDotSegment h, pctNorm_splitOn p.length p (Nat.le_refl _)]

/-! ## Encoded unreserved characters, and the normal form up to case

> URIs that differ in the replacement of an unreserved character with its
> corresponding percent-encoded US-ASCII octet are equivalent: they identify
> the same resource. However, URI comparison implementations do not always
> perform normalization prior to comparison (see Section 6). For
> consistency, percent-encoded octets in the ranges of ALPHA (%41-%5A and
> %61-%7A), DIGIT (%30-%39), hyphen (%2D), period (%2E), underscore (%5F),
> or tilde (%7E) should not be created by URI producers (§2.3)

`hasEncodedUnreserved` finds such a triplet: exactly the triplets §6.2.2.2
decodes. `pctCase` is §6.2.2.1 alone on a path — every triplet's hex digits
upper case, every other character as written (`pctCase_upToHexCase`). Together
with `hasDotSegment` they say when §6.2.2 changes a path by more than the
case of a hex digit:

* **`normalUpToCase_iff`** — `normalUpToCase p` (no encoded unreserved
  character, no dot-segment) holds exactly when `normPath p = pctCase p`:
  the path is already its own RFC 3986 normal form, up to §6.2.2.1.

One predicate, two causes, because they are one rule — *what normalisation
would change* — and a reader of a request path who does not normalise (a
proxy matching raw bytes) disagrees with one who does on exactly these
paths. Encoded dots are the overlap: `%2E` is an encoded unreserved
character and, alone in a segment, a dot-segment. -/

/-- **Some triplet encodes an unreserved character** — `%41`–`%5A`, `%61`–
`%7A`, `%30`–`%39`, `%2D`, `%2E`, `%5F`, `%7E`, hex digits in either case:
the triplets §2.3 says producers should not create and §6.2.2.2 decodes. A
`%` that begins no triplet is passed over, as `pctNorm` keeps it. -/
@[expose] def hasEncodedUnreserved : List Char → Bool
  | [] => false
  | c :: rest =>
    let skip := hasEncodedUnreserved rest
    if c = '%' then
      match rest with
      | h :: l :: rest' =>
        match hexVal h, hexVal l with
        | some x, some y => isUnreserved (Char.ofNat (16 * x + y)) || hasEncodedUnreserved rest'
        | _, _ => skip
      | _ => skip
    else skip

/-- **§6.2.2.1 on a path**: every triplet's hex digits upper case; nothing
else changes (`pctCase_upToHexCase`). A `%` that begins no triplet is kept. -/
@[expose] def pctCase : List Char → List Char
  | [] => []
  | c :: rest =>
    let kept := c :: pctCase rest
    if c = '%' then
      match rest with
      | h :: l :: rest' =>
        match hexVal h, hexVal l with
        | some x, some y => '%' :: hexDigit x :: hexDigit y :: pctCase rest'
        | _, _ => kept
      | _ => kept
    else kept

/-- **What normalisation would change, beyond hex case: nothing.** The path
holds no encoded unreserved character and no dot-segment, plain or encoded
(`normalUpToCase_iff`). -/
@[expose] def normalUpToCase (p : List Char) : Bool := !(hasEncodedUnreserved p || hasDotSegment p)

/-! ### Equations -/

theorem hexVal_pct : hexVal '%' = none := by decide

theorem hasEU_plain {c : Char} (rest : List Char) (hc : c ≠ '%') :
    hasEncodedUnreserved (c :: rest) = hasEncodedUnreserved rest := by
  rw [hasEncodedUnreserved.eq_def]; simp [hc]

theorem hasEU_triplet {h l : Char} {x y : Nat} (rest : List Char) (hx : hexVal h = some x)
    (hy : hexVal l = some y) :
    hasEncodedUnreserved ('%' :: h :: l :: rest) =
      (isUnreserved (Char.ofNat (16 * x + y)) || hasEncodedUnreserved rest) := by
  simp [hasEncodedUnreserved, hx, hy]

/-- A `%` that begins no triplet is passed over. -/
theorem hasEU_kept {r : List Char} (hr : ∀ h l t, r = h :: l :: t → hexVal h = none ∨ hexVal l = none) :
    hasEncodedUnreserved ('%' :: r) = hasEncodedUnreserved r := by
  match r, hr with
  | [], _ => simp [hasEncodedUnreserved]
  | [_], _ => simp [hasEncodedUnreserved]
  | h :: l :: t, hr =>
    rcases hr h l t rfl with e | e <;> simp [hasEncodedUnreserved, e]

theorem pctCase_plain {c : Char} (rest : List Char) (hc : c ≠ '%') :
    pctCase (c :: rest) = c :: pctCase rest := by
  rw [pctCase.eq_def]; simp [hc]

theorem pctCase_triplet {h l : Char} {x y : Nat} (rest : List Char) (hx : hexVal h = some x)
    (hy : hexVal l = some y) :
    pctCase ('%' :: h :: l :: rest) = '%' :: hexDigit x :: hexDigit y :: pctCase rest := by
  simp [pctCase, hx, hy]

theorem pctCase_kept {r : List Char} (hr : ∀ h l t, r = h :: l :: t → hexVal h = none ∨ hexVal l = none) :
    pctCase ('%' :: r) = '%' :: pctCase r := by
  match r, hr with
  | [], _ => simp [pctCase]
  | [_], _ => simp [pctCase]
  | h :: l :: t, hr =>
    rcases hr h l t rfl with e | e <;> simp [pctCase, e]

theorem pctNorm_kept (low : Bool) {r : List Char}
    (hr : ∀ h l t, r = h :: l :: t → hexVal h = none ∨ hexVal l = none) :
    pctNorm low ('%' :: r) = '%' :: pctNorm low r := by
  match r, hr with
  | [], _ => simp [pctNorm]
  | [_], _ => simp [pctNorm]
  | h :: l :: t, hr =>
    rcases hr h l t rfl with e | e
    · exact pctNorm_pct_none₁ low _ e
    · exact pctNorm_pct_none₂ low _ e

/-- The three shapes a list beginning with `%` can have, as the functions
above see it: a triplet, or a `%` that begins none. -/
theorem pct_cases (r : List Char) :
    (∃ h l t x y, r = h :: l :: t ∧ hexVal h = some x ∧ hexVal l = some y) ∨
      (∀ h l t, r = h :: l :: t → hexVal h = none ∨ hexVal l = none) := by
  match r with
  | [] => exact Or.inr (by simp)
  | [_] => exact Or.inr (by simp)
  | h :: l :: t =>
    cases hh : hexVal h with
    | none => exact Or.inr (by simp [hh])
    | some x =>
      cases hl : hexVal l with
      | none => exact Or.inr (by simp [hl])
      | some y => exact Or.inl ⟨h, l, t, x, y, rfl, hh, hl⟩

/-! ### `pctCase` changes hex case and nothing else -/

/-- Two characters equal, or the same hex digit in two cases. -/
@[expose] def SameUpToHexCase (a b : Char) : Prop := a = b ∨ ((hexVal a).isSome ∧ hexVal a = hexVal b)

/-- Two strings of the same length, position by position `SameUpToHexCase`. -/
inductive UpToHexCase : List Char → List Char → Prop
  | nil : UpToHexCase [] []
  | cons {a b : Char} {s t : List Char} : SameUpToHexCase a b → UpToHexCase s t →
      UpToHexCase (a :: s) (b :: t)

theorem UpToHexCase.length_eq {s t : List Char} (h : UpToHexCase s t) : s.length = t.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem hexDigit_same {h : Char} {x : Nat} (hx : hexVal h = some x) : SameUpToHexCase (hexDigit x) h :=
  Or.inr ⟨by rw [hexVal_hexDigit' (hexVal_lt hx)]; rfl, by rw [hexVal_hexDigit' (hexVal_lt hx), hx]⟩

/-- **`pctCase` keeps every character in place, and changes one only to the
same hex digit in the other case**: it neither inserts, removes, reorders,
decodes nor encodes. (By its definition, the digits it touches are a
triplet's.) -/
theorem pctCase_upToHexCase : ∀ (n : Nat) (p : List Char), p.length ≤ n →
    UpToHexCase (pctCase p) p := by
  intro n
  induction n with
  | zero => intro p hp; match p, hp with | [], _ => exact .nil
  | succ n ih =>
    intro p hp
    match p, hp with
    | [], _ => exact .nil
    | c :: r, hp =>
      have hr : r.length ≤ n := by simp at hp; omega
      by_cases hc : c = '%'
      · subst hc
        rcases pct_cases r with ⟨h, l, t, x, y, rfl, hx, hy⟩ | hk
        · rw [pctCase_triplet t hx hy]
          have ht : t.length ≤ n := by simp at hr; omega
          exact .cons (Or.inl rfl) (.cons (hexDigit_same hx) (.cons (hexDigit_same hy) (ih t ht)))
        · rw [pctCase_kept hk]; exact .cons (Or.inl rfl) (ih r hr)
      · rw [pctCase_plain r hc]; exact .cons (Or.inl rfl) (ih r hr)

theorem length_pctCase (p : List Char) : (pctCase p).length = p.length :=
  (pctCase_upToHexCase p.length p (Nat.le_refl _)).length_eq

/-! ### Encoded unreserved characters are what `pctNorm` decodes -/

/-- **Without an encoded unreserved character, §6.2.2.1–2 is §6.2.2.1**:
percent normalisation only upper-cases hex digits. -/
theorem pctNorm_eq_pctCase : ∀ (n : Nat) (p : List Char), p.length ≤ n →
    hasEncodedUnreserved p = false → pctNorm false p = pctCase p := by
  intro n
  induction n with
  | zero => intro p hp _; match p, hp with | [], _ => rfl
  | succ n ih =>
    intro p hp he
    match p, hp with
    | [], _ => rfl
    | c :: r, hp =>
      have hr : r.length ≤ n := by simp at hp; omega
      by_cases hc : c = '%'
      · subst hc
        rcases pct_cases r with ⟨h, l, t, x, y, rfl, hx, hy⟩ | hk
        · rw [hasEU_triplet t hx hy, Bool.or_eq_false_iff] at he
          have ht : t.length ≤ n := by simp at hr; omega
          rw [pctNorm_triplet false t hx hy, pctCase_triplet t hx hy, he.1, ih t ht he.2]
          rfl
        · rw [hasEU_kept hk] at he
          rw [pctNorm_kept false hk, pctCase_kept hk, ih r hr he]
      · rw [hasEU_plain r hc] at he
        rw [pctNorm_plain false r hc, pctCase_plain r hc, ih r hr he]
        rfl

/-- **An encoded unreserved character shortens the percent-normal form**:
§6.2.2.2 replaces its three characters by one. -/
theorem length_pctNorm_lt : ∀ (n : Nat) (p : List Char), p.length ≤ n →
    hasEncodedUnreserved p = true → (pctNorm false p).length < p.length := by
  intro n
  induction n with
  | zero => intro p hp he; match p, hp with | [], _ => simp [hasEncodedUnreserved] at he
  | succ n ih =>
    intro p hp he
    match p, hp with
    | [], _ => simp [hasEncodedUnreserved] at he
    | c :: r, hp =>
      have hr : r.length ≤ n := by simp at hp; omega
      by_cases hc : c = '%'
      · subst hc
        rcases pct_cases r with ⟨h, l, t, x, y, rfl, hx, hy⟩ | hk
        · have ht : t.length ≤ n := by simp at hr; omega
          have hle := length_pctNorm_le false t
          rw [pctNorm_triplet false t hx hy]
          split
          · simp only [List.length_cons]; omega
          · next hu =>
            simp only [Bool.not_eq_true] at hu
            rw [hasEU_triplet t hx hy, hu, Bool.false_or] at he
            have := ih t ht he
            simp only [List.length_cons]; omega
        · rw [hasEU_kept hk] at he
          rw [pctNorm_kept false hk]
          have := ih r hr he
          simp only [List.length_cons]; omega
      · rw [hasEU_plain r hc] at he
        rw [pctNorm_plain false r hc]
        have := ih r hr he
        simp only [List.length_cons]; omega

/-- **`hasEncodedUnreserved` is "§6.2.2.2 decodes something"**: exactly when
percent normalisation shortens the path. -/
theorem hasEncodedUnreserved_iff (p : List Char) :
    hasEncodedUnreserved p = true ↔ (pctNorm false p).length < p.length := by
  constructor
  · exact length_pctNorm_lt p.length p (Nat.le_refl _)
  · intro hl
    cases he : hasEncodedUnreserved p
    · rw [pctNorm_eq_pctCase p.length p (Nat.le_refl _) he, length_pctCase] at hl
      exact absurd hl (Nat.lt_irrefl _)
    · rfl

/-- **Upper-casing hex digits changes nothing §6.2.2.1–2 sees**: the percent-
normal form of `pctCase p` is that of `p`. -/
theorem pctNorm_pctCase (low : Bool) : ∀ (n : Nat) (p : List Char), p.length ≤ n →
    pctNorm low (pctCase p) = pctNorm low p := by
  intro n
  induction n with
  | zero => intro p hp; match p, hp with | [], _ => rfl
  | succ n ih =>
    intro p hp
    match p, hp with
    | [], _ => rfl
    | c :: r, hp =>
      have hr : r.length ≤ n := by simp at hp; omega
      by_cases hc : c = '%'
      · subst hc
        rcases pct_cases r with ⟨h, l, t, x, y, rfl, hx, hy⟩ | hk
        · have ht : t.length ≤ n := by simp at hr; omega
          rw [pctCase_triplet t hx hy,
            pctNorm_triplet low _ (hexVal_hexDigit' (hexVal_lt hx)) (hexVal_hexDigit' (hexVal_lt hy)),
            pctNorm_triplet low t hx hy, ih t ht]
        · -- `pctCase` keeps the shape: no triplet begins at this `%` afterwards either.
          rw [pctCase_kept hk, pctNorm_kept low hk, ← ih r hr]
          apply pctNorm_kept low
          intro h' l' t' e
          have f := pctCase_upToHexCase r.length r (Nat.le_refl _)
          rw [e] at f
          match r, f, hk with
          | a :: b :: s, .cons fa (.cons fb _), hk =>
            rcases hk a b s rfl with ha | hb
            · left
              rcases fa with rfl | ⟨hs, _⟩
              · exact ha
              · rw [ha] at *; simp_all
            · right
              rcases fb with rfl | ⟨hs, _⟩
              · exact hb
              · rw [hb] at *; simp_all
      · rw [pctCase_plain r hc, pctNorm_plain low r hc, pctNorm_plain low _ hc, ih r hr]

theorem hasEncodedUnreserved_pctCase (p : List Char) :
    hasEncodedUnreserved (pctCase p) = hasEncodedUnreserved p := by
  apply Bool.eq_iff_iff.mpr
  rw [hasEncodedUnreserved_iff, hasEncodedUnreserved_iff, length_pctCase,
    pctNorm_pctCase false p.length p (Nat.le_refl _)]

theorem hasDotSegment_pctCase (p : List Char) : hasDotSegment (pctCase p) = hasDotSegment p := by
  simp only [hasDotSegment, pctNorm_pctCase false p.length p (Nat.le_refl _)]

theorem normPath_pctCase (p : List Char) : normPath (pctCase p) = normPath p := by
  simp only [normPath, pctNorm_pctCase false p.length p (Nat.le_refl _)]

/-! ### The normal form up to case -/

/-- **A path is `normalUpToCase` exactly when RFC 3986 §6.2.2 changes it by
nothing but the case of hex digits**: its normal form is `pctCase p`. Every
other path — one holding an encoded unreserved character or a dot-segment —
is changed by §6.2.2.2 or §6.2.2.3, and is changed in length. -/
theorem normalUpToCase_iff (p : List Char) : normalUpToCase p = true ↔ normPath p = pctCase p := by
  constructor
  · intro h
    simp only [normalUpToCase, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    rw [normPath_of_not_hasDotSegment h.2, pctNorm_eq_pctCase p.length p (Nat.le_refl _) h.1]
  · intro h
    simp only [normalUpToCase, Bool.not_eq_true', Bool.or_eq_false_iff]
    have hl : (normPath p).length = p.length := by rw [h, length_pctCase]
    have he : hasEncodedUnreserved p = false := by
      cases he : hasEncodedUnreserved p
      · rfl
      · have := length_pctNorm_lt p.length p (Nat.le_refl _) he
        have := length_removeDotSegments_le (pctNorm false p)
        simp only [normPath] at hl
        omega
    refine ⟨he, ?_⟩
    rw [normPath, pctNorm_eq_pctCase p.length p (Nat.le_refl _) he] at h
    have hn : NoDots (pctCase p) := h ▸ removeDotSegments_noDots _
    simp [hasDotSegment, pctNorm_eq_pctCase p.length p (Nat.le_refl _) he, (noDots_iff _).mpr hn]

theorem normalUpToCase_pctCase (p : List Char) : normalUpToCase (pctCase p) = normalUpToCase p := by
  simp only [normalUpToCase, hasEncodedUnreserved_pctCase, hasDotSegment_pctCase]

/-! ### What we produce holds none

§2.3's "should not be created by URI producers", as a property of this
library's producer: `encode isUnreserved` (and so `encodeText`) leaves every
unreserved character as itself, so it never writes an encoded one. -/

set_option maxRecDepth 8000 in
theorem octet_unreserved' : ∀ n : Fin 256, isUnreserved (Char.ofNat n.val) = true →
    n.val < 128 ∧ Char.ofNat n.val ≠ '%' := by
  decide

theorem octet_unreserved (b : UInt8) (h : isUnreserved (Char.ofNat b.toNat) = true) :
    b.toNat < 128 ∧ Char.ofNat b.toNat ≠ '%' :=
  octet_unreserved' ⟨b.toNat, b.toNat_lt⟩ h

/-- **`encode isUnreserved` never creates an encoded unreserved character.** -/
theorem hasEncodedUnreserved_encode (bs : List UInt8) :
    hasEncodedUnreserved (encode isUnreserved bs) = false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encode, List.flatMap_cons, triplet] at ih ⊢
    split
    · next hk =>
      rw [List.singleton_append, hasEU_plain _ hk.2.2]; exact ih
    · next hk =>
      have hb : b.toNat < 256 := b.toNat_lt
      have hx := hexVal_hexDigit' (x := b.toNat / 16) (by omega)
      have hy := hexVal_hexDigit' (x := b.toNat % 16) (by omega)
      simp only [List.cons_append, List.nil_append]
      rw [hasEU_triplet _ hx hy, ih, Bool.or_false,
        show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega]
      cases hu : isUnreserved (Char.ofNat b.toNat)
      · rfl
      · exact absurd ⟨(octet_unreserved b hu).1, hu, (octet_unreserved b hu).2⟩ hk

/-- **`encodeText` never creates an encoded unreserved character**: a path
built from its segments is refused by no server that refuses them. -/
theorem hasEncodedUnreserved_encodeText (s : String) :
    hasEncodedUnreserved (encodeText s).toList = false := by
  simp only [encodeText, String.toList_ofList, hasEncodedUnreserved_encode]

end Normalize

open Normalize

/-- §3.2 and §3.2.3: *"URI producers and normalizers should omit the ":"
delimiter that separates host from port if the port component is empty."*

`@[expose]`d with `Authority.normalize`, `Components.normalize` and
`Components.schemeNormal`: evaluated in DPoP's `"htu"` comparison (the
file's exposure note, at `namespace Normalize`). -/
@[expose] def normPort : Option String → Option String
  | some p => if p.toList.isEmpty then none else some p
  | none => none

theorem normPort_idem (p : Option String) : normPort (normPort p) = normPort p := by
  cases p with
  | none => rfl
  | some q => by_cases h : q.toList.isEmpty <;> simp [normPort, h]

/-- §6.2.2 on the authority: the userinfo's percent-encodings, the host's
case and percent-encodings; an empty port is dropped (§3.2), any other port
is left as written (a default port is §6.2.3's, scheme-based). -/
@[expose] def Authority.normalize (a : Authority) : Authority :=
  { userinfo := a.userinfo.map (normString false), host := normString true a.host, port := normPort a.port }

/-- §6.2.2, all three, on a URI's components. -/
@[expose] def Components.normalize (r : Components) : Components :=
  { scheme := r.scheme.map lowerString
    authority := r.authority.map Authority.normalize
    path := String.ofList (normPath r.path.toList)
    query := r.query.map (normString false)
    fragment := r.fragment.map (normString false) }

theorem Authority.normalize_idem {a : Authority} (h : a.Valid) : a.normalize.normalize = a.normalize := by
  have hu := pctWF_of_optLang userinfo_pctSafe h.userinfo
  have hh : pctWF a.host.toList = true := pctWF_of_lang _ host_pctSafe h.host
  simp only [Authority.normalize, Authority.mk.injEq]
  refine ⟨?_, normString_idem true hh, normPort_idem _⟩
  cases e : a.userinfo with
  | none => rfl
  | some u => simp [normString_idem false (hu u e)]

theorem Components.normalize_idem {r : Components} (h : r.Valid) : r.normalize.normalize = r.normalize := by
  have hp : pctWF r.path.toList = true := pctWF_of_lang _ (pathRule_pctSafe _ _) h.path
  have hq := pctWF_of_optLang query_pctSafe h.query
  have hf := pctWF_of_optLang fragment_pctSafe h.fragment
  simp only [Components.normalize, Components.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases r.scheme <;> simp [lowerString_idem]
  · cases e : r.authority with
    | none => rfl
    | some a => simp [Authority.normalize_idem (h.authority a e)]
  · simp [String.toList_ofList, normPath_idem hp]
  · cases e : r.query with
    | none => rfl
    | some q => simp [normString_idem false (hq q e)]
  · cases e : r.fragment with
    | none => rfl
    | some f => simp [normString_idem false (hf f e)]

/-- §6.2.2 syntax-based normalization of a URI: case, percent-encoding,
dot-segments — then the `/.` guard (`Rfc3986.Resolve`, "The `/.` guard";
U2): an authority-less path that removing dot-segments makes `//`-initial
(`a:/.//`, `a:/..//`) is written `/.//…` rather than refused, since `a://`
would read back with an (empty) authority. `none` only if a normalized
component leaves its grammar, which no input is known to do (README, "The
honest wall": that is not proved). -/
def Uri.normalize? (u : Uri) : Option Uri :=
  (UriReference.ofComponents? u.toComponents.normalize.dotGuard).bind Uri.ofReference?

/-- remove_dot_segments takes the guard's `/.` away, so `normPath` does too. -/
theorem normPath_dotGuardPath (a : Option Authority) (p : List Char) :
    normPath (dotGuardPath a p) = normPath p := by
  rcases dotGuardPath_cases a p with ⟨-, ⟨t, rfl⟩, e⟩ | ⟨-, e⟩
  · rw [e]
    have hs : ∀ r, pctNorm false ('/' :: r) = '/' :: pctNorm false r := fun r =>
      pctNorm_plain false r (by decide)
    have hd : ∀ r, pctNorm false ('.' :: r) = '.' :: pctNorm false r := fun r =>
      pctNorm_plain false r (by decide)
    simp only [normPath, hs, hd]
    have key := removeDotSegments_dotGuardPath none ('/' :: '/' :: pctNorm false t)
    rcases dotGuardPath_cases none ('/' :: '/' :: pctNorm false t) with ⟨-, -, e'⟩ | ⟨h, -⟩
    · rw [e'] at key; exact key
    · exact absurd ⟨rfl, _, rfl⟩ h
  · rw [e]

theorem Uri.normalize?_components {u v : Uri} (h : u.normalize? = some v) :
    v.toComponents = u.toComponents.normalize.dotGuard := by
  unfold Uri.normalize? UriReference.ofComponents? Uri.ofReference? at h
  split at h
  · simp only [Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  · simp at h

/-- **Normalization is idempotent**: a normal form normalizes to itself. -/
theorem Uri.normalize?_idem {u v : Uri} (h : u.normalize? = some v) : v.normalize? = some v := by
  have hc := Uri.normalize?_components h
  have hn : v.toComponents.normalize.dotGuard = v.toComponents := by
    rw [hc]
    -- normalizing the guarded form undoes the guard (`normPath_dotGuardPath`),
    -- normalization is idempotent, and the guard is re-applied
    have hN := Components.normalize_idem u.valid
    generalize u.toComponents.normalize = N at hN ⊢
    obtain ⟨s, a, p, q, f⟩ := N
    simp only [Components.normalize, Components.dotGuard, Components.mk.injEq] at hN ⊢
    obtain ⟨hs, ha, hp, hq, hf⟩ := hN
    refine ⟨hs, ha, ?_, hq, hf⟩
    simp only [String.toList_ofList, normPath_dotGuardPath, ha]
    have hp' := congrArg String.toList hp
    simp only [String.toList_ofList] at hp'
    rw [hp']
  unfold Uri.normalize?
  rw [hn]
  have h1 : UriReference.ofComponents? v.toComponents = some v.toUriReference := by
    simp [UriReference.ofComponents?, v.valid]
  have h2 : Uri.ofReference? v.toUriReference = some v := by
    simp [Uri.ofReference?, v.scheme_isSome]
  rw [h1, Option.bind_some, h2]

/-- Normalize a URI given as a string. -/
def normalizeString? (s : String) : Option String :=
  ((Uri.parse? s).bind Uri.normalize?).map Uri.toString


/-! ## §6.2.3 Scheme-based normalization, for schemes the caller describes -/

/-- §6.2.3 for a scheme whose default port the caller supplies (this package
names no scheme: RFC 9110 §4.2 gives `"http"` 80 and `"https"` 443): with an
authority, an empty path becomes `"/"` (*"a URI that uses the generic syntax
for authority with an empty path should be normalized to a path of "/""*),
and a port equal to the scheme's default is dropped (*"an explicit ":port",
for which the port is empty or the default for the scheme, … should be
removed"*). Nothing else: a scheme's default authority (§6.2.3's
`"file"`-like case) is not described here. -/
@[expose] def Components.schemeNormal (defaultPort : String → Option Nat) (r : Components) : Components :=
  match r.authority with
  | none => r
  | some a =>
    { r with
      authority := some { a with
        port := if (a.port?.isSome && a.port? == r.scheme.bind defaultPort) then none else a.port }
      path := if r.path.toList.isEmpty then "/" else r.path }

theorem normPath_slash : normPath ['/'] = ['/'] := by decide +kernel

theorem Components.schemeNormal_idem (dp : String → Option Nat) (r : Components) :
    (r.schemeNormal dp).schemeNormal dp = r.schemeNormal dp := by
  unfold Components.schemeNormal
  cases ha : r.authority with
  | none => simp [ha]
  | some a =>
    simp only
    have hpath : (if (if r.path.toList.isEmpty = true then "/" else r.path).toList.isEmpty = true then "/"
        else (if r.path.toList.isEmpty = true then "/" else r.path)) =
        (if r.path.toList.isEmpty = true then "/" else r.path) := by
      by_cases he : r.path.toList.isEmpty = true
      · simp only [he, ite_true]; decide
      · simp [he]
    rw [hpath]
    by_cases hc : (a.port?.isSome && a.port? == r.scheme.bind dp) = true
    · simp only [hc, ite_true]
      simp [Authority.port?]
    · simp only [hc, Bool.false_eq_true, ite_false]

/-- Scheme-based normalization keeps a syntax-normal form syntax-normal. -/
theorem Components.normalize_schemeNormal (dp : String → Option Nat) {N : Components}
    (hN : N.normalize = N) : (N.schemeNormal dp).normalize = N.schemeNormal dp := by
  have hfields := hN
  unfold Components.normalize at hfields
  obtain ⟨_, _⟩ := N
  simp only [Components.mk.injEq] at hfields
  obtain ⟨hs, ha, hp, hq, hf⟩ := hfields
  unfold Components.schemeNormal
  rename_i scheme authority path query fragment
  cases hau : authority with
  | none =>
    unfold Components.normalize
    simp only [hau, Option.map_none] at ha ⊢
    simp [hs, hp, hq, hf]
  | some a =>
    simp only [hau, Option.map_some, Option.some.injEq] at ha
    have ha' := ha
    unfold Authority.normalize at ha'
    obtain ⟨_, _, _⟩ := a
    simp only [Authority.mk.injEq] at ha'
    obtain ⟨hu, hh, hpo⟩ := ha'
    simp only
    unfold Components.normalize Authority.normalize
    simp only [Option.map_some, Components.mk.injEq, Option.some.injEq, Authority.mk.injEq]
    refine ⟨hs, ⟨hu, hh, ?_⟩, ?_, hq, hf⟩
    · split
      · rfl
      · exact hpo
    · split
      · show String.ofList (normPath ['/']) = "/"
        rw [normPath_slash]
      · exact hp

/-- §6.2.2 then §6.2.3: syntax-based, then scheme-based normalization, for a
scheme whose default port `defaultPort` names. -/
def Uri.normalizeScheme? (defaultPort : String → Option Nat) (u : Uri) : Option Uri :=
  (UriReference.ofComponents? (u.toComponents.normalize.schemeNormal defaultPort)).bind Uri.ofReference?

theorem Uri.normalizeScheme?_components {dp : String → Option Nat} {u v : Uri}
    (h : u.normalizeScheme? dp = some v) : v.toComponents = u.toComponents.normalize.schemeNormal dp := by
  unfold Uri.normalizeScheme? UriReference.ofComponents? Uri.ofReference? at h
  split at h
  · simp only [Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  · simp at h

/-- **Scheme-based normalization is idempotent** too. -/
theorem Uri.normalizeScheme?_idem {dp : String → Option Nat} {u v : Uri}
    (h : u.normalizeScheme? dp = some v) : v.normalizeScheme? dp = some v := by
  have hc := Uri.normalizeScheme?_components h
  have hn : v.toComponents.normalize.schemeNormal dp = v.toComponents := by
    rw [hc, Components.normalize_schemeNormal dp (Components.normalize_idem u.valid),
      Components.schemeNormal_idem]
  unfold Uri.normalizeScheme?
  rw [hn]
  have h1 : UriReference.ofComponents? v.toComponents = some v.toUriReference := by
    simp [UriReference.ofComponents?, v.valid]
  have h2 : Uri.ofReference? v.toUriReference = some v := by
    simp [Uri.ofReference?, v.scheme_isSome]
  rw [h1, Option.bind_some, h2]

/-- Scheme-based normalization of a URI given as a string. -/
def normalizeSchemeString? (defaultPort : String → Option Nat) (s : String) : Option String :=
  ((Uri.parse? s).bind (Uri.normalizeScheme? defaultPort)).map Uri.toString

/-! ## §6.2.2.1 on the scheme and the host alone, keeping validity

`Components.normalize` re-validates its result (`Uri.normalize?` is an
`Option`). The case step alone needs no re-validation: lower-casing ASCII
letters keeps every string of the scheme and host rules in its rule
(`lang_map_lower`, over the rules `lowerSafe` accepts, which the kernel
decides per rule). So `AbsoluteUri.lowerSchemeHost` is total.

It lower-cases the **whole** host, the hexadecimal digits of a percent-encoding
included (they are case-insensitive, §2.1). That is a case *fold*, the key
under which two hosts are §6.2.2.1-equivalent — not §6.2.2.1's normal form,
which writes those digits upper case (`Authority.normalize` does). Used where
a URI is compared with its scheme and host case-insensitively and everything
else exactly: MCP's resource identifiers ("implementations SHOULD accept
uppercase scheme and host components"), and an OAuth issuer or resource
identifier's canonical form. -/

namespace Normalize

/-- `lower` changes only the ASCII upper-case letters. -/
theorem lower_of_not_upper {c : Char} (h : ¬(65 ≤ c.toNat ∧ c.toNat ≤ 90)) : lower c = c := by
  simp only [lower]; split
  · exact absurd ‹_› h
  · rfl

theorem lower_toNat_upper {c : Char} (h : 65 ≤ c.toNat ∧ c.toNat ≤ 90) : (lower c).toNat = c.toNat + 32 := by
  simp only [lower, h, and_self, ite_true]
  have hv : (c.toNat + 32).isValidChar := by unfold Nat.isValidChar; omega
  simp only [Char.ofNat, hv, ↓reduceDIte]
  show (UInt32.ofNatLT _ _).toNat = _
  exact UInt32.toNat_ofNatLT ..

/-- RFC 5234 §2.3's case-insensitive comparison does not see `lower`. -/
theorem fold_lower (c : Char) : fold (lower c) = fold c := by
  by_cases h : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · have hl := lower_toNat_upper h
    simp only [fold, hl, h, and_self, ite_true]
    split <;> omega
  · rw [lower_of_not_upper h]

/-- Rules whose language is closed under `lower`: no range that holds an
upper-case letter, except `ALPHA` itself (whose upper-case range lower-cases
into its other alternative). Decided per rule. -/
def lowerSafe : Abnf → Bool
  | .range lo hi => decide (hi.toNat < 65) || decide (90 < lo.toNat)
  | .lit _ => true
  | .seq a b => lowerSafe a && lowerSafe b
  | .alt a b => decide (Abnf.alt a b = ALPHA) || (lowerSafe a && lowerSafe b)
  | .rep _ _ a => lowerSafe a

/-- **A lower-safe rule's language is closed under lower-casing.** -/
theorem lang_map_lower : ∀ (a : Abnf), lowerSafe a = true → ∀ {s : List Char}, a.Lang s → a.Lang (s.map lower)
  | .range lo hi, hs, s, h => by
      obtain ⟨c, rfl, h1, h2⟩ := h
      have h1' := char_le_iff.mp h1
      have h2' := char_le_iff.mp h2
      have hn : ¬(65 ≤ c.toNat ∧ c.toNat ≤ 90) := by
        simp only [lowerSafe, Bool.or_eq_true, decide_eq_true_eq] at hs; omega
      exact ⟨c, by simp [lower_of_not_upper hn], h1, h2⟩
  | .lit p, _, s, h => by
      simp only [Lang] at h ⊢
      rw [List.map_map, ← h]
      exact List.map_congr_left (fun c _ => fold_lower c)
  | .seq a b, hs, s, h => by
      simp only [lowerSafe, Bool.and_eq_true] at hs
      obtain ⟨x, y, rfl, hx, hy⟩ := h
      exact ⟨x.map lower, y.map lower, by simp, lang_map_lower a hs.1 hx, lang_map_lower b hs.2 hy⟩
  | .alt a b, hs, s, h => by
      simp only [lowerSafe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with he | ⟨ha, hb⟩
      · -- `ALPHA`: an upper-case letter lands in the lower-case range.
        simp only [ALPHA, Abnf.alt.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hone : ∀ c : Char, (Abnf.range 'A' 'Z' ⫽ Abnf.range 'a' 'z').Lang [c] →
            (Abnf.range 'A' 'Z' ⫽ Abnf.range 'a' 'z').Lang [lower c] := by
          intro c hc
          rcases hc with ⟨d, hd, h1, h2⟩ | ⟨d, hd, h1, h2⟩ <;> simp only [List.cons.injEq, and_true] at hd <;> subst hd
          · have h1' := char_le_iff.mp h1
            have h2' := char_le_iff.mp h2
            have hu : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by simp at h1' h2'; omega
            have hl := lower_toNat_upper hu
            exact Or.inr ⟨lower c, rfl, char_le_iff.mpr (by simp; omega), char_le_iff.mpr (by simp; omega)⟩
          · have h1' := char_le_iff.mp h1
            have h2' := char_le_iff.mp h2
            have hn : ¬(65 ≤ c.toNat ∧ c.toNat ≤ 90) := by simp at h1' h2'; omega
            rw [lower_of_not_upper hn]; exact Or.inr ⟨c, rfl, h1, h2⟩
        rcases h with ⟨c, rfl, _, _⟩ | ⟨c, rfl, _, _⟩ <;> exact hone c (by first | exact Or.inl ⟨c, rfl, ‹_›, ‹_›⟩ | exact Or.inr ⟨c, rfl, ‹_›, ‹_›⟩)
      · rcases h with h | h
        · exact Or.inl (lang_map_lower a ha h)
        · exact Or.inr (lang_map_lower b hb h)
  | .rep lo hi a, hs, s, h => by
      obtain ⟨parts, rfl, hlo, hhi, hp⟩ := h
      refine ⟨parts.map (List.map lower), by simp [List.map_flatten], by simpa using hlo,
        fun n hn => by simpa using hhi n hn, fun p hpp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpp
      exact lang_map_lower a hs (hp q hq)

theorem scheme_lowerSafe : lowerSafe Grammar.scheme = true := by decide
theorem host_lowerSafe : lowerSafe Grammar.host = true := by decide

end Normalize

open Normalize in
/-- §6.2.2.1 on the scheme and the host: both lower-cased, everything else as
written. `@[expose]`d with `AbsoluteUri.lowerSchemeHost`: a client's
identifier type reasons through and evaluates it (the file's exposure
note). -/
@[expose] def Components.lowerSchemeHost (r : Components) : Components :=
  { r with scheme := r.scheme.map lowerString
           authority := r.authority.map fun a => { a with host := lowerString a.host } }

open Normalize in
/-- **Lower-casing the scheme and the host keeps a URI reference valid.** -/
theorem Components.lowerSchemeHost_valid {r : Components} (h : r.Valid) : r.lowerSchemeHost.Valid := by
  refine ⟨?_, ?_, ?_, h.query, h.fragment⟩
  · have hs := h.scheme
    cases e : r.scheme with
    | none => simp [lowerSchemeHost, e, OptLang]
    | some s =>
      simp only [e, OptLang] at hs
      simp only [lowerSchemeHost, e, Option.map_some, OptLang, lowerString, String.toList_ofList]
      exact lang_map_lower _ scheme_lowerSafe hs
  · intro a ha
    simp only [lowerSchemeHost, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hv := h.authority b hb
    exact ⟨hv.userinfo, by simpa [lowerString] using lang_map_lower _ host_lowerSafe hv.host, hv.port⟩
  · simpa [lowerSchemeHost] using h.path

theorem Components.lowerSchemeHost_fragment (r : Components) : r.lowerSchemeHost.fragment = r.fragment := (rfl)
theorem Components.lowerSchemeHost_path (r : Components) : r.lowerSchemeHost.path = r.path := (rfl)
theorem Components.lowerSchemeHost_query (r : Components) : r.lowerSchemeHost.query = r.query := (rfl)

/-- §6.2.2.1 on an absolute URI's scheme and host — total, since validity is
kept (`Components.lowerSchemeHost_valid`). -/
@[expose] def AbsoluteUri.lowerSchemeHost (u : AbsoluteUri) : AbsoluteUri :=
  ⟨⟨⟨u.toComponents.lowerSchemeHost, Components.lowerSchemeHost_valid u.valid⟩,
    by simpa [Components.lowerSchemeHost] using u.scheme_isSome⟩, u.fragment_none⟩

theorem AbsoluteUri.lowerSchemeHost_components (u : AbsoluteUri) :
    u.lowerSchemeHost.toComponents = u.toComponents.lowerSchemeHost := (rfl)

/-- Two absolute URIs with one string are one URI. -/
theorem AbsoluteUri.toString_injective {u v : AbsoluteUri} (h : u.toString = v.toString) :
    u.toComponents = v.toComponents := by
  have := UriReference.toString_injective h
  rw [this]

end Rfc3986
