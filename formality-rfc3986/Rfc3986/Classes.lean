-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Path
public import Rfc3986.Reference
public import Rfc3986.Percent
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Rfc3986.Reference

/-!
# `Rfc3986.Classes` — a rule's language over a character class

Several Appendix A rules are, character for character, a *class*: `reg-name`
without its percent-encodings is `*( unreserved / sub-delims )`, `port` is
`*DIGIT`, and `query` is `*( pchar / "/" / "?" )` where `pchar` is a class
plus `pct-encoded`. A producer that writes a URL from parts it has checked
character by character — a host whose every character is in a class, a port
written in decimal, a request target read by RFC 9112's `origin-form` —
needs the bridge from "every character is in the class" to "the string is in
the rule's language". This module is that bridge, stated once.

## The technique: the recognizer, on every ASCII character

A class here is a `Char → Bool`. `Abnf.lang_singleton_of_ascii` turns a
claim about *every* character of a class into a claim the kernel can decide:
the classes of RFC 3986 are ASCII, so it suffices that the recognizer
(`Abnf.accepts`, proved equal to `Abnf.Lang` by `Abnf.accepts_iff`) accepts
`[Char.ofNat n]` for each `n < 128` the class admits — 128 evaluations,
`decide`d. No case analysis is written by hand, so the class and the rule
cannot drift apart without the `decide` failing.

## What is here

| result | statement |
|---|---|
| `Abnf.lang_singleton_of_ascii` | an ASCII class is in a rule's language, from 128 recognizer runs |
| `Abnf.star_of_singletons` | a string whose every character is in `a` is in `*a` |
| `regName_of_chars` | every character `isRegNameChar` ⇒ `reg-name` |
| `port_of_digits` | every character a decimal digit ⇒ `port` |
| `query_nil`, `query_cons_char`, `query_cons_pct` | `query`, built a token at a time: a class character, or a `pct-encoded` triplet |
| `query_split_question` | a `?` is a whole `query` token, so both sides of one are `query`s |
| `PathOK.of_query` | a `query` without `?` is made of path characters |
| `pathAbempty_slash` | `/` then path characters is `path-abempty` |
| `decValue_toDigits`, `Authority.port?_toString` | a port written in decimal reads back as its number |
| `Authority.hostKind_ne_ipLiteral` | a host without `[` is not an IP-literal |

The classes are the RFC's (§2.2, §2.3, §3.3, §3.4); each is checked against
the grammar by `decide` in the lemma that uses it.
-/

public section

namespace Rfc3986

open Grammar Abnf

/-! ## The technique -/

namespace Abnf

/-- **A rule's language at one ASCII character, from the recognizer.** If the
recognizer accepts every ASCII character the class `p` admits — a `decide` over
128 values — then every character of the class (which must be ASCII) is in the
rule's language. -/
theorem lang_singleton_of_ascii {a : Abnf} (hw : a.WF = true) {p : Char → Bool}
    (h : ∀ n, n < 128 → p (Char.ofNat n) = true → a.accepts [Char.ofNat n] = true)
    {c : Char} (hc : p c = true) (hascii : c.toNat < 128) : a.Lang [c] := by
  have e : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  rw [← e] at hc ⊢
  exact (accepts_iff hw).mp (h _ hascii hc)

/-- A string whose every character is in `a`'s language is in `*a`'s. -/
theorem star_of_singletons {a : Abnf} : ∀ {s : List Char}, (∀ c ∈ s, a.Lang [c]) → (star a).Lang s
  | [], _ => lang_star_nil
  | c :: s, h => by
    have := star_append (x := [c]) (star_of (h c (by simp)))
      (star_of_singletons (s := s) (fun d hd => h d (by simp [hd])))
    simpa using this

end Abnf

/-! ## The classes (§2.2, §2.3, §3.3, §3.4)

**Exposed: RFC data** (FP-3xbcfa5m). Each class is its rule's set of single
characters written as a table (proved equal to the rule below, `*_iff`), not
an implementation of anything. Clients decide facts over all 128 ASCII
characters through them: `formality-http-client`'s
`HttpClient.Endpoint.isRegNameChar_of_host` (`decide`),
`HttpClient.OriginForm.isQueryChar_of_origin`,
`HttpClient.OriginForm.isHexDigit_of_hex` (by `h`: the two definitions are one
term), `formality-html`'s `Html.LocalPath`. -/

/-- §2.3 `unreserved`: `ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
@[expose] def isUnreservedChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || "-._~".toList.contains c

/-- §2.2 `sub-delims`. -/
@[expose] def isSubDelimChar (c : Char) : Bool := "!$&'()*+,;=".toList.contains c

/-- `reg-name`'s characters other than a percent-encoding (§3.2.2). -/
@[expose] def isRegNameChar (c : Char) : Bool := isUnreservedChar c || isSubDelimChar c

/-- `pchar`'s characters other than a percent-encoding (§3.3). -/
@[expose] def isPcharChar (c : Char) : Bool := isRegNameChar c || c == ':' || c == '@'

/-- `query`'s characters other than a percent-encoding (§3.4): `pchar`, `/`, `?`. -/
@[expose] def isQueryChar (c : Char) : Bool := isPcharChar c || c == '/' || c == '?'

/-- `HEXDIG`, either case (§2.1). -/
@[expose] def isHexDigitChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A character of a list of ASCII characters is ASCII (the list decided by
the kernel: `ascii_of_contains (by decide) h`). -/
theorem ascii_of_contains {c : Char} {l : List Char} (hl : l.all (fun d => decide (d.toNat < 128)) = true)
    (h : l.contains c = true) : c.toNat < 128 := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hl
  exact hl c (by simpa using h)

/-- A character at most an ASCII one is ASCII. -/
theorem ascii_of_le {c d : Char} (h : c ≤ d) (hd : d.toNat < 128) : c.toNat < 128 :=
  Nat.lt_of_le_of_lt (Char.le_def.mp h) hd

/-- Every class here is ASCII, so the recognizer on 128 characters decides it. -/
theorem isRegNameChar_ascii {c : Char} (h : isRegNameChar c = true) : c.toNat < 128 := by
  simp only [isRegNameChar, isUnreservedChar, isSubDelimChar, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | h) | h
  · exact ascii_of_le h (by decide)
  · exact ascii_of_le h (by decide)
  · exact ascii_of_le h (by decide)
  · exact ascii_of_contains (by decide) h
  · exact ascii_of_contains (by decide) h

theorem isPcharChar_ascii {c : Char} (h : isPcharChar c = true) : c.toNat < 128 := by
  simp only [isPcharChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | rfl) | rfl
  · exact isRegNameChar_ascii h
  · decide
  · decide

theorem isQueryChar_ascii {c : Char} (h : isQueryChar c = true) : c.toNat < 128 := by
  simp only [isQueryChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | rfl) | rfl
  · exact isPcharChar_ascii h
  · decide
  · decide

theorem isHexDigitChar_ascii {c : Char} (h : isHexDigitChar c = true) : c.toNat < 128 := by
  simp only [isHexDigitChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ <;> exact ascii_of_le h (by decide)

theorem isDigit_ascii {c : Char} (h : c.isDigit = true) : c.toNat < 128 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ascii_of_le (d := '9') h.2 (by decide)

theorem isUnreservedChar_ascii {c : Char} (h : isUnreservedChar c = true) : c.toNat < 128 :=
  isRegNameChar_ascii (by simp [isRegNameChar, h])

theorem isSubDelimChar_ascii {c : Char} (h : isSubDelimChar c = true) : c.toNat < 128 :=
  isRegNameChar_ascii (by simp [isRegNameChar, h])

/-! ## Each class IS its rule (completeness)

The bridges below use one direction, class ⇒ rule. Each class is also *no
smaller* than its rule: a class that dropped `'a'` from `unreserved` would
still satisfy every soundness theorem, and a producer using it would
percent-encode a character RFC 3986 §2.3 says it should not (*"URIs that differ
in the replacement of an unreserved character with its corresponding
percent-encoded US-ASCII octet are equivalent"*; *"should not be created by URI
producers"*). So each class is stated as an `↔` with its rule's one-character
strings, by `Abnf.singleton_iff_of_ascii`: on ASCII, 128 recognizer runs; off
it, both refuse. These are the class's specification; the definitions are its
implementation. -/

/-- **`isUnreservedChar` is `unreserved`** (§2.3). -/
theorem isUnreservedChar_iff (c : Char) : isUnreservedChar c = true ↔ unreserved.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isUnreservedChar_ascii) (by decide) c

/-- **`isSubDelimChar` is `sub-delims`** (§2.2). -/
theorem isSubDelimChar_iff (c : Char) : isSubDelimChar c = true ↔ subDelims.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isSubDelimChar_ascii) (by decide) c

/-- **`isRegNameChar` is a one-character `reg-name`** (§3.2.2). -/
theorem isRegNameChar_iff (c : Char) : isRegNameChar c = true ↔ regName.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isRegNameChar_ascii) (by decide) c

/-- **`isPcharChar` is a one-character `pchar`** (§3.3). -/
theorem isPcharChar_iff (c : Char) : isPcharChar c = true ↔ pchar.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isPcharChar_ascii) (by decide) c

/-- **`isQueryChar` is a one-character `query`** (§3.4). -/
theorem isQueryChar_iff (c : Char) : isQueryChar c = true ↔ query.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isQueryChar_ascii) (by decide) c

/-- **`isHexDigitChar` is `HEXDIG`**, either case (§2.1, RFC 5234 §2.3). -/
theorem isHexDigitChar_iff (c : Char) : isHexDigitChar c = true ↔ HEXDIG.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isHexDigitChar_ascii) (by decide) c

/-- `Percent` has its own tests for two of these classes (written for
`Percent.encodeText` and RFC 6901's fragments before this module existed). Each is
proved to be its rule too, so the two spellings are one class. -/
theorem isUnreservedChar_eq : isUnreservedChar = Percent.isUnreserved :=
  funext fun c => Bool.eq_iff_iff.mpr ((isUnreservedChar_iff c).trans (Percent.isUnreserved_iff c).symm)

theorem isSubDelimChar_eq : isSubDelimChar = Percent.isSubDelim :=
  funext fun c => Bool.eq_iff_iff.mpr ((isSubDelimChar_iff c).trans (Percent.isSubDelim_iff c).symm)

/-! ## `reg-name` and `port` -/

theorem regNameUnit_of {c : Char} (h : isRegNameChar c = true) :
    (unreserved ⫽ pctEncoded ⫽ subDelims).Lang [c] :=
  lang_singleton_of_ascii (by decide) (by decide) h (isRegNameChar_ascii h)

/-- **`reg-name` over its class**: a string of `unreserved` and `sub-delims`
characters is a `reg-name` (§3.2.2). -/
theorem regName_of_chars {s : List Char} (h : ∀ c ∈ s, isRegNameChar c = true) : regName.Lang s :=
  star_of_singletons fun c hc => regNameUnit_of (h c hc)

/-- **`port` over its class**: a string of decimal digits is a `port` (§3.2.3). -/
theorem port_of_digits {s : List Char} (h : ∀ c ∈ s, c.isDigit = true) : port.Lang s :=
  star_of_singletons fun c hc =>
    lang_singleton_of_ascii (p := Char.isDigit) (by decide) (by decide) (h c hc) (isDigit_ascii (h c hc))

/-! ## `query`, a token at a time -/

/-- `query`'s repeated unit. -/
abbrev queryUnit : Abnf := pchar ⫽ ch '/' ⫽ ch '?'

theorem query_eq : query = star queryUnit := rfl

theorem queryUnit_of_char {c : Char} (h : isQueryChar c = true) : queryUnit.Lang [c] :=
  lang_singleton_of_ascii (by decide) (by decide) h (isQueryChar_ascii h)

theorem pctEncoded_of {a b : Char} (ha : isHexDigitChar a = true) (hb : isHexDigitChar b = true) :
    pctEncoded.Lang ['%', a, b] := by
  have hx : ∀ {c}, isHexDigitChar c = true → HEXDIG.Lang [c] := fun h =>
    lang_singleton_of_ascii (by decide) (by decide) h (isHexDigitChar_ascii h)
  exact ⟨['%'], [a, b], rfl, (lang_ch (by decide)).mpr rfl, [a], [b], rfl, hx ha, hx hb⟩

theorem query_nil : query.Lang [] := lang_star_nil

/-- A class character, then a `query`. -/
theorem query_cons_char {c : Char} {r : List Char} (hc : isQueryChar c = true) (hr : query.Lang r) :
    query.Lang (c :: r) :=
  star_append (x := [c]) (star_of (queryUnit_of_char hc)) hr

/-- A `pct-encoded` triplet, then a `query`. -/
theorem query_cons_pct {a b : Char} {r : List Char} (ha : isHexDigitChar a = true)
    (hb : isHexDigitChar b = true) (hr : query.Lang r) : query.Lang ('%' :: a :: b :: r) :=
  star_append (x := ['%', a, b]) (star_of (Or.inl (Or.inr (Or.inl (pctEncoded_of ha hb))))) hr

theorem queryUnit_question {x : List Char} (h : queryUnit.Lang x) (hq : '?' ∈ x) : x = ['?'] := by
  rcases h with h | h | h
  · exact absurd hq (Lang.not_mem h (by decide))
  · rw [(lang_ch (by decide)).mp h] at hq; simp at hq
  · exact (lang_ch (by decide)).mp h

/-- A repetition splits at a character that only ever occurs as a whole unit. -/
theorem star_split_at {a : Abnf} {d : Char} (hd : ∀ x, a.Lang x → d ∈ x → x = [d]) :
    ∀ (parts : List (List Char)) {x y : List Char}, (∀ p ∈ parts, a.Lang p) →
      parts.flatten = x ++ d :: y → (star a).Lang x ∧ (star a).Lang y
  | [], x, y, _, hp => by simp at hp
  | q :: qs, x, y, hall, hp => by
    simp only [List.flatten_cons] at hp
    have hq := hall q (by simp)
    have hqs : ∀ p ∈ qs, a.Lang p := fun p hp => hall p (by simp [hp])
    rcases List.append_eq_append_iff.mp hp with ⟨a', hx, ha'⟩ | ⟨c', hq', hc'⟩
    · obtain ⟨h1, h2⟩ := star_split_at hd qs hqs ha'
      rw [hx]
      exact ⟨star_append (star_of hq) h1, h2⟩
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hq' hc'
        subst hq'
        exact ⟨star_of hq, (star_split_at hd qs (x := []) hqs hc'.symm).2⟩
      | cons c c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        have := hd q hq (by rw [hq']; simp)
        rw [this] at hq'
        have hx' : x = [] := by
          cases x with
          | nil => rfl
          | cons _ t => cases t <;> simp at hq'
        subst hx'
        simp only [List.nil_append, List.cons.injEq] at hq'
        obtain ⟨-, rfl⟩ := hq'
        exact ⟨lang_star_nil, lang_star.mpr ⟨qs, by simp, hqs⟩⟩

/-- **A `?` is a whole `query` character**, so both sides of one are `query`s
— where an `origin-form` target's path ends and its query begins. -/
theorem query_split_question {x y : List Char} (h : query.Lang (x ++ '?' :: y)) :
    query.Lang x ∧ query.Lang y := by
  obtain ⟨parts, hp, hall⟩ := lang_star.mp h
  exact star_split_at (fun x hx hq => queryUnit_question hx hq) parts hall hp.symm

/-- **A `query` without `?` is made of path characters** (`*( pchar / "/" )`). -/
theorem PathOK.of_query {x : List Char} (h : query.Lang x) (hq : '?' ∉ x) : PathOK x := by
  obtain ⟨parts, rfl, hall⟩ := lang_star.mp h
  refine lang_star.mpr ⟨parts, rfl, fun p hp => ?_⟩
  rcases hall p hp with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [(lang_ch (by decide)).mp h] at hp
    exact absurd (List.mem_flatten.mpr ⟨_, hp, by simp⟩) hq

/-- **`/` then path characters is `path-abempty`** (§3.3). -/
theorem pathAbempty_slash {x : List Char} (h : PathOK x) : pathAbempty.Lang ('/' :: x) :=
  pathAbempty_iff.mpr ⟨h.slash, Or.inr ⟨x, rfl⟩⟩

/-! ## A port written in decimal (§3.2.3) -/

theorem decValue_append (x y : List Char) :
    (x ++ y).foldl (fun n c => 10 * n + (c.toNat - 48)) 0
      = y.foldl (fun n c => 10 * n + (c.toNat - 48)) (x.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) :=
  List.foldl_append

/-- `Nat.toDigits 10 n`, read back in decimal, is `n`. -/
theorem decValue_toDigits (n : Nat) :
    (Nat.toDigits 10 n).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      simp [Nat.toNat_digitChar_sub_48_of_lt_ten h]
    · rename_i h
      rw [decValue_append, ih (n / 10) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Nat.toNat_digitChar_sub_48_of_lt_ten (Nat.mod_lt _ (by decide))]
      omega

theorem toList_toString_nat (n : Nat) : (toString n).toList = Nat.toDigits 10 n := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]

/-- **A port written in decimal reads back as its number** (`Authority.port?`). -/
theorem Authority.port?_toString (a : Authority) (n : Nat) :
    ({ a with port := some (toString n) } : Authority).port? = some n := by
  have hne : (toString n).isEmpty = false :=
    String.isEmpty_eq_false_iff.mpr (by rw [Nat.toString_eq_repr]; exact Nat.repr_ne_empty)
  simp only [Authority.port?, hne, Bool.false_eq_true, ite_false, toList_toString_nat, Option.some.injEq]
  exact decValue_toDigits n

/-- The digits of a port written in decimal are `port`'s. -/
theorem port_toString (n : Nat) : port.Lang (toString n).toList := by
  rw [toList_toString_nat]
  exact port_of_digits fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

/-! ## The host's kind -/

/-- **A host without `[` is not an IP-literal** (§3.2.2: an IP-literal is
bracketed). -/
theorem Authority.hostKind_ne_ipLiteral {a : Authority} (h : '[' ∉ a.host.toList) :
    a.hostKind ≠ .ipLiteral := by
  intro hk
  obtain ⟨x, y, hxy, hx, -⟩ := (Authority.hostKind_ipLiteral a).mp hk
  rw [(lang_ch (by decide)).mp hx] at hxy
  exact h (by rw [hxy]; simp)

end Rfc3986
