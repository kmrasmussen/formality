-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# `Rfc3986.Abnf` — ABNF (RFC 5234), its meaning, and a decision procedure

RFC 3986 defines its syntax in ABNF (§1.3: *"This specification uses the
Augmented Backus-Naur Form (ABNF) notation of [RFC2234]"*, since obsoleted by
RFC 5234, which keeps the notation). Appendix A collects the grammar. This
module is the notation, so that `Rfc3986.Grammar` can write Appendix A down
**as data**, rule for rule, and every other module can ask "is this string
in the language of that rule?" of one definition.

## The operators RFC 3986 uses

| ABNF (RFC 5234) | here |
|---|---|
| `%x30-39` (§3.4, value range) | `range '0' '9'` |
| `"text"` (§2.3, case-insensitive literal) | `lit ['t', 'e', 'x', 't']` |
| `a b` (§3.1, concatenation) | `seq a b` |
| `a / b` (§3.2, alternatives) | `alt a b` |
| `m*n a` (§3.6), `n a` (§3.7), `[a]` (§3.8) | `rep m (some n) a`, `rep n (some n) a`, `rep 0 (some 1) a` |
| `*a`, `1*a` | `rep 0 none a`, `rep 1 none a` |

Grouping `( … )` is the tree itself. RFC 3986's grammar refers to no rule
recursively, so a rule *reference* is a Lean name: `Grammar.hierPart` mentions
`Grammar.authority` by using the value.

## The meaning: `Abnf.Lang`

`Lang a s` — "`s` is in the language of `a`" — is RFC 5234 read as a
definition: a range matches one character between its bounds; a literal
matches its characters, ASCII letters in either case (§2.3: *"ABNF strings
are case insensitive"*); a concatenation matches a split; an alternative
either side; a repetition a list of parts, between `m` and `n` of them,
each in the body's language. Nothing operational: it is the specification
that the decision procedure is proved against.

## The decision procedure: `Abnf.run`

`run a s` is every remainder `r` such that a prefix of `s` is in `a`'s
language and `r` is what follows it — a backtracking recognizer that keeps
all alternatives. `accepts a s` is "the empty remainder is among them".
Proved, for every rule whose repetitions have non-nullable bodies
(`Abnf.WF`, decided per rule by the kernel):

* `run_sound` — every remainder is preceded by a match;
* `run_complete` — every match yields its remainder;
* `accepts_iff` — `accepts a s = true ↔ Lang a s`.

Repetition is bounded by fuel (the input's length + 1), not by well-founded
recursion, so the kernel can evaluate `run` (`decide` on the grammar works
without `native_decide`); `run_complete` proves the fuel is always enough.

## What this is not

A general ABNF library: no prose values, no incremental alternatives, no
rule names as data, no recursion. Those are what RFC 3986 does not use, and
adding them is adding a feature nobody here needs (RFC 9110's grammar, when
it is proved, will need rule names and recursion; that is the time).
-/

public section

namespace Rfc3986

/-- An ABNF rule (RFC 5234), with the operators RFC 3986 uses. -/
inductive Abnf where
  /-- `%xLO-HI`: one character in the range (RFC 5234 §3.4). -/
  | range (lo hi : Char)
  /-- `"…"`: these characters, ASCII letters in either case (RFC 5234 §2.3). -/
  | lit (s : List Char)
  /-- `a b`: concatenation (RFC 5234 §3.1). -/
  | seq (a b : Abnf)
  /-- `a / b`: alternatives (RFC 5234 §3.2). -/
  | alt (a b : Abnf)
  /-- `m*n a`: between `m` and `n` (`none`: unbounded) repetitions (RFC 5234
  §3.6–§3.8). -/
  | rep (lo : Nat) (hi : Option Nat) (a : Abnf)
  deriving Repr, Inhabited, @[expose] DecidableEq
  -- `@[expose]` on the derived equality: a grammar is data, and a client
  -- deciding an equation of rules by kernel evaluation unfolds it.

namespace Abnf

/-- The case-insensitive comparison of RFC 5234 §2.3, as a code point: an
ASCII upper-case letter (`'A'`–`'Z'`, 65–90) counts as its lower-case letter;
every other character as itself.

`@[expose]`d with `Lang` and `Plain` (FP-cgdv0as7): these three are the
SPECIFICATION — RFC 5234 read as a definition — that the recognizer is
proved against; a statement about a language is a statement about their
bodies. -/
@[expose] def fold (c : Char) : Nat := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat

/-- A character that is not an ASCII letter: no other character folds onto it. -/
@[expose] def Plain (c : Char) : Prop := ¬(65 ≤ c.toNat ∧ c.toNat ≤ 90) ∧ ¬(97 ≤ c.toNat ∧ c.toNat ≤ 122)

instance (c : Char) : Decidable (Plain c) := inferInstanceAs (Decidable (_ ∧ _))

theorem fold_eq_iff {c d : Char} (hc : Plain c) : fold d = fold c ↔ d = c := by
  rw [← Char.toNat_inj]
  unfold fold Plain at *
  constructor
  · intro h; split at h <;> split at h <;> omega
  · intro h; rw [h]

/-- The language of a rule: `Lang a s` says `s` matches `a`. RFC 5234's
definitions, one clause per operator. -/
@[expose] def Lang : Abnf → List Char → Prop
  | .range lo hi, s => ∃ c, s = [c] ∧ lo ≤ c ∧ c ≤ hi
  | .lit p, s => s.map fold = p.map fold
  | .seq a b, s => ∃ x y, s = x ++ y ∧ Lang a x ∧ Lang b y
  | .alt a b, s => Lang a s ∨ Lang b s
  | .rep lo hi a, s => ∃ parts : List (List Char), s = parts.flatten ∧ lo ≤ parts.length ∧
      (∀ n, hi = some n → parts.length ≤ n) ∧ ∀ p ∈ parts, Lang a p

/-- Can `a` match the empty string? Decided syntactically (`lang_nil`). -/
@[expose] def nullable : Abnf → Bool
  | .range _ _ => false
  | .lit s => s.isEmpty
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .rep lo _ a => lo == 0 || a.nullable

/-- Every repetition's body consumes input: the condition under which `run`
is complete (a nullable body could repeat forever without progress). Every
rule of RFC 3986 has it, which the kernel decides per rule.

`@[expose]`d with `nullable` — a SPECIFICATION of a grammar, not a procedure
on strings: `accepts_iff` takes `a.WF = true` as its hypothesis, and a client
that writes its own rule over this notation discharges it by `decide` on its
rule (as `Grammar` does for each of Appendix A's: `Grammar.scheme_wf`, …). -/
@[expose] def WF : Abnf → Bool
  | .range _ _ => true
  | .lit _ => true
  | .seq a b => a.WF && b.WF
  | .alt a b => a.WF && b.WF
  | .rep _ _ a => !a.nullable && a.WF

/-! ## The recognizer

**Exposed: the decision procedure for a literal** (FP-3xbcfa5m). `litRest`,
`runRep`, `run` and `accepts` are exposed because clients admit URI literals
by kernel evaluation, in code that ships: `formality-oauth`'s
`Oauth.RedirectUri.ofLiteral`, `Oauth.HttpsIdentifier.ofLiteral` and
`Oauth.Issuer.ofLiteral` discharge their admission proof `by kernel_decide` at
every call site (`formality-auth`, `formality-mcp`, …), and the kernel can
only reduce an exposed body. `run` is also the RFC 5234 reference reading of
`Lang` (proved sound and complete, `accepts_iff`), which is what a client
relies on when it decides membership of a literal: `formality-http-client`'s
`HttpClient.Endpoint` proves `scheme.Lang` of `"http"` by
`(accepts_iff scheme_wf).mp (by decide)`. Measured by hiding the recognizer
and rebuilding the dependents: the kernel checks of `formality-url`'s
`Url.LoopbackHost.Examples.classify_examples` and `formality-oauth`'s
`Oauth.RedirectUri.Examples` stop compiling. -/

/-- What follows the literal `p` at the start of `s`, if it is there (ASCII
letters in either case). -/
@[expose] def litRest : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | c :: p, d :: s => if fold d = fold c then litRest p s else none

/-- `m*n` repetitions of a body whose remainders `f` computes, with `fuel`
bounding the number of further repetitions. A repetition that consumes
nothing is dropped (it is never needed when the body is not nullable). -/
@[expose] def runRep (f : List Char → List (List Char)) : Nat → Nat → Option Nat → List Char → List (List Char)
  | 0, lo, _, s => if lo = 0 then [s] else []
  | fuel + 1, lo, hi, s =>
    (if lo = 0 then [s] else []) ++
    (if hi = some 0 then [] else
      ((f s).filter (fun r => decide (r.length < s.length))).flatMap
        (runRep f fuel (lo - 1) (hi.map (· - 1))))

/-- Every remainder: `r ∈ run a s` iff `s = x ++ r` for some `x` in `a`'s
language (`run_sound`, `run_complete`). -/
@[expose] def run : Abnf → List Char → List (List Char)
  | .range _ _, [] => []
  | .range lo hi, c :: s => if lo ≤ c ∧ c ≤ hi then [s] else []
  | .lit p, s => (litRest p s).toList
  | .seq a b, s => (run a s).flatMap (run b)
  | .alt a b, s => run a s ++ run b s
  | .rep lo hi a, s => runRep (run a) (s.length + 1) lo hi s

/-- Does `s`, all of it, match `a`? -/
@[expose] def accepts (a : Abnf) (s : List Char) : Bool := (run a s).any List.isEmpty

/-! ## Laws -/

theorem lang_nil : ∀ {a : Abnf}, Lang a [] → a.nullable = true
  | .range _ _, h => by obtain ⟨c, hc, _⟩ := h; cases hc
  | .lit p, h => by
      simp only [Lang, List.map_nil] at h
      cases p with
      | nil => rfl
      | cons _ _ => simp at h
  | .seq a b, h => by
      obtain ⟨x, y, hxy, ha, hb⟩ := h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxy.symm
      simp [nullable, lang_nil ha, lang_nil hb]
  | .alt a b, h => by
      rcases h with h | h <;> simp [nullable, lang_nil h]
  | .rep lo _ a, h => by
      obtain ⟨parts, hp, hlo, _, hall⟩ := h
      cases parts with
      | nil => simp at hlo; simp [nullable, hlo]
      | cons p ps =>
        have : p = [] := by
          have := congrArg List.length hp
          simp at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simp [nullable, lang_nil (hall [] (by simp))]

theorem litRest_sound : ∀ {p s r : List Char}, litRest p s = some r →
    ∃ x, s = x ++ r ∧ x.map fold = p.map fold
  | [], s, r, h => by simp [litRest] at h; exact ⟨[], by simp [h]⟩
  | _ :: _, [], _, h => by simp [litRest] at h
  | c :: p, d :: s, r, h => by
      simp only [litRest] at h
      split at h
      · obtain ⟨x, hx, hm⟩ := litRest_sound h
        exact ⟨d :: x, by simp [hx], by simp_all⟩
      · simp at h

theorem litRest_complete : ∀ {p x : List Char} (r : List Char), x.map fold = p.map fold →
    litRest p (x ++ r) = some r
  | [], x, r, h => by
      have : x = [] := by simpa using h
      subst this; rfl
  | c :: p, [], r, h => by simp at h
  | c :: p, d :: x, r, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp [litRest, h.1, litRest_complete r h.2]

theorem runRep_sound {a : Abnf} {f : List Char → List (List Char)}
    (hf : ∀ s r, r ∈ f s → ∃ x, s = x ++ r ∧ Lang a x) :
    ∀ fuel lo hi s r, r ∈ runRep f fuel lo hi s → ∃ x, s = x ++ r ∧ Lang (.rep lo hi a) x
  | 0, lo, hi, s, r, h => by
      simp only [runRep] at h
      split at h
      · simp at h; subst h
        exact ⟨[], by simp, [], by simp, by omega, by simp, by simp⟩
      · simp at h
  | fuel + 1, lo, hi, s, r, h => by
      simp only [runRep, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp at h; subst h
          exact ⟨[], by simp, [], by simp, by omega, by simp, by simp⟩
        · simp at h
      · split at h
        · simp at h
        · rename_i hhi
          simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at h
          obtain ⟨m, ⟨hm, _⟩, hr⟩ := h
          obtain ⟨x, hx, hax⟩ := hf s m hm
          obtain ⟨y, hy, parts, hparts, hlo, hhi', hall⟩ := runRep_sound hf fuel _ _ m r hr
          refine ⟨x ++ y, by simp [hx, hy], x :: parts, by simp [hparts], by simp; omega, ?_, ?_⟩
          · intro n hn
            subst hn
            cases n with
            | zero => exact absurd rfl hhi
            | succ n =>
              have := hhi' n (by simp)
              simp; omega
          · intro p hp
            simp at hp
            rcases hp with rfl | hp
            · exact hax
            · exact hall p hp

theorem run_sound : ∀ (a : Abnf) (s r : List Char), r ∈ run a s → ∃ x, s = x ++ r ∧ Lang a x
  | .range lo hi, [], r, h => by simp [run] at h
  | .range lo hi, c :: s, r, h => by
      simp only [run] at h
      split at h
      · rename_i hc
        simp at h; subst h
        exact ⟨[c], rfl, c, rfl, hc.1, hc.2⟩
      · simp at h
  | .lit p, s, r, h => by
      simp only [run, Option.mem_toList] at h
      exact litRest_sound (by simpa [eq_comm] using h)
  | .seq a b, s, r, h => by
      simp only [run, List.mem_flatMap] at h
      obtain ⟨m, hm, hr⟩ := h
      obtain ⟨x, hx, ha⟩ := run_sound a s m hm
      obtain ⟨y, hy, hb⟩ := run_sound b m r hr
      exact ⟨x ++ y, by simp [hx, hy], x, y, rfl, ha, hb⟩
  | .alt a b, s, r, h => by
      simp only [run, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨x, hx, ha⟩ := run_sound a s r h; exact ⟨x, hx, Or.inl ha⟩
      · obtain ⟨x, hx, hb⟩ := run_sound b s r h; exact ⟨x, hx, Or.inr hb⟩
  | .rep lo hi a, s, r, h => by
      simp only [run] at h
      exact runRep_sound (run_sound a) _ lo hi s r h

theorem runRep_complete {a : Abnf} {f : List Char → List (List Char)}
    (hf : ∀ x r, Lang a x → r ∈ f (x ++ r)) (hn : a.nullable = false) :
    ∀ (parts : List (List Char)) fuel lo hi r, (parts.flatten).length < fuel + 1 →
      lo ≤ parts.length → (∀ n, hi = some n → parts.length ≤ n) → (∀ p ∈ parts, Lang a p) →
      r ∈ runRep f fuel lo hi (parts.flatten ++ r)
  | [], fuel, lo, hi, r, _, hlo, _, _ => by
      have : lo = 0 := by simp at hlo; exact hlo
      subst this
      cases fuel <;> simp [runRep]
  | p :: ps, 0, lo, hi, r, hlen, _, _, hall => by
      have hp := hall p (by simp)
      have : p ≠ [] := fun h => by subst h; simp [lang_nil hp] at hn
      have := List.length_pos_iff.mpr this
      simp only [List.flatten_cons, List.length_append] at hlen; omega
  | p :: ps, fuel + 1, lo, hi, r, hlen, hlo, hhi, hall => by
      have hp := hall p (by simp)
      have hne : p ≠ [] := fun h => by subst h; simp [lang_nil hp] at hn
      have hplen := List.length_pos_iff.mpr hne
      simp only [runRep, List.mem_append]
      right
      have hhi0 : hi ≠ some 0 := by
        intro h; have := hhi 0 h; simp at this
      simp only [hhi0, ite_false, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      refine ⟨ps.flatten ++ r, ⟨?_, ?_⟩, ?_⟩
      · have := hf p (ps.flatten ++ r) hp
        simpa [List.flatten_cons, List.append_assoc] using this
      · simp only [List.flatten_cons, List.length_append]; omega
      · apply runRep_complete hf hn ps fuel _ _ r
        · simp only [List.flatten_cons, List.length_append] at hlen; omega
        · simp at hlo; omega
        · intro n hn'
          cases hi with
          | none => simp at hn'
          | some m =>
            simp at hn'
            have := hhi m rfl
            simp at this; omega
        · intro q hq; exact hall q (by simp [hq])

theorem run_complete : ∀ (a : Abnf), a.WF = true → ∀ x r, Lang a x → r ∈ run a (x ++ r)
  | .range lo hi, _, x, r, h => by
      obtain ⟨c, rfl, h1, h2⟩ := h
      simp [run, h1, h2]
  | .lit p, _, x, r, h => by
      simp [run, litRest_complete r h]
  | .seq a b, hw, x, r, h => by
      simp only [WF, Bool.and_eq_true] at hw
      obtain ⟨x1, x2, rfl, ha, hb⟩ := h
      simp only [run, List.mem_flatMap]
      exact ⟨x2 ++ r, by simpa [List.append_assoc] using run_complete a hw.1 x1 (x2 ++ r) ha,
        run_complete b hw.2 x2 r hb⟩
  | .alt a b, hw, x, r, h => by
      simp only [WF, Bool.and_eq_true] at hw
      simp only [run, List.mem_append]
      rcases h with h | h
      · exact Or.inl (run_complete a hw.1 x r h)
      · exact Or.inr (run_complete b hw.2 x r h)
  | .rep lo hi a, hw, x, r, h => by
      simp only [WF, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨parts, rfl, hlo, hhi, hall⟩ := h
      simp only [run]
      exact runRep_complete (fun x r hx => run_complete a hw.2 x r hx) hw.1 parts _ lo hi r
        (by simp; omega) hlo hhi hall

/-- The recognizer decides the language, for every well-formed rule. -/
theorem accepts_iff {a : Abnf} (hw : a.WF = true) {s : List Char} : accepts a s = true ↔ Lang a s := by
  constructor
  · intro h
    simp only [accepts, List.any_eq_true] at h
    obtain ⟨r, hr, he⟩ := h
    have : r = [] := by simpa using he
    subst this
    obtain ⟨x, hx, ha⟩ := run_sound a s [] hr
    simpa [hx] using ha
  · intro h
    simp only [accepts, List.any_eq_true]
    exact ⟨[], by simpa using run_complete a hw s [] h, rfl⟩

/-- A well-formed rule's language is decidable, by the recognizer. -/
def decLang {a : Abnf} (hw : a.WF = true) (s : List Char) : Decidable (Lang a s) :=
  decidable_of_iff _ (accepts_iff hw)

/-! ## Which characters a rule can contain -/

/-- An over-approximation of the characters `a`'s strings can contain
(`Lang.mayContain`). Decided per rule by the kernel, it is how the parser's
splits are proved unique: `Grammar.scheme` cannot contain `:`, a path cannot contain
`?`, so the first `?` ends the path. -/
def mayContain : Abnf → Char → Bool
  | .range lo hi, c => decide (lo ≤ c) && decide (c ≤ hi)
  | .lit p, c => p.any (fun d => fold d == fold c)
  | .seq a b, c => a.mayContain c || b.mayContain c
  | .alt a b, c => a.mayContain c || b.mayContain c
  | .rep _ _ a, c => a.mayContain c

theorem Lang.mayContain : ∀ {a : Abnf} {s : List Char}, Lang a s → ∀ c ∈ s, a.mayContain c = true
  | .range lo hi, s, h, c, hc => by
      obtain ⟨d, rfl, h1, h2⟩ := h
      simp at hc; subst hc; simp [Abnf.mayContain, h1, h2]
  | .lit p, s, h, c, hc => by
      simp only [Lang] at h
      have : fold c ∈ p.map fold := by rw [← h]; exact List.mem_map_of_mem hc
      obtain ⟨d, hd, he⟩ := List.mem_map.mp this
      simp only [Abnf.mayContain, List.any_eq_true, beq_iff_eq]
      exact ⟨d, hd, he⟩
  | .seq a b, s, h, c, hc => by
      obtain ⟨x, y, rfl, ha, hb⟩ := h
      simp only [List.mem_append] at hc
      simp only [Abnf.mayContain, Bool.or_eq_true]
      rcases hc with hc | hc
      · exact Or.inl (Lang.mayContain ha c hc)
      · exact Or.inr (Lang.mayContain hb c hc)
  | .alt a b, s, h, c, hc => by
      simp only [Abnf.mayContain, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (Lang.mayContain h c hc)
      · exact Or.inr (Lang.mayContain h c hc)
  | .rep lo hi a, s, h, c, hc => by
      obtain ⟨parts, rfl, _, _, hall⟩ := h
      obtain ⟨p, hp, hcp⟩ := List.mem_flatten.mp hc
      exact Lang.mayContain (hall p hp) c hcp

/-- A character a rule cannot contain is not in any of its strings. -/
theorem Lang.not_mem {a : Abnf} {s : List Char} (h : Lang a s) {c : Char}
    (hc : a.mayContain c = false) : c ∉ s := fun hm => by
  simp [Lang.mayContain h c hm] at hc

/-! ## A character class is a rule's one-character strings

A *class* is a `Char → Bool`. "The class is exactly the rule's one-character
strings" is a statement about every `Char`, which no `decide` can range over.
It splits in two: on the 128 ASCII characters the class and the recognizer
agree — 128 runs of `accepts`, decided by the kernel — and off ASCII both
refuse: the class by its own bound, the rule because every character it
mentions is ASCII (`Ascii`, decided per rule), so `mayContain` refuses the
rest. `singleton_iff_of_ascii` puts the halves together; neither direction is
argued by hand, so a class and its rule cannot drift apart in either one
without a `decide` failing. -/

/-- Every character the rule mentions is ASCII: each range ends below 128, and
each literal is ASCII. -/
def Ascii : Abnf → Bool
  | .range _ hi => decide (hi.toNat < 128)
  | .lit p => p.all fun d => decide (d.toNat < 128)
  | .seq a b => a.Ascii && b.Ascii
  | .alt a b => a.Ascii && b.Ascii
  | .rep _ _ a => a.Ascii

/-- An ASCII rule can contain only ASCII characters. -/
theorem mayContain_ascii : ∀ {a : Abnf}, a.Ascii = true → ∀ {c : Char}, a.mayContain c = true → c.toNat < 128
  | .range lo hi, ha, c, hc => by
      simp only [Ascii, decide_eq_true_eq] at ha
      simp only [mayContain, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Nat.lt_of_le_of_lt (Char.le_def.mp hc.2) ha
  | .lit p, ha, c, hc => by
      simp only [Ascii, List.all_eq_true, decide_eq_true_eq] at ha
      simp only [mayContain, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨d, hd, he⟩ := hc
      have := ha d hd
      unfold fold at he
      split at he <;> split at he <;> omega
  | .seq a b, ha, c, hc => by
      simp only [Ascii, Bool.and_eq_true] at ha
      simp only [mayContain, Bool.or_eq_true] at hc
      exact hc.elim (mayContain_ascii ha.1) (mayContain_ascii ha.2)
  | .alt a b, ha, c, hc => by
      simp only [Ascii, Bool.and_eq_true] at ha
      simp only [mayContain, Bool.or_eq_true] at hc
      exact hc.elim (mayContain_ascii ha.1) (mayContain_ascii ha.2)
  | .rep _ _ a, ha, c, hc => mayContain_ascii (a := a) ha hc

/-- Every character of an ASCII rule's strings is ASCII. -/
theorem Lang.ascii {a : Abnf} (ha : a.Ascii = true) {s : List Char} (h : Lang a s) :
    ∀ c ∈ s, c.toNat < 128 :=
  fun c hc => mayContain_ascii ha (Lang.mayContain h c hc)

/-- **A class is exactly a rule's one-character strings**, from 128 recognizer
runs (`h`, a `decide`) plus the class's own ASCII bound (`hp`). -/
theorem singleton_iff_of_ascii {a : Abnf} (hw : a.WF = true) (ha : a.Ascii = true) {p : Char → Bool}
    (hp : ∀ c, p c = true → c.toNat < 128)
    (h : ∀ n, n < 128 → p (Char.ofNat n) = a.accepts [Char.ofNat n]) (c : Char) :
    p c = true ↔ Lang a [c] := by
  by_cases hc : c.toNat < 128
  · have e : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    rw [← accepts_iff hw, ← e, h _ hc]
  · exact ⟨fun h' => absurd (hp c h') hc, fun h' => absurd (Lang.ascii ha h' c (by simp)) hc⟩

end Abnf

end Rfc3986
