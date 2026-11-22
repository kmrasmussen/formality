-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Dereference
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Dereference

/-!
# `Rfc3986.IpValue` — what the numeric host values are (§3.2.2, §7.4)

`Rfc3986.Dereference` computes a host's number: an `IPv4address` as
`ipv4Value`, an `IPv6address` as `ipv6Words` (its eight 16-bit pieces) and
`ipv6Value` (those, read in base 2¹⁶). Its docstring calls them "32-bit" and
"128-bit". Until 2026-11-15 nothing proved either word; a three-spelling
example and one test vector stood for the claim that distinct addresses get
distinct numbers. A mutation scan of the package found what that cost:
`h16 = 1*5HEXDIG` (one digit too many) survived every theorem and test, and
with it a five-digit group became a "word" ≥ 2¹⁶ — which `ipv6Value` then
carries into the neighbouring word, so two different addresses could compare
equal. The `::`-expansion count (`8 - …`) could be changed six
ways, and `cutDouble` emptied, killed only by the vector `[2001:db8::7]`.

## What is proved, for every string of the grammar

| theorem | statement |
|---|---|
| `ipv4Value_lt` | an `IPv4address` is a 32-bit number |
| `ipv6Words_length`, `ipv6Words_lt` | an `IPv6address` is exactly **eight** words, **each below 2¹⁶** — whichever of Appendix A's nine forms it is written in |
| `ipv6Value_lt` | …so its value is a 128-bit number |
| `ipv6Value_inj` | **two `IPv6address`es with the same value have the same eight words**: the number loses nothing |

The proof follows the grammar, not the code: from `Abnf.Lang` of each of the
nine alternatives it extracts the groups on either side of the `::` (each an
`h16` of at most four hex digits, the last possibly a dotted quad counting as
two), and shows `cutDouble` finds that `::` and `groups` gives those groups
back. A mutant of either side — the grammar's `h16`, the code's count, its
split — breaks a proof.

## What is not proved

That the eight words are the ones RFC 4291 §2.2 means. The words are a
function of the spelling, and the theorems above say that function has the
right *shape* (eight, 16-bit, injective into the value); that, say, `1::2`
means `1:0:0:0:0:0:0:2` is still shown by kernel examples
(`Dereference.ipv6_loopback_spellings`, `Dereference.ip_values`) and the
suite's vectors, not by a theorem. Stating it needs an independent reading of
RFC 4291 §2.2 to compare against (the eight words as data, and a printer
from them — an RFC 5952 canonical printer would be that reading).
-/

public section

namespace Rfc3986

open Grammar Abnf

namespace IpValue

/-! ## Groups and their delimiters -/

/-- Groups joined by `d` — what `splitAll d` takes apart. -/
def join (d : Char) : List (List Char) → List Char
  | [] => []
  | [g] => g
  | g :: gs => g ++ d :: join d gs

theorem join_cons_cons (d : Char) (g h : List Char) (gs : List (List Char)) :
    join d (g :: h :: gs) = g ++ d :: join d (h :: gs) := (rfl)

theorem splitAll_ne_nil (d : Char) : ∀ x, splitAll d x ≠ []
  | [] => by simp [splitAll]
  | c :: cs => by
    unfold splitAll
    split
    · simp
    · split <;> simp

theorem splitAll_of_not_mem {d : Char} : ∀ {x : List Char}, d ∉ x → splitAll d x = [x]
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c ≠ d := fun e => h (by simp [e])
    have ih := splitAll_of_not_mem (x := cs) (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [splitAll, hc, ite_false, ih]

theorem splitAll_append_cons {d : Char} : ∀ {x : List Char} (y : List Char), d ∉ x →
    splitAll d (x ++ d :: y) = x :: splitAll d y
  | [], y, _ => by simp [splitAll]
  | c :: cs, y, h => by
    have hc : c ≠ d := fun e => h (by simp [e])
    have ih := splitAll_append_cons (x := cs) y (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [List.cons_append, splitAll, hc, ite_false, ih]

/-- **Splitting undoes joining**, for groups without the delimiter. -/
theorem splitAll_join {d : Char} : ∀ {gs : List (List Char)}, gs ≠ [] → (∀ g ∈ gs, d ∉ g) →
    splitAll d (join d gs) = gs
  | [g], _, h => splitAll_of_not_mem (h g (by simp))
  | g :: h :: gs, _, hg => by
    rw [join_cons_cons, splitAll_append_cons _ (hg g (by simp)),
      splitAll_join (gs := h :: gs) (by simp) (fun x hx => hg x (by simp [hx]))]

theorem join_eq_nil {d : Char} : ∀ {gs : List (List Char)}, (∀ g ∈ gs, g ≠ []) → join d gs = [] → gs = []
  | [], _, _ => rfl
  | [g], h, e => absurd e (h g (by simp))
  | g :: h :: gs, hg, e => by simp [join_cons_cons] at e

theorem groups_join {gs : List (List Char)} (hn : ∀ g ∈ gs, g ≠ []) (hc : ∀ g ∈ gs, ':' ∉ g) :
    groups (join ':' gs) = gs := by
  cases e : join ':' gs with
  | nil => simp [groups, join_eq_nil hn e]
  | cons c cs =>
    have hne : gs ≠ [] := by rintro rfl; simp [join] at e
    rw [← e]
    simp only [groups]
    rw [e]
    simp only
    rw [← e]
    exact splitAll_join hne hc

/-- `g :` repeated, then groups joined: one join. -/
theorem flatten_join (d : Char) : ∀ (gs : List (List Char)) {hs : List (List Char)}, hs ≠ [] →
    (gs.map (· ++ [d])).flatten ++ join d hs = join d (gs ++ hs)
  | [], _, _ => by simp
  | g :: gs, hs, hne => by
    have ih := flatten_join d gs hne
    cases gs with
    | nil =>
      cases hs with
      | nil => exact absurd rfl hne
      | cons h hs => simp [join_cons_cons]
    | cons g' gs =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append] at ih ⊢
      rw [join_cons_cons, ← ih]
      simp

/-! ## Finding the `::` -/

theorem cutDouble_cons_ne {c : Char} (hc : c ≠ ':') (r : List Char) :
    cutDouble (c :: r) = (cutDouble r).map fun (l, r) => (c :: l, r) :=
  cutDouble.eq_2 c r (fun _ h _ => hc h)

theorem cutDouble_colon_ne {h : Char} (hh : h ≠ ':') (t : List Char) :
    cutDouble (':' :: h :: t) = (cutDouble (h :: t)).map fun (l, r) => (':' :: l, r) :=
  cutDouble.eq_2 ':' (h :: t) (fun _ _ e => hh (List.cons.inj e).1)

theorem cutDouble_append {g : List Char} (hg : ':' ∉ g) (r : List Char) :
    cutDouble (g ++ r) = (cutDouble r).map fun (l, r) => (g ++ l, r) := by
  induction g with
  | nil => simp
  | cons c g ih =>
    have hc : c ≠ ':' := fun e => hg (by simp [e])
    rw [List.cons_append, cutDouble_cons_ne hc, ih (fun hm => hg (by simp [hm]))]
    cases cutDouble r <;> simp

/-- Groups that are each non-empty and colon-free. -/
def ColonFree (gs : List (List Char)) : Prop := ∀ g ∈ gs, g ≠ [] ∧ ':' ∉ g

/-- **The first `::` after colon-separated groups is the one after them.** -/
theorem cutDouble_join : ∀ {gs : List (List Char)}, ColonFree gs → ∀ r,
    cutDouble (join ':' gs ++ ':' :: ':' :: r) = some (join ':' gs, r)
  | [], _, r => rfl
  | [g], h, r => by
    simp only [join]
    rw [cutDouble_append (h g (by simp)).2, cutDouble.eq_1]
    simp
  | g :: g' :: gs, h, r => by
    obtain ⟨-, hg⟩ := h g (by simp)
    obtain ⟨hne, hg'⟩ := h g' (by simp)
    have ih := cutDouble_join (gs := g' :: gs) (fun x hx => h x (by simp [hx])) r
    rw [join_cons_cons, List.append_assoc, cutDouble_append hg, List.cons_append]
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc : c ≠ ':' := fun e => hg' (by simp [e])
    have e2 : join ':' ((c :: t) :: gs) ++ ':' :: ':' :: r = c :: (t ++ (join ':' ((c :: t) :: gs)).drop (c :: t).length ++ ':' :: ':' :: r) := by
      cases gs <;> simp [join]
    rw [e2, cutDouble_colon_ne hc, ← e2, ih]
    rfl

/-- **Colon-separated groups contain no `::`.** -/
theorem cutDouble_join_none : ∀ {gs : List (List Char)}, ColonFree gs → cutDouble (join ':' gs) = none
  | [], _ => rfl
  | [g], h => by
    simp only [join]
    rw [← List.append_nil g, cutDouble_append (h g (by simp)).2]
    rfl
  | g :: g' :: gs, h => by
    obtain ⟨-, hg⟩ := h g (by simp)
    obtain ⟨hne, hg'⟩ := h g' (by simp)
    have ih := cutDouble_join_none (gs := g' :: gs) (fun x hx => h x (by simp [hx]))
    rw [join_cons_cons, cutDouble_append hg]
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc : c ≠ ':' := fun e => hg' (by simp [e])
    have e2 : join ':' ((c :: t) :: gs) = c :: (join ':' ((c :: t) :: gs)).tail := by
      cases gs <;> simp [join]
    rw [e2, cutDouble_colon_ne hc, ← e2, ih]
    rfl

/-! ## Numbers in a base -/

/-- A numeral's digits, read in base `B` after `n`, stay below the next power. -/
theorem foldl_lt {α : Type} (B : Nat) (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x < B) → ∀ (n : Nat),
      xs.foldl (fun n x => B * n + f x) n < (n + 1) * B ^ xs.length
  | [], _, n => by simp
  | x :: xs, hf, n => by
    have ih := foldl_lt B f xs (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (B * n + f x)
    have h1 : B * n + f x + 1 ≤ B * (n + 1) := by
      have := hf x (List.mem_cons_self ..); rw [Nat.mul_succ]; omega
    have h2 := Nat.mul_le_mul_right (B ^ xs.length) h1
    simp only [List.foldl_cons, List.length_cons]
    refine Nat.lt_of_lt_of_le ih (Nat.le_trans h2 (Nat.le_of_eq ?_))
    rw [Nat.pow_succ, Nat.mul_comm B (n + 1), Nat.mul_assoc, Nat.mul_comm B]

theorem foldl_shift (B : Nat) : ∀ (ws : List Nat) (a : Nat),
    ws.foldl (fun n w => B * n + w) a = a * B ^ ws.length + ws.foldl (fun n w => B * n + w) 0
  | [], a => by simp
  | w :: ws, a => by
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [foldl_shift B ws (B * a + w), foldl_shift B ws w, Nat.add_mul, Nat.pow_succ, ← Nat.add_assoc,
      Nat.mul_comm B a, Nat.mul_assoc, Nat.mul_comm B]

/-- **A numeral of fixed length is one number**: digits below `B`, the same
count, the same value — the same digits. -/
theorem foldl_inj (B : Nat) : ∀ (ws vs : List Nat), ws.length = vs.length → (∀ w ∈ ws, w < B) →
    (∀ v ∈ vs, v < B) → ws.foldl (fun n w => B * n + w) 0 = vs.foldl (fun n w => B * n + w) 0 → ws = vs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | w :: ws, v :: vs, hl, hw, hv, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add] at he
    rw [foldl_shift B ws w, foldl_shift B vs v, hl] at he
    have fw : ws.foldl (fun n w => B * n + w) 0 < 1 * B ^ ws.length :=
      foldl_lt B (fun w => w) ws (fun x hx => hw x (List.mem_cons_of_mem _ hx)) 0
    have fv : vs.foldl (fun n w => B * n + w) 0 < 1 * B ^ vs.length :=
      foldl_lt B (fun w => w) vs (fun x hx => hv x (List.mem_cons_of_mem _ hx)) 0
    rw [hl, Nat.one_mul] at fw
    rw [Nat.one_mul] at fv
    have hP : 0 < B ^ vs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) fv
    have hd : ∀ (x F : Nat), F < B ^ vs.length → (x * B ^ vs.length + F) / B ^ vs.length = x := by
      intro x F hF
      rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hF, Nat.add_zero]
    have hwv : w = v := by rw [← hd w _ fw, ← hd v _ fv, he]
    subst hwv
    have hF : ws.foldl (fun n w => B * n + w) 0 = vs.foldl (fun n w => B * n + w) 0 := by omega
    rw [foldl_inj B ws vs (by rw [hl]) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hF]

/-- Every hexadecimal digit's value is below 16 (and a non-digit counts 0). -/
theorem hexVal_lt (c : Char) : (Percent.hexVal c).getD 0 < 16 := by
  unfold Percent.hexVal
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · simp

theorem hexValue_lt (cs : List Char) : hexValue cs < 16 ^ cs.length := by
  unfold hexValue
  refine Nat.lt_of_lt_of_le (foldl_lt 16 _ cs (fun c _ => ?_) 0) (by simp)
  unfold Percent.hexVal
  repeat' split
  all_goals simp <;> omega

/-! ## What the grammar's pieces are -/

theorem map_fold_plain : ∀ {p : List Char}, (∀ c ∈ p, Plain c) → ∀ (y : List Char),
    y.map fold = p.map fold ↔ y = p
  | [], _, y => by cases y <;> simp
  | c :: p, hp, y => by
    cases y with
    | nil => simp
    | cons d y =>
      simp only [List.map_cons, List.cons.injEq, fold_eq_iff (hp c (List.mem_cons_self ..)),
        map_fold_plain (p := p) (fun d hd => hp d (List.mem_cons_of_mem _ hd)) y]

/-- A literal of characters that are not letters matches only itself. -/
theorem lang_lit_plain {p : List Char} (hp : ∀ c ∈ p, Plain c) {y : List Char} :
    (Abnf.lit p).Lang y ↔ y = p :=
  map_fold_plain hp y

theorem lang_colons {y : List Char} : (str "::").Lang y ↔ y = [':', ':'] :=
  lang_lit_plain (by decide)

/-- `m*n a`, unfolded: its parts. -/
theorem lang_rep {lo : Nat} {hi : Option Nat} {a : Abnf} {x : List Char} :
    (Abnf.rep lo hi a).Lang x ↔ ∃ parts : List (List Char), x = parts.flatten ∧ lo ≤ parts.length ∧
      (∀ n, hi = some n → parts.length ≤ n) ∧ ∀ p ∈ parts, a.Lang p := Iff.rfl

/-- A `HEXDIG` is one character. -/
theorem HEXDIG_length {x : List Char} (h : HEXDIG.Lang x) : x.length = 1 := by
  rcases h with ⟨c, rfl, -⟩ | h | h | h | h | h | h
  · rfl
  all_goals (have := congrArg List.length h; simpa [ch] using this)

theorem length_flatten_ones : ∀ (parts : List (List Char)), (∀ p ∈ parts, p.length = 1) →
    parts.flatten.length = parts.length
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h p (List.mem_cons_self ..), length_flatten_ones ps (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    omega

/-- **`h16`: one to four hex digits, so a 16-bit number.** -/
theorem h16_value {g : List Char} (h : h16.Lang g) : hexValue g < 65536 := by
  obtain ⟨parts, rfl, -, hhi, hp⟩ := lang_rep.mp h
  have hl : parts.flatten.length ≤ 4 := by
    rw [length_flatten_ones parts (fun p hp' => HEXDIG_length (hp p hp'))]; exact hhi 4 rfl
  exact Nat.lt_of_lt_of_le (hexValue_lt _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (by decide))

theorem h16_ne_nil {g : List Char} (h : h16.Lang g) : g ≠ [] := by
  rintro rfl; exact absurd (lang_nil h) (by decide)

theorem h16_no_colon {g : List Char} (h : h16.Lang g) : ':' ∉ g := Lang.not_mem h (by decide)
theorem h16_no_dot {g : List Char} (h : h16.Lang g) : '.' ∉ g := Lang.not_mem h (by decide)

/-! ### `dec-octet` and `IPv4address` -/

/-- **A `dec-octet` holds no `.`**, so the separator of `IPv4address` cannot
occur inside one of its octets and splitting at `.` recovers them. Stated as a
law because a client cannot decide it: `Abnf.mayContain` is not exposed
(a web framework's IPv4 bind-address proof had to decide it through a
cross-package `import all`). -/
theorem decOctet_no_dot {g : List Char} (h : decOctet.Lang g) : '.' ∉ g :=
  Lang.not_mem h (by decide)

/-- A `DIGIT`'s value is at most 9. -/
theorem digit_val {x : List Char} (h : DIGIT.Lang x) : ∃ c, x = [c] ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  obtain ⟨c, rfl, h1, h2⟩ := h
  exact ⟨c, rfl, Char.le_def.mp h1, Char.le_def.mp h2⟩

theorem decValue_cons (c : Char) (cs : List Char) :
    decValue (c :: cs) = cs.foldl (fun n c => 10 * n + (c.toNat - 48)) (c.toNat - 48) := by
  simp [decValue]

/-- **A `dec-octet` is at most 255** — its five alternatives, read as numbers. -/
theorem decOctet_value {x : List Char} (h : decOctet.Lang x) : decValue x ≤ 255 := by
  rcases h with h | ⟨a, b, rfl, ⟨c1, rfl, h1, h2⟩, hb⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, rfl, ha, hb⟩
  · obtain ⟨c, rfl, -, h2⟩ := digit_val h
    simp [decValue]; omega
  · obtain ⟨c, rfl, -, h4⟩ := digit_val hb
    have : c1.toNat ≤ 57 := Char.le_def.mp h2
    simp [decValue]; omega
  · rw [(lang_ch (by decide)).mp ha]
    obtain ⟨parts, rfl, hlo, hhi, hp⟩ := lang_rep.mp hb
    match parts, hlo, hhi 2 rfl, hp with
    | [p, q], _, _, hp =>
      obtain ⟨c, rfl, -, h1⟩ := digit_val (hp p (by simp))
      obtain ⟨d, rfl, -, h2⟩ := digit_val (hp q (by simp))
      simp [decValue]; omega
  · rw [(lang_ch (by decide)).mp ha]
    obtain ⟨y, z, rfl, ⟨c, rfl, -, h1⟩, hz⟩ := hb
    obtain ⟨d, rfl, -, h2⟩ := digit_val hz
    have : c.toNat ≤ 52 := Char.le_def.mp h1
    simp [decValue]; omega
  · rw [(lang_lit_plain (by decide)).mp ha]
    obtain ⟨c, rfl, -, h1⟩ := hb
    have : c.toNat ≤ 53 := Char.le_def.mp h1
    simp [decValue]; omega

theorem decOctet_ne_nil {x : List Char} (h : decOctet.Lang x) : x ≠ [] := by
  rintro rfl; exact absurd (lang_nil h) (by decide)

/-- An `IPv4address` is four `dec-octet`s joined by `.`. -/
theorem ipv4_join {g : List Char} (h : IPv4address.Lang g) :
    ∃ a b c d, decOctet.Lang a ∧ decOctet.Lang b ∧ decOctet.Lang c ∧ decOctet.Lang d ∧
      g = join '.' [a, b, c, d] := by
  obtain ⟨a, r1, rfl, ha, x1, r2, rfl, hd1, b, r3, rfl, hb, x2, r4, rfl, hd2, c, r5, rfl, hc, x3, d, rfl, hd3, hd⟩ := h
  rw [(lang_ch (by decide)).mp hd1, (lang_ch (by decide)).mp hd2, (lang_ch (by decide)).mp hd3]
  exact ⟨a, b, c, d, ha, hb, hc, hd, by simp [join]⟩

/-- **An `IPv4address` is a 32-bit number** (§7.4: *"converted to numeric form"*). -/
theorem _root_.Rfc3986.ipv4Value_lt {g : List Char} (h : IPv4address.Lang g) : ipv4Value g < 2 ^ 32 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := ipv4_join h
  have hs : splitAll '.' (join '.' [a, b, c, d]) = [a, b, c, d] :=
    splitAll_join (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Lang.not_mem (by assumption) (by decide))
  have va := decOctet_value ha
  have vb := decOctet_value hb
  have vc := decOctet_value hc
  have vd := decOctet_value hd
  simp only [ipv4Value, hs, List.foldl_cons, List.foldl_nil]
  omega

theorem ipv4_ne_nil {g : List Char} (h : IPv4address.Lang g) : g ≠ [] := by
  rintro rfl; exact absurd (lang_nil h) (by decide)

theorem ipv4_no_colon {g : List Char} (h : IPv4address.Lang g) : ':' ∉ g := Lang.not_mem h (by decide)

theorem ipv4_dot {g : List Char} (h : IPv4address.Lang g) : '.' ∈ g := by
  obtain ⟨a, b, c, d, -, -, -, -, rfl⟩ := ipv4_join h
  simp [join]

/-! ## The words of groups -/

/-- The words of `gs` are `n` 16-bit numbers. -/
def WordsOK (gs : List (List Char)) (n : Nat) : Prop :=
  (h16Words gs).length = n ∧ ∀ w ∈ h16Words gs, w < 65536

theorem h16Words_append (a b : List (List Char)) : h16Words (a ++ b) = h16Words a ++ h16Words b := by
  simp [h16Words, List.flatMap_append]

theorem WordsOK.nil : WordsOK [] 0 := ⟨rfl, by simp [h16Words]⟩

theorem WordsOK.append {a b : List (List Char)} {n m : Nat} (ha : WordsOK a n) (hb : WordsOK b m) :
    WordsOK (a ++ b) (n + m) := by
  refine ⟨by rw [h16Words_append, List.length_append, ha.1, hb.1], fun w hw => ?_⟩
  rw [h16Words_append, List.mem_append] at hw
  exact hw.elim (ha.2 w) (hb.2 w)

/-- An `h16` is one word. -/
theorem WordsOK.h16 {g : List Char} (h : h16.Lang g) : WordsOK [g] 1 := by
  have : h16Words [g] = [hexValue g] := by simp [h16Words, h16_no_dot h]
  refine ⟨by rw [this]; rfl, fun w hw => ?_⟩
  rw [this, List.mem_singleton] at hw
  exact hw ▸ h16_value h

/-- A dotted quad is two words (`ls32`). -/
theorem WordsOK.ipv4 {g : List Char} (h : IPv4address.Lang g) : WordsOK [g] 2 := by
  have : h16Words [g] = [ipv4Value g / 65536, ipv4Value g % 65536] := by simp [h16Words, ipv4_dot h]
  refine ⟨by rw [this]; rfl, fun w hw => ?_⟩
  have hv := ipv4Value_lt h
  rw [this] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Nat.div_lt_of_lt_mul (by omega)
  · exact Nat.mod_lt _ (by decide)

theorem WordsOK.h16s : ∀ {gs : List (List Char)}, (∀ g ∈ gs, Grammar.h16.Lang g) → WordsOK gs gs.length
  | [], _ => WordsOK.nil
  | g :: gs, h => by
    have := (WordsOK.h16 (h g (List.mem_cons_self ..))).append
      (WordsOK.h16s (gs := gs) (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    rw [Nat.add_comm] at this
    exact this

theorem colonFree_h16s {gs : List (List Char)} (h : ∀ g ∈ gs, h16.Lang g) : ColonFree gs :=
  fun g hg => ⟨h16_ne_nil (h g hg), h16_no_colon (h g hg)⟩

theorem ColonFree.append {a b : List (List Char)} (ha : ColonFree a) (hb : ColonFree b) :
    ColonFree (a ++ b) := fun g hg => (List.mem_append.mp hg).elim (ha g) (hb g)

/-! ## The grammar's pieces, as groups -/

/-- `h16 ":"`, repeated: each part a group and its colon. -/
theorem h16c_parts : ∀ (parts : List (List Char)), (∀ p ∈ parts, h16c.Lang p) →
    ∃ gs : List (List Char), gs.length = parts.length ∧ (∀ g ∈ gs, h16.Lang g) ∧
      parts.flatten = (gs.map (· ++ [':'])).flatten
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | p :: ps, h => by
    obtain ⟨g, y, rfl, hg, hy⟩ := h p (List.mem_cons_self ..)
    rw [(lang_ch (by decide)).mp hy]
    obtain ⟨gs, hl, hgs, he⟩ := h16c_parts ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨g :: gs, by simp [hl], fun x hx => ?_, by simp [he]⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hg
    · exact hgs x hx

/-- `h16 ":"` repeated, then `ls32`: groups joined by `:`, two words more than
the repetitions. -/
theorem tail_ls32 {gs : List (List Char)} (hg : ∀ g ∈ gs, h16.Lang g) {z : List Char} (hz : ls32.Lang z) :
    ∃ R, (gs.map (· ++ [':'])).flatten ++ z = join ':' R ∧ ColonFree R ∧ WordsOK R (gs.length + 2) := by
  rcases hz with ⟨a, y, rfl, ha, c, b, rfl, hc, hb⟩ | hz
  · rw [(lang_ch (by decide)).mp hc]
    refine ⟨gs ++ [a, b], ?_, (colonFree_h16s hg).append (colonFree_h16s (by simp [ha, hb])),
      (WordsOK.h16s hg).append ((WordsOK.h16 ha).append (WordsOK.h16 hb))⟩
    rw [← flatten_join ':' gs (hs := [a, b]) (by simp)]
    simp [join]
  · refine ⟨gs ++ [z], ?_, (colonFree_h16s hg).append (fun g hg => by
      rw [List.mem_singleton.mp hg]; exact ⟨ipv4_ne_nil hz, ipv4_no_colon hz⟩),
      (WordsOK.h16s hg).append (WordsOK.ipv4 hz)⟩
    rw [← flatten_join ':' gs (hs := [z]) (by simp)]
    rfl

/-- `n h16 ":"` then `ls32`. -/
theorem tail_times {k : Nat} {z : List Char} (h : (times k h16c ⊹ ls32).Lang z) :
    ∃ R, z = join ':' R ∧ ColonFree R ∧ WordsOK R (k + 2) := by
  obtain ⟨x, y, rfl, hx, hy⟩ := h
  obtain ⟨parts, rfl, hlo, hhi, hp⟩ := lang_rep.mp hx
  obtain ⟨gs, hl, hg, he⟩ := h16c_parts parts hp
  have hk : gs.length = k := by have := hhi k rfl; omega
  obtain ⟨R, e, hR, wR⟩ := tail_ls32 hg hy
  exact ⟨R, by rw [he, e], hR, hk ▸ wR⟩

/-- `h16 ":" ls32` (the sixth form's tail). -/
theorem tail_one {z : List Char} (h : (h16c ⊹ ls32).Lang z) :
    ∃ R, z = join ':' R ∧ ColonFree R ∧ WordsOK R 3 := by
  obtain ⟨x, y, rfl, hx, hy⟩ := h
  obtain ⟨gs, hl, hg, he⟩ := h16c_parts [x] (by simpa using hx)
  obtain ⟨R, e, hR, wR⟩ := tail_ls32 hg hy
  refine ⟨R, ?_, hR, by simpa [hl] using wR⟩
  rw [← e, ← he]; simp

/-- `ls32` alone (the seventh form's tail). -/
theorem tail_zero {z : List Char} (h : ls32.Lang z) : ∃ R, z = join ':' R ∧ ColonFree R ∧ WordsOK R 2 := by
  obtain ⟨R, e, hR, wR⟩ := tail_ls32 (gs := []) (by simp) h
  exact ⟨R, by simpa using e, hR, wR⟩

/-- `[ *n( h16 ":" ) h16 ]`, before the `::`: at most `n + 1` groups. -/
theorem prefix_upTo {n : Nat} {x : List Char} (h : (opt (upTo n h16c ⊹ h16)).Lang x) :
    ∃ L, x = join ':' L ∧ ColonFree L ∧ WordsOK L L.length ∧ L.length ≤ n + 1 := by
  obtain ⟨parts, rfl, -, hhi, hp⟩ := lang_rep.mp h
  match parts, hhi 1 rfl, hp with
  | [], _, _ => exact ⟨[], rfl, by simp [ColonFree], WordsOK.nil, by simp⟩
  | [p], _, hp =>
    obtain ⟨y, g, rfl, hy, hg⟩ := hp p (by simp)
    obtain ⟨qs, rfl, -, hqhi, hq⟩ := lang_rep.mp hy
    obtain ⟨gs, hl, hgs, he⟩ := h16c_parts qs hq
    have hall : ∀ x ∈ gs ++ [g], h16.Lang x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hgs x hx
      · rw [List.mem_singleton.mp hx]; exact hg
    refine ⟨gs ++ [g], ?_, colonFree_h16s hall, WordsOK.h16s hall, ?_⟩
    · rw [List.flatten_singleton, he, ← flatten_join ':' gs (hs := [g]) (by simp)]; rfl
    · have := hqhi n rfl; simp; omega
  | _ :: _ :: _, h1, _ => simp at h1

/-- `[ h16 ]`, before the `::` of the third form. -/
theorem prefix_opt {x : List Char} (h : (opt h16).Lang x) :
    ∃ L, x = join ':' L ∧ ColonFree L ∧ WordsOK L L.length ∧ L.length ≤ 1 := by
  obtain ⟨parts, rfl, -, hhi, hp⟩ := lang_rep.mp h
  match parts, hhi 1 rfl, hp with
  | [], _, _ => exact ⟨[], rfl, by simp [ColonFree], WordsOK.nil, by simp⟩
  | [p], _, hp =>
    have hg := hp p (by simp)
    exact ⟨[p], by simp [join], colonFree_h16s (by simpa using hg), WordsOK.h16 hg, by simp⟩
  | _ :: _ :: _, h1, _ => simp at h1

/-! ## The eight words -/

/-- The words of `L :: R`: the groups either side, and as many zero words
between them as make eight. -/
theorem ipv6Words_double {L R : List (List Char)} {nl nr : Nat} (hL : ColonFree L) (hR : ColonFree R)
    (wl : WordsOK L nl) (wr : WordsOK R nr) (hn : nl + nr ≤ 7) :
    (ipv6Words (join ':' L ++ ':' :: ':' :: join ':' R)).length = 8 ∧
      ∀ w ∈ ipv6Words (join ':' L ++ ':' :: ':' :: join ':' R), w < 65536 := by
  have gl := groups_join (fun g hg => (hL g hg).1) (fun g hg => (hL g hg).2)
  have gr := groups_join (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2)
  simp only [ipv6Words, cutDouble_join hL, gl, gr]
  refine ⟨by simp only [List.length_append, List.length_replicate, wl.1, wr.1]; omega, fun w hw => ?_⟩
  simp only [List.mem_append, List.mem_replicate] at hw
  rcases hw with (hw | hw) | hw <;>
    first | exact wl.2 w hw | exact wr.2 w hw | (have := hw.2; omega)

/-- The words of groups without `::`: the groups' own, which must be eight. -/
theorem ipv6Words_full {R : List (List Char)} (hR : ColonFree R) (wr : WordsOK R 8) :
    (ipv6Words (join ':' R)).length = 8 ∧ ∀ w ∈ ipv6Words (join ':' R), w < 65536 := by
  have gr := groups_join (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2)
  simp only [ipv6Words, cutDouble_join_none hR, gr]
  exact wr

/-- One of the eight forms with `::`, from its two sides. -/
theorem double_of {x y cs : List Char} {nl nr : Nat}
    (hx : ∃ L, x = join ':' L ∧ ColonFree L ∧ WordsOK L L.length ∧ L.length ≤ nl)
    (hy : ∃ R, y = join ':' R ∧ ColonFree R ∧ WordsOK R nr) (hn : nl + nr ≤ 7)
    (e : cs = x ++ ':' :: ':' :: y) :
    (ipv6Words cs).length = 8 ∧ ∀ w ∈ ipv6Words cs, w < 65536 := by
  obtain ⟨L, rfl, hL, wl, hl⟩ := hx
  obtain ⟨R, rfl, hR, wr⟩ := hy
  subst e
  exact ipv6Words_double hL hR wl wr (by omega)

end IpValue

open IpValue in
/-- **An `IPv6address` is eight 16-bit words** — whichever of Appendix A's
nine forms spells it. -/
theorem ipv6Words_spec {cs : List Char} (h : IPv6address.Lang cs) :
    (ipv6Words cs).length = 8 ∧ ∀ w ∈ ipv6Words cs, w < 65536 := by
  have noL : ∃ L, ([] : List Char) = join ':' L ∧ ColonFree L ∧ WordsOK L L.length ∧ L.length ≤ 0 :=
    ⟨[], rfl, by simp [ColonFree], WordsOK.nil, Nat.le_refl _⟩
  rcases h with h | h | h | h | h | h | h | h | h
  · -- 6( h16 ":" ) ls32
    obtain ⟨R, rfl, hR, wR⟩ := tail_times h
    exact ipv6Words_full hR wR
  · -- "::" 5( h16 ":" ) ls32
    obtain ⟨y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of noL (tail_times h2) (by decide) rfl
  · -- [ h16 ] "::" 4( h16 ":" ) ls32
    obtain ⟨x, y, rfl, hx, y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_opt hx) (tail_times h2) (by decide) rfl
  · obtain ⟨x, y, rfl, hx, y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_upTo hx) (tail_times h2) (by decide) rfl
  · obtain ⟨x, y, rfl, hx, y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_upTo hx) (tail_times h2) (by decide) rfl
  · obtain ⟨x, y, rfl, hx, y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_upTo hx) (tail_one h2) (by decide) rfl
  · obtain ⟨x, y, rfl, hx, y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_upTo hx) (tail_zero h2) (by decide) rfl
  · -- [ *5( h16 ":" ) h16 ] "::" h16
    obtain ⟨x, y, rfl, hx, y1, y2, rfl, h1, h2⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_upTo hx) ⟨[y2], by simp [join], colonFree_h16s (by simpa using h2),
      WordsOK.h16 h2⟩ (by decide) rfl
  · -- [ *6( h16 ":" ) h16 ] "::"
    obtain ⟨x, y, rfl, hx, h1⟩ := h
    rw [lang_colons.mp h1]
    exact double_of (prefix_upTo hx) ⟨[], rfl, by simp [ColonFree], WordsOK.nil⟩ (by decide) rfl

theorem ipv6Words_length {cs : List Char} (h : IPv6address.Lang cs) : (ipv6Words cs).length = 8 :=
  (ipv6Words_spec h).1

theorem ipv6Words_lt {cs : List Char} (h : IPv6address.Lang cs) : ∀ w ∈ ipv6Words cs, w < 65536 :=
  (ipv6Words_spec h).2

/-- **An `IPv6address` is a 128-bit number.** -/
theorem ipv6Value_lt {cs : List Char} (h : IPv6address.Lang cs) : ipv6Value cs < 2 ^ 128 := by
  have := IpValue.foldl_lt 65536 (fun w => w) (ipv6Words cs) (ipv6Words_lt h) 0
  rw [ipv6Words_length h] at this
  simpa [ipv6Value] using this

/-- **Two `IPv6address`es with the same value have the same eight words** —
the number a filter compares (§7.4) loses nothing of the address. -/
theorem ipv6Value_inj {cs ds : List Char} (hc : IPv6address.Lang cs) (hd : IPv6address.Lang ds)
    (h : ipv6Value cs = ipv6Value ds) : ipv6Words cs = ipv6Words ds :=
  IpValue.foldl_inj 65536 _ _ (by rw [ipv6Words_length hc, ipv6Words_length hd]) (ipv6Words_lt hc)
    (ipv6Words_lt hd) h

/-! ## …and so a host's value -/

/-- What an IPv6 host value is: the bracketed `IPv6address`'s value. -/
theorem Authority.hostValue_ipv6 {a : Authority} {v : Nat} (h : a.hostValue = .ipv6 v) :
    IPv6address.Lang (a.host.toList.drop 1).dropLast ∧ v = ipv6Value (a.host.toList.drop 1).dropLast := by
  unfold Authority.hostValue at h
  split at h
  · cases h
  · simp only at h
    split at h
    · rename_i hacc
      exact ⟨(Abnf.accepts_iff (by decide)).mp hacc, (HostValue.ipv6.inj h).symm⟩
    · cases h
  · cases h

/-- **An IPv6 host value is a 128-bit number.** -/
theorem Authority.hostValue_ipv6_lt {a : Authority} {v : Nat} (h : a.hostValue = .ipv6 v) : v < 2 ^ 128 := by
  obtain ⟨hl, rfl⟩ := Authority.hostValue_ipv6 h
  exact ipv6Value_lt hl

/-- **Two IPv6 hosts with the same value are the same address** (the same
eight words), however each was spelled. -/
theorem Authority.hostValue_ipv6_inj {a b : Authority} {v : Nat} (ha : a.hostValue = .ipv6 v)
    (hb : b.hostValue = .ipv6 v) :
    ipv6Words (a.host.toList.drop 1).dropLast = ipv6Words (b.host.toList.drop 1).dropLast := by
  obtain ⟨la, ea⟩ := Authority.hostValue_ipv6 ha
  obtain ⟨lb, eb⟩ := Authority.hostValue_ipv6 hb
  exact ipv6Value_inj la lb (ea.symm.trans eb)

/-- **An IPv4 host value is a 32-bit number.** -/
theorem Authority.hostValue_ipv4_lt {a : Authority} {v : Nat} (h : a.hostValue = .ipv4 v) : v < 2 ^ 32 := by
  unfold Authority.hostValue at h
  split at h
  · rename_i hk
    cases h
    exact ipv4Value_lt ((Authority.hostKind_ipv4 a).mp hk).1
  · simp only at h; split at h <;> cases h
  · cases h

end Rfc3986
