-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
public import Rfc8259.JsonText
import Parse.Bytes.Decimal
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): `escapeChar`, `hex2` and `printString` are hidden
-- procedures, and `printNumber_frac_eq`/`padList_digits` are stated over
-- `padList`, whose body this file reads.
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.JsonText

public section

/-!
# The compact printer writes no control character

```
theorem JsonValue.print?_noControl (h : print? d j = some s) : NoControl s
theorem JsonValue.print?_no_eol    (h : print? d j = some s) : '\n' ∉ s.toList ∧ '\r' ∉ s.toList
theorem jsonText_noControl (v : JsonValue) : NoControl (jsonText v)
```

`NoControl s` says every character of `s` is at least U+0020: none of the
C0 controls, so in particular **no LF and no CR**. The printer emits no
whitespace between tokens, escapes every character below U+0020 inside a
string (§7: `\n`, `\r`, `\t`, `\b`, `\f`, otherwise `\u00XX`), and its
numbers are digits, `-` and `.`; so its text is one line, for every value it
prints, at every depth.

## Why this is a theorem and not a check

A newline-delimited transport (MCP's stdio, "Messages … MUST NOT contain
embedded newlines"; an event-stream `data:` line, which the WHATWG decoder
ends at CR, LF or CR LF) frames a message by putting the printer's text on a
line. Until this file, an MCP framer built on this package re-scanned that text for CR/LF and refused
to frame a message holding one — a runtime error path for a case the printer
never produces, guarded because nobody had proved that it never does. The
rule is a byte-level property of *this* printer, so it is
stated here, once, and every framer that puts the printer's text on a line
cites it instead of re-checking.

## Its teeth

`lineSafeSpec` (`Rfc8259/NoControlSpec.lean`, a plain file so that its
counter does not ship in the library) states the property over printers and exhibits the
plausible wrong one: an `escapeChar` that writes a raw LF instead of `\n`. A
reader of the RFC might think that harmless — the escape is required *inside
a string*, and a raw LF in a string is refused by a JSON reader, so the round
trip catches it too — but `lineSafeSpec` is the statement that names *what
the framer relies on*, independently of whether the text reads back.

## What "control" means here, and what it does not

U+0000–U+001F, the set §7 requires escaped. NOT U+007F (DEL), U+0085 (NEL),
U+2028/U+2029 (LINE/PARAGRAPH SEPARATOR): JSON writes them raw and so does
this printer. None of them ends a line for MCP's stdio framing (which splits
on LF) or for an event stream (CR, LF), so the transports in this tree need
nothing more; a transport that also splits on U+2028 (a JavaScript-source
embedder) would need a printer that escapes it, which this one does not.
-/

namespace Rfc8259
open Parse

/-- **No character below U+0020** — none of the C0 controls, in particular no
LF and no CR. -/
@[expose] def NoControl (s : String) : Prop := ∀ c ∈ s.toList, 0x20 ≤ c.toNat

instance : DecidablePred NoControl := fun s =>
  inferInstanceAs (Decidable (∀ c ∈ s.toList, 0x20 ≤ c.toNat))

namespace NoControl

/-- **No line feed and no carriage return**: the two characters a line-framed
transport splits on. -/
theorem no_eol {s : String} (h : NoControl s) : '\n' ∉ s.toList ∧ '\r' ∉ s.toList :=
  ⟨fun hm => absurd (h _ hm) (by decide), fun hm => absurd (h _ hm) (by decide)⟩

theorem append {a b : String} (ha : NoControl a) (hb : NoControl b) : NoControl (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem join {l : List String} (h : ∀ s ∈ l, NoControl s) : NoControl (String.join l) := by
  induction l with
  | nil => intro c hc; simp at hc
  | cons s ss ih =>
    rw [String.join_cons]
    exact append (h s (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem intercalate {sep : String} (hsep : NoControl sep) :
    ∀ {l : List String}, (∀ s ∈ l, NoControl s) → NoControl (String.intercalate sep l)
  | [], _ => by intro c hc; simp at hc
  | [s], h => by simpa using h s (by simp)
  | s :: t :: ts, h => by
    rw [String.intercalate_cons_cons]
    exact append (append (h s (by simp)) hsep)
      (intercalate hsep (fun u hu => h u (List.mem_cons_of_mem _ hu)))

end NoControl

/-! ## The tokens -/

theorem hex2_noControl (n : Nat) : NoControl (hex2 n) := by
  intro c hc
  simp only [hex2, String.toList_ofList, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hall : ∀ c ∈ "0123456789abcdef".toList, 0x20 ≤ c.toNat := by decide
  have hdig : ∀ k, 0x20 ≤ ("0123456789abcdef".toList.getD k '0').toNat := by
    intro k
    rw [List.getD]
    cases h : "0123456789abcdef".toList[k]? with
    | none => decide
    | some c => exact hall c (List.mem_of_getElem? h)
  rcases hc with rfl | rfl <;> exact hdig _

/-- **§7's escaping leaves no control character**: each of the five short
escapes and `\u00XX` is printable ASCII, and an unescaped character is at
least U+0020 because every one below it is escaped. -/
theorem escapeChar_noControl (c : Char) : NoControl (escapeChar c) := by
  unfold escapeChar
  repeat' split
  all_goals (try decide)
  · exact NoControl.append (by decide) (hex2_noControl _)
  · rename_i h7 h8
    intro x hx
    simp only [String.toList_singleton, List.mem_singleton] at hx
    subst hx
    omega

theorem printString_noControl (s : String) : NoControl (printString s) := by
  unfold printString
  refine NoControl.append (NoControl.append ?_ (NoControl.join ?_)) ?_
  · intro x hx; simp at hx; subst hx; decide
  · intro t ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
    exact escapeChar_noControl c
  · intro x hx; simp at hx; subst hx; decide

/-- A digit of `Nat.toDigits 10`, `'-'`, `'.'`: what a number is made of. -/
private theorem toString_nat_noControl (k : Nat) : NoControl (toString k) := by
  intro c hc
  have := toDigits_range (n := k) (c := c) (by simpa [Nat.toString_eq_ofList_toDigits] using hc)
  omega

theorem printNumber_noControl (n : Decimal) : NoControl (printNumber n) := by
  obtain ⟨m, e⟩ := n
  by_cases he : e = 0
  · subst he
    rw [printNumber_exp_zero]
    match m with
    | .ofNat k => exact toString_nat_noControl k
    | .negSucc k =>
      show NoControl ("-" ++ toString (k + 1))
      exact NoControl.append (by intro x hx; simp at hx; subst hx; decide) (toString_nat_noControl _)
  · rw [printNumber_frac_eq m e he]
    have hpad : ∀ c ∈ padList m.natAbs e, 0x20 ≤ c.toNat := fun c hc => by
      have := padList_digits m.natAbs e c hc; omega
    refine NoControl.append (NoControl.append (NoControl.append ?_ ?_) ?_) ?_
    · split <;> (intro x hx; simp at hx; try (subst hx; decide))
    · intro c hc
      simp at hc
      exact hpad c (List.mem_of_mem_take hc)
    · intro x hx; simp at hx; subst hx; decide
    · intro c hc
      simp at hc
      exact hpad c (List.mem_of_mem_drop hc)

/-! ## The values -/

namespace JsonValue

private theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h => by simp at h; subst h; simp
  | x :: xs, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys =>
        simp [hx, hxs] at h
        subst h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨w, hw, hfw⟩ := mapM_mem hxs z hz
          exact ⟨w, by simp [hw], hfw⟩

private theorem lit_noControl {s : String} (h : ∀ c ∈ s.toList, 0x20 ≤ c.toNat) : NoControl s := h

/-- **The compact printer writes no control character**, for every value it
prints, at every depth. -/
theorem print?_noControl : ∀ {d : Nat} {j : JsonValue} {s : String}, print? d j = some s → NoControl s
  | 0, j, s, h => by cases j <;> simp [print?] at h
  | d + 1, .null, s, h => by simp [print?] at h; subst h; exact lit_noControl (by decide)
  | d + 1, .bool true, s, h => by simp [print?] at h; subst h; exact lit_noControl (by decide)
  | d + 1, .bool false, s, h => by simp [print?] at h; subst h; exact lit_noControl (by decide)
  | d + 1, .num n, s, h => by simp [print?] at h; subst h; exact printNumber_noControl n
  | d + 1, .str t, s, h => by simp [print?] at h; subst h; exact printString_noControl t
  | d + 1, .arr items, s, h => by
    simp only [print?, Option.bind_eq_bind] at h
    cases hp : items.mapM (print? d) with
    | none => simp [hp] at h
    | some parts =>
      simp [hp] at h
      subst h
      refine NoControl.append (NoControl.append (lit_noControl (by decide))
        (NoControl.intercalate (lit_noControl (by decide)) ?_)) (lit_noControl (by decide))
      intro p hpm
      obtain ⟨x, _, hx⟩ := mapM_mem hp p hpm
      exact print?_noControl hx
  | d + 1, .obj members, s, h => by
    simp only [print?, Option.bind_eq_bind] at h
    obtain ⟨parts, hp, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine NoControl.append (NoControl.append (lit_noControl (by decide))
      (NoControl.intercalate (lit_noControl (by decide)) ?_)) (lit_noControl (by decide))
    intro p hpm
    obtain ⟨kv, _, hkv⟩ := mapM_mem hp p hpm
    cases hv : print? d kv.2 with
    | none => rw [hv] at hkv; cases hkv
    | some v =>
      rw [hv] at hkv
      cases hkv
      exact NoControl.append (NoControl.append (printString_noControl _)
        (lit_noControl (by decide))) (print?_noControl hv)

/-- **No line break in a printed value** — the corollary a line-framed
transport cites. -/
theorem print?_no_eol {d : Nat} {j : JsonValue} {s : String} (h : print? d j = some s) :
    '\n' ∉ s.toList ∧ '\r' ∉ s.toList :=
  (print?_noControl h).no_eol

theorem print_noControl {j : JsonValue} {s : String} (h : print j = some s) : NoControl s :=
  print?_noControl h

theorem printD_noControl (j : JsonValue) : NoControl (printD j) := by
  rw [printD_eq]
  cases h : print j with
  | none => exact lit_noControl (by decide)
  | some s => exact print_noControl h

end JsonValue

/-- **`jsonText` writes no control character** — total, at any depth: it is the
printer's text at the default depth or at the value's own. -/
theorem jsonText_noControl (v : JsonValue) : NoControl (jsonText v) := by
  rcases jsonText_print? v with h | h
  · exact JsonValue.print?_noControl h
  · exact JsonValue.print?_noControl h

theorem jsonText_no_eol (v : JsonValue) : '\n' ∉ (jsonText v).toList ∧ '\r' ∉ (jsonText v).toList :=
  (jsonText_noControl v).no_eol

end Rfc8259
