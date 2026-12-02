-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Form.Core

public section
@[expose] section

/-!
# `Html.Form.Controls` — typed controls for the field types a form carries

Each control here is a `Control ε τ` with its three laws discharged once, for
every use: what it writes for a value it admits, writes in its own order, and
reads back as that value.

| control | field type | kind |
|---|---|---|
| `hidden` | `String` | `<input type=hidden>` |
| `text` | `String` | `<textarea>` |
| `line` | `Line` (a string without a line break: what a text input can hold) | `<input type=text>` |
| `nat bad` | `Nat` | `<input type=number>`; anything but digits is the user's error `bad v` |
| `natOpt bad` | `Option Nat` | the same, empty for `none` |
| `hiddenNat bad` | `Nat` | `<input type=hidden>`, the page's digits; anything else is `bad v` |
| `checkbox` | `Bool` | one checkbox |
| `select` | a `FormEnum` | `<select>` over its values |
| `radio` | `Option` of a `FormEnum` | radio buttons, none checked for `none` |
| `checkboxes` | `σ → Bool` for a `FormEnum σ` (a set of its values) | one checkbox per value |
| `submit` | a `FormEnum` | one submit button per value; the one pressed is the field |

A typed enumeration (`FormEnum`) is listed once: its values, the wire value
of each (distinct, proved), and the label a user reads. The page cannot offer
a value that is not one, and the handler receives the value, not a string.
-/

namespace Html.Form

/-! ## Typed enumerations -/

/-- **A finite set of values a form offers**, each with its wire value and
label. -/
class FormEnum (σ : Type) where
  all : List σ
  wire : σ → String
  label : σ → String
  complete : ∀ s, s ∈ all
  nodup : (all.map wire).Nodup

namespace FormEnum
variable {σ : Type} [FormEnum σ]

/-- The options, as a control offers them. -/
def opts : List Opt := (all : List σ).map fun s => ⟨wire s, label s⟩

theorem opts_values : (opts (σ := σ)).map (·.value) = (all : List σ).map wire := by
  simp [opts]

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by cases hx
  | a :: l, hn, x, hx, y, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd ⟨y, hy, he.symm⟩ hn.1
    · exact absurd ⟨x, hx, he⟩ hn.1
    · exact nodup_map_inj f l hn.2 x hx y hy he

/-- The value with this wire value, if there is one. -/
def ofWire (v : String) : Option σ := (all : List σ).find? (wire · == v)

theorem ofWire_wire (s : σ) : ofWire (wire s) = some s := by
  unfold ofWire
  cases h : (all : List σ).find? (wire · == wire s) with
  | none =>
    have := List.find?_eq_none.mp h s (complete s)
    simp at this
  | some x =>
    have hx := List.find?_some h
    simp only [beq_iff_eq] at hx
    rw [nodup_map_inj wire all nodup x (List.mem_of_find?_eq_some h) s (complete s) hx]

theorem ofWire_isSome {v : String} (h : (opts (σ := σ)).any (·.value == v) = true) : (ofWire (σ := σ) v).isSome := by
  obtain ⟨o, ho, hv⟩ := List.any_eq_true.mp h
  simp only [opts, List.mem_map] at ho
  obtain ⟨s, _, rfl⟩ := ho
  simp only [beq_iff_eq] at hv
  rw [← hv, ofWire_wire]
  rfl

theorem wire_admitted (s : σ) : (opts (σ := σ)).any (·.value == wire s) = true :=
  List.any_eq_true.mpr ⟨⟨wire s, label s⟩, by simp [opts]; exact ⟨s, complete s, rfl, rfl⟩, by simp⟩

end FormEnum

/-! ## Text -/

/-- **A line of text**: a string without a line break — exactly what an
`<input type=text>` can hold and send. -/
structure Line where
  val : String
  ok : noNewline val = true
  deriving DecidableEq, Repr

namespace Control
variable {ε : Type}

/-- A hidden value: written by the page, sent back as written. -/
def hidden : Control ε String where
  kind := .hidden
  read vs _ := match vs with
    | [v] => .ok v
    | _ => .ok ""
  toValues v := [v]
  toValues_admits _ := rfl
  toValues_canon _ := rfl
  read_toValues _ := rfl

/-- Free text, any number of lines. -/
def text : Control ε String where
  kind := .area
  read vs _ := match vs with
    | [v] => .ok v
    | _ => .ok ""
  toValues v := [v]
  toValues_admits _ := rfl
  toValues_canon _ := rfl
  read_toValues _ := rfl

/-- One line of text, checked by `parse` (whose errors are the user's), shown
by `print`. -/
def lineWith {τ : Type} (parse : Line → Except ε τ) (print : τ → Line)
    (law : ∀ a, parse (print a) = .ok a) : Control ε τ where
  kind := .line
  read vs h := match vs, h with
    | [v], h => parse ⟨v, by simpa [Kind.admits] using h⟩
    | [], h => by simp [Kind.admits] at h
    | _ :: _ :: _, h => by simp [Kind.admits] at h
  toValues a := [(print a).val]
  toValues_admits a := by simp [Kind.admits, (print a).ok]
  toValues_canon _ := rfl
  read_toValues a := by simp [law]

/-- One line of text. -/
def line : Control ε Line := lineWith .ok id (fun _ => rfl)

/-! ## Numbers -/

theorem digits_validFloat (n : Nat) : validFloat (String.ofList (digits n)) = true := by
  have hall := digits_all_digit n
  have hne := digits_ne_nil n
  have hdrop : ∀ (l : List Char), l.all isDigitChar = true →
      l.dropWhile (fun d => '0' ≤ d && d ≤ '9') = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hl
      have : ('0' ≤ c && c ≤ '9') = true := hl.1
      simp [this, ih hl.2]
  unfold validFloat
  rw [String.toList_ofList]
  cases h : digits n with
  | nil => exact absurd h hne
  | cons c cs =>
    rw [h] at hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hc : ('0' ≤ c && c ≤ '9') = true := hall.1
    have hcd : c ≠ '-' := by intro e; subst e; revert hc; decide
    have hrun : digitRun (c :: cs) = some [] := by
      simp [digitRun, hc, hdrop cs hall.2]
    split
    · rename_i r hr; cases hr; exact absurd rfl hcd
    · simp [validUnsigned, hrun, validExponent]

/-- Digits only, read as a natural number. -/
def readNat (v : String) : Option Nat :=
  if v.toList ≠ [] ∧ v.toList.all isDigitChar = true then some (ofDigits v.toList) else none

theorem readNat_digits (n : Nat) : readNat (String.ofList (digits n)) = some n := by
  simp [readNat, String.toList_ofList, digits_ne_nil, digits_all_digit, ofDigits_digits]

/-- A natural number. Anything but digits is the user's error `bad v` — a
browser can send `1.5` or `-2` from a number box, and the user is told. -/
def nat (bad : String → ε) : Control ε Nat where
  kind := .number
  read vs _ := match vs with
    | [v] => match readNat v with
      | some n => .ok n
      | none => .error (bad v)
    | _ => .error (bad "")
  toValues n := [String.ofList (digits n)]
  toValues_admits n := by simp [Kind.admits, digits_validFloat]
  toValues_canon _ := rfl
  read_toValues n := by simp [readNat_digits]

/-- **A natural number the page writes and the user does not edit** — a row
id a form acts on (a grant page's consent row). Hidden, so
anything but digits is not a user's mistake but a page this server did not
write: `bad v` lets the route say so. The page writes the number's digits
(`toValues`), and they read back as the number (`read_toValues`), so the
handler receives a `Nat`, never a string to parse. -/
def hiddenNat (bad : String → ε) : Control ε Nat where
  kind := .hidden
  read vs _ := match vs with
    | [v] => match readNat v with
      | some n => .ok n
      | none => .error (bad v)
    | _ => .error (bad "")
  toValues n := [String.ofList (digits n)]
  toValues_admits _ := rfl
  toValues_canon _ := rfl
  read_toValues n := by simp [readNat_digits]

/-- A natural number, or nothing (an empty box). -/
def natOpt (bad : String → ε) : Control ε (Option Nat) where
  kind := .number
  read vs _ := match vs with
    | [""] => .ok none
    | [v] => match readNat v with
      | some n => .ok (some n)
      | none => .error (bad v)
    | _ => .error (bad "")
  toValues
    | none => [""]
    | some n => [String.ofList (digits n)]
  toValues_admits
    | none => rfl
    | some n => by simp [Kind.admits, digits_validFloat]
  toValues_canon _ := by cases ‹Option Nat› <;> rfl
  read_toValues
    | none => rfl
    | some n => by
      have hne : String.ofList (digits n) ≠ "" := by
        intro h
        have := congrArg String.toList h
        simp [digits_ne_nil] at this
      simp [hne, readNat_digits]

/-! ## Choices -/

/-- One checkbox: checked or not. -/
def checkbox : Control ε Bool where
  kind := .checkbox "on"
  read vs _ := .ok (vs == ["on"])
  toValues b := if b then ["on"] else []
  toValues_admits b := by cases b <;> rfl
  toValues_canon b := by cases b <;> rfl
  read_toValues b := by cases b <;> rfl

variable {σ : Type} [FormEnum σ]

/-- The value a select, or a set of submit buttons, sends. -/
def pickOne (kind : Kind) (hk : ∀ v, kind.admits [v] = (FormEnum.opts (σ := σ)).any (·.value == v))
    (vs : List String) (h : kind.admits vs = true) (hlen : ∀ vs, kind.admits vs = true → vs.length = 1) : σ :=
  match vs, h with
  | [v], h => (FormEnum.ofWire v).get (FormEnum.ofWire_isSome (by rw [← hk]; exact h))
  | [], h => absurd (hlen [] h) (by simp)
  | _ :: _ :: _, h => absurd (hlen _ h) (by simp)

theorem pickOne_wire (kind : Kind) (hk : ∀ v, kind.admits [v] = (FormEnum.opts (σ := σ)).any (·.value == v))
    (hlen : ∀ vs, kind.admits vs = true → vs.length = 1) (s : σ) (h : kind.admits [FormEnum.wire s] = true) :
    pickOne kind hk [FormEnum.wire s] h hlen = s := by
  simp [pickOne, FormEnum.ofWire_wire]

/-- **A select over a typed enumeration.** -/
def select : Control ε σ where
  kind := .select FormEnum.opts
  read vs h := .ok (pickOne (.select FormEnum.opts) (fun _ => rfl) vs h (fun vs h => by
    match vs, h with
    | [_], _ => rfl
    | [], h => simp [Kind.admits] at h
    | _ :: _ :: _, h => simp [Kind.admits] at h))
  toValues s := [FormEnum.wire s]
  toValues_admits s := FormEnum.wire_admitted s
  toValues_canon _ := rfl
  read_toValues s := by simp only [Except.ok.injEq]; exact pickOne_wire _ _ _ s _

/-- **Submit buttons, one per value**: the one pressed is the field's value. -/
def submit : Control ε σ where
  kind := .submit FormEnum.opts
  read vs h := .ok (pickOne (.submit FormEnum.opts) (fun _ => rfl) vs h (fun vs h => by
    match vs, h with
    | [_], _ => rfl
    | [], h => simp [Kind.admits] at h
    | _ :: _ :: _, h => simp [Kind.admits] at h))
  toValues s := [FormEnum.wire s]
  toValues_admits s := FormEnum.wire_admitted s
  toValues_canon _ := rfl
  read_toValues s := by simp only [Except.ok.injEq]; exact pickOne_wire _ _ _ s _

/-- **Radio buttons over a typed enumeration**; none checked is `none`. -/
def radio : Control ε (Option σ) where
  kind := .radio FormEnum.opts
  read vs _ := .ok (vs.head?.bind FormEnum.ofWire)
  toValues
    | none => []
    | some s => [FormEnum.wire s]
  toValues_admits
    | none => rfl
    | some s => FormEnum.wire_admitted s
  toValues_canon o := by cases o <;> rfl
  read_toValues
    | none => rfl
    | some s => by simp [FormEnum.ofWire_wire]

theorem contains_wire (p : σ → Bool) (s : σ) :
    (((FormEnum.all : List σ).filter p).map FormEnum.wire).contains (FormEnum.wire s) = p s := by
  cases hp : p s
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    have ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    rw [FormEnum.nodup_map_inj FormEnum.wire FormEnum.all FormEnum.nodup t ht1 s (FormEnum.complete s) he] at ht2
    rw [hp] at ht2; cases ht2
  · exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨FormEnum.complete s, hp⟩, rfl⟩)

/-- The checkbox values a predicate selects are already canonical. Stated on
its own (not inline in `checkboxes`) so the module system elaborates it against
a closed goal. -/
theorem checkboxes_canon (p : σ → Bool) :
    (Kind.checkboxes (FormEnum.opts (σ := σ))).canon
        (((FormEnum.all : List σ).filter p).map FormEnum.wire) =
      ((FormEnum.all : List σ).filter p).map FormEnum.wire := by
    simp only [Kind.canon, FormEnum.opts_values]
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro s _
    simp only [Function.comp]
    exact contains_wire p s

/-- **Checkboxes, one per value**: the set of values checked. -/
def checkboxes : Control ε (σ → Bool) where
  kind := .checkboxes FormEnum.opts
  read vs _ := .ok fun s => vs.contains (FormEnum.wire s)
  toValues p := ((FormEnum.all : List σ).filter p).map FormEnum.wire
  toValues_admits p := by
    simp only [Kind.admits, FormEnum.opts_values]
    exact List.isSublist_iff_sublist.mpr ((List.filter_sublist).map _)
  toValues_canon := checkboxes_canon
  read_toValues p := by
    simp only [Except.ok.injEq]
    funext s
    exact contains_wire p s

end Control

end Html.Form
