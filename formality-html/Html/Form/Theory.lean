-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Form.Core

public section
@[expose] section

/-!
# `Html.Form.Theory` — the page and the handler cannot disagree

The law, over the REAL page and the REAL decoder:

* **`decode_page`** — for a form `F`, a page `h` that conforms (`Form.Conforms`:
  it places exactly `F`'s controls, through handles or not, in any markup) and
  ANY interaction `u` of a user with it, decoding what the browser submits
  (`walk u h`, WHATWG's entry list) gives exactly what decoding the form's own
  emission gives (`Form.emits`) — whatever the layout.
* **`page_never_refused`** — for a well-formed form and a submission activated
  by one of its buttons, that is never `refused`: the handler is never handed a
  "schema violation" for something its own page sent.
* **`page_reads_inputs`** — and every field reads exactly what its control
  holds after the interaction: the user's input.
* **`decode_producible`** — the converse: a submission the decoder does not
  refuse is, up to order, what some interaction with any conforming page
  sends. Re-showing a page with what was sent (`View.again`) and sending it
  again unchanged sends it again (`redisplay_resubmits`).
* **`decode_plug`** — a form whose part is decoded in a second stage (`rest`)
  agrees with the page's form, in which that part is plugged in.
* **`pageSpec`** — a `Formality.Spec` whose counter is the shape that failed on
  2026-10-22: a page and a handler written independently.

What is assumed, not proved, is stated in `Html.Form.Browser`: the browser
builds the DOM of `render h` with the controls of `h`; the urlencoded round
trip; constraint validation is not relied on.
-/

set_option linter.unusedSimpArgs false

namespace Html.Form
open Html

/-! ## Each control: what its elements contribute -/

@[simp] theorem isSome_ite_some {p : Prop} [Decidable p] {α : Type} (a : α) :
    (if p then some a else none).isSome = decide p := by
  split <;> simp_all

syntax "browser_simp" : tactic
macro_rules
  | `(tactic| browser_simp) => `(tactic| simp [Kind.elements, Kind.choiceHtml, Kind.emit, occurrences, occurrencesList,
    H.input, H.voidEl, H.el, H.select, H.button, H.textarea, isTag, lc, asciiLower, Occ.entries, inputEntries, buttonEntries,
    selectEntries, textareaEntries, attr?, hasAttr, H.type_, H.name_, H.value_, H.attr, H.flag, textOf, textOfList,
    Html.Attr.present, Html.Attr.name, Html.Attr.valueStr, stripLeadingLF])

theorem optionsOfList_options (cur : List String) (os : List Opt) :
    optionsOfList (os.map fun o => H.option [H.value_ o.value, H.flag "selected" (some o.value == cur.head?)] [H.txt o.label])
      = os.map fun o => (o.value, some o.value == cur.head?) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, optionsOfList, ih]
    have e : decide (some o.value = cur.head?) = (some o.value == cur.head?) := by
      cases h : (some o.value == cur.head?) <;> simp_all
    simp [optionsOf, H.option, H.el, isTag, lc, asciiLower, attr?, hasAttr, H.value_, H.attr, H.flag,
        Html.Attr.present, Html.Attr.name, Html.Attr.valueStr, e]

theorem entries_choices (u : Interaction) (w : String) (hw : w ≠ "") (cur : List String) (c : Kind)
    (hc : c.choiceOpts ≠ []) (l : List Opt) :
    ((l.map fun o => c.choiceHtml w cur [] o).flatMap occurrences).flatMap (Occ.entries u) =
      (l.filterMap fun o => match c with
        | .radio _ => if checkedNow u true w o.value (some o.value == cur.head?) then some o.value else none
        | .checkboxes _ => if checkedNow u false w o.value (cur.contains o.value) then some o.value else none
        | _ => if u.submitter == some (w, o.value) then some o.value else none).map (w, ·) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, ih, List.filterMap_cons]
    cases c with
    | radio os =>
      have e : decide (some o.value = cur.head?) = (some o.value == cur.head?) := by
        cases h : (some o.value == cur.head?) <;> simp_all
      browser_simp
      rw [ite_eq_right hw, e]
      by_cases hb : checkedNow u true w o.value (some o.value == cur.head?) = true <;> simp [hb]
    | checkboxes os =>
      browser_simp
      rw [ite_eq_right hw]
      by_cases hb : checkedNow u false w o.value (decide (o.value ∈ cur)) = true <;> simp [hb]
    | submit os =>
      browser_simp
      rw [ite_eq_right hw]
      split <;> simp_all
    | _ => simp [Kind.choiceOpts] at hc

theorem entries_elements (u : Interaction) (w : String) (hw : w ≠ "") (cur : List String) (c : Kind) :
    ((c.elements w cur []).flatMap occurrences).flatMap (Occ.entries u) = (c.emit u w cur).map (w, ·) := by
  cases c with
  | line | number | hidden | area => browser_simp <;> simp [hw]
  | select os =>
    have := optionsOfList_options cur os
    simp only [H.value_, H.flag, H.attr] at this
    browser_simp
    rw [ite_eq_right hw, this]
  | checkbox v => cases h : cur.contains v <;> browser_simp <;> rw [ite_eq_right hw] <;> split <;> simp_all
  | radio os | checkboxes os | submit os =>
    cases os with
    | nil => simp [Kind.elements, Kind.emit]
    | cons o os =>
      simp only [Kind.elements, Kind.emit]
      rw [entries_choices u w hw cur _ (by simp [Kind.choiceOpts])]

/-! ## Names on the wire are never empty -/

theorem Seg.chars_ne_nil (s : Seg) : s.chars ≠ [] := by
  cases s with
  | index n => exact digits_ne_nil n
  | name i =>
    obtain ⟨c, cs, hl, _, _⟩ := identOk_head i.ok
    simp [Seg.chars, hl]

theorem wire_ne_empty {p : Path} (hp : p ≠ []) : Path.wire p ≠ "" := by
  intro h
  have h2 := congrArg String.toList h
  simp only [Path.wire, String.toList_ofList] at h2
  cases p with
  | nil => exact hp rfl
  | cons s ps =>
    cases ps with
    | nil => simp at h2; exact Seg.chars_ne_nil s h2
    | cons t ts =>
      simp [List.intercalate_cons_cons, Seg.chars_ne_nil] at h2

/-! ## The form's entries, control by control -/

variable {ε : Type}

/-- The key of an entry on the wire. -/
def wk (e : Path × String) : String × String := (Path.wire e.1, e.2)

/-- The entries of controls, from their kinds. -/
def emitsOf (raw : Raw) (u : Interaction) (l : List (Path × Kind)) : List (Path × String) :=
  l.flatMap fun (p, k) => (k.emit u (Path.wire p) (raw p)).map (p, ·)

theorem emits_eq {α : Type} (raw : Raw) (u : Interaction) (F : Form ε α) :
    ∀ pre, F.emits raw u pre = emitsOf raw u (F.controls pre) := by
  induction F with
  | here c => intro pre; simp [Form.emits, Form.controls, emitsOf]
  | pair x y ihx ihy => intro pre; simp [Form.emits, Form.controls, emitsOf, ihx, ihy, List.flatMap_append]
  | conv _ _ _ x ih => intro pre; simp [Form.emits, Form.controls, ih]
  | scope s x ih => intro pre; simp [Form.emits, Form.controls, ih]
  | present x ih => intro pre; simp [Form.emits, Form.controls, ih]
  | _ => intro pre; simp [Form.emits, Form.controls, emitsOf]

/-- What `expected` turns into, on the wire. -/
theorem expected_entries (raw : Raw) (u : Interaction) :
    ∀ (l : List (Path × Kind)), (∀ x ∈ l, x.1 ≠ []) →
      (l.flatMap fun (p, k) => ((k.elements (Path.wire p) (raw p) []).flatMap occurrences).map Occ.strip).flatMap
        (Occ.entries u) = (emitsOf raw u l).map wk
  | [], _ => rfl
  | (p, k) :: l, hl => by
    have hp : p ≠ [] := hl (p, k) (by simp)
    have ih := expected_entries raw u l (fun x hx => hl x (by simp [hx]))
    simp only [List.flatMap_cons, List.flatMap_append, emitsOf, List.map_append] at ih ⊢
    rw [ih]
    congr 1
    have : ((List.map Occ.strip (List.flatMap occurrences (k.elements (Path.wire p) (raw p) []))).flatMap
        (Occ.entries u)) = (List.flatMap occurrences (k.elements (Path.wire p) (raw p) [])).flatMap (Occ.entries u) := by
      rw [List.flatMap_map]; congr 1; funext o; exact Occ.entries_strip u o
    rw [this, entries_elements u _ (wire_ne_empty hp)]
    simp [wk]

/-- Unnamed controls contribute nothing. -/
theorem flatMap_entries_named (u : Interaction) :
    ∀ (l : List Occ), l.flatMap (Occ.entries u) = (l.filter Occ.named).flatMap (Occ.entries u)
  | [] => rfl
  | o :: l => by
    have ih := flatMap_entries_named u l
    cases h : o.named
    · simp [List.filter_cons, h, Occ.entries_unnamed u o h, ih]
    · simp [List.filter_cons, h, ih]

/-- **A conforming page submits the form's entries**, up to order. -/
theorem walk_conforms {α : Type} (F : Form ε α) (v : View ε) (h : Html) (hc : F.Conforms v h)
    (u : Interaction) : (walk u h).Perm ((F.expected v).flatMap (Occ.entries u)) := by
  rw [walk_occurrences, flatMap_entries_named]
  have hp : (((occurrences h).filter Occ.named).map Occ.strip).Perm (F.expected v) :=
    List.isPerm_iff.mp hc
  have := hp.flatMap_right (Occ.entries u)
  rw [List.flatMap_map] at this
  have e : (fun o => Occ.entries u (Occ.strip o)) = Occ.entries u := funext (Occ.entries_strip u)
  rw [e] at this
  exact this

/-! ## Reading keys back -/

/-- The entry a wire key reads back to. -/
def unwk (e : String × String) : Path × String := ((Path.parse? e.1).getD [], e.2)

theorem unwk_wk {e : Path × String} (h : e.1 ≠ []) : unwk (wk e) = e := by
  simp [unwk, wk, parse?_wire h]

theorem mapM_ok {α β γ : Type} (f : α → Except γ β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (by simp)
    have ih := mapM_ok f g l (fun y hy => h y (by simp [hy]))
    simp only [List.mapM_cons, hx, ih, List.map_cons]
    rfl

/-- **Keys the page sends read back**: a permutation of the form's entries,
on the wire, parses to a permutation of them. -/
theorem parseKeys_perm (l : List (String × String)) (E : List (Path × String))
    (hl : l.Perm (E.map wk)) (hE : ∀ e ∈ E, e.1 ≠ []) :
    parseKeys l = .ok (l.map unwk) ∧ (l.map unwk).Perm E := by
  constructor
  · apply mapM_ok
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hl.mem_iff.mp hx)
    have hne := hE e he
    obtain ⟨p, v⟩ := e
    cases p with
    | nil => exact absurd rfl hne
    | cons s q => simp [wk, unwk, parse?_wire hne]
  · have := hl.map unwk
    rw [List.map_map] at this
    have e : List.map (unwk ∘ wk) E = E := by
      conv => rhs; rw [← List.map_id E]
      exact List.map_congr_left fun e he => unwk_wk (hE e he)
    rwa [e] at this

/-! ## Decoding does not depend on the order of the entries -/

theorem perm_short {vs vs' : List String} (h : vs.Perm vs') (hl : vs.length ≤ 1) : vs = vs' := by
  match vs, hl with
  | [], _ => exact h.nil_eq
  | [a], _ => exact (List.Perm.eq_singleton h.symm).symm

theorem admits_short {k : Kind} {vs : List String} (hk : ∀ os, k ≠ .checkboxes os)
    (h : k.admits vs = true) : vs.length ≤ 1 := by
  cases k with
  | checkboxes os => exact absurd rfl (hk os)
  | _ => match vs with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => simp [Kind.admits] at h

theorem canon_perm {k : Kind} {vs vs' : List String} (h : vs.Perm vs') : k.canon vs = k.canon vs' ∨
    (∀ os, k ≠ .checkboxes os) := by
  cases k with
  | checkboxes os =>
    left
    simp only [Kind.canon]
    exact List.filter_congr fun x _ => h.contains_eq
  | _ => right; intro os h; cases h

/-- **A control reads the same from any order of its values.** -/
theorem readAt_perm {τ : Type} (c : Control ε τ) (p : Path) {vs vs' : List String} (h : vs.Perm vs') :
    c.readAt p vs = c.readAt p vs' := by
  rcases hk : c.kind with _ | _ | _ | _ | _ | _ | _ | os | _
  case checkboxes =>
    have hc : c.kind.canon vs = c.kind.canon vs' := by
      rw [hk]; exact List.filter_congr fun x _ => h.contains_eq
    have hp : vs.isPerm (c.kind.canon vs') = vs'.isPerm (c.kind.canon vs') := by
      rw [← hc]
      cases h1 : vs.isPerm (c.kind.canon vs) <;> cases h2 : vs'.isPerm (c.kind.canon vs)
      · rfl
      · exact absurd (List.isPerm_iff.mpr (h.trans (List.isPerm_iff.mp h2))) (by simp [h1])
      · exact absurd (List.isPerm_iff.mpr (h.symm.trans (List.isPerm_iff.mp h1))) (by simp [h2])
      · rfl
    unfold Control.readAt
    simp only [hc]
    simp only [hp]
  all_goals
    have hnc : ∀ os, c.kind ≠ .checkboxes os := by intro os h'; rw [hk] at h'; cases h'
    have hid : ∀ ws, c.kind.canon ws = ws := by intro ws; rw [hk]; rfl
    by_cases ha : c.kind.admits vs = true
    · have e := perm_short h (admits_short hnc ha); subst e; rfl
    · by_cases ha' : c.kind.admits vs' = true
      · have e := perm_short h.symm (admits_short hnc ha'); subst e; rfl
      · unfold Control.readAt
        simp only [hid]
        rw [dite_eq_right (by simp [ha]), dite_eq_right (by simp [ha'])]

/-- **Two values for one control are refused** — unless the control is a set of
checkboxes, the one kind a page sends several values for. This is the rule the
legacy form bridge broke: it read the first of a repeated key
(`queryToJson_first_wins`) where the typed form refuses the request. -/
theorem canon_self {k : Kind} (hk : ∀ os, k ≠ .checkboxes os) (vs : List String) :
    k.canon vs = vs := by
  cases k with
  | checkboxes os => exact absurd rfl (hk os)
  | line => rfl
  | area => rfl
  | number => rfl
  | hidden => rfl
  | select os => rfl
  | radio os => rfl
  | checkbox x => rfl
  | submit os => rfl

theorem admits_two_refused {k : Kind} (hk : ∀ os, k ≠ .checkboxes os) (v w : String) :
    k.admits [v, w] = false := by
  cases k with
  | checkboxes os => exact absurd rfl (hk os)
  | line => rfl
  | area => rfl
  | number => rfl
  | hidden => rfl
  | select os => rfl
  | radio os => rfl
  | checkbox x => rfl
  | submit os => rfl

/-- **Two values for one control are refused** — unless the control is a set of
checkboxes, the one kind a page sends several values for. This is the rule the
legacy form bridge broke: it read the first of a repeated key
(`queryToJson_first_wins`) where the typed form refuses the request. -/
theorem readAt_two_refused {τ : Type} (c : Control ε τ) (p : Path)
    (hk : ∀ os, c.kind ≠ .checkboxes os) (v w : String) :
    c.readAt p [v, w] = .refused (.inadmissible p) := by
  have hcanon : c.kind.canon [v, w] = [v, w] := canon_self hk _
  have hadm : c.kind.admits (c.kind.canon [v, w]) = false := by
    rw [hcanon]; exact admits_two_refused hk v w
  unfold Control.readAt
  dsimp only
  split
  · rename_i h
    rw [h.1] at hadm
    exact absurd hadm (by decide)
  · rfl

/-- **A closed form reads the same from any lookups that agree up to order.** -/
theorem read_congr {α : Type} (look look' : Path → List String) (es es' : List (Path × String))
    (hl : ∀ p, (look p).Perm (look' p)) (F : Form ε α) (hF : F.closed = true) :
    ∀ pre, F.read look es pre = F.read look' es' pre := by
  induction F with
  | here c => intro pre; exact readAt_perm c pre (hl pre)
  | pair x y ihx ihy =>
    simp only [Form.closed, Bool.and_eq_true] at hF
    intro pre; simp [Form.read, ihx hF.1, ihy hF.2]
  | conv _ _ _ x ih => intro pre; simp [Form.read, ih (by simpa [Form.closed] using hF)]
  | scope s x ih => intro pre; simp [Form.read, ih (by simpa [Form.closed] using hF)]
  | present x ih => intro pre; simp [Form.read, ih (by simpa [Form.closed] using hF)]
  | rest => simp [Form.closed] at hF
  | _ => intro pre; rfl

theorem valuesAt_perm {es es' : List (Path × String)} (h : es.Perm es') (p : Path) :
    (valuesAt es p).Perm (valuesAt es' p) := (h.filter _).map _

theorem claims_controls {α : Type} (F : Form ε α) :
    ∀ pre, ∀ x ∈ F.controls pre, (⟨x.1, false⟩ : Form.Claim) ∈ F.claims pre := by
  induction F with
  | here c => intro pre x hx; simp [Form.controls] at hx; simp [Form.claims, hx]
  | pair x y ihx ihy =>
    intro pre z hz
    simp only [Form.controls, List.mem_append] at hz
    simp only [Form.claims, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (ihx pre z hz)
    · exact .inr (ihy pre z hz)
  | conv _ _ _ x ih => intro pre; exact ih pre
  | scope s x ih => intro pre; exact ih (pre ++ [s])
  | present x ih => intro pre; exact ih pre
  | _ => intro pre x hx; simp [Form.controls] at hx

theorem mem_emitsOf {raw : Raw} {u : Interaction} {l : List (Path × Kind)} {e : Path × String}
    (h : e ∈ emitsOf raw u l) : ∃ k, (e.1, k) ∈ l := by
  simp only [emitsOf, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨p, k⟩, hpk, v, _, rfl⟩ := h
  exact ⟨k, hpk⟩

/-- **The decoder reads a permutation of the form's own entries as it reads
them.** -/
theorem decodeEntries_perm {α : Type} (F : Form ε α) (hF : F.closed = true) (raw : Raw) (u : Interaction)
    {es : List (Path × String)} (h : es.Perm (F.emits raw u [])) :
    F.decodeEntries es = F.decodeEntries (F.emits raw u []) := by
  have hown : ∀ e ∈ F.emits raw u [], (F.claims []).any (·.owns e.1) = true := by
    intro e he
    rw [emits_eq] at he
    obtain ⟨k, hk⟩ := mem_emitsOf he
    exact List.any_eq_true.mpr ⟨_, claims_controls F [] _ hk, by simp [Form.Claim.owns]⟩
  have h1 : es.find? (fun e => !(F.claims []).any (·.owns e.1)) = none :=
    List.find?_eq_none.mpr fun x hx => by simp [hown x (h.mem_iff.mp hx)]
  have h2 : (F.emits raw u []).find? (fun e => !(F.claims []).any (·.owns e.1)) = none :=
    List.find?_eq_none.mpr fun x hx => by simp [hown x hx]
  unfold Form.decodeEntries Form.decodeAt
  rw [h1, h2]
  exact read_congr _ _ _ _ (valuesAt_perm h) F hF []

/-! ## The law: a page decodes as the form -/

theorem controls_paths {α : Type} (F : Form ε α) (hwf : F.wf = true) :
    ∀ x ∈ F.controls [], x.1 ≠ [] := by
  intro x hx
  simp only [Form.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  have := hwf.1.1.1 _ (claims_controls F [] x hx)
  simpa using this

/-- **`decode_page`.** For a well-formed form with no deferred part and ANY page
that contains exactly its controls — laid out however its developer likes —
and ANY interaction a user has with that page, decoding what the browser
submits is decoding the form's own entries for that interaction. The page's
layout, and the order its controls appear in, change nothing. -/
theorem decode_page {α : Type} (F : Form ε α) (hwf : F.wf = true) (hF : F.closed = true)
    (v : View ε) (h : Html) (hc : F.Conforms v h) (u : Interaction) :
    decode F (walk u h) = F.decodeEntries (F.emits v.raw u []) := by
  have hpaths := controls_paths F hwf
  have hE : ∀ e ∈ F.emits v.raw u [], e.1 ≠ [] := by
    intro e he
    rw [emits_eq] at he
    obtain ⟨k, hk⟩ := mem_emitsOf he
    exact hpaths _ hk
  have hw : (walk u h).Perm ((F.emits v.raw u []).map wk) := by
    have := walk_conforms F v h hc u
    rwa [Form.expected, expected_entries v.raw u _ hpaths, ← emits_eq] at this
  obtain ⟨hp, hperm⟩ := parseKeys_perm _ _ hw hE
  unfold decode
  rw [hp]
  exact decodeEntries_perm F hF v.raw u hperm

/-! ## What each control submits, it admits -/

theorem filterMap_ite_value (P : String → Bool) :
    ∀ (os : List Opt), os.filterMap (fun o => if P o.value then some o.value else none) = (os.map (·.value)).filter P
  | [] => rfl
  | o :: os => by
    have ih := filterMap_ite_value P os
    by_cases h : P o.value <;> simp [List.filterMap_cons, h, ih, List.filter_cons]

theorem nodup_filter_eq (x : String) : ∀ (l : List String), l.Nodup →
    l.filter (fun v => v == x) = if x ∈ l then [x] else []
  | [] => fun _ => rfl
  | a :: l => by
    intro hn
    have ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have ih := nodup_filter_eq x l hl
    by_cases hax : a = x
    · subst hax
      have : l.filter (fun v => v == a) = [] := by rw [ih]; simp [ha]
      simp [List.filter_cons, this]
    · simp [List.filter_cons, hax, ih]
      by_cases hx : x ∈ l <;> simp [hx, Ne.symm hax]

theorem noNewline_strip (s : String) : noNewline (stripNewlines s) = true := by
  simp only [noNewline, stripNewlines, String.toList_ofList, List.all_eq_true]
  intro c hc
  exact (List.mem_filter.mp hc).2

theorem number_admits (s : String) : Kind.admits .number [sanitizeNumber s] = true := by
  unfold sanitizeNumber
  split <;> simp_all [Kind.admits]

theorem pickOption_mem (ch : Option (List String)) (os : List (String × Bool)) (h : os ≠ []) :
    ∃ o ∈ os, pickOption ch os = [o.1] := by
  unfold pickOption
  split
  · rename_i o ho
    simp only [Option.bind_eq_some_iff] at ho
    obtain ⟨_, _, ho⟩ := ho
    exact ⟨o, List.mem_of_find?_eq_some ho, rfl⟩
  · split
    · rename_i o ho
      exact ⟨o, List.mem_reverse.mp (List.mem_of_find?_eq_some ho), rfl⟩
    · split
      · rename_i o ho
        exact ⟨o, List.mem_of_mem_head? ho, rfl⟩
      · rename_i hh
        cases os with
        | nil => exact absurd rfl h
        | cons a _ => simp at hh

theorem beq_str_comm (x y : String) : (x == y) = (y == x) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
theorem beq_some_comm (x y : String) : (some x == some y) = (y == x) := by
  have : (some x == some y) = (x == y) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Option.some.injEq]
  rw [this, beq_str_comm]
theorem beq_opt_comm (x : Option String) (y : String) : (some y == x) = (x == some y) := by
  cases x with
  | none => rfl
  | some x => rw [beq_some_comm, beq_some_comm, beq_str_comm]

theorem beq_pair_comm (w a b : String) : (some (w, a) == some (w, b)) = (b == a) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq, true_and]
  exact ⟨Eq.symm, Eq.symm⟩

theorem isPerm_self (l : List String) : l.isPerm l = true := List.isPerm_iff.mpr (List.Perm.refl l)

theorem single_admits_of_mem {os : List Opt} {x : String} (h : x ∈ os.map (·.value)) :
    os.any (·.value == x) = true := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
  exact List.any_eq_true.mpr ⟨o, ho, by simp⟩

/-- A radio group under one name submits at most the one value that is checked. -/
theorem radio_emit (u : Interaction) (w : String) (cur : List String) (os : List Opt)
    (hn : (os.map (·.value)).Nodup) :
    (Kind.radio os).emit u w cur = [] ∨ ∃ x ∈ os.map (·.value), (Kind.radio os).emit u w cur = [x] := by
  have key : ∀ (X : Option String), (os.filterMap fun o => if (X == some o.value) = true then some o.value else none) = [] ∨
      ∃ x ∈ os.map (·.value), (os.filterMap fun o => if (X == some o.value) = true then some o.value else none) = [x] := by
    intro X
    cases X with
    | none => left; simp
    | some x =>
      have e : (os.filterMap fun o => if (some x == some o.value) = true then some o.value else none) =
          (os.map (·.value)).filter (fun v => v == x) := by
        rw [← filterMap_ite_value]
        congr 1; funext o
        rw [beq_some_comm]
      rw [e, nodup_filter_eq x _ hn]
      by_cases hx : x ∈ os.map (·.value)
      · right; exact ⟨x, hx, by simp [hx]⟩
      · left; simp [hx]
  simp only [Kind.emit, checkedNow]
  cases hch : u.chosen w with
  | some vs => simpa using key vs.head?
  | none =>
    simp only
    have := key cur.head?
    have e : (os.filterMap fun o => if (some o.value == cur.head?) = true then some o.value else none) =
        (os.filterMap fun o => if (cur.head? == some o.value) = true then some o.value else none) := by
      congr 1; funext o; rw [beq_opt_comm]
    rw [e]; exact this

/-- **What a well-formed control submits, it admits** — after putting it in
its own order, which leaves it as it is. A set of submit buttons needs the
submitter to be one of them. -/
theorem emit_admits (u : Interaction) (w : String) (cur : List String) (k : Kind) (hk : k.wf = true)
    (hs : ∀ os, k = .submit os → ∃ o ∈ os, u.submitter = some (w, o.value)) :
    k.admits (k.canon (k.emit u w cur)) = true ∧ (k.emit u w cur).isPerm (k.canon (k.emit u w cur)) = true := by
  cases k with
  | line => simp [Kind.canon, Kind.emit, Kind.admits, noNewline_strip, isPerm_self]
  | area | hidden => simp [Kind.canon, Kind.emit, Kind.admits, isPerm_self]
  | number => simp [Kind.canon, Kind.emit, number_admits, isPerm_self]
  | checkbox v =>
    simp only [Kind.canon, Kind.emit, isPerm_self, and_true]
    split <;> simp [Kind.admits]
  | select os =>
    simp only [Kind.wf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hk
    obtain ⟨o, ho, he⟩ := pickOption_mem (u.chosen w) (os.map fun o => (o.value, some o.value == cur.head?))
      (by simpa using hk.1)
    simp only [Kind.canon, Kind.emit, he, isPerm_self, and_true, Kind.admits]
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact single_admits_of_mem (List.mem_map.mpr ⟨o', ho', rfl⟩)
  | radio os =>
    simp only [Kind.wf, decide_eq_true_eq] at hk
    simp only [Kind.canon, isPerm_self, and_true]
    rcases radio_emit u w cur os hk with h | ⟨x, hx, h⟩
    · rw [h]; rfl
    · rw [h]; simp only [Kind.admits]; exact single_admits_of_mem hx
  | checkboxes os =>
    simp only [Kind.wf, decide_eq_true_eq] at hk
    have e : (Kind.checkboxes os).emit u w cur = (os.map (·.value)).filter
        (fun v => checkedNow u false w v (cur.contains v)) := by
      simp only [Kind.emit]; exact filterMap_ite_value (fun v => checkedNow u false w v (cur.contains v)) os
    have hc : (Kind.checkboxes os).canon ((Kind.checkboxes os).emit u w cur) = (Kind.checkboxes os).emit u w cur := by
      rw [e]
      simp only [Kind.canon]
      apply List.filter_congr
      intro x hx
      simp [List.mem_filter, hx]
    rw [hc]
    refine ⟨?_, isPerm_self _⟩
    simp only [Kind.admits]
    rw [e]
    exact List.isSublist_iff_sublist.mpr List.filter_sublist
  | submit os =>
    simp only [Kind.wf, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨o, ho, hsub⟩ := hs os rfl
    have e : (Kind.submit os).emit u w cur = (os.map (·.value)).filter (fun v => v == o.value) := by
      simp only [Kind.emit, hsub]
      rw [← filterMap_ite_value]
      congr 1; funext o'
      rw [beq_pair_comm]
    have hmem : o.value ∈ os.map (·.value) := List.mem_map.mpr ⟨o, ho, rfl⟩
    simp only [Kind.canon, isPerm_self, and_true]
    rw [e, nodup_filter_eq _ _ hk.2, ite_eq_left hmem]
    exact single_admits_of_mem hmem

/-! ## A page's submission is never refused -/

theorem controls_sublist_claims {α : Type} (F : Form ε α) :
    ∀ pre, ((F.controls pre).map (·.1)).Sublist ((F.claims pre).map (·.path)) := by
  induction F with
  | here c => intro pre; simp [Form.controls, Form.claims]
  | pair x y ihx ihy => intro pre; simpa [Form.controls, Form.claims] using (ihx pre).append (ihy pre)
  | conv _ _ _ x ih => intro pre; exact ih pre
  | scope s x ih => intro pre; exact ih (pre ++ [s])
  | present x ih => intro pre; exact ih pre
  | _ => intro pre; simp [Form.controls]

/-- In a well-formed form no two controls share a path. -/
theorem controls_distinct {α : Type} (F : Form ε α) (hwf : F.wf = true) :
    ((F.controls []).map (·.1)).Pairwise (· ≠ ·) := by
  simp only [Form.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  apply ((hwf.1.1.2).sublist (controls_sublist_claims F [])).imp
  intro a b hab heq
  subst heq
  have : List.isPrefixOf a a = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl a)
  rw [this] at hab; cases hab.1

theorem valuesAt_append (es es' : List (Path × String)) (p : Path) :
    valuesAt (es ++ es') p = valuesAt es p ++ valuesAt es' p := by
  simp [valuesAt, List.filter_append]

theorem valuesAt_map_same (vs : List String) (p : Path) : valuesAt (vs.map (p, ·)) p = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simpa [valuesAt, List.filter_cons] using ih

theorem valuesAt_map_other (vs : List String) {p q : Path} (h : q ≠ p) : valuesAt (vs.map (q, ·)) p = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [valuesAt, List.filter_cons, h]

theorem valuesAt_emitsOf_away (raw : Raw) (u : Interaction) (p : Path) :
    ∀ (l : List (Path × Kind)), (∀ x ∈ l, x.1 ≠ p) → valuesAt (emitsOf raw u l) p = []
  | [], _ => rfl
  | (q, k) :: l, h => by
    simp only [emitsOf, List.flatMap_cons] at *
    rw [valuesAt_append, valuesAt_map_other _ (h (q, k) (by simp))]
    exact valuesAt_emitsOf_away raw u p l (fun x hx => h x (by simp [hx]))

theorem valuesAt_emitsOf (raw : Raw) (u : Interaction) :
    ∀ (l : List (Path × Kind)), (l.map (·.1)).Pairwise (· ≠ ·) → ∀ p k, (p, k) ∈ l →
      valuesAt (emitsOf raw u l) p = k.emit u (Path.wire p) (raw p)
  | [], _, _, _, h => by simp at h
  | (q, k') :: l, hd, r, k, h => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hd
    simp only [emitsOf, List.flatMap_cons]
    rw [valuesAt_append]
    simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h
      rw [valuesAt_map_same]
      have := valuesAt_emitsOf_away raw u q l (fun x hx he => hd.1 x.1 ⟨x, hx, rfl⟩ he.symm)
      simp only [emitsOf] at this
      rw [this, List.append_nil]
    · have hpq : q ≠ r := fun he => hd.1 r ⟨(r, k), h, rfl⟩ he
      rw [valuesAt_map_other _ hpq, List.nil_append]
      exact valuesAt_emitsOf raw u l hd.2 r k h

theorem read_not_refused {α : Type} (look : Path → List String) (es : List (Path × String)) (F : Form ε α) :
    ∀ pre, (∀ x ∈ F.controls pre, x.2.admits (x.2.canon (look x.1)) = true ∧
        (look x.1).isPerm (x.2.canon (look x.1)) = true) →
      (F.read look es pre).isRefused = false := by
  induction F with
  | here c =>
    intro pre h
    have := h (pre, c.kind) (by simp [Form.controls])
    simp only [Form.read, Control.readAt]
    rw [dite_eq_left this]
    split <;> rfl
  | pair x y ihx ihy =>
    intro pre h
    have hx := ihx pre (fun z hz => h z (by simp [Form.controls, hz]))
    have hy := ihy pre (fun z hz => h z (by simp [Form.controls, hz]))
    simp only [Form.read]
    revert hx hy
    cases Form.read look es pre x <;> cases Form.read look es pre y <;> simp [Outcome.both, Outcome.isRefused]
  | conv _ _ _ x ih =>
    intro pre h
    have := ih pre h
    simp only [Form.read]
    revert this; cases Form.read look es pre x <;> simp [Outcome.map, Outcome.isRefused]
  | scope s x ih => intro pre h; exact ih (pre ++ [s]) h
  | present x ih =>
    intro pre h
    have := ih pre h
    simp only [Form.read]
    revert this; cases Form.read look es pre x <;> simp [Outcome.map, Outcome.isRefused]
  | _ => intro pre _; rfl

theorem mem_submitFields {α : Type} {F : Form ε α} {p : Path} {os : List Opt}
    (h : (p, Kind.submit os) ∈ F.controls []) : (p, os) ∈ F.submitFields := by
  simp only [Form.submitFields, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-- **The form's own entries are never refused** — for a well-formed form and
a submission one of its buttons activated. -/
theorem emits_not_refused {α : Type} (F : Form ε α) (hwf : F.wf = true) (raw : Raw) (u : Interaction)
    (hu : F.Activates u) : (F.decodeEntries (F.emits raw u [])).isRefused = false := by
  have hown : ∀ e ∈ F.emits raw u [], (F.claims []).any (·.owns e.1) = true := by
    intro e he
    rw [emits_eq] at he
    obtain ⟨k, hk⟩ := mem_emitsOf he
    exact List.any_eq_true.mpr ⟨_, claims_controls F [] _ hk, by simp [Form.Claim.owns]⟩
  have hnone : (F.emits raw u []).find? (fun e => !(F.claims []).any (·.owns e.1)) = none :=
    List.find?_eq_none.mpr fun x hx => by simp [hown x hx]
  unfold Form.decodeEntries Form.decodeAt
  rw [hnone]
  apply read_not_refused
  intro x hx
  rw [emits_eq, valuesAt_emitsOf raw u _ (controls_distinct F hwf) x.1 x.2 hx]
  simp only [Form.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  apply emit_admits u _ _ x.2 (hwf.1.2 x hx)
  intro os hos
  obtain ⟨o, ho, hs⟩ := hu x.1 os (mem_submitFields (by rw [← hos]; exact hx))
  exact ⟨o, ho, hs⟩

/-- **`page_never_refused`**: whatever a user does with a page that contains
the form's controls, if one of its buttons sends it, the handler is not handed
a refusal. This is the theorem the 2026-10-22 defect violates: the page that
was served sent no `max_messages`, and the handler refused it. -/
theorem page_never_refused {α : Type} (F : Form ε α) (hwf : F.wf = true) (hF : F.closed = true)
    (v : View ε) (h : Html) (hc : F.Conforms v h) (u : Interaction) (hu : F.Activates u) :
    (decode F (walk u h)).isRefused = false := by
  rw [decode_page F hwf hF v h hc u]
  exact emits_not_refused F hwf v.raw u hu

/-- **`page_reads_inputs`**: and each control reads exactly what it holds after
the interaction — its `emit` — so the decoded value is built from the user's
input, control by control. -/
theorem page_reads_inputs {α : Type} (F : Form ε α) (hwf : F.wf = true) (hF : F.closed = true)
    (v : View ε) (h : Html) (hc : F.Conforms v h) (u : Interaction) :
    decode F (walk u h) =
      F.read (fun p => valuesAt (F.emits v.raw u []) p) (F.emits v.raw u []) [] ∧
    ∀ x ∈ F.controls [], valuesAt (F.emits v.raw u []) x.1 = x.2.emit u (Path.wire x.1) (v.raw x.1) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [decode_page F hwf hF v h hc u]
    have hown : ∀ e ∈ F.emits v.raw u [], (F.claims []).any (·.owns e.1) = true := by
      intro e he
      rw [emits_eq] at he
      obtain ⟨k, hk⟩ := mem_emitsOf he
      exact List.any_eq_true.mpr ⟨_, claims_controls F [] _ hk, by simp [Form.Claim.owns]⟩
    have hnone : (F.emits v.raw u []).find? (fun e => !(F.claims []).any (·.owns e.1)) = none :=
      List.find?_eq_none.mpr fun x hx => by simp [hown x hx]
    unfold Form.decodeEntries Form.decodeAt
    rw [hnone]
  · rw [emits_eq]; exact valuesAt_emitsOf v.raw u _ (controls_distinct F hwf) x.1 x.2 hx

/-! ## decode ∘ submit = id -/

theorem write_paths {α : Type} (F : Form ε α) :
    ∀ pre a es, F.write pre a = some es → ∀ e ∈ es, ∃ k, (e.1, k) ∈ F.controls pre := by
  induction F with
  | here c =>
    intro pre a es h e he
    simp only [Form.write, Option.some.injEq] at h
    subst h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    exact ⟨c.kind, by simp [Form.controls]⟩
  | unit => intro pre a es h e he; simp [Form.write] at h; subst h; simp at he
  | nil => intro pre a es h e he; simp only [Form.write] at h; split at h <;> simp_all
  | pair x y ihx ihy =>
    intro pre ab es h e he
    obtain ⟨a, b⟩ := ab
    simp only [Form.write, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ea, hea, eb, heb, rfl⟩ := h
    rcases List.mem_append.mp he with he | he
    · obtain ⟨k, hk⟩ := ihx pre a ea hea e he; exact ⟨k, by simp [Form.controls, hk]⟩
    · obtain ⟨k, hk⟩ := ihy pre b eb heb e he; exact ⟨k, by simp [Form.controls, hk]⟩
  | conv to of law x ih =>
    intro pre b es h e he
    simp only [Form.write, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, ha⟩ := h
    exact ih pre a es ha e he
  | scope s x ih => intro pre a es h e he; exact ih (pre ++ [s]) a es h e he
  | absent => intro pre a es h e he; cases a <;> simp [Form.write] at h; subst h; simp at he
  | present x ih =>
    intro pre a es h e he
    cases a with
    | none => simp [Form.write] at h
    | some a => exact ih pre a es h e he
  | rest => intro pre a es h; simp [Form.write] at h

theorem readAt_toValues {τ : Type} (c : Control ε τ) (p : Path) (a : τ) :
    c.readAt p (c.toValues a) = .ok a := by
  unfold Control.readAt
  simp only [c.toValues_canon]
  rw [dite_eq_left ⟨c.toValues_admits a, isPerm_self _⟩, c.read_toValues a]

/-- **What a form writes for a value, it reads back as that value** — the
form-level half of `decode ∘ submit = id`, for any lookup that agrees with
the written entries at the form's controls. -/
theorem read_write {α : Type} (F : Form ε α) :
    ∀ pre a es (look : Path → List String) (es' : List (Path × String)),
      ((F.controls pre).map (·.1)).Pairwise (· ≠ ·) → F.write pre a = some es →
      (∀ x ∈ F.controls pre, look x.1 = valuesAt es x.1) → F.read look es' pre = .ok a := by
  induction F with
  | here c =>
    intro pre a es look es' _ h hl
    simp only [Form.write, Option.some.injEq] at h
    subst h
    have := hl (pre, c.kind) (by simp [Form.controls])
    simp only [Form.read, this, valuesAt_map_same, readAt_toValues]
  | unit => intro pre a _ _ _ _ _ _; rfl
  | nil =>
    intro pre a es look es' _ h _
    simp only [Form.write] at h
    split at h
    · rename_i he; simp only [List.isEmpty_iff] at he; subst he; rfl
    · cases h
  | pair x y ihx ihy =>
    intro pre ab es look es' hd h hl
    obtain ⟨a, b⟩ := ab
    simp only [Form.write, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ea, hea, eb, heb, rfl⟩ := h
    simp only [Form.controls, List.map_append, List.pairwise_append] at hd
    have hx : x.read look es' pre = .ok a := by
      apply ihx pre a ea look es' hd.1 hea
      intro z hz
      rw [hl z (by simp [Form.controls, hz]), valuesAt_append]
      have : valuesAt eb z.1 = [] := by
        simp only [valuesAt, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
        intro e he hez
        obtain ⟨k, hk⟩ := write_paths y pre b eb heb e he
        exact hd.2.2 z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩) e.1 (List.mem_map.mpr ⟨_, hk, rfl⟩) hez.symm
      rw [this, List.append_nil]
    have hy : y.read look es' pre = .ok b := by
      apply ihy pre b eb look es' hd.2.1 heb
      intro z hz
      rw [hl z (by simp [Form.controls, hz]), valuesAt_append]
      have : valuesAt ea z.1 = [] := by
        simp only [valuesAt, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
        intro e he hez
        obtain ⟨k, hk⟩ := write_paths x pre a ea hea e he
        exact hd.2.2 e.1 (List.mem_map.mpr ⟨_, hk, rfl⟩) z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩) hez
      rw [this, List.nil_append]
    simp [Form.read, hx, hy, Outcome.both]
  | conv to of law x ih =>
    intro pre b es look es' hd h hl
    simp only [Form.write, Option.bind_eq_some_iff] at h
    obtain ⟨a, hof, ha⟩ := h
    simp [Form.read, ih pre a es look es' hd ha hl, Outcome.map, law a b hof]
  | scope s x ih => intro pre a es look es' hd h hl; exact ih (pre ++ [s]) a es look es' hd h hl
  | absent =>
    intro pre a es look es' _ h _
    cases a with
    | none => rfl
    | some _ => simp [Form.write] at h
  | present x ih =>
    intro pre a es look es' hd h hl
    cases a with
    | none => simp [Form.write] at h
    | some a => simp [Form.read, ih pre a es look es' hd h hl, Outcome.map]
  | rest => intro pre a es look es' _ h; simp [Form.write] at h

theorem claimed_of_controls {α : Type} (F : Form ε α) (es : List (Path × String))
    (h : ∀ e ∈ es, ∃ k, (e.1, k) ∈ F.controls []) :
    es.find? (fun e => !(F.claims []).any (·.owns e.1)) = none := by
  apply List.find?_eq_none.mpr
  intro e he
  obtain ⟨k, hk⟩ := h e he
  have : (F.claims []).any (·.owns e.1) = true :=
    List.any_eq_true.mpr ⟨_, claims_controls F [] _ hk, by simp [Form.Claim.owns]⟩
  simp [this]

/-- **`decode_write`: decoding what the controls send for a value gives the
value** — at the level of entries. -/
theorem decode_write {α : Type} (F : Form ε α) (hwf : F.wf = true) (a : α) (es : List (Path × String))
    (h : F.write [] a = some es) : F.decodeEntries es = .ok a := by
  unfold Form.decodeEntries Form.decodeAt
  rw [claimed_of_controls F es (write_paths F [] a es h)]
  exact read_write F [] a es _ es (controls_distinct F hwf) h (fun _ _ => rfl)

/-! ## An untouched page sends what it holds -/

theorem strip_of_noNewline {v : String} (h : noNewline v = true) : stripNewlines v = v := by
  simp only [noNewline, List.all_eq_true] at h
  simp only [stripNewlines]
  rw [List.filter_eq_self.mpr (fun c hc => h c hc), String.ofList_toList]

theorem flag_find (os : List Opt) (v : String) (hv : v ∈ os.map (·.value)) :
    ∃ o, ((os.map fun o => (o.value, o.value == v)).reverse.find? (·.2)) = some o ∧ o.1 = v := by
  have hex : ∃ x ∈ (os.map fun o => (o.value, o.value == v)).reverse, x.2 = true := by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
    exact ⟨(o.value, true), List.mem_reverse.mpr (List.mem_map.mpr ⟨o, ho, by simp⟩), rfl⟩
  cases hf : (os.map fun o => (o.value, o.value == v)).reverse.find? (·.2) with
  | none =>
    obtain ⟨x, hx, hx2⟩ := hex
    exact absurd hx2 (by simpa using List.find?_eq_none.mp hf x hx)
  | some o =>
    refine ⟨o, rfl, ?_⟩
    have h2 := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    obtain ⟨o', _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    simpa using h2

theorem radio_untouched (s : Option (String × String)) (w : String) (os : List Opt) (v : String)
    (hk : (os.map (·.value)).Nodup) (hv : v ∈ os.map (·.value)) :
    (Kind.radio os).emit (Interaction.untouched s) w [v] = [v] := by
  simp only [Kind.emit, checkedNow, Interaction.untouched, List.head?_cons, beq_some_comm,
    filterMap_ite_value (fun x => v == x) os]
  have : (fun x => v == x) = (fun x => x == v) := by funext x; rw [beq_str_comm]
  rw [this, nodup_filter_eq _ _ hk, ite_eq_left hv]

/-- **An untouched control sends what it holds** — in its own order. A set of
submit buttons sends what the submitter says. -/
theorem emit_untouched (s : Option (String × String)) (w : String) (k : Kind) (hk : k.wf = true)
    (vs : List String) (ha : k.admits (k.canon vs) = true)
    (hs : ∀ os, k = .submit os → s = vs.head?.map (w, ·)) :
    k.emit (Interaction.untouched s) w vs = k.canon vs := by
  cases k with
  | line =>
    match vs, ha with
    | [v], ha => simp only [Kind.canon, Kind.admits] at ha; simp [Kind.emit, Interaction.untouched, Kind.canon, strip_of_noNewline ha]
  | area | hidden =>
    match vs, ha with
    | [v], _ => simp [Kind.emit, Interaction.untouched, Kind.canon]
  | number =>
    match vs, ha with
    | [v], ha =>
      simp only [Kind.canon, Kind.admits, Bool.or_eq_true, beq_iff_eq] at ha
      simp only [Kind.emit, Interaction.untouched, Kind.canon, Option.getD_none, List.head?_cons, Option.getD_some,
        sanitizeNumber]
      rcases ha with rfl | ha
      · have : validFloat "" = false := by decide
        simp [this]
      · simp [ha]
  | checkbox w' =>
    match vs, ha with
    | [], _ => simp [Kind.emit, Interaction.untouched, checkedNow, Kind.canon]
    | [v], ha =>
      simp only [Kind.canon, Kind.admits, beq_iff_eq] at ha; subst ha
      simp [Kind.emit, Interaction.untouched, checkedNow, Kind.canon]
  | select os =>
    match vs, ha with
    | [v], ha =>
      simp only [Kind.canon, Kind.admits, List.any_eq_true, beq_iff_eq] at ha
      obtain ⟨o, ho, rfl⟩ := ha
      obtain ⟨o', hf, he⟩ := flag_find os o.value (List.mem_map.mpr ⟨o, ho, rfl⟩)
      simp [Kind.emit, Interaction.untouched, pickOption, Kind.canon]
      rw [hf]
      simp [he]
  | radio os =>
    simp only [Kind.wf, decide_eq_true_eq] at hk
    have e : ∀ (X : Option String), (os.filterMap fun o =>
        if checkedNow (Interaction.untouched s) true w o.value (some o.value == X) then some o.value else none) =
        (os.map (·.value)).filter (fun v => some v == X) := by
      intro X; rw [← filterMap_ite_value]; rfl
    match vs, ha with
    | [], _ =>
      simp only [Kind.emit, e, Kind.canon, List.head?_nil]
      simp [checkedNow, Interaction.untouched]
    | [v], ha =>
      simp only [Kind.canon, Kind.admits, List.any_eq_true, beq_iff_eq] at ha
      obtain ⟨o, ho, rfl⟩ := ha
      exact radio_untouched s w os o.value hk (List.mem_map.mpr ⟨o, ho, rfl⟩)
  | checkboxes os =>
    simp only [Kind.emit, Kind.canon, checkedNow, Interaction.untouched]
    exact filterMap_ite_value (fun v => vs.contains v) os
  | submit os =>
    simp only [Kind.wf, Bool.and_eq_true, decide_eq_true_eq] at hk
    match vs, ha with
    | [v], ha =>
      have hsv := hs os rfl
      simp only [List.head?_cons, Option.map_some] at hsv
      simp only [Kind.canon, Kind.admits, List.any_eq_true, beq_iff_eq] at ha
      obtain ⟨o, ho, rfl⟩ := ha
      simp only [Kind.emit, Interaction.untouched, hsv, Kind.canon]
      have : os.filterMap (fun o' => if (some (w, o.value) == some (w, o'.value)) = true then some o'.value else none)
          = (os.map (·.value)).filter (fun x => x == o.value) := by
        rw [← filterMap_ite_value]; congr 1; funext o'; rw [beq_pair_comm]
      rw [this, nodup_filter_eq _ _ hk.2, ite_eq_left (List.mem_map.mpr ⟨o, ho, rfl⟩)]

/-! ## From "read did not refuse" back to each control -/

theorem readAt_not_refused {τ : Type} {c : Control ε τ} {p : Path} {vs : List String}
    (h : (c.readAt p vs).isRefused = false) :
    c.kind.admits (c.kind.canon vs) = true ∧ vs.isPerm (c.kind.canon vs) = true := by
  unfold Control.readAt at h
  dsimp only at h
  split at h
  · assumption
  · simp [Outcome.isRefused] at h

theorem read_valid {α : Type} (look : Path → List String) (es : List (Path × String)) (F : Form ε α) :
    ∀ pre, (F.read look es pre).isRefused = false → ∀ x ∈ F.controls pre,
      x.2.admits (x.2.canon (look x.1)) = true ∧ (look x.1).isPerm (x.2.canon (look x.1)) = true := by
  induction F with
  | here c =>
    intro pre h x hx
    simp only [Form.controls, List.mem_singleton] at hx
    subst hx
    exact readAt_not_refused h
  | pair x y ihx ihy =>
    intro pre h z hz
    simp only [Form.read] at h
    simp only [Form.controls, List.mem_append] at hz
    have hx : (Form.read look es pre x).isRefused = false := by
      revert h; cases Form.read look es pre x <;> cases Form.read look es pre y <;> simp [Outcome.both, Outcome.isRefused]
    have hy : (Form.read look es pre y).isRefused = false := by
      revert h; cases Form.read look es pre x <;> cases Form.read look es pre y <;> simp [Outcome.both, Outcome.isRefused]
    rcases hz with hz | hz
    · exact ihx pre hx z hz
    · exact ihy pre hy z hz
  | conv _ _ _ x ih =>
    intro pre h
    apply ih pre
    simp only [Form.read] at h; revert h; cases Form.read look es pre x <;> simp [Outcome.map, Outcome.isRefused]
  | scope s x ih => intro pre h; exact ih (pre ++ [s]) h
  | present x ih =>
    intro pre h
    apply ih pre
    simp only [Form.read] at h; revert h; cases Form.read look es pre x <;> simp [Outcome.map, Outcome.isRefused]
  | _ => intro pre _ x hx; simp [Form.controls] at hx

/-! ## Per-key agreement is agreement up to order -/

theorem count_valuesAt (p : Path) (v : String) :
    ∀ (es : List (Path × String)), es.count (p, v) = (valuesAt es p).count v
  | [] => rfl
  | (q, w) :: es => by
    have ih := count_valuesAt p v es
    by_cases hq : q = p
    · subst hq
      by_cases hw : w = v
      · subst hw; simp [valuesAt, List.count_cons, ih]
      · simp [valuesAt, List.count_cons, ih, hw]
    · simp [valuesAt, List.count_cons, hq, ih]

theorem perm_of_valuesAt {es es' : List (Path × String)} (h : ∀ p, (valuesAt es p).Perm (valuesAt es' p)) :
    es.Perm es' := by
  apply List.perm_iff_count.mpr
  intro ⟨p, v⟩
  rw [count_valuesAt, count_valuesAt]
  exact (h p).count_eq v

/-! ## Claims of a closed form are its controls -/

theorem claims_closed {α : Type} (F : Form ε α) (hF : F.closed = true) :
    ∀ pre, ∀ c ∈ F.claims pre, c.isPrefix = false ∧ ∃ k, (c.path, k) ∈ F.controls pre := by
  induction F with
  | here c => intro pre x hx; simp [Form.claims] at hx; subst hx; exact ⟨rfl, c.kind, by simp [Form.controls]⟩
  | pair x y ihx ihy =>
    simp only [Form.closed, Bool.and_eq_true] at hF
    intro pre c hc
    simp only [Form.claims, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨h1, k, hk⟩ := ihx hF.1 pre c hc; exact ⟨h1, k, by simp [Form.controls, hk]⟩
    · obtain ⟨h1, k, hk⟩ := ihy hF.2 pre c hc; exact ⟨h1, k, by simp [Form.controls, hk]⟩
  | conv _ _ _ x ih => intro pre; exact ih (by simpa [Form.closed] using hF) pre
  | scope s x ih => intro pre; exact ih (by simpa [Form.closed] using hF) (pre ++ [s])
  | present x ih => intro pre; exact ih (by simpa [Form.closed] using hF) pre
  | rest => simp [Form.closed] at hF
  | _ => intro pre c hc; simp [Form.claims] at hc

theorem claimed_closed {α : Type} (F : Form ε α) (hF : F.closed = true) (es : List (Path × String))
    (h : es.find? (fun e => !(F.claims []).any (·.owns e.1)) = none) :
    ∀ e ∈ es, ∃ k, (e.1, k) ∈ F.controls [] := by
  intro e he
  have := List.find?_eq_none.mp h e he
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true] at this
  obtain ⟨c, hc, ho⟩ := this
  obtain ⟨hp, k, hk⟩ := claims_closed F hF [] c hc
  simp [Form.Claim.owns, hp] at ho
  exact ⟨k, ho ▸ hk⟩

/-! ## Decoding up to order, generally -/

theorem decodeEntries_perm' {α : Type} (F : Form ε α) (hF : F.closed = true)
    {es es' : List (Path × String)} (h : es.Perm es') (hcl : ∀ e ∈ es', ∃ k, (e.1, k) ∈ F.controls []) :
    F.decodeEntries es = F.decodeEntries es' := by
  unfold Form.decodeEntries Form.decodeAt
  rw [claimed_of_controls F es (fun e he => hcl e (h.mem_iff.mp he)), claimed_of_controls F es' hcl]
  exact read_congr _ _ _ _ (valuesAt_perm h) F hF []

/-! ## The submitter of a sent page -/

/-- The submitter a submission names: the value at the form's submit control. -/
def submitterOf {α : Type} (F : Form ε α) (es : List (Path × String)) : Option (String × String) :=
  match F.submitFields with
  | (p, _) :: _ => (valuesAt es p).head?.map (Path.wire p, ·)
  | [] => none

theorem submitFields_single {α : Type} (F : Form ε α) (hwf : F.wf = true) {p : Path} {os : List Opt}
    (h : (p, Kind.submit os) ∈ F.controls []) : F.submitFields = [(p, os)] := by
  simp only [Form.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hlen : (F.submitFields).length ≤ 1 := by
    have e : F.submitFields.length = ((F.controls []).filter (Form.isSubmit ·.2)).length := by
      simp only [Form.submitFields]
      induction F.controls [] with
      | nil => rfl
      | cons x l ih =>
        obtain ⟨q, k⟩ := x
        cases k <;> simp [List.filterMap_cons, List.filter_cons, Form.isSubmit, ih]
    rw [e]; exact hwf.2
  have hm := mem_submitFields h
  match hs : F.submitFields, hlen with
  | [], _ => rw [hs] at hm; cases hm
  | [x], _ => rw [hs] at hm; simp at hm; rw [hm]

/-- **The untouched page sends what it was filled with** — up to the order of
its controls. -/
theorem emits_untouched {α : Type} (F : Form ε α) (hwf : F.wf = true) (_hF : F.closed = true)
    (es : List (Path × String)) (hcl : ∀ e ∈ es, ∃ k, (e.1, k) ∈ F.controls [])
    (hv : ∀ x ∈ F.controls [], x.2.admits (x.2.canon (valuesAt es x.1)) = true ∧
      (valuesAt es x.1).isPerm (x.2.canon (valuesAt es x.1)) = true) :
    (F.emits (valuesAt es) (Interaction.untouched (submitterOf F es)) []).Perm es := by
  apply perm_of_valuesAt
  intro p
  rw [emits_eq]
  by_cases hp : ∃ k, (p, k) ∈ F.controls []
  · obtain ⟨k, hk⟩ := hp
    rw [valuesAt_emitsOf _ _ _ (controls_distinct F hwf) p k hk]
    have hwf0 := hwf
    simp only [Form.wf, Bool.and_eq_true, List.all_eq_true] at hwf
    have hkwf := hwf.1.2 (p, k) hk
    have ⟨ha, hperm⟩ := hv (p, k) hk
    rw [emit_untouched _ _ k hkwf _ ha]
    · exact (List.isPerm_iff.mp hperm).symm
    · intro os hos
      subst hos
      rw [submitterOf, submitFields_single F hwf0 hk]
  · simp only [not_exists] at hp
    rw [valuesAt_emitsOf_away _ _ p _ (fun x hx he => hp x.2 (he ▸ hx))]
    have : valuesAt es p = [] := by
      simp only [valuesAt, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro e he hep
      obtain ⟨k, hk⟩ := hcl e he
      exact hp k (hep ▸ hk)
    rw [this]

/-- **`decode_fill` — decode ∘ submit = id.** Fill a page with a value (`Form.fill`),
lay it out however (`Conforms`), let the user send it untouched with the
button the value names: the handler decodes exactly that value. -/
theorem decode_fill {α : Type} (F : Form ε α) (hwf : F.wf = true) (hF : F.closed = true)
    (a : α) (es : List (Path × String)) (hw : F.write [] a = some es)
    (h : Html) (hc : F.Conforms { raw := valuesAt es } h) :
    decode F (walk (Interaction.untouched (submitterOf F es)) h) = .ok a := by
  rw [decode_page F hwf hF _ h hc]
  have hcl := write_paths F [] a es hw
  have hread := read_write F [] a es (valuesAt es) es (controls_distinct F hwf) hw (fun _ _ => rfl)
  have hv := read_valid (valuesAt es) es F [] (by rw [hread]; rfl)
  rw [decodeEntries_perm' F hF (emits_untouched F hwf hF es hcl hv) hcl]
  exact decode_write F hwf a es hw

/-! ## The converse: the decoder accepts nothing a page could not send -/

theorem parse?_some {k : String} {q : Path} (h : Path.parse? k = some q) : Path.wire q = k := by
  unfold Path.parse? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem parseKeys_wire : ∀ {es' : List (String × String)} {es : List (Path × String)},
    parseKeys es' = .ok es → es' = es.map wk ∧ ∀ e ∈ es, e.1 ≠ []
  | [], es, h => by simp [parseKeys] at h; cases h; simp
  | (k, v) :: es', es, h => by
    simp only [parseKeys, List.mapM_cons] at h
    split at h
    · rename_i s q hk
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i rest hrest
        cases h
        have ih := parseKeys_wire (es' := es') (es := rest) hrest
        refine ⟨?_, ?_⟩
        · simp [wk, parse?_some hk, ih.1]
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · simp
          · exact ih.2 e he
    · simp [bind, Except.bind] at h

/-- **`decode_producible`.** For a well-formed form with no deferred part: a
submission the decoder does not refuse is — up to order — exactly what any
page containing the form's controls sends when it is shown holding that
submission and sent untouched with the button the submission names. So the
decoder accepts nothing such a page could not have produced. -/
theorem decode_producible {α : Type} (F : Form ε α) (hwf : F.wf = true) (hF : F.closed = true)
    (es' : List (String × String)) (hd : (decode F es').isRefused = false) :
    ∃ es, parseKeys es' = .ok es ∧ ∀ h, F.Conforms { raw := valuesAt es } h →
      (walk (Interaction.untouched (submitterOf F es)) h).Perm es' := by
  unfold decode at hd
  split at hd
  · simp [Outcome.isRefused] at hd
  · rename_i es hp
    refine ⟨es, hp, fun h hc => ?_⟩
    obtain ⟨he', hne⟩ := parseKeys_wire hp
    unfold Form.decodeEntries Form.decodeAt at hd
    split at hd
    · simp [Outcome.isRefused] at hd
    · rename_i hnone
      have hcl := claimed_closed F hF es hnone
      have hv := read_valid (valuesAt es) es F [] hd
      have hpaths := controls_paths F hwf
      have hw := walk_conforms F { raw := valuesAt es } h hc (Interaction.untouched (submitterOf F es))
      rw [Form.expected, expected_entries _ _ _ hpaths, ← emits_eq] at hw
      rw [he']
      exact hw.trans ((emits_untouched F hwf hF es hcl hv).map wk)

/-- **`redisplay_resubmits`.** Showing a page again with what was sent
(`View.again`) and sending it again unchanged decodes as the first submission
did — the same value, or the same field errors. -/
theorem redisplay_resubmits {α : Type} (F : Form ε α) (hwf : F.wf = true) (hF : F.closed = true)
    (es' : List (String × String)) (hd : (decode F es').isRefused = false) (errs : List (Path × ε)) :
    ∃ es, parseKeys es' = .ok es ∧ ∀ h, F.Conforms (View.again es errs) h →
      decode F (walk (Interaction.untouched (submitterOf F es)) h) = decode F es' := by
  obtain ⟨es, hp, hall⟩ := decode_producible F hwf hF es' hd
  refine ⟨es, hp, fun h hc => ?_⟩
  have hperm := hall h hc
  obtain ⟨he', hne⟩ := parseKeys_wire hp
  rw [he'] at hperm
  have hE : ∀ e ∈ es, e.1 ≠ [] := hne
  obtain ⟨hp2, hperm2⟩ := parseKeys_perm _ es hperm hE
  have d1 : decode F es' = F.decodeEntries es := by simp [decode, hp]
  have d2 : decode F (walk (Interaction.untouched (submitterOf F es)) h) =
      F.decodeEntries ((walk (Interaction.untouched (submitterOf F es)) h).map unwk) := by
    simp [decode, hp2]
  rw [d1, d2]
  have hd' : (F.decodeEntries es).isRefused = false := by rw [← d1]; exact hd
  have hnone : es.find? (fun e => !(F.claims []).any (·.owns e.1)) = none := by
    unfold Form.decodeEntries Form.decodeAt at hd'
    split at hd'
    · simp [Outcome.isRefused] at hd'
    · assumption
  exact decodeEntries_perm' F hF hperm2 (claimed_closed F hF es hnone)

/-! ## A part decoded in a second stage agrees with the page -/

theorem read_congr_on {α : Type} (look look' : Path → List String) (es es' : List (Path × String))
    (F : Form ε α) (hF : F.closed = true) :
    ∀ pre, (∀ x ∈ F.controls pre, look x.1 = look' x.1) → F.read look es pre = F.read look' es' pre := by
  induction F with
  | here c => intro pre h; simp [Form.read, h (pre, c.kind) (by simp [Form.controls])]
  | pair x y ihx ihy =>
    simp only [Form.closed, Bool.and_eq_true] at hF
    intro pre h
    simp [Form.read, ihx hF.1 pre (fun z hz => h z (by simp [Form.controls, hz])),
      ihy hF.2 pre (fun z hz => h z (by simp [Form.controls, hz]))]
  | conv _ _ _ x ih => intro pre h; simp [Form.read, ih (by simpa [Form.closed] using hF) pre h]
  | scope s x ih => intro pre h; simp [Form.read, ih (by simpa [Form.closed] using hF) (pre ++ [s]) h]
  | present x ih => intro pre h; simp [Form.read, ih (by simpa [Form.closed] using hF) pre h]
  | rest => simp [Form.closed] at hF
  | _ => intro pre _; rfl

theorem controls_prefix {α : Type} (F : Form ε α) :
    ∀ pre, ∀ x ∈ F.controls pre, pre.isPrefixOf x.1 = true := by
  induction F with
  | here c => intro pre x hx; simp [Form.controls] at hx; subst hx; exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
  | pair x y ihx ihy =>
    intro pre z hz
    simp only [Form.controls, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ihx pre z hz
    · exact ihy pre z hz
  | conv _ _ _ x ih => intro pre; exact ih pre
  | scope s x ih =>
    intro pre z hz
    have := List.isPrefixOf_iff_prefix.mp (ih (pre ++ [s]) z hz)
    exact List.isPrefixOf_iff_prefix.mpr ((List.prefix_append pre [s]).trans this)
  | present x ih => intro pre; exact ih pre
  | _ => intro pre x hx; simp [Form.controls] at hx

theorem valuesAt_under {p pfx : Path} (h : pfx.isPrefixOf p = true) (es : List (Path × String)) :
    valuesAt (under pfx es) p = valuesAt es p := by
  simp only [valuesAt, under, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases he : e.1 = p
  · subst he; simp [h]
  · simp [he]

theorem find_split {α : Type} (A B P : α → Bool) :
    ∀ (es : List α), (∀ e ∈ es, A e = true ∨ P e = true) → (∀ e, P e = true → A e = false) →
      es.find? (fun e => !(A e || B e)) = (es.filter P).find? (fun e => !B e)
  | [], _, _ => rfl
  | e :: es, hall, hdis => by
    have ih := find_split A B P es (fun x hx => hall x (by simp [hx])) hdis
    simp only [Bool.not_or, List.find?_filter] at ih
    by_cases hp : P e = true
    · simp [List.filter_cons, hp, hdis e hp, List.find?_cons, ih]
    · have ha : A e = true := by
        rcases hall e (by simp) with h | h
        · exact h
        · exact absurd h hp
      simp [List.filter_cons, hp, ha, List.find?_cons, ih]

/-- **`decode_plug`.** A route decodes its static part `S` and keeps the
entries under `k` (`Form.withPart`); the handler then looks up whatever decides the
dependent part `G` and decodes those entries with it (`Form.decodeAt`). That
two-stage decode is EXACTLY the decode of the page's form, in which `G` is
plugged in under `k` — the same value, the same field errors, the same
refusal. So a route whose body type is computed from a value it must look up
first still decodes exactly what the page, built from that value, sends. -/
theorem decode_plug {α β : Type} (S : Form ε α) (G : Form ε β) (k : Ident)
    (hS : S.closed = true) (hG : G.closed = true) (hwf : (S.withPart k).wf = true)
    (es' : List (String × String)) (s : α) (r : List (Path × String))
    (h1 : decode (S.withPart k) es' = .ok (s, r)) :
    decode (S.plug k G) es' = (G.decodeAt [.name k] r).map (s, ·) := by
  unfold decode at h1 ⊢
  split at h1
  · cases h1
  rename_i es _
  -- the route's decode
  unfold Form.decodeEntries Form.decodeAt at h1
  split at h1
  · cases h1
  rename_i hnone
  simp only [Form.withPart, Form.read] at h1
  have hSok : S.read (valuesAt es) es [] = .ok s := by
    cases hx : S.read (valuesAt es) es [] with
    | ok a => rw [hx] at h1; simp [Outcome.both] at h1; rw [h1.1]
    | invalid e => rw [hx] at h1; simp [Outcome.both] at h1
    | refused e => rw [hx] at h1; simp [Outcome.both] at h1
  have hr : under ([] ++ [.name k]) es = r := by
    rw [hSok] at h1; simp [Outcome.both] at h1; exact h1
  subst hr
  -- S owns nothing under k
  have hwf' := hwf
  simp only [Form.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf'
  have hpair := hwf'.1.1.2
  rw [show Form.claims [] (S.withPart k) = S.claims [] ++ [⟨[] ++ [.name k], true⟩] from rfl,
    List.map_append, List.pairwise_append] at hpair
  have hdis : ∀ e : Path × String, [Seg.name k].isPrefixOf e.1 = true →
      (S.claims []).any (·.owns e.1) = false := by
    intro e he
    apply List.any_eq_false.mpr
    intro c hc hown
    obtain ⟨hpx, kk, _⟩ := claims_closed S hS [] c hc
    simp only [Form.Claim.owns, hpx, beq_iff_eq, Bool.false_eq_true, ite_false] at hown
    have := (hpair.2.2 c.path (List.mem_map.mpr ⟨c, hc, rfl⟩) ([] ++ [Seg.name k]) (by simp)).2
    rw [hown] at this
    simp at this
    rw [he] at this; cases this
  have hall : ∀ e ∈ es, (S.claims []).any (·.owns e.1) = true ∨ [Seg.name k].isPrefixOf e.1 = true := by
    intro e he
    have := List.find?_eq_none.mp hnone e he
    simp only [Form.withPart, Form.claims, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at this
    rcases this with h | h
    · exact .inl h
    · right; simpa [Form.Claim.owns] using h
  -- the page's decode
  unfold Form.decodeEntries Form.decodeAt
  have hfind : es.find? (fun e => !(Form.claims [] (S.plug k G)).any (·.owns e.1)) =
      (under ([] ++ [Seg.name k]) es).find? (fun e => !(G.claims [Seg.name k]).any (·.owns e.1)) := by
    simp only [Form.plug, Form.claims, List.any_append, List.nil_append, under]
    exact find_split (fun e => (S.claims []).any (·.owns e.1)) (fun e => (G.claims [Seg.name k]).any (·.owns e.1))
      (fun e => [Seg.name k].isPrefixOf e.1) es hall hdis
  rw [hfind]
  cases hf : (under ([] ++ [Seg.name k]) es).find? (fun e => !(G.claims [Seg.name k]).any (·.owns e.1)) with
  | some e => simp [hf, Outcome.map]
  | none =>
    simp only [hf, Form.plug, Form.read, hSok]
    have hc : G.read (valuesAt es) es ([] ++ [Seg.name k]) =
        G.read (valuesAt (under ([] ++ [Seg.name k]) es)) (under ([] ++ [Seg.name k]) es) [Seg.name k] := by
      apply read_congr_on _ _ _ _ G hG
      intro x hx
      exact (valuesAt_under (controls_prefix G _ x hx) es).symm
    rw [hc]
    cases G.read (valuesAt (under ([] ++ [Seg.name k]) es)) (under ([] ++ [Seg.name k]) es) [Seg.name k] <;>
      rfl

end Html.Form
