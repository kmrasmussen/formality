-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Form.Controls
public import Spec
import KernelDecide
meta import KernelDecide
import Html.Form.Derive
import Html.Form.Theory
import Std.Data.DTreeMap.Internal.Operations
import Std.Tactic.BVDecide.Normalize.Prop

public section
@[expose] section

/-!
# `Html.Form.Spec` — the law has teeth: today's shape fails it

`pageSpec` is a `Formality.Spec` over (page, handler) pairs. Its property is
the one the 2026-10-22 defect broke: **whatever a user does with the page, if
one of its buttons sends it, the handler accepts what the browser submits.**

* `impl` — a page laid out by hand around the controls of `Answer.FormFor`'s
  slots, and `decode` of the same form. It satisfies the property by
  `page_never_refused`.
* `counter` — the shape that failed: a page and a handler written
  independently. The page is a consent form for a scope-only request as it was
  served (`consent_id`, Approve, Deny — no narrowing, because the registry had
  none); the handler requires `consent_id`, `decision` and `max_messages`, as
  `ConsentForm` did. Refuted on the
  concrete submission of pressing Approve: what failed live, as a theorem.

The page is checked to conform by `decide` (`page_conforms`): this is the
compile-time check, available whenever the page's layout is a closed term.
-/

namespace Html.Form.Example

open Html Html.H Html.Form

/-- Approve or deny. -/
inductive Decision where
  | approve
  | deny
  deriving DecidableEq, Repr

instance : FormEnum Decision where
  all := [.approve, .deny]
  wire | .approve => "approve" | .deny => "deny"
  label | .approve => "Approve" | .deny => "Deny"
  complete s := by cases s <;> simp
  nodup := by decide

/-- A scope-only consent answer: the screen's id and the decision. -/
structure Answer where
  consentId : String
  decision : Decision

derive_form_for Answer

/-- Its form: a hidden id, and one submit button per decision. -/
def answerForm : Answer.FormFor String :=
  { consentId := .control .hidden, decision := .control .submit }

/-- A view holding a consent id. -/
def view : View String := { raw := fun p => if p = [.name (Ident.ofLit "consentId")] then ["c1"] else [] }

/-- **A page laid out by hand**: text, wrappers and classes are the page's;
the controls come from the slots. -/
def page (v : View String) : Html :=
  H.form [method_ "post", action (.path "consent")]
    [ H.p [] [txt "Allow this application to act for you?"]
    , answerForm.consentId.html v
    , H.div [klass "actions"] ((answerForm.decision.choices v).map fun (o, el) => el [klass o.value]) ]

theorem answerForm_wf : answerForm.toForm.wf = true := by decide

theorem answerForm_closed : answerForm.toForm.closed = true := by decide

/-- **The page contains exactly the form's controls** — decided by the kernel. -/
theorem page_conforms : answerForm.toForm.Conforms view (page view) = true := by decide

/-- The old handler: `ConsentForm`'s three required fields, each exactly
once. -/
def oldHandler (es : List (String × String)) : Bool :=
  ["consent_id", "decision", "max_messages"].all fun k => (es.filter (·.1 == k)).length == 1

/-- The old page, for a scope-only request: no narrowing field, because the
registry has nothing to narrow. -/
def oldPage : Html :=
  H.form [method_ "post", action (.path "consent")]
    [ H.input [type_ "hidden", name_ "consent_id", value_ "c1"]
    , H.button [type_ "submit", name_ "decision", value_ "approve"] [txt "Approve"]
    , H.button [type_ "submit", name_ "decision", value_ "deny"] [txt "Deny"] ]

/-- A page and the handler it posts to. -/
abbrev PageAndHandler := Html × (List (String × String) → Bool)

theorem activates (u : Interaction)
    (h : u.submitter = some ("decision", "approve") ∨ u.submitter = some ("decision", "deny")) :
    answerForm.toForm.Activates u := by
  intro p os hp
  have : answerForm.toForm.submitFields = [([.name (Ident.ofLit "decision")], FormEnum.opts (σ := Decision))] := by
    decide
  rw [this] at hp
  simp only [List.mem_singleton, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hw : Path.wire [.name (Ident.ofLit "decision")] = "decision" := by decide
  rcases h with h | h
  · exact ⟨⟨"approve", "Approve"⟩, by decide, by rw [hw, h]⟩
  · exact ⟨⟨"deny", "Deny"⟩, by decide, by rw [hw, h]⟩

/-- **The page and the handler agree, with teeth.** -/
def pageSpec : Formality.Spec PageAndHandler where
  prop ph := ∀ u : Interaction,
    (u.submitter = some ("decision", "approve") ∨ u.submitter = some ("decision", "deny")) →
      ph.2 (walk u ph.1) = true
  impl := (page view, fun es => !(decode answerForm.toForm es).isRefused)
  satisfies u hu := by
    simp only [Bool.not_eq_true']
    have := page_never_refused answerForm.toForm answerForm_wf answerForm_closed view (page view)
      page_conforms u (activates u hu)
    simp [this]
  counter := (oldPage, oldHandler)
  rejects h := by
    have := h (Interaction.untouched (some ("decision", "approve"))) (.inl rfl)
    revert this
    decide

end Html.Form.Example

/-! ## A refusal's text: stable, readable, and nothing of the request's bytes

`Refusal.describe` is what a `400 bad_form` says. Two things are pinned here:

* **the exact words** — `describe_owner_id` and its neighbours below, so a refactor of `Refusal` or of
  `Path` cannot silently change the wire text (it was Lean's `repr` until
  2026-11-11, which changes with every such refactor);
* **its alphabet** — `describeSpec`: every character of a refusal's text is
  an identifier character, a digit, `.`, or the sentence's own space, quote
  and comma. A key that is not a field name is whatever the client sent; the
  counter is the version that names it, the change a person makes on purpose
  ("say WHICH key"), and it puts the client's bytes in the response. -/

namespace Html.Form

/-- The characters a refusal's text is made of: a field name's
(`isIdentRest`, which includes the digits), the path separator, and the
sentence's space, apostrophe and comma. -/
def describeChar (c : Char) : Bool :=
  isIdentRest c || c == '.' || c == ' ' || c == '\'' || c == ','

private theorem intercalate_all {P : Char → Bool} {ys : List Char} (hy : ys.all P = true) :
    ∀ {xs : List (List Char)}, (∀ x ∈ xs, x.all P = true) → (ys.intercalate xs).all P = true
  | [], _ => by simp
  | [x], h => by simpa using h x (by simp)
  | x :: x' :: xs, h => by
    rw [List.intercalate_cons_cons]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨h x (by simp), hy⟩, intercalate_all hy fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

private theorem identStart_rest {c : Char} (h : isIdentStart c = true) : isIdentRest c = true := by
  simp [isIdentRest, h]

private theorem digit_rest {c : Char} (h : isDigitChar c = true) : isIdentRest c = true := by
  simp [isIdentRest, h]

/-- Every character of a segment's spelling is an identifier character. -/
theorem Seg.chars_rest (s : Seg) : s.chars.all isIdentRest = true := by
  cases s with
  | index n =>
    have := digits_all_digit n
    simp only [Seg.chars, List.all_eq_true] at this ⊢
    exact fun c hc => digit_rest (this c hc)
  | name i =>
    obtain ⟨c, cs, hl, hc, hcs⟩ := identOk_head i.ok
    simp only [Seg.chars, hl, List.all_cons, identStart_rest hc, hcs, Bool.and_self]

/-- **A path's one spelling is identifier characters and `.`.** -/
theorem Path.wire_chars (p : Path) : (Path.wire p).toList.all describeChar = true := by
  have hseg : ∀ x ∈ p.map Seg.chars, x.all describeChar = true := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    have := s.chars_rest
    simp only [List.all_eq_true] at this ⊢
    intro c hc; simp [describeChar, this c hc]
  simp only [Path.wire, String.toList_ofList]
  exact intercalate_all (by decide) hseg

/-- The property: a refusal's text is made of `describeChar`s only. -/
def DescribesSafely (f : Refusal → String) : Prop :=
  ∀ r, (f r).toList.all describeChar = true

/-- **`Refusal.describe` sends nothing of the request but a canonical field
name.** -/
theorem Refusal.describe_chars : DescribesSafely Refusal.describe := by
  intro r
  cases r with
  | notAKey k => simp only [Refusal.describe]; decide
  | unclaimed p =>
    simp only [Refusal.describe, String.toList_append, List.all_append, Path.wire_chars,
      Bool.and_true]
    decide
  | inadmissible p =>
    simp only [Refusal.describe, String.toList_append, List.all_append, Path.wire_chars,
      Bool.and_true]
    decide

/-- The counter: the same sentences, but a key that is not a field name is
named — the client's bytes, verbatim, in the response. -/
def describeEchoing : Refusal → String
  | .notAKey k => s!"key '{k}' is not a field name"
  | r => r.describe

/-- **A refusal's text, with teeth.** -/
def describeSpec : Formality.Spec (Refusal → String) where
  prop := DescribesSafely
  impl := Refusal.describe
  satisfies := Refusal.describe_chars
  counter := describeEchoing
  rejects h := by
    have := h (.notAKey "<script>")
    revert this
    decide

/-! The wire text, word for word, kernel-checked. A change here is a change to
what clients read: make it on purpose, and update the client that asserts it
with it. -/

theorem describe_owner_id :
    (Refusal.unclaimed [.name (Ident.ofLit "owner_id")]).describe
      = "field 'owner_id' is not part of this form" := by decide

theorem describe_indexed :
    (Refusal.inadmissible [.name (Ident.ofLit "rooms"), .index 0, .name (Ident.ofLit "rent")]).describe
      = "field 'rooms.0.rent' is missing, repeated, or has a value its control cannot send" := by
  kernel_decide

theorem describe_notAKey (k : String) :
    (Refusal.notAKey k).describe = "a key that is not a field name" := rfl

end Html.Form
