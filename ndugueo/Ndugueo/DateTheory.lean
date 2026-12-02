-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module



public import Ndugueo.Dispatch
public import Ndugueo.ResponseTheory
import Ndugueo.CredentialTheory
public import Ndugueo.ResponseDate
public import Ndugueo.WireFieldsTheory
public import Spec
public meta import Spec
import KernelDecide
public meta import KernelDecide
import all Ndugueo.ResponseFields
import all Ndugueo.Reads
import all Ndugueo.Error
import all Ndugueo.Diagnostics
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Ndugueo.Route
import all Ndugueo.Status
import all Ndugueo.WireFields
import all Ndugueo.Event
import all Std.Http.Internal.Char
import all Std.Http.Internal.String
import all Std.Http.Internal.LowerCase
import all Std.Http.Data.Headers.Value
import all Std.Http.Data.Headers.Name
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString


import all Ndugueo.ResponseDate
import all Ndugueo.Credential

public section
@[expose] section
open Std.Http
open Rfc9110

/-!
# `Ndugueo.DateTheory` — every routed response carries the request's `Date`

RFC 9110 §6.6.1 (rfc9110-6.6.1-2) and §5.6.7 (rfc9110-5.6.7-2), over
`routedResponse` — what `handleAdmitted` sends for a routed request (read in
`NdugueoNative.Server`: `(routedResponse t res).send`, with `t` the request's
`RequestTime`):

* `routedResponse_date` — **exactly one `Date` line, and it is the request's
  instant in IMF-fixdate**: its value is `d.toImfFixdate` for the date `d`
  of `t.now` (`unixSeconds d = t.now`), and the stack's IMF-fixdate reader
  reads it back as `d` (`HttpDate.print_parseImf`). For every request below
  year 10000 (`httpDateOfUnix_isSome`).
* `routedResponse_disciplined` — the dated response keeps the discipline every
  response Ndugueo writes keeps (`WireResponse.Disciplined`): distinct names,
  each line sent as written, no later layer's field, no other role's, every
  `Location` generatable.
* `routedResponse_envelope` — dating changes nothing else: status and content
  are `envelopeResponse`'s.
* `dateSpec` — with teeth: the counter is the planner before 2026-11-11, which
  left `Date` to `Std.Http`.
* Every other planned response (below, "Every response the dispatcher
  plans"): `Undated`, `datedAt_dateLines`, `datedAt_disciplined`,
  `planFor_answer_undated`, `busyFor_datedAt`, `routedBusy_date` — and, over
  the dispatcher's output, `PipelineTheory.answersDatedSpec`.

What is read, not proved (`ContextAsync`): that `WireResponse.send` folds the
lines, and that `Std.Http`'s `prepareResponseHead` then inserts no second
`Date` (it inserts only if absent; `Server/Connection.lean:176`, v4.35.0).
`statustest` checks the wire.

TheoDD-comment-required: regression theorem added — `routedResponse_date` and
`dateSpec` (counter: the undated planner), each failing under mutation
(checked: D1–D3).
-/

namespace Ndugueo

/-! ## An IMF-fixdate is sent as written -/

private theorem digits_vchar : ∀ k, k < 10 → isFieldVchar (DateText.digitChar k) = true := by
  kernel_decide

private theorem digit_field (n : Nat) : isFieldChar (DateText.digitChar (n % 10)) = true := by
  have := digits_vchar (n % 10) (Nat.mod_lt _ (by decide))
  simp [isFieldChar, this]

private theorem weekday_field (w : Weekday) : w.short.all isFieldChar = true := by
  cases w <;> decide

private theorem month_field (m : Month) : m.short.all isFieldChar = true := by
  cases m <;> decide

private theorem weekday_head (w : Weekday) :
    ∃ c cs, w.short = c :: cs ∧ isFieldVchar c = true := by
  cases w <;> exact ⟨_, _, rfl, by decide⟩

/-- **Every IMF-fixdate is a field value `Std.Http` sends as written** — for
every date: letters, digits, `,`, `:`, single spaces, beginning with the
day-name and ending with `GMT`. -/
theorem imfChars_sendable (d : HttpDate) : charsSendable d.imfChars = true := by
  obtain ⟨c, cs, hw, hc⟩ := weekday_head d.weekday
  have hwa := weekday_field d.weekday
  have hma := month_field d.month
  unfold charsSendable
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [HttpDate.imfChars, DateText.render2, DateText.render4, HttpDate.renderTime,
      List.all_append, List.all_cons, List.all_nil, hwa, hma, digit_field, Bool.and_true, Bool.true_and]
    decide
  · simp [HttpDate.imfChars, hw, hc]
  · have hl : d.imfChars.getLast? = some 'T' := by
      simp [HttpDate.imfChars, List.getLast?_eq_head?_reverse, List.reverse_append]
    rw [hl]; decide

private theorem date_name :
    Header.IsValidHeaderName dateFieldName.toLower ∧ Internal.IsLowerCase dateFieldName.toLower := by
  kernel_decide

/-- **The `Date` line is sent as written.** -/
theorem dateLine_exact (d : HttpDate) : fieldExact (dateFieldName, d.toImfFixdate) = true :=
  fieldExact_of_valid _ _ date_name (charsSendable_valid (imfChars_sendable d))

/-! ## No envelope's response carries a `Date` of its own -/

/-- **No security line is a `Date`** (nor any name the dispatcher adds),
whatever the policy. -/
theorem securityLines_no_dispatcher (s : ResponseSecurity) :
    ∀ f ∈ s.lines, dispatcherFieldNames.contains f.1.toLower = false := by
  intro f hf
  have := s.lines_names f hf
  simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h <;> rw [h] <;> kernel_decide

private theorem text_no_date (s : Status) (msg : String) :
    ∀ f ∈ (WireResponse.text s msg).lines, dispatcherFieldNames.contains f.1.toLower = false := by
  intro f hf
  simp only [WireResponse.text, WireResponse.lines, List.nil_append, List.mem_append] at hf
  rcases hf with hf | hf
  · exact securityLines_no_dispatcher _ f hf
  · simp only [List.mem_singleton] at hf
    subst hf
    simp only [contentTypeField]
    kernel_decide

/-- **`envelopeResponse` writes no `Date`** — admitted or refused, for every
result: the `Date` a routed response carries is the dispatcher's alone. -/
theorem envelopeResponse_no_date (res : RouteResult) :
    ∀ f ∈ (envelopeResponse res).lines, dispatcherFieldNames.contains f.1.toLower = false := by
  unfold envelopeResponse Envelope.response
  split
  · exact text_no_date _ _
  split
  · exact text_no_date _ _
  split
  · exact text_no_date _ _
  split
  · exact text_no_date _ _
  split
  · exact text_no_date _ _
  intro f hf
  rw [Envelope.admitted_lines] at hf
  exact wireFields_no_date res.envelope res.body f hf

/-! ## The dated response -/

private theorem not_date_of (f : String × String) (h : dispatcherFieldNames.contains f.1.toLower = false) :
    isDateLine f = false := by
  simpa [isDateLine, dispatcherFieldNames] using h

private theorem date_lower : dateFieldName.toLower = dateFieldName := by kernel_decide
private theorem date_rep : mayRepeat dateFieldName = false := by kernel_decide
private theorem date_not_later : laterFieldNames.contains dateFieldName.toLower = false := by kernel_decide
private theorem date_not_otherRole : otherRoleFieldNames.contains dateFieldName.toLower = false := by
  kernel_decide
private theorem date_not_location : (dateFieldName.toLower = locationFieldName) = False := by
  simp only [eq_iff_iff, iff_false]; intro h; revert h; kernel_decide

/-- **Dating changes nothing but the `Date`**: status and content are the
envelope's response's, and its lines follow the `Date` line. -/
theorem routedResponse_envelope (t : RequestTime) (res : RouteResult) :
    (routedResponse t res).status = (envelopeResponse res).status ∧
    (routedResponse t res).content = (envelopeResponse res).content ∧
    (routedResponse t res).lines = dateLines t.now ++ (envelopeResponse res).lines := by
  refine ⟨rfl, rfl, ?_⟩
  simp [routedResponse, WireResponse.datedAt, WireResponse.lines]

/-- A dated response's lines: the `Date` line, then its own. -/
theorem datedAt_lines (now : Nat) (w : WireResponse) :
    (w.datedAt now).lines = dateLines now ++ w.lines := by
  simp [WireResponse.datedAt, WireResponse.lines]

/-- Dating an envelope's response at an instant that names a date: exactly
one `Date` line, that date's IMF-fixdate. -/
theorem datedAt_date (now : Nat) (res : RouteResult) (d : HttpDate) (h : httpDateOfUnix? now = some d) :
    ((envelopeResponse res).datedAt now).lines.filter isDateLine = [(dateFieldName, d.toImfFixdate)] := by
  rw [datedAt_lines]
  have hnone : (envelopeResponse res).lines.filter isDateLine = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    simp [not_date_of f (envelopeResponse_no_date res f hf)]
  have hdl : isDateLine (dateFieldName, d.toImfFixdate) = true := by
    unfold isDateLine; dsimp only; rw [date_lower]; exact beq_self_eq_true _
  simp only [dateLines, h, List.singleton_append]
  rw [List.filter_cons_of_pos hdl, hnone]

/-- **rfc9110-6.6.1-2 and 5.6.7-2, routed half: exactly one `Date`, the
request's instant, in IMF-fixdate.** For every request whose reading names a
date (every one below year 10000, `httpDateOfUnix_isSome`) and every result:
the response's only `Date` line is `d.toImfFixdate`, `d` is the instant the
dispatcher read (`unixSeconds d = t.now`), and the stack's IMF-fixdate reader
reads the value back as `d`. -/
theorem routedResponse_date (t : RequestTime) (res : RouteResult) (d : HttpDate)
    (h : httpDateOfUnix? t.now = some d) :
    (routedResponse t res).lines.filter isDateLine = [(dateFieldName, d.toImfFixdate)] ∧
      unixSeconds d = t.now ∧ HttpDate.parseImf d.toImfFixdate = some d :=
  ⟨datedAt_date t.now res d h, unixSeconds_httpDateOfUnix h, HttpDate.print_parseImf d⟩

/-- **Every request below year 10000 is answered dated** — the `Date` of the
reading the dispatcher took. -/
theorem routedResponse_dated (t : RequestTime) (res : RouteResult) (h : t.now < unixLimit) :
    ∃ d, (routedResponse t res).lines.filter isDateLine = [(dateFieldName, d.toImfFixdate)] ∧
      unixSeconds d = t.now := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (httpDateOfUnix_isSome t.now h)
  exact ⟨d, (routedResponse_date t res d hd).1, (routedResponse_date t res d hd).2.1⟩

/-! ## Every response the dispatcher plans (2026-11-11)

The routed half above is one response, `envelopeResponse`. The rest are the
responses `respond` plans without a route — the fixed answers of `planFor`, a
static file, the `404` — the handler-threw `500`, the gate's refusals and a
stream's `503`. Each is `Undated` (no `Date` of its own), and dating an
undated, disciplined response gives exactly the instant's `Date` and keeps the
discipline: `datedAt_dateLines`, `datedAt_disciplined`. What `respond` sends,
over its output for every plan branch, is `PipelineTheory.answersDatedSpec`. -/

/-- **A response with no `Date` line of its own.** Every response Ndugueo plans
is one before it is dated (`planFor_answer_undated`, `envelopeResponse_undated`,
…), so that dating it gives exactly one. -/
def WireResponse.Undated (w : WireResponse) : Prop := w.lines.filter isDateLine = []

private theorem isDateLine_dateLine (d : HttpDate) : isDateLine (dateFieldName, d.toImfFixdate) = true := by
  unfold isDateLine; dsimp only; rw [date_lower]; exact beq_self_eq_true _

/-- The `Date` lines for an instant are `Date` lines. -/
theorem dateLines_filter (now : Nat) : (dateLines now).filter isDateLine = dateLines now := by
  unfold dateLines
  split
  · rename_i d _; simp [isDateLine_dateLine d]
  · rfl

/-- **Dating an undated response: its `Date` lines are exactly the instant's** —
one, its IMF-fixdate, below year 10000; none past it. -/
theorem datedAt_dateLines {w : WireResponse} (now : Nat) (hu : w.Undated) :
    (w.datedAt now).lines.filter isDateLine = dateLines now := by
  rw [datedAt_lines, List.filter_append, hu, List.append_nil, dateLines_filter]

/-- `dateLines now`, below year 10000: one line, the IMF-fixdate of a date that
names `now`. -/
theorem dateLines_some {now : Nat} (h : now < unixLimit) :
    ∃ d, dateLines now = [(dateFieldName, d.toImfFixdate)] ∧ unixSeconds d = now := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (httpDateOfUnix_isSome now h)
  exact ⟨d, by simp [dateLines, hd], unixSeconds_httpDateOfUnix hd⟩

private theorem contentType_not_date (c : BodyPlan) : isDateLine (contentTypeField c) = false := by
  simp only [isDateLine, contentTypeField]
  kernel_decide

/-- A response is undated when its fields are: `Content-Type` is not `Date`. -/
theorem undated_of_fields (w : WireResponse) (h : w.fields.filter isDateLine = []) : w.Undated := by
  have hs : w.security.lines.filter isDateLine = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    have := securityLines_no_dispatcher w.security f hf
    simpa [isDateLine, dispatcherFieldNames] using this
  unfold WireResponse.Undated WireResponse.lines
  rw [List.filter_append, List.filter_append, h, hs, List.nil_append, List.nil_append,
    List.filter_cons_of_neg (by simp [contentType_not_date])]
  rfl

theorem undated_of_nil (w : WireResponse) (h : w.fields = []) : w.Undated :=
  undated_of_fields w (by rw [h]; rfl)

/-- `isDateLine` reads the name only. -/
private theorem isDateLine_name (n v : String) : isDateLine (n, v) = (n.toLower == dateFieldName) := rfl

/-- **The dispatcher's own responses carry no `Date` of their own.** -/
theorem text_undated (s : Status) (msg : String) : (WireResponse.text s msg).Undated :=
  undated_of_nil _ rfl

theorem envelopeResponse_undated (res : RouteResult) : (envelopeResponse res).Undated := by
  unfold WireResponse.Undated
  rw [List.filter_eq_nil_iff]
  intro f hf
  simp [not_date_of f (envelopeResponse_no_date res f hf)]

theorem methodRefusal_undated (r : MethodRefusal) : r.response.Undated := by
  apply undated_of_fields
  cases r with
  | notImplemented => rfl
  | notAllowed ms =>
    show [(allowFieldName.value, allowValue ms)].filter isDateLine = []
    rw [List.filter_cons_of_neg (by rw [isDateLine_name]; kernel_decide)]
    rfl

theorem staticResponse_undated (sec : ResponseSecurity) (rel : String) (bytes : ByteArray) :
    (staticResponse sec rel bytes).Undated :=
  undated_of_nil _ rfl

theorem shellResponse_undated (a : ShellAnswer) : (shellResponse a).Undated := by
  apply undated_of_fields
  show [(cacheControlFieldName.value, CacheControl.noCache.render)].filter isDateLine = []
  rw [List.filter_cons_of_neg (by rw [isDateLine_name]; kernel_decide)]
  rfl

theorem handlerThrewResponse_undated : handlerThrewResponse.Undated := undated_of_nil _ rfl

theorem busyResponse_undated (s : ResponseStream) : s.busyResponse.Undated := by
  apply undated_of_fields
  show [(retryAfterFieldName.value, toString s.budget.policy.retryAfterSecs)].filter isDateLine = []
  rw [List.filter_cons_of_neg (by rw [isDateLine_name]; kernel_decide)]
  rfl

/-- **Every fixed answer of the plan is undated and disciplined** — the `501`s,
the `405`, the `400`s, `/openapi.json`, `/docs`, the `404`: whatever the head
and the dispatch. -/
theorem planFor_answer_undated {Env : Type} (app : App Env) (head : RequestHead) (d : Dispatch Env)
    (w : WireResponse) (h : planFor app head d = .answer w) : w.Undated ∧ w.Disciplined := by
  unfold planFor at h
  split at h
  · cases h; exact ⟨text_undated _ _, unsupportedCodingResponse_disciplined⟩
  cases d with
  | nonNormalPath => cases h; exact ⟨text_undated _ _, nonNormalPathResponse_disciplined⟩
  | openapi => cases h; exact ⟨undated_of_nil _ rfl, openapiResponse_disciplined _⟩
  | docs => cases h; exact ⟨undated_of_nil _ rfl, docsResponse_disciplined⟩
  | unsupportedMethod => cases h; exact ⟨methodRefusal_undated _, methodRefusal_disciplined _⟩
  | route r =>
    dsimp only at h
    split at h
    · cases h; exact ⟨text_undated _ _, partialPutResponse_disciplined⟩
    · cases h
  | page pg => cases h; exact ⟨shellResponse_undated _, shellResponse_disciplined _⟩
  | unrouted m =>
    dsimp only at h
    split at h
    · cases h
    · cases h; exact ⟨text_undated _ _, notFoundResponse_disciplined⟩
  | methodNotAllowed ms => cases h; exact ⟨methodRefusal_undated _, methodRefusal_disciplined _⟩

/-- **Dating keeps the discipline** of every undated response: the `Date` line
is a singleton name the response did not have, sent as written, of the
server's role, not a later layer's, not a `Location`. -/
theorem datedAt_disciplined (now : Nat) {w : WireResponse} (hd : w.Disciplined) (hu : w.Undated) :
    (w.datedAt now).Disciplined := by
  have hl := datedAt_lines now w
  have hno : ∀ f ∈ w.lines, isDateLine f = false := by
    intro f hf
    have := List.filter_eq_nil_iff.mp hu f hf
    simpa using this
  unfold dateLines at hl
  split at hl
  · rename_i d _
    have hnot : dateFieldName ∉ singletonNames w.lines := by
      intro hm
      unfold singletonNames at hm
      simp only [List.mem_filter, List.mem_map] at hm
      obtain ⟨⟨f, hf, hfl⟩, _⟩ := hm
      have h1 := hno f hf
      rw [isDateLine, hfl] at h1
      simp at h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hl]
      have : singletonNames ([(dateFieldName, d.toImfFixdate)] ++ w.lines)
          = dateFieldName :: singletonNames w.lines := by
        simp [singletonNames, date_lower, date_rep]
      rw [this]
      exact List.nodup_cons.2 ⟨hnot, hd.distinct⟩
    · rw [hl]; intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · simp only [List.mem_singleton] at hf; subst hf; exact date_not_later
      · exact hd.noLater f hf
    · rw [hl]; intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · simp only [List.mem_singleton] at hf; subst hf; exact dateLine_exact d
      · exact hd.exact f hf
    · rw [hl]; intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · simp only [List.mem_singleton] at hf; subst hf; exact date_not_otherRole
      · exact hd.serverRole f hf
    · rw [hl]; intro f hf hn
      rcases List.mem_append.1 hf with hf | hf
      · simp only [List.mem_singleton] at hf; subst hf; rw [date_not_location] at hn; exact hn.elim
      · exact hd.location f hf hn
    · intro f hf
      simp only [WireResponse.datedAt, dateLines] at hf
      rw [‹httpDateOfUnix? now = some d›] at hf
      rcases List.mem_append.1 hf with hf | hf
      · simp only [List.mem_singleton] at hf; subst hf; dsimp only; kernel_decide
      · exact hd.securityOnce f hf
  · rw [List.nil_append] at hl
    refine ⟨by rw [hl]; exact hd.distinct, by rw [hl]; exact hd.noLater, by rw [hl]; exact hd.exact,
      by rw [hl]; exact hd.serverRole, by rw [hl]; exact hd.location, ?_⟩
    intro f hf
    simp only [WireResponse.datedAt, dateLines] at hf
    rw [‹httpDateOfUnix? now = none›, List.nil_append] at hf
    exact hd.securityOnce f hf

/-- **The dated response keeps the discipline** of every response Ndugueo
writes (`WireResponse.Disciplined`). -/
theorem routedResponse_disciplined (t : RequestTime) (res : RouteResult) :
    (routedResponse t res).Disciplined :=
  datedAt_disciplined t.now (envelopeResponse_disciplined res) (envelopeResponse_undated res)

/-! ### A stream's `503` -/

private theorem undated_fields {w : WireResponse} (hu : w.Undated) : w.fields.filter isDateLine = [] := by
  unfold WireResponse.Undated WireResponse.lines at hu
  rw [List.filter_append, List.filter_append] at hu
  exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hu).1).1

/-- **A stream refused for want of a slot is sent the `503` dated as the
response it replaces**: `busyFor` of a dated undated response is the `503`
dated at the same instant — the same reading, so the same `Date`. -/
theorem busyFor_datedAt (now : Nat) {w : WireResponse} (hu : w.Undated) (s : ResponseStream) :
    (w.datedAt now).busyFor s = s.busyResponse.datedAt now := by
  simp only [WireResponse.busyFor, WireResponse.datedAt, List.filter_append, undated_fields hu,
    List.append_nil, dateLines_filter]

/-- **The `503` a routed stream is refused with**: exactly the request's `Date`,
and every discipline (`busyResponse_disciplined`, dated). -/
theorem routedBusy_date (t : RequestTime) (res : RouteResult) (s : ResponseStream) :
    ((routedResponse t res).busyFor s).lines.filter isDateLine = dateLines t.now ∧
      ((routedResponse t res).busyFor s).Disciplined := by
  rw [routedResponse, busyFor_datedAt _ (envelopeResponse_undated res)]
  exact ⟨datedAt_dateLines _ (busyResponse_undated s),
    datedAt_disciplined _ (busyResponse_disciplined s) (busyResponse_undated s)⟩

/-! ## The `Spec` -/

/-- The property, over planners from an instant and a route's result to a
response: below year 10000, exactly one `Date` line, naming that instant. -/
def DatedAtRequest (plan : Nat → RouteResult → WireResponse) : Prop :=
  ∀ now res, now < unixLimit →
    ∃ d, (plan now res).lines.filter isDateLine = [(dateFieldName, d.toImfFixdate)] ∧ unixSeconds d = now

/-- **The planner before 2026-11-11**: the envelope's response, undated —
`Date` left to `Std.Http`, which writes it `+0000` (v4.35.0) from a clock
reading of its own, and not at all on its own error responses. -/
def undatedPlanner (_ : Nat) (res : RouteResult) : WireResponse := envelopeResponse res

/-- A sample result: a JSON `null`, plain. -/
def sampleResult : RouteResult := { body := "null", envelope := Envelope.plain }

/-- **rfc9110-6.6.1-2 / 5.6.7-2, with teeth.** The implementation is
`routedResponse`'s (`routedResponse t res = (envelopeResponse res).datedAt
t.now`, by definition); the counter is the undated planner. -/
def dateSpec : Formality.Spec (Nat → RouteResult → WireResponse) where
  prop := DatedAtRequest
  impl := fun now res => (envelopeResponse res).datedAt now
  satisfies := fun now res h => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (httpDateOfUnix_isSome now h)
    exact ⟨d, datedAt_date now res d hd, unixSeconds_httpDateOfUnix hd⟩
  counter := undatedPlanner
  rejects := by
    intro h
    obtain ⟨d, hd, _⟩ := h 0 sampleResult (by unfold unixLimit lastDay unixEpochDay; decide)
    have hnone : (envelopeResponse sampleResult).lines.filter isDateLine = [] := by
      rw [List.filter_eq_nil_iff]
      intro f hf
      simp [not_date_of f (envelopeResponse_no_date sampleResult f hf)]
    unfold undatedPlanner at hd
    rw [hnone] at hd
    cases hd

end Ndugueo
