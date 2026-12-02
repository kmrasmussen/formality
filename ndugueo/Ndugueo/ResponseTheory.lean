-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
public import Ndugueo.WireFieldsTheory
import Ndugueo.CspTheory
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

public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.ResponseTheory` — every response the server writes, under one discipline

`Ndugueo.WireFieldsTheory` proved RFC 9110 §5.3 over a routed response's
fields. Everything else the dispatcher wrote — the method refusals, `/openapi.json`,
`/docs`, static files, `404`, the `400` refusals, the handler-threw `500`, a
stream's `503` — was a chain of `Std.Http` builder calls in `ContextAsync`,
outside every theorem. And the
success of a JSON route — `200`, `application/json`, its codec's output — was
sent from `IO`, so RFC 8414 §3.2 and RFC 9728 §3.2 ("A successful response
MUST use the 200 OK HTTP status code and return a JSON object using the
application/json content type") were graded MISSING twice, for want of a
statement (milestone M6).

Since 2026-11-10 every one of them is a `WireResponse` — data — sent by one
function, `WireResponse.send`. This module states the discipline once
(`WireResponse.Disciplined`) and proves it of each:

* **distinct names**, `Set-Cookie` aside (RFC 9110 §5.3-3 and the declared
  strengthening, `mayRepeat`) — so **exactly one `Content-Type`**, the
  content's (`Disciplined.one_contentType`: `WireResponse` has no field for it
  but the one `lines` derives from the content);
* **no field a later layer writes** (`laterFieldNames`: `Std.Http`'s
  `Server`, framing and `Connection`, and the observer's `Server-Timing`) — so
  each of those is on the wire once, its owner's. `Date` is the dispatcher's
  since 2026-11-11 (`Ndugueo.DateTheory`): every planned response is sent
  `datedAt` the request's reading, exactly one, and `Std.Http` writes none
  (`serverConfig_no_std_date`; `PipelineTheory.answersDatedSpec`);
* **every line sent exactly as written** (`fieldExact`) — so the fold in
  `WireResponse.head` drops nothing and changes nothing
  (`Disciplined.sent_as_written`).

## The theorems

* `envelopeResponse_disciplined` — **every routed response**, admitted or
  refused, for every envelope and body.
* `plain_response` / `jsonOk_response` / `jsonOk_wire` — **M6**: a route
  whose envelope is `Envelope.plain` (every `anyRoute`, so both metadata
  routes) sends its `.ok` as `200`, with exactly one `Content-Type:
  application/json`, and content its codec's output, `jsonText (Json.encode out)`.
* `methodRefusal_disciplined`, `openapiResponse_disciplined`,
  `docsResponse_disciplined`, `staticResponse_disciplined`,
  `notFoundResponse_disciplined`, `nonNormalPathResponse_disciplined`,
  `partialPutResponse_disciplined`, `handlerThrewResponse_disciplined`,
  `busyResponse_disciplined` — **the framework's own responses**.
* `jsonOkSpec` (counter: a success written as `text/plain`, as `Std.Http`'s
  `.text` writes it) and `allowSpec` (counter: the `405` without `Allow` this
  dispatcher sent until 2026-11-05) — the teeth.

## What is trusted, and why

`WireResponse.send` runs in `ContextAsync`, so that it folds `lines` and writes
the content with `fromBytes` is read, not proved ("you cannot prove a function
is called"), and so is `run`'s last line handing `.ok out` to
`RouteResult.ofOk`. Read in `Std.Http` v4.35.0: `Response.Builder.header`
appends the field it is given (`IndexMultiMap.insert` is a push),
`fromBytes` sets the body and no field (`Data/Body/Full.lean`), and the server
then writes `Date`/`Server` if absent and erases-then-sets the framing and
`Connection` (`Server/Connection.lean`, `Protocol/H1.lean`). `statustest`
checks the result on the wire.
-/

open Rfc8259 (jsonText)

namespace Ndugueo

/-! ## The discipline -/

/-- **The discipline of a list of field lines**: what every response's lines
satisfy (`WireResponse.Disciplined`), stated of a list so that it can be
proved of the part of a response that is not its security
(`linesOk_with_security`). -/
structure LinesOk (ls : List (String × String)) : Prop where
  /-- No name but `Set-Cookie` twice (RFC 9110 §5.3-3, and `mayRepeat`). -/
  distinct : (singletonNames ls).Nodup
  /-- No field `Std.Http` or the observer writes after the plan. -/
  noLater : ∀ f ∈ ls, laterFieldNames.contains f.1.toLower = false
  /-- Every line is sent exactly as written. -/
  exact : ∀ f ∈ ls, fieldExact f = true
  /-- No field of another role: no request field, no intermediary's (RFC 9110
  §2.2, rfc9110-2.2-3; `otherRoleFieldNames`). -/
  serverRole : ∀ f ∈ ls, otherRoleFieldNames.contains f.1.toLower = false
  /-- Every `Location` is an RFC 3986 URI reference whose `http(s)` authority
  has a host and no userinfo (RFC 9110 §4.2.1, §4.2.2, §4.2.4, §10.2.2;
  `locationValueOk`). -/
  location : ∀ f ∈ ls, f.1.toLower = locationFieldName → locationValueOk f.2 = true

/-- **What every response Ndugueo writes satisfies.** -/
structure WireResponse.Disciplined (w : WireResponse) : Prop where
  /-- No name but `Set-Cookie` twice (RFC 9110 §5.3-3, and `mayRepeat`). -/
  distinct : (singletonNames w.lines).Nodup
  /-- No field `Std.Http` or the observer writes after the plan. -/
  noLater : ∀ f ∈ w.lines, laterFieldNames.contains f.1.toLower = false
  /-- Every line is sent exactly as written. -/
  exact : ∀ f ∈ w.lines, fieldExact f = true
  /-- No field of another role: no request field, no intermediary's (RFC 9110
  §2.2, rfc9110-2.2-3; `otherRoleFieldNames`). -/
  serverRole : ∀ f ∈ w.lines, otherRoleFieldNames.contains f.1.toLower = false
  /-- Every `Location` is an RFC 3986 URI reference whose `http(s)` authority
  has a host and no userinfo (RFC 9110 §4.2.1, §4.2.2, §4.2.4, §10.2.2;
  `locationValueOk`). -/
  location : ∀ f ∈ w.lines, f.1.toLower = locationFieldName → locationValueOk f.2 = true
  /-- **The security headers have one source**, the response's `security`
  (2026-11-14): no other field of it is named `X-Frame-Options`,
  `Content-Security-Policy`, `Referrer-Policy` or `X-Content-Type-Options`.
  So each of them is on the wire exactly as `ResponseSecurity.lines` renders
  it (`Disciplined.secured`). -/
  securityOnce : ∀ f ∈ w.fields, securityFieldNames.contains f.1.toLower = false

/-- The discipline over a closed list of lines, as a `Bool` the kernel decides. -/
def linesDisciplined (ls : List (String × String)) : Bool :=
  Envelope.cookieNamesDistinct.namesDistinct (singletonNames ls)
    && ls.all (fun f => !laterFieldNames.contains f.1.toLower && fieldExact f
                        && !otherRoleFieldNames.contains f.1.toLower
                        && (f.1.toLower != locationFieldName || locationValueOk f.2))

theorem linesOk_of_bool (ls : List (String × String)) (hb : linesDisciplined ls = true) :
    LinesOk ls := by
  unfold linesDisciplined at hb
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
  refine ⟨(Envelope.namesDistinct_iff _).1 hb.1, fun f hf => (hb.2 f hf).1.1.1,
    fun f hf => (hb.2 f hf).1.1.2, fun f hf => (hb.2 f hf).1.2, fun f hf hn => ?_⟩
  have := (hb.2 f hf).2
  simpa [hn] using this

/-- **The discipline of two lines does not depend on the first one's value**,
when that value is sent as written and the line is not a `Location`: what the
kernel decided of a placeholder holds of the real value. (`Allow`'s and
`Retry-After`'s values are not closed terms; their names are.) -/
theorem linesOk_value_irrelevant {n v v' : String} {ct : String × String}
    (h : LinesOk [(n, v), ct]) (hx : fieldExact (n, v') = true)
    (hloc : (n.toLower == locationFieldName) = false) : LinesOk [(n, v'), ct] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [singletonNames] using h.distinct
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h.noLater (n, v) (by simp)
    · exact h.noLater f (by simp)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hx
    · exact h.exact f (by simp)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h.serverRole (n, v) (by simp)
    · exact h.serverRole f (by simp)
  · intro f hf hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hl (by simpa using hloc)
    · exact h.location f (by simp) hl

/-- No security name is a name the later layers write, another role's, or
`Location`, and none may repeat — decided over the four. -/
private theorem securityNames_facts :
    ∀ n ∈ securityFieldNames, n.toLower = n ∧ laterFieldNames.contains n = false
      ∧ otherRoleFieldNames.contains n = false ∧ (n == locationFieldName) = false
      ∧ mayRepeat n = false := by
  kernel_decide

/-- The singleton names of a response's security: a sublist of the four, so
without repetition. -/
theorem securityLines_singletonNames (s : ResponseSecurity) :
    List.Sublist (singletonNames s.lines) securityFieldNames := by
  have h := securityNames_facts
  simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨⟨l1, -, -, -, r1⟩, ⟨l2, -, -, -, r2⟩, ⟨l3, -, -, -, r3⟩, ⟨l4, -, -, -, r4⟩⟩ := h
  unfold ResponseSecurity.lines securityFieldNames
  cases s.referrer with
  | none => simp [singletonNames, l1, l2, l4, r1, r2, r4]
  | some r => simp [singletonNames, l1, l2, l3, l4, r1, r2, r3, r4]

/-- **A response's security keeps a discipline it is inserted into**: if the
other lines and the content type are disciplined and name none of the four,
then the lines with the security between them are — for EVERY policy. The
lemma a static file needs, whose policy is the app's. -/
theorem linesOk_with_security (fs : List (String × String)) (ct : String × String)
    (s : ResponseSecurity) (h : LinesOk (fs ++ [ct]))
    (hs : ∀ f ∈ fs ++ [ct], securityFieldNames.contains f.1.toLower = false) :
    LinesOk (fs ++ s.lines ++ [ct]) := by
  have hfacts := securityNames_facts
  have hname : ∀ f ∈ s.lines, f.1.toLower ∈ securityFieldNames ∧ f.1.toLower = f.1 := by
    intro f hf
    have hm := s.lines_names f hf
    have := (hfacts _ hm).1
    rw [this]; exact ⟨hm, rfl⟩
  have hmem : ∀ f ∈ fs ++ s.lines ++ [ct], f ∈ fs ++ [ct] ∨ f ∈ s.lines := by
    intro f hf
    simp only [List.mem_append] at hf ⊢
    rcases hf with (h1 | h2) | h3
    · exact .inl (.inl h1)
    · exact .inr h2
    · exact .inl (.inr h3)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- distinct: the other names are distinct, the security's are, and they share none
    have hperm : (singletonNames (fs ++ s.lines ++ [ct])).Perm
        (singletonNames s.lines ++ singletonNames (fs ++ [ct])) := by
      simp only [singletonNames_append]
      have := (List.perm_append_comm (l₁ := singletonNames fs)
        (l₂ := singletonNames s.lines)).append_right (singletonNames [ct])
      simpa [List.append_assoc] using this
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨(securityLines_singletonNames s).nodup (by kernel_decide), h.distinct, ?_⟩
    intro a ha b hb hab
    subst hab
    have ha' : a ∈ securityFieldNames := (securityLines_singletonNames s).subset ha
    simp only [singletonNames, List.mem_filter, List.mem_map] at hb
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := hb
    have h1 := hs f hf
    have h2 : securityFieldNames.contains f.1.toLower = true := by simpa using ha'
    rw [h1] at h2
    cases h2
  · intro f hf
    rcases hmem f hf with hf | hf
    · exact h.noLater f hf
    · obtain ⟨hm, -⟩ := hname f hf; exact (hfacts _ hm).2.1
  · intro f hf
    rcases hmem f hf with hf | hf
    · exact h.exact f hf
    · exact CspTheory.ResponseSecurity.lines_exact s f hf
  · intro f hf
    rcases hmem f hf with hf | hf
    · exact h.serverRole f hf
    · obtain ⟨hm, -⟩ := hname f hf; exact (hfacts _ hm).2.2.1
  · intro f hf hn
    rcases hmem f hf with hf | hf
    · exact h.location f hf hn
    · obtain ⟨hm, -⟩ := hname f hf
      have := (hfacts _ hm).2.2.2.1
      rw [hn] at this
      simp at this

/-- **A response is disciplined when its lines but the security are**, and
none of them is a security name — whatever its policy. -/
theorem WireResponse.disciplined_of_base (w : WireResponse)
    (h : LinesOk (w.fields ++ [contentTypeField w.content]))
    (hs : ∀ f ∈ w.fields ++ [contentTypeField w.content],
      securityFieldNames.contains f.1.toLower = false) : w.Disciplined := by
  have hl := linesOk_with_security w.fields (contentTypeField w.content) w.security h hs
  exact ⟨hl.distinct, hl.noLater, hl.exact, hl.serverRole, hl.location,
    fun f hf => hs f (List.mem_append_left _ hf)⟩

/-- The discipline of a response whose other lines are a closed list: decided
by the kernel (`linesDisciplined`, and no security name among them), for every
policy the response is sent under. -/
theorem disciplined_of_lines (w : WireResponse) (ls : List (String × String))
    (h : w.fields ++ [contentTypeField w.content] = ls)
    (hb : (linesDisciplined ls && ls.all fun f => !securityFieldNames.contains f.1.toLower) = true) :
    w.Disciplined := by
  rw [Bool.and_eq_true] at hb
  apply w.disciplined_of_base
  · rw [h]; exact linesOk_of_bool ls hb.1
  · rw [h]; intro f hf; simpa using List.all_eq_true.1 hb.2 f hf

/-- `exactField?` changes nothing it accepts: the name is the line's,
lower-cased, and the value is the line's. -/
theorem exactField?_sound (f : String × String) (n : Header.Name) (v : Header.Value)
    (h : exactField? f = some (n, v)) : n.value = f.1.toLower ∧ v.value = f.2 := by
  unfold exactField? at h
  dsimp only at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- **A disciplined response's lines are sent as written**: for each line,
`exactField?` — what `WireResponse.head` hands `Response.Builder.header` —
yields that line, its name lower-cased. So the fold drops no line and changes
none. -/
theorem WireResponse.Disciplined.sent_as_written {w : WireResponse} (h : w.Disciplined) :
    ∀ f ∈ w.lines, ∃ n v, exactField? f = some (n, v) ∧ n.value = f.1.toLower ∧ v.value = f.2 := by
  intro f hf
  have he := h.exact f hf
  unfold fieldExact at he
  cases hx : exactField? f with
  | none => rw [hx] at he; cases he
  | some p =>
    obtain ⟨n, v⟩ := p
    exact ⟨n, v, rfl, exactField?_sound f n v hx⟩

private theorem rep_ct' : mayRepeat contentTypeFieldName.value = false := by kernel_decide
private theorem lower_ct' : contentTypeFieldName.value.toLower = contentTypeFieldName.value := by
  kernel_decide

/-- **Exactly one `Content-Type`, the content's.** A `WireResponse` has no
field for it: `lines` adds the content's. Distinct names then leave no room
for a second. -/
theorem WireResponse.Disciplined.one_contentType {w : WireResponse} (h : w.Disciplined) :
    w.lines.filter isContentType = [contentTypeField w.content] := by
  have hd := h.distinct
  unfold WireResponse.lines at hd ⊢
  rw [singletonNames_append, contentTypeField_names] at hd
  have hnot : contentTypeFieldName.value ∉ singletonNames (w.fields ++ w.security.lines) := by
    intro hm
    exact (List.nodup_append.1 hd).2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hf : (w.fields ++ w.security.lines).filter isContentType = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf hc
    apply hnot
    have hl : f.1.toLower = contentTypeFieldName.value := by simpa [isContentType] using hc
    unfold singletonNames
    rw [List.mem_filter]
    exact ⟨List.mem_map.2 ⟨f, hf, hl⟩, by rw [rep_ct']; rfl⟩
  rw [List.filter_append, hf, contentTypeField_ct, List.nil_append]

/-! ## Field values the kernel cannot list: `Allow` and `Retry-After` -/

/-- A character list is a field value (RFC 9110 §5.5) when every character is
field content and the first and last are visible. -/
private def ValueChars (l : List Char) : Prop :=
  l.all Internal.Char.fieldContent = true ∧
  (∀ c, l.head? = some c → Internal.Char.fieldVchar c = true) ∧
  (∀ c, l.getLast? = some c → Internal.Char.fieldVchar c = true)

private theorem valid_of_chars (s : String) (h : ValueChars s.toList) : Header.IsValidHeaderValue s := by
  obtain ⟨ha, hh, hl⟩ := h
  refine ⟨ha, ?_, ?_⟩
  · cases hc : s.toList.head? with
    | none => rfl
    | some c => simpa using hh c hc
  · cases hc : s.toList.getLast? with
    | none => rfl
    | some c => simpa using hl c hc

private theorem fieldContent_of_vchar (c : Char) (h : Internal.Char.fieldVchar c = true) :
    Internal.Char.fieldContent c = true := by
  simp [Internal.Char.fieldContent, h]

private theorem chars_of_vchar (l : List Char) (h : ∀ c ∈ l, Internal.Char.fieldVchar c = true) :
    ValueChars l :=
  ⟨List.all_eq_true.2 fun c hc => fieldContent_of_vchar c (h c hc),
   fun c hc => h c (List.mem_of_mem_head? hc), fun c hc => h c (List.mem_of_getLast? hc)⟩

private def sepChars : List Char := [',', ' ']

private theorem chars_join (a b : List Char) (ha : ValueChars a) (hb : ValueChars b)
    (ha0 : a ≠ []) (hb0 : b ≠ []) : ValueChars (a ++ sepChars ++ b) := by
  unfold ValueChars at *
  obtain ⟨aa, ah, al⟩ := ha
  obtain ⟨ba, bh, bl⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [List.all_append, List.all_append, aa, ba]
    show (true && sepChars.all Internal.Char.fieldContent && true) = true
    kernel_decide
  · intro c hc
    cases ha' : a with
    | nil => exact absurd ha' ha0
    | cons x xs =>
      rw [ha'] at hc ah
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact ah x rfl
  · intro c hc
    rw [List.getLast?_append] at hc
    cases hb' : b.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hb') hb0
    | some y =>
      rw [hb'] at hc
      simp only [Option.some_or, Option.some.injEq] at hc
      subst hc
      exact bl _ hb'

/-- `", "`-joined lists of non-empty visible-ASCII words are field values —
`Allow`'s shape (`allowValue`). -/
private theorem chars_intercalate (ws : List (List Char))
    (h : ∀ w ∈ ws, w ≠ [] ∧ ∀ c ∈ w, Internal.Char.fieldVchar c = true) :
    ValueChars (sepChars.intercalate ws) ∧ (ws ≠ [] → sepChars.intercalate ws ≠ []) := by
  induction ws with
  | nil =>
    refine ⟨?_, fun h => absurd rfl h⟩
    unfold ValueChars
    simp [List.intercalate_nil]
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    cases t with
    | nil =>
      rw [List.intercalate_singleton]
      exact ⟨chars_of_vchar a ha.2, fun _ => ha.1⟩
    | cons b t' =>
      have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      rw [List.intercalate_cons_cons]
      refine ⟨chars_join _ _ (chars_of_vchar a ha.2) ih'.1 ha.1 (ih'.2 (List.cons_ne_nil _ _)), ?_⟩
      intro _ hn
      simp [ha.1] at hn

private theorem methodName_chars (m : Method) :
    m.httpName.toList ≠ [] ∧ ∀ c ∈ m.httpName.toList, Internal.Char.fieldVchar c = true := by
  cases m <;> kernel_decide

/-- **`Allow` is always sent as written**, for every method list. -/
theorem allowValue_valid (ms : List Method) : Header.IsValidHeaderValue (allowValue ms) := by
  apply valid_of_chars
  unfold allowValue
  rw [String.toList_intercalate]
  have := chars_intercalate ((ms.map Method.httpName).map String.toList) (by
    intro w hw
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hw
    obtain ⟨m, _, rfl⟩ := hw
    exact methodName_chars m)
  exact this.1

private theorem vchar_of_digit (c : Char) (h : c.isDigit = true) :
    Internal.Char.fieldVchar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Internal.Char.fieldVchar, Internal.Char.vchar, decide_eq_true_eq]
  obtain ⟨h1, h2⟩ := h
  simp only [Char.le_def, UInt32.le_iff_toNat_le] at h1 h2 ⊢
  constructor <;> (simp at h1 h2 ⊢; omega)

/-- **`Retry-After`'s seconds are always sent as written.** -/
theorem natValue_valid (n : Nat) : Header.IsValidHeaderValue (toString n) := by
  apply valid_of_chars
  apply chars_of_vchar
  intro c hc
  have : c ∈ Nat.toDigits 10 n := by
    have h := Nat.toList_repr (n := n)
    simp only [toString] at hc
    rwa [h] at hc
  exact vchar_of_digit c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) this)

/-- A line with a literal name and a field value is sent as written. -/
theorem fieldExact_of_valid (n v : String)
    (hn : Header.IsValidHeaderName n.toLower ∧ Internal.IsLowerCase n.toLower)
    (hv : Header.IsValidHeaderValue v) : fieldExact (n, v) = true := by
  unfold fieldExact exactField?
  dsimp only
  split <;> (try split) <;> first | rfl | contradiction

/-! ## Every routed response -/

theorem Envelope.response_lines (env : Envelope) (body : String)
    (h : env.statusRefused = false) (hf : env.fieldsRefused body = false)
    (hc : env.cookieNamesDistinct = true) (hl : env.locationRefused = false)
    (he : (env.wireFields body).all fieldExact = true) :
    env.response body =
      { status := env.wireStatus
      , fields := env.typedFields (env.bodyPlan body) ++ env.otherHeaders
      , content := env.bodyPlan body
      , security := env.security } := by
  simp [Envelope.response, h, hf, hc, hl, he]

/-- **A routed response's lines are `wireFields`**: its fields (the typed
ones, then `Envelope.otherHeaders`), its security (`Envelope.securityHeaders`,
the end of `responseHeaders`), its `Content-Type`. -/
theorem Envelope.admitted_lines (env : Envelope) (body : String) :
    ({ status := env.wireStatus
     , fields := env.typedFields (env.bodyPlan body) ++ env.otherHeaders
     , content := env.bodyPlan body
     , security := env.security } : WireResponse).lines = env.wireFields body := by
  simp [WireResponse.lines, Envelope.wireFields, responseHeaders, Envelope.securityHeaders]

/-- **Every short text answer is disciplined**: one field, its `Content-Type`. -/
theorem text_disciplined (s : Status) (msg : String) : (WireResponse.text s msg).Disciplined :=
  disciplined_of_lines _ [(contentTypeFieldName.value, Rfc9110.MediaType.plain.render)] rfl
    (by kernel_decide)

/-- **Every routed response is disciplined** — admitted or refused, for every
envelope and body: names distinct but `Set-Cookie`, none a later layer writes,
each line sent as written, and so exactly one `Content-Type`. -/
theorem envelopeResponse_disciplined (res : RouteResult) : (envelopeResponse res).Disciplined := by
  unfold envelopeResponse Envelope.response
  split
  · exact text_disciplined _ _
  split
  · exact text_disciplined _ _
  split
  · exact text_disciplined _ _
  split
  · exact text_disciplined _ _
  split
  · exact text_disciplined _ _
  rename_i _ hf _ hlr he
  have hl := Envelope.admitted_lines res.envelope res.body
  refine ⟨?_, ?_, ?_, ?_, ?_, Envelope.fields_noSecurity _ _⟩
  · rw [hl]; exact wireFields_distinct _ _ (by simpa using hf)
  · rw [hl]; exact wireFields_no_later _ _
  · rw [hl]; simpa using he
  · rw [hl]; exact wireFields_no_otherRole _ _
  · rw [hl]
    intro f hf hn
    have hm : f ∈ linesNamed locationFieldName (res.envelope.wireFields res.body) := by
      simp [linesNamed, hf, hn]
    rw [wireFields_location] at hm
    unfold locPart at hm
    cases hloc : res.envelope.location with
    | none => simp [hloc] at hm
    | some l =>
      simp only [hloc, Option.map_some, Option.toList_some, List.mem_singleton] at hm
      subst hm
      simpa [Envelope.locationRefused, hloc] using hlr

/-- **Every routed response carries exactly one `Content-Type`, its content's.** -/
theorem envelopeResponse_one_contentType (res : RouteResult) :
    (envelopeResponse res).lines.filter isContentType = [contentTypeField (envelopeResponse res).content] :=
  (envelopeResponse_disciplined res).one_contentType

/-! ## A stated caching policy reaches the wire -/

/-- **An envelope's `Cache-Control` is sent, or nothing of the response is**:
when `cacheControl = some cc`, the response carries the line
`cache-control: <cc.render>`, unless it is one of the framework's own `500`
text answers — which carry none of the route's content, so nothing a route
meant to keep out of caches. (2026-11-10, for RFC 6749 §5.1's `no-store` on
token responses, stated over the typed field rather than a header list.) -/
theorem Envelope.response_cacheControl (env : Envelope) (body : String) {cc : CacheControl}
    (h : env.cacheControl = some cc) :
    (cacheControlFieldName.value, cc.render) ∈ (env.response body).lines ∨
      ∃ msg, env.response body = .text .internalServerError msg := by
  unfold Envelope.response
  split
  · exact .inr ⟨_, rfl⟩
  split
  · exact .inr ⟨_, rfl⟩
  split
  · exact .inr ⟨_, rfl⟩
  split
  · exact .inr ⟨_, rfl⟩
  split
  · exact .inr ⟨_, rfl⟩
  exact .inl (by simp [WireResponse.lines, Envelope.typedFields, Envelope.cacheControlFields, h])

/-- A refusal's caching policy is its envelope's (`errorResult`), so
`Envelope.response_cacheControl` covers refusals too. -/
theorem errorResult_cacheControl (e : HttpErrorResponse) :
    (errorResult e).envelope.cacheControl = e.cacheControl := rfl

/-! ## M6: a JSON route's success is `200 application/json`, its codec's output -/

theorem plain_bodyPlan (body : String) : Envelope.plain.bodyPlan body = .bytes .json body := by
  simp [Envelope.bodyPlan, Envelope.plain]
  kernel_decide

private theorem plain_typedFields (body : String) :
    Envelope.plain.typedFields (Envelope.plain.bodyPlan body) = [] := by
  rw [plain_bodyPlan]; rfl

private theorem plain_wireFields (body : String) :
    Envelope.plain.wireFields body
      = [] ++ responseHeaders Envelope.plain
        ++ [(contentTypeFieldName.value, Rfc9110.MediaType.json.render)] := by
  unfold Envelope.wireFields
  rw [plain_typedFields, plain_bodyPlan]
  rfl

/-- **M6, over the envelope.** A result whose envelope is `Envelope.plain`
is sent as `200`, with no field but `Envelope.plain`'s security headers (its
`security`) and its body as `application/json` — whatever the body. -/
theorem plain_response (body : String) :
    envelopeResponse { body, envelope := Envelope.plain } =
      { status := .ok, fields := [], content := .bytes .json body
      , security := Envelope.plain.security } := by
  unfold envelopeResponse
  dsimp only
  rw [Envelope.response_lines _ _ (by kernel_decide) (typedFields_never_refused _ _ rfl)
    (by kernel_decide) rfl (by rw [plain_wireFields]; kernel_decide), plain_typedFields, plain_bodyPlan]
  rfl

/-- **M6 with a caching policy.** `Envelope.plain` with `cacheControl := some
cc` is sent as `200`, with `Envelope.plain`'s fields, then one
`Cache-Control: <cc.render>`, and the body as `application/json` — never
refused, whatever the body. The JSON success that must not be cached (RFC 6749
§5.1's token response) is this envelope. -/
theorem plainCached_response (cc : CacheControl) (body : String) :
    envelopeResponse { body, envelope := { Envelope.plain with cacheControl := some cc } } =
      { status := .ok
      , fields := [(cacheControlFieldName.value, cc.render)]
      , content := .bytes .json body
      , security := Envelope.plain.security } := by
  have hb : ({ Envelope.plain with cacheControl := some cc } : Envelope).bodyPlan body = .bytes .json body :=
    plain_bodyPlan body
  have hw : ({ Envelope.plain with cacheControl := some cc } : Envelope).wireFields body
      = [(cacheControlFieldName.value, cc.render)] ++ responseHeaders Envelope.plain
        ++ [(contentTypeFieldName.value, Rfc9110.MediaType.json.render)] := by
    unfold Envelope.wireFields
    rw [hb]
    rfl
  unfold envelopeResponse
  dsimp only
  rw [Envelope.response_lines _ _ (by cases cc <;> kernel_decide) (typedFields_never_refused _ _ rfl)
    (by cases cc <;> kernel_decide) rfl (by rw [hw]; cases cc <;> kernel_decide), hb]
  rfl

/-- **M6.** A handler's `.ok out` under `Envelope.plain` — the envelope of
every route registered with `anyRoute` (`anyRoute_envelope_is_plain`), so of
both metadata routes, RFC 8414's and RFC 9728's — is sent as `200`, its
content `jsonText (Json.encode out)`: the route's codec output, as
`application/json`. -/
theorem jsonOk_response {Out : Type} [Json.Encode Out] (out : Out) :
    envelopeResponse (RouteResult.ofOk (fun _ => Envelope.plain) out) =
      { status := .ok, fields := []
      , content := .bytes .json (jsonText (Json.encode out))
      , security := Envelope.plain.security } :=
  plain_response _

/-- **M6, on the wire's terms**: status `200`, exactly one `Content-Type`, and
it is `application/json` (`MediaType.json.render`, the one place the string is
spelled); the content is the codec's output; and the response
is disciplined, so every one of those lines is sent as written. -/
theorem jsonOk_wire {Out : Type} [Json.Encode Out] (out : Out) :
    let w := envelopeResponse (RouteResult.ofOk (fun _ => Envelope.plain) out)
    w.status = .ok ∧
    w.lines.filter isContentType = [(contentTypeFieldName.value, Rfc9110.MediaType.json.render)] ∧
    w.content = .bytes .json (jsonText (Json.encode out)) ∧
    w.Disciplined := by
  intro w
  have hw : w = _ := jsonOk_response out
  refine ⟨by rw [hw], ?_, by rw [hw], envelopeResponse_disciplined _⟩
  rw [(envelopeResponse_disciplined _).one_contentType]
  show [contentTypeField w.content] = _
  rw [hw]; rfl

/-! ## The framework's own responses -/

/-- **The method refusals**: a `501` with its text; a `405` with `Allow` and its
text — for every method list. -/
theorem methodRefusal_disciplined (r : MethodRefusal) : r.response.Disciplined := by
  cases r with
  | notImplemented =>
    exact disciplined_of_lines _ [(contentTypeFieldName.value, Rfc9110.MediaType.plain.render)] rfl
      (by kernel_decide)
  | notAllowed ms =>
    have hn := linesOk_of_bool [(allowFieldName.value, ""),
         (contentTypeFieldName.value, Rfc9110.MediaType.plain.render)] (by kernel_decide)
    have hx : fieldExact (allowFieldName.value, allowValue ms) = true :=
      fieldExact_of_valid _ _ (by kernel_decide) (allowValue_valid ms)
    apply WireResponse.disciplined_of_base
    · show LinesOk [(allowFieldName.value, allowValue ms),
        (contentTypeFieldName.value, Rfc9110.MediaType.plain.render)]
      exact linesOk_value_irrelevant hn hx (by kernel_decide)
    · intro f hf
      have hf' : f = (allowFieldName.value, allowValue ms) ∨
          f = contentTypeField (MethodRefusal.notAllowed ms).response.content := by
        simpa [MethodRefusal.response, MethodRefusal.headers] using hf
      rcases hf' with rfl | rfl
      · dsimp only; kernel_decide
      · show securityFieldNames.contains contentTypeFieldName.value.toLower = false
        kernel_decide

theorem openapiResponse_disciplined (text : String) : (openapiResponse text).Disciplined :=
  disciplined_of_lines _ [(contentTypeFieldName.value, Rfc9110.MediaType.json.render)] rfl
    (by kernel_decide)

theorem docsResponse_disciplined : docsResponse.Disciplined :=
  disciplined_of_lines _ [(contentTypeFieldName.value, Rfc9110.MediaType.html.render)] rfl
    (by kernel_decide)

theorem shellResponse_disciplined (a : ShellAnswer) : (shellResponse a).Disciplined :=
  disciplined_of_lines _ [(cacheControlFieldName.value, CacheControl.noCache.render),
    (contentTypeFieldName.value, Rfc9110.MediaType.html.render)] rfl (by kernel_decide)

theorem notFoundResponse_disciplined : notFoundResponse.Disciplined := text_disciplined _ _
theorem nonNormalPathResponse_disciplined : nonNormalPathResponse.Disciplined := text_disciplined _ _
theorem partialPutResponse_disciplined : partialPutResponse.Disciplined := text_disciplined _ _

theorem handlerThrewResponse_disciplined : handlerThrewResponse.Disciplined :=
  disciplined_of_lines _ [(contentTypeFieldName.value, Rfc9110.MediaType.json.render)] rfl
    (by kernel_decide)

private theorem staticMediaType_mem (rel : String) :
    staticMediaType rel ∈ [ Rfc9110.MediaType.html, .css, .javascript, .json, .svg, .png
                          , .octetStream ] := by
  unfold staticMediaType
  repeat (first | split | simp)

/-- **A static file**, for every path and every content. -/
theorem staticResponse_disciplined (sec : ResponseSecurity) (rel : String) (bytes : ByteArray) :
    (staticResponse sec rel bytes).Disciplined := by
  have hall : ∀ mt ∈ [ Rfc9110.MediaType.html, .css, .javascript, .json, .svg, .png
                     , .octetStream ],
      (linesDisciplined [(contentTypeFieldName.value, mt.render)]
        && [(contentTypeFieldName.value, mt.render)].all
          fun f => !securityFieldNames.contains f.1.toLower) = true := by kernel_decide
  exact disciplined_of_lines _ _ rfl (hall _ (staticMediaType_mem rel))

/-- **A stream's `503`**, for every budget policy. -/
theorem busyResponse_disciplined (rs : ResponseStream) : rs.busyResponse.Disciplined := by
  have hn := linesOk_of_bool [(retryAfterFieldName.value, ""),
       (contentTypeFieldName.value, Rfc9110.MediaType.json.render)] (by kernel_decide)
  have hx : fieldExact (retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs) = true :=
    fieldExact_of_valid _ _ (by kernel_decide) (natValue_valid _)
  apply WireResponse.disciplined_of_base
  · show LinesOk [(retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs),
      (contentTypeFieldName.value, Rfc9110.MediaType.json.render)]
    exact linesOk_value_irrelevant hn hx (by kernel_decide)
  · intro f hf
    have hf' : f = (retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs) ∨
        f = contentTypeField rs.busyResponse.content := by
      simpa [ResponseStream.busyResponse] using hf
    rcases hf' with rfl | rfl
    · dsimp only; kernel_decide
    · show securityFieldNames.contains contentTypeFieldName.value.toLower = false
      kernel_decide

/-- **The observer's field name is `serverTimingFieldName`** — the constant
`serveObserved` writes with — so reserving `observerFieldNames` reserves the
field it writes. -/
theorem observerFieldNames_spelling : observerFieldNames = [serverTimingFieldName.value] := by
  kernel_decide

/-! ## Teeth -/

/-- A planner that sends a success as `Std.Http`'s `.text` builder would:
the status and fields right, the content as `text/plain`. The plausible
wrong version: it is what every framework writer outside `applyEnvelope`
used until 2026-11-10, and an HTML page went out as `text/plain` this way
once already (`Envelope.body`'s docstring). -/
def textPlainPlanner (res : RouteResult) : WireResponse :=
  { status := res.envelope.wireStatus, fields := responseHeaders res.envelope
  , content := .bytes .plain res.body }

/-- **RFC 8414 §3.2 / RFC 9728 §3.2, as a property of the planner**: a JSON
route's success is `200`, its content the body as `application/json`, and
disciplined (so exactly one `Content-Type`). -/
def JsonSuccess (plan : RouteResult → WireResponse) : Prop :=
  ∀ body : String,
    (plan { body, envelope := Envelope.plain }).status = .ok ∧
    (plan { body, envelope := Envelope.plain }).content = .bytes .json body ∧
    (plan { body, envelope := Envelope.plain }).Disciplined

/-- **M6 has teeth**: the planner `applyEnvelope` sends satisfies it, and one
that writes the success as `text/plain` does not. -/
def jsonOkSpec : Formality.Spec (RouteResult → WireResponse) where
  prop := JsonSuccess
  impl := envelopeResponse
  satisfies := fun body => by
    rw [plain_response body]
    refine ⟨rfl, rfl, ?_⟩
    rw [← plain_response body]
    exact envelopeResponse_disciplined _
  counter := textPlainPlanner
  rejects := fun h => by
    have := (h "{}").2.1
    simp only [textPlainPlanner, BodyPlan.bytes.injEq] at this
    exact absurd this.1 (by decide)

/-- The method refusals as this dispatcher sent them until 2026-11-05: a `405`
for every refused method, with no `Allow` — RFC 9110 §15.5.6's MUST broken
(and §9.1's `501` for an unknown method missed). -/
def allowlessRefusal (_ : MethodRefusal) : WireResponse :=
  .text .methodNotAllowed "method not allowed"

/-- **RFC 9110 §15.5.6 / §10.2.1, as a property of the refusal planner**: a
`405` carries `Allow` with the methods the path serves, and is disciplined. -/
def AllowOn405 (plan : MethodRefusal → WireResponse) : Prop :=
  ∀ ms : List Method,
    (plan (.notAllowed ms)).status = .methodNotAllowed ∧
    (allowFieldName.value, allowValue ms) ∈ (plan (.notAllowed ms)).lines ∧
    (plan (.notAllowed ms)).Disciplined

/-- **The `405` has teeth**: `MethodRefusal.response` carries `Allow`, the
`Allow`-less refusal of 2026-11-05 does not. -/
def allowSpec : Formality.Spec (MethodRefusal → WireResponse) where
  prop := AllowOn405
  impl := MethodRefusal.response
  satisfies := fun ms => ⟨rfl, by simp [MethodRefusal.response, WireResponse.lines,
    MethodRefusal.headers], methodRefusal_disciplined _⟩
  counter := allowlessRefusal
  rejects := fun h => by
    have := (h [.get]).2.1
    revert this
    kernel_decide

/-! ## RFC 9110 §4.2 and §10.2.2: every `Location` Ndugueo sends

`Disciplined.location`, for routed responses (`envelopeResponse_disciplined`)
and the framework's own (none of which has a `Location`), says every
`Location` line passes `locationValueOk`. What that means, in RFC 3986's and
RFC 9110's terms: -/

/-- **A `Location` that passes is an RFC 3986 URI reference** — in the language
of Appendix A's `URI-reference` (rfc9110-2.2-2 for this field: `Location =
URI-reference`, §10.2.2) — and its parse keeps §4.2's sender rules. -/
theorem locationValueOk_sound {v : String} (h : locationValueOk v = true) :
    Rfc3986.Grammar.URIreference.Lang v.toList ∧
      ∃ u, Rfc3986.UriReference.parse? v = some u ∧ referenceGeneratable u = true := by
  unfold locationValueOk at h
  cases hp : Rfc3986.UriReference.parse? v with
  | none => rw [hp] at h; cases h
  | some u =>
    rw [hp] at h
    exact ⟨Rfc3986.UriReference.parse?_isSome_iff.1 (by simp [hp]), u, rfl, h⟩

/-- **§4.2.1, §4.2.2, §4.2.4**: an `http`/`https` reference that passes has an
authority, its host is not empty, and it has no userinfo. -/
theorem referenceGeneratable_http {u : Rfc3986.UriReference} (h : referenceGeneratable u = true)
    {s : String} (hs : u.scheme = some s) (hh : isHttpScheme s = true) :
    ∃ a, u.authority = some a ∧ a.userinfo = none ∧ a.host ≠ "" := by
  unfold referenceGeneratable at h
  rw [hs] at h
  simp only [hh, ite_true] at h
  cases ha : u.authority with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    simp only [Option.map_some, Option.getD_some, authorityGeneratable, Bool.and_eq_true,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
    refine ⟨a, rfl, h.1, fun he => ?_⟩
    rw [he] at h
    exact absurd h.2 (by decide)

/-- **A network-path reference that passes** (`//host/p`, resolved against
the response's own http(s) URI) has a host and no userinfo too. -/
theorem referenceGeneratable_networkPath {u : Rfc3986.UriReference} (h : referenceGeneratable u = true)
    (hs : u.scheme = none) {a : Rfc3986.Authority} (ha : u.authority = some a) :
    a.userinfo = none ∧ a.host ≠ "" := by
  unfold referenceGeneratable at h
  rw [hs, ha] at h
  simp only [authorityGeneratable, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  refine ⟨h.1, fun he => ?_⟩
  rw [he] at h
  exact absurd h.2 (by decide)

/-- **rfc9110-4.2.1-1, 4.2.2-1, 4.2.4-1 (server), and 2.2-2 for `Location`.**
Every `Location` line of every routed response — admitted or refused, for
every envelope and body — is a URI reference that keeps §4.2's sender rules.
With `Disciplined.location` of the framework's own responses (which carry
none), every `Location` Ndugueo plans. -/
theorem envelopeResponse_location (res : RouteResult) :
    ∀ f ∈ (envelopeResponse res).lines, f.1.toLower = locationFieldName → locationValueOk f.2 = true :=
  (envelopeResponse_disciplined res).location

/-- **What `Envelope.response` was until 2026-11-11**: every check but the
`Location` one. -/
def responseUncheckedLocation (env : Envelope) (body : String) : WireResponse :=
  if env.statusRefused then
    .text .internalServerError "status"
  else if env.fieldsRefused body then
    .text .internalServerError "fields"
  else if !env.cookieNamesDistinct then
    .text .internalServerError "names"
  else if !(env.wireFields body).all fieldExact then
    .text .internalServerError "exact"
  else
    { status := env.wireStatus
    , fields := responseHeaders env ++ env.typedFields (env.bodyPlan body)
    , content := env.bodyPlan body }

/-- The property, over planners: every `Location` they send is one a sender
may generate. -/
def LocationsGeneratable (plan : RouteResult → WireResponse) : Prop :=
  ∀ res, ∀ f ∈ (plan res).lines, f.1.toLower = locationFieldName → locationValueOk f.2 = true

/-- A redirect to an `https` URI carrying a userinfo — the shape of a
credential smuggled into a link (§4.2.4, §17.5's "phishing by userinfo"). -/
def userinfoRedirect : RouteResult :=
  { body := "null", envelope := { location := some "https://user@example.com/" } }

/-- **The `Location` check has teeth**: `envelopeResponse` satisfies
`LocationsGeneratable`, and the planner without the check sends
`Location: https://user@example.com/`. -/
def locationSpec : Formality.Spec (RouteResult → WireResponse) where
  prop := LocationsGeneratable
  impl := envelopeResponse
  satisfies := envelopeResponse_location
  counter := fun res => responseUncheckedLocation res.envelope res.body
  rejects := fun h => by
    have := h userinfoRedirect (locationFieldName, "https://user@example.com/") (by kernel_decide)
      (by kernel_decide)
    revert this
    kernel_decide

/-! ## RFC 9110 §15.2: Ndugueo plans no `1xx`

"A server MUST NOT send a 1xx response to an HTTP/1.0 client" (rfc9110-15.2-1).
Ndugueo sends no `1xx` to anyone: every response it plans has a final status.
The one `1xx` on a Ndugueo server's wire is `Std.Http`'s own `100 Continue`,
which `hasExpectContinue` (`Protocol/H1.lean`, v4.35.0, `private`) sends only
to an HTTP/1.1 request — read, not proved. -/

/-- Is this response's status final (`200`–`599`)? -/
def WireResponse.final (w : WireResponse) : Bool :=
  Rfc9110.StatusCode.isFinal (Envelope.statusCode w.status)

/-- **Every routed response has a final status** — admitted or refused, for
every envelope and body: the `500` text answers, or `wireStatus`. -/
theorem final_of_status (w : WireResponse) (s : Status) (h : w.status = s)
    (hs : Rfc9110.StatusCode.isFinal (Envelope.statusCode s) = true) : w.final = true := by
  unfold WireResponse.final; rw [h]; exact hs

private theorem text500_final (msg : String) : (WireResponse.text .internalServerError msg).final = true :=
  final_of_status _ .internalServerError rfl (by decide)

theorem envelopeResponse_final (res : RouteResult) : (envelopeResponse res).final = true := by
  unfold envelopeResponse Envelope.response
  split
  · exact text500_final _
  split
  · exact text500_final _
  split
  · exact text500_final _
  split
  · exact text500_final _
  split
  · exact text500_final _
  exact wireStatus_final _

/-- **The framework's own responses have final statuses.** -/
theorem frameworkResponses_final (r : MethodRefusal) (text : String) (sec : ResponseSecurity) (rel : String)
    (bytes : ByteArray) (rs : ResponseStream) :
    r.response.final = true ∧ (openapiResponse text).final = true ∧ docsResponse.final = true ∧
    notFoundResponse.final = true ∧ nonNormalPathResponse.final = true ∧
    partialPutResponse.final = true ∧ handlerThrewResponse.final = true ∧
    (staticResponse sec rel bytes).final = true ∧ rs.busyResponse.final = true := by
  refine ⟨?_, final_of_status _ .ok rfl (by decide), final_of_status _ .ok rfl (by decide),
    final_of_status _ .notFound rfl (by decide), final_of_status _ .badRequest rfl (by decide),
    final_of_status _ .badRequest rfl (by decide),
    final_of_status _ handlerFailureResponse.status rfl (by decide),
    final_of_status _ .ok rfl (by decide), final_of_status _ .serviceUnavailable rfl (by decide)⟩
  cases r
  · exact final_of_status _ .notImplemented rfl (by decide)
  · exact final_of_status _ .methodNotAllowed rfl (by decide)

/-! ## RFC 9110 §15.6.4: the framework's `503` says when to retry

"The server MAY send a Retry-After header field (Section 10.2.3) to suggest
an appropriate amount of time for the client to wait before retrying the
request" (rfc9110-15.6.4-1). Taken: the one `503` Ndugueo builds — a stream
over its budget (`ResponseStream.busyResponse`, sent by
`ResponseStream.respond`) — carries `Retry-After` as `delay-seconds`
(§10.2.3: `Retry-After = HTTP-date / delay-seconds`, `delay-seconds =
1*DIGIT`), the policy's, sent as written. -/

/-- **The stream's `503` carries `Retry-After: <the policy's seconds>`**, as
`delay-seconds` — a run of digits, so never an HTTP-date to get wrong — for
every budget policy. -/
theorem busyResponse_retryAfter (rs : ResponseStream) :
    rs.busyResponse.status = .serviceUnavailable ∧
    (retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs) ∈ rs.busyResponse.lines ∧
    (toString rs.budget.policy.retryAfterSecs).toList.all Char.isDigit = true ∧
    (toString rs.budget.policy.retryAfterSecs).toList ≠ [] := by
  refine ⟨rfl, by simp [ResponseStream.busyResponse, WireResponse.lines], ?_, ?_⟩
  · have h := Nat.toList_repr (n := rs.budget.policy.retryAfterSecs)
    simp only [toString]
    rw [h, List.all_eq_true]
    intro c hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  · have h := Nat.toList_repr (n := rs.budget.policy.retryAfterSecs)
    simp only [toString]
    rw [h]
    exact Nat.toDigits_ne_nil

/-! ## RFC 9110 §8.3: content goes out with its `Content-Type`

"A sender that generates a message containing content SHOULD generate a
Content-Type header field in that message unless the intended media type of
the enclosed representation is unknown to the sender" (rfc9110-8.3-1). By
type: `WireResponse` has no field for `Content-Type`; `lines` derives the one
it carries from the content's plan, so a response whose content has no type,
or a type that disagrees with the content, has no inhabitant. -/

/-- **Every planned response carries its content's `Content-Type`**, for every
response — the routed ones and the framework's own alike, because they are
all `WireResponse`s. With `Disciplined.one_contentType`: exactly one. -/
theorem WireResponse.contentType_sent (w : WireResponse) :
    contentTypeField w.content ∈ w.lines := by
  simp [WireResponse.lines]

/-! ## RFC 9112 §6.1: the transfer codings refused -/

/-- `gzip, chunked` — the coding `Std.Http` admits and does not decode — is
refused, and so are a parameter and two lines; one `chunked` line, in any
case, is not, and no field is not. (Here, not in `NdugueoNative.Server`: deciding
`String.toLower` needs its body, `import all`.) -/
theorem unsupportedCoding_examples :
    unsupportedCoding ["gzip, chunked"] = true ∧ unsupportedCoding ["chunked;x=1"] = true ∧
    unsupportedCoding ["gzip", "chunked"] = true ∧ unsupportedCoding ["chunked"] = false ∧
    unsupportedCoding ["Chunked"] = false ∧ unsupportedCoding [] = false := by
  kernel_decide

/-- **The `501` is disciplined and final.** -/
theorem unsupportedCodingResponse_disciplined : unsupportedCodingResponse.Disciplined :=
  text_disciplined _ _

theorem unsupportedCodingResponse_final : unsupportedCodingResponse.final = true :=
  final_of_status _ .notImplemented rfl (by decide)

end Ndugueo
