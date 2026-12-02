-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.PipelineTheory
public import Spec
import all Ndugueo.Observable
import all Ndugueo.Route
import all Ndugueo.Reads
import all Ndugueo.Error
import all Ndugueo.OpenApi

public section
@[expose] section

/-!
# `Ndugueo.RefusalDocTheory` — every refusal the checks can produce is documented

(2026-11-11.)

The OpenAPI document is generated from the route list the server dispatches
from; that is the promise that it is not a hand-maintained fiction. Until this
module it kept the promise for requests and broke it for refusals: every
operation listed `200` alone, while the four checks the dispatcher makes before
a handler (`AnyRoute.checks`) answered `400`, `401` with a challenge, `403`,
`422` or a `303` to the sign-in — none of them in the document.

The theorem here is about the dispatcher's own checks and the document's own
projection, so it cannot be satisfied by a helper the dispatcher does not use:

* `refusal_documented` — for every route, environment and request, whatever
  refusal **any** check produces (`Check.run`, the value `prepare` folds) has
  an entry in `route.toOperation.responses` at its status — or `default`, for a
  guard that does not declare its refusals — and that entry describes its
  `WWW-Authenticate` (when it carries challenges) and its `Location` (when it
  redirects);
* `prepare_refusal_documented` — the same for what `prepare` answers;
* `refusalDocSpec` — the property as a `Formality.Spec` over projections,
  whose counter is the projection of before (`200` alone), rejected on
  `PipelineTheory.screenedRoute`;
* `toOperation_keys_codes` — a route whose guard declares its refusals gets no
  `default`: every key is a status. `toOperation_default` — one that does not,
  does.

What makes the projection possible is that each check's refusals are a value
of the route: the required reads' `Refusal`s are in the declaration already;
the decoder's are `FrameworkError`'s two statuses; the screen and the guard,
which are functions, DECLARE theirs (`Route.screenRefusals`,
`AnyRoute.guardRefusals`), and the route's type holds them to the declaration
(`Route.screenDeclared`, `AnyRoute.guardDeclared`).
-/

namespace Ndugueo

open AnyRoute Std.Http

/-! ## The decoder -/

/-- **A decoding failure is `400` or `422`**, with no challenge and no
`Location`: what `decodeRefusalShapes` publishes. -/
theorem frameworkError_shape (e : FrameworkError) :
    (ApiErrorLike.toHttpErrorResponse e).shape ∈ decodeRefusalShapes := by
  cases e
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.head _
  · exact List.Mem.head _

/-! ## The projection: one entry per status, describing its headers -/

theorem refusalHeaders_www {ds : List DocumentedRefusal} {d : DocumentedRefusal} (hd : d ∈ ds)
    (hc : d.shape.challenges ≠ []) :
    ∃ h ∈ refusalHeaders ds, h.name = wwwAuthenticateHeader := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hc
  have hmem : x ∈ (ds.flatMap (·.shape.challenges)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d, hd, hx⟩)
  have hne : ((ds.flatMap (·.shape.challenges)).eraseDups).isEmpty = false := by
    cases h : (ds.flatMap (·.shape.challenges)).eraseDups with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  refine ⟨wwwAuthenticateDoc ((ds.flatMap (·.shape.challenges)).eraseDups), ?_, rfl⟩
  simp only [refusalHeaders, hne]
  simp

theorem refusalHeaders_location {ds : List DocumentedRefusal} {d : DocumentedRefusal} (hd : d ∈ ds)
    (hr : d.shape.redirects = true) :
    ∃ h ∈ refusalHeaders ds, h.name = locationFieldName := by
  have hany : ds.any (·.shape.redirects) = true := List.any_eq_true.mpr ⟨d, hd, hr⟩
  exact ⟨locationDoc, by simp [refusalHeaders, hany], rfl⟩

/-- Headers that include a group's headers describe every member's shape. -/
theorem describes_of_headers {ds : List DocumentedRefusal} {d : DocumentedRefusal} (hd : d ∈ ds)
    (resp : Response) (hh : ∀ h ∈ refusalHeaders ds, h ∈ resp.headers) :
    resp.Describes d.shape :=
  ⟨fun hc => let ⟨h, hm, hn⟩ := refusalHeaders_www hd hc; ⟨h, hh h hm, hn⟩,
   fun hr => let ⟨h, hm, hn⟩ := refusalHeaders_location hd hr; ⟨h, hh h hm, hn⟩⟩

/-- **Completeness of the projection**: every documented refusal has an entry
at its status that describes its shape. -/
theorem refusalResponses_complete (success : Response) (ds : List DocumentedRefusal)
    (undeclared : Bool) {d : DocumentedRefusal} (hd : d ∈ ds) :
    ∃ k resp, (k, resp) ∈ refusalResponses success ds undeclared ∧ k = codeKey d.shape.code
      ∧ resp.Describes d.shape := by
  by_cases hok : d.shape.code = Status.ok.toCode
  · -- at the success's status: the success entry carries the group's headers
    have hin : d ∈ ds.filter (·.shape.code == Status.ok.toCode) :=
      List.mem_filter.mpr ⟨hd, by simp [hok]⟩
    have hne : (ds.filter (·.shape.code == Status.ok.toCode)).isEmpty = false := by
      cases h : ds.filter (·.shape.code == Status.ok.toCode) with
      | nil => rw [h] at hin; cases hin
      | cons _ _ => rfl
    let atOk := ds.filter (·.shape.code == Status.ok.toCode)
    refine ⟨codeKey Status.ok.toCode,
      { success with
        description := success.description ++ ". Or: " ++ refusalDescription atOk
        headers := success.headers ++ refusalHeaders atOk },
      ?_, by rw [hok], describes_of_headers hin _ (fun h hm => List.mem_append_right _ hm)⟩
    simp only [refusalResponses, hne]
    exact List.mem_append_left _ (List.mem_cons_self ..)
  · -- elsewhere: the entry of its own status
    have hc : d.shape.code ∈ ((ds.map (·.shape.code)).eraseDups).filter (· != Status.ok.toCode) :=
      List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map_of_mem hd), by simpa using hok⟩
    have hin : d ∈ ds.filter (·.shape.code == d.shape.code) := List.mem_filter.mpr ⟨hd, by simp⟩
    refine ⟨codeKey d.shape.code,
      { description := refusalDescription (ds.filter (·.shape.code == d.shape.code))
        headers := refusalHeaders (ds.filter (·.shape.code == d.shape.code)) },
      ?_, rfl, describes_of_headers hin _ (fun _ hm => hm)⟩
    simp only [refusalResponses]
    refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_map.mpr ⟨d.shape.code, hc, rfl⟩

/-- **An undeclared guard's refusals are documented by `default`**, which
names both headers a refusal may carry, so it describes every shape. -/
theorem refusalResponses_default (success : Response) (ds : List DocumentedRefusal) :
    ∃ resp, (defaultResponseKey, resp) ∈ refusalResponses success ds true
      ∧ ∀ s, resp.Describes s := by
  refine ⟨undeclaredGuardResponse, ?_, fun _ =>
    ⟨fun _ => ⟨wwwAuthenticateDoc [], by simp [undeclaredGuardResponse], rfl⟩,
     fun _ => ⟨locationDoc, by simp [undeclaredGuardResponse], rfl⟩⟩⟩
  simp [refusalResponses]

/-- **Without an undeclared guard, every key is a status**: no `default`. -/
theorem refusalResponses_keys (success : Response) (ds : List DocumentedRefusal) :
    ∀ p ∈ refusalResponses success ds false, ∃ c, p.1 = codeKey c := by
  intro p hp
  simp only [refusalResponses, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
    List.mem_map] at hp
  rcases hp with rfl | ⟨c, _, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨c, rfl⟩

/-! ## A route's refusals are in its document -/

theorem codeKey_shape (e : HttpErrorResponse) : codeKey e.shape.code = codeKey e.status.toCode := rfl

/-- The projection lemma at the route: a documented refusal of `refusalDocs`
documents every response of that shape. -/
theorem documents_of_mem {Env : Type} (route : AnyRoute Env) (e : HttpErrorResponse)
    (src : RefusalSource) (h : ⟨src, e.shape⟩ ∈ route.refusalDocs) :
    Documents route.toOperation.responses e := by
  obtain ⟨k, resp, hk, rfl, hd⟩ := refusalResponses_complete route.successResponse
    route.refusalDocs (!route.guardRefusals.isDeclared) h
  exact ⟨_, resp, hk, Or.inl rfl, hd⟩

/-- **The theorem.** Whatever refusal any of the checks the dispatcher makes
before a handler produces — for every route, environment and request — the
route's OpenAPI operation has an entry for it: at its status, or `default`
when the route's guard does not declare its refusals; and that entry
describes its `WWW-Authenticate` and its `Location`. -/
theorem refusal_documented {Env : Type} (route : AnyRoute Env) (env : Env) (req : RawRequest)
    (c : Check) (e : HttpErrorResponse) (h : c.run route env req = .error e) :
    Documents route.toOperation.responses e := by
  cases c with
  | screen =>
    simp only [Check.run] at h
    split at h
    · rename_i f hf
      cases h
      apply documents_of_mem route _ .screen
      rw [Refusal.shape_pick]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      exact List.mem_map.mpr ⟨f.shape, route.screen_declared _ f hf, rfl⟩
    · cases h
  | requiredReads =>
    simp only [Check.run] at h
    split at h
    · rename_i e' he
      cases h
      obtain ⟨f, hf, rfl⟩ := missingRequired_shape route.kind _ e he
      apply documents_of_mem route _ .requiredRead
      rw [Refusal.shape_pick]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    · cases h
  | guard =>
    simp only [Check.run] at h
    split at h
    · rename_i f hf
      cases h
      have ha := route.guardDeclared env _ f hf
      cases hg : route.guardRefusals with
      | undeclared =>
        obtain ⟨resp, hm, hd⟩ := refusalResponses_default route.successResponse route.refusalDocs
        refine ⟨_, resp, ?_, Or.inr rfl, hd _⟩
        simpa [AnyRoute.toOperation, hg, RefusalDecl.isDeclared] using hm
      | declared ss =>
        rw [hg] at ha
        apply documents_of_mem route _ .guard
        rw [Refusal.shape_pick]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        exact List.mem_map.mpr ⟨f.shape, by rw [hg]; exact ha, rfl⟩
    · cases h
  | decode =>
    simp only [Check.run] at h
    split at h
    · rename_i fe hfe
      cases h
      apply documents_of_mem route _ .decode
      refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨_, frameworkError_shape fe, rfl⟩
    · cases h

/-- **And for what `prepare` answers**: a refusal of the dispatcher's
pre-handler pipeline is one check's (`prepare_eq`), so it is documented. -/
theorem prepare_refusal_documented {Env : Type} (route : AnyRoute Env) (env : Env)
    (req : RawRequest) (e : HttpErrorResponse) (h : route.prepare env req = .error e) :
    Documents route.toOperation.responses e := by
  rw [prepare_eq] at h
  split at h
  · rename_i f hf
    cases h
    exact refusal_documented route env req .screen _ (by simp [Check.run, hf])
  · split at h
    · rename_i e' hm
      cases h
      exact refusal_documented route env req .requiredReads _ (by simp [Check.run, hm])
    · split at h
      · rename_i f hp
        cases h
        exact refusal_documented route env req .guard _ (by simp [Check.run, hp])
      · split at h
        · rename_i fe hd
          cases h
          exact refusal_documented route env req .decode _ (by simp [Check.run, hd])
        · cases h

/-- **A refusal that carries a challenge is documented with
`WWW-Authenticate`** — RFC 9110 §11.6.1's header, in the document as on the
wire (`HttpErrorResponse.wireHeaders`). -/
theorem refusal_challenge_documented {Env : Type} (route : AnyRoute Env) (env : Env)
    (req : RawRequest) (c : Check) (e : HttpErrorResponse) (h : c.run route env req = .error e)
    (hc : e.challenges ≠ []) :
    ∃ k resp, (k, resp) ∈ route.toOperation.responses
      ∧ (k = codeKey e.status.toCode ∨ k = defaultResponseKey)
      ∧ ∃ hd ∈ resp.headers, hd.name = wwwAuthenticateHeader := by
  obtain ⟨k, resp, hm, hk, hw, _⟩ := refusal_documented route env req c e h
  exact ⟨k, resp, hm, hk, hw (fun h0 => hc ((HttpErrorResponse.shape_challenges_eq_nil e).mp h0))⟩

/-- **A route whose guard declares its refusals gets no `default`**: every key
of its responses is a status, so every refusal is documented at its own. -/
theorem toOperation_keys_codes {Env : Type} (route : AnyRoute Env)
    (hg : route.guardRefusals.isDeclared = true) :
    ∀ p ∈ route.toOperation.responses, ∃ c, p.1 = codeKey c := by
  have : (!route.guardRefusals.isDeclared) = false := by simp [hg]
  simp only [AnyRoute.toOperation, this]
  exact refusalResponses_keys _ _

/-- **A route whose guard does not declare its refusals says so**: its
responses have a `default` entry. -/
theorem toOperation_default {Env : Type} (route : AnyRoute Env)
    (hg : route.guardRefusals = .undeclared) :
    ∃ resp, (defaultResponseKey, resp) ∈ route.toOperation.responses := by
  obtain ⟨resp, hm, _⟩ := refusalResponses_default route.successResponse route.refusalDocs
  exact ⟨resp, by simpa [AnyRoute.toOperation, hg, RefusalDecl.isDeclared] using hm⟩

/-! ## The property, with teeth -/

/-- A projection of routes to operations, as `buildDoc` uses one. -/
abbrev Projection : Type 1 := ∀ {Env : Type}, AnyRoute Env → Operation

/-- **Every refusal the checks can produce is documented by the projection.** -/
def RefusalsDocumented (proj : Projection) : Prop :=
  ∀ {Env : Type} (route : AnyRoute Env) (env : Env) (req : RawRequest) (c : Check)
    (e : HttpErrorResponse), c.run route env req = .error e → Documents (proj route).responses e

/-- **The projection of before (until 2026-11-11)**: the success alone, at
`"200"` — the key spelled as it was. -/
def successOnly : Projection := fun r =>
  { r.toOperation with responses := [("200", r.successResponse)] }

theorem toOperation_documents : RefusalsDocumented (fun r => r.toOperation) :=
  fun route env req c e h => refusal_documented route env req c e h

/-- **The projection of before documents no refusal**: on
`PipelineTheory.screenedRoute`, whose screen refuses every head with `403`,
it has no `"403"` and no `default`. -/
theorem successOnly_violates : ¬ RefusalsDocumented successOnly := by
  intro h
  obtain ⟨k, resp, hm, hk, _⟩ :=
    h PipelineTheory.screenedRoute () {} .screen PipelineTheory.screenRefusal.api rfl
  simp only [successOnly, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  revert hk
  decide

/-- **The spec, bundled**: `impl` is the projection `buildDoc` uses; `counter`
the one it used until 2026-11-11, which listed `200` alone. -/
def refusalDocSpec : Formality.Spec Projection where
  prop := RefusalsDocumented
  impl := fun r => r.toOperation
  satisfies := toOperation_documents
  counter := successOnly
  rejects := successOnly_violates

end Ndugueo
