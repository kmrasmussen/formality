-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Reads
public import Ndugueo.Route
import all Ndugueo.Reads
import all Ndugueo.Route

public section
@[expose] section

/-!
# RFC 6265 on the server side: what a route reads does not depend on order

RFC 6265 §4.2.2: "servers SHOULD NOT rely upon the serialization order" of the
`Cookie` header, and "if the Cookie header contains two cookies with the same
name … servers SHOULD NOT rely upon the order in which these cookies appear".

The classified read a handler gets (`RequestContext.cookie` — `absent`, `one`,
`repeated`, `malformed`) is a function of the *multiset* of pieces: permuting
the pieces of the request's `Cookie` fields changes nothing (`classify_perm`).
Two copies of one name are `repeated`, never a value (`Single.ofList`), so the
second half of §4.2.2 holds by the same theorem: there is no position to rely
on. The ordered list (`RequestContext.cookies`) is still offered, for a handler
that writes `(ctx.cookies n).bind List.head?` — first-wins visibly, at its own
call site. That is why the standards matrix grades the framework row weak and the
sign-in layer's session read strong.

The response side of RFC 6265 (one `Set-Cookie` per cookie-name) is
`Envelope.cookieNamesDistinct`, refused by `applyEnvelope` when false.
-/

namespace Ndugueo

/-- `Single.ofList` sees only the length and, for one element, the element. -/
theorem Single.ofList_perm {α : Type} {l l' : List α} (h : l.Perm l') :
    Single.ofList l = Single.ofList l' := by
  match l, l', h with
  | [], l', h => rw [List.Perm.nil_eq h]
  | [a], l', h => rw [List.perm_singleton.mp h.symm]
  | a :: b :: t, l', h =>
    match l', h with
    | [], h => exact absurd h.length_eq (by simp)
    | [c], h => exact absurd h.length_eq (by simp)
    | c :: d :: u, h => simp only [Single.ofList, h.length_eq]

/-- The classified reading of one cookie name, as `RequestContext.cookie`
computes it from the captured pieces. -/
def classifyReading (nm : List UInt8) (segs : List (List UInt8)) : Single String :=
  match readingOf nm segs with
  | none => .malformed
  | some vs => .ofList vs

/-- **Permuting the `Cookie` pieces changes no classified read** (RFC 6265
§4.2.2). -/
theorem classify_perm (nm : List UInt8) {segs segs' : List (List UInt8)}
    (h : segs.Perm segs') : classifyReading nm segs = classifyReading nm segs' := by
  have hown : (ownSegments nm segs).Perm (ownSegments nm segs') := h.filter _
  have hall : (ownSegments nm segs).all (fun p => (okValue p).isSome)
      = (ownSegments nm segs').all (fun p => (okValue p).isSome) := hown.all_eq
  unfold classifyReading readingOf
  by_cases hb : (ownSegments nm segs').all (fun p => (okValue p).isSome) = true
  · simp only [hall, hb, ite_true]
    exact Single.ofList_perm (hown.filterMap _)
  · simp only [hall, hb]; rfl

/-- **What a handler reads is `classifyReading` of every piece of the
request's `Cookie` fields**, so `classify_perm` is a fact about
`RequestContext.cookie` on the context the dispatcher captures. -/
theorem cookie_capture_classify (rs : Reads) (q : Array (String × String))
    (f : Std.Http.Header.Name → List String) (b : String) (n : CookieName)
    (h : rs.declaresCookie n = true) :
    (capture rs q f b).cookie n h = classifyReading n.bytes (cookieSegments (f cookieFieldName)) := by
  simp only [RequestContext.cookie, cookies_capture rs q f b n h, classifyReading]
  cases readingOf n.bytes (cookieSegments (f cookieFieldName)) <;> rfl

/-- Two admissible copies of one name are `repeated`, whatever they say and in
whichever order. -/
theorem classify_two (nm : List UInt8) (p q : List UInt8)
    (hp : Rfc6265.claimedName p = nm) (hq : Rfc6265.claimedName q = nm)
    (vp vq : String) (hvp : okValue p = some vp) (hvq : okValue q = some vq) :
    classifyReading nm [p, q] = .repeated 2 := by
  simp [classifyReading, readingOf, ownSegments, hp, hq, hvp, hvq, Single.ofList]

end Ndugueo
