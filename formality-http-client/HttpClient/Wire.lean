-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Credential
public import HttpClient.Limits

public section
@[expose] section

/-!
# `HttpClient.Wire` — a request, its endpoint, its bounds, its credential

A caller builds a `Request`: method, headers, body, `Limits` — and **no
credential**. It cannot hold an `Authorization` field (`noCredential`,
generalising `Http.BearerRequest.noCredential` to every material), so the
only way a secret reaches the request is `prepare`, which attaches a
`Credential` only when the endpoint's origin is in its audience.

`Wire` is what `prepare` returns: a `Draft` (endpoint, request, credential)
**with the proof that it is bound** (`Draft.Bound`). So a wire carrying a
credential outside its audience has no inhabitant, and the Spec below states
the same fact about the attaching *function*, with the counter that today's
helpers are (`attachAny`).

## Redirects

`HttpClient.send` follows nothing: a 3xx comes back with its `Location`
parsed as an `Endpoint .peer`. A caller that follows builds the follow-up with
`Wire.retarget`, which is `prepare` again — the credential is re-derived from
its audience on the new origin, the new endpoint is a peer one (https, dialled
through the SSRF vet), and nothing is copied. Scheme and port are part of the
origin, so a same-host `https → http` downgrade (requests CVE-2018-18074), a
port change (curl CVE-2022-27776) and a host change (curl CVE-2018-1000007)
are one check (`redirectSpec`).

## Methods

`Request.sendable`: never `TRACE` (it reflects the request, credentials
included — a declared strengthening on our own output) and never
`CONNECT` (it takes an authority-form target, which `Rfc9112.RequestTarget`
cannot hold).
-/

namespace HttpClient

open Rfc9112 (RequestTarget)
open Rfc9110 (Method)

/-- Methods this client sends: not `TRACE`, not `CONNECT`. -/
def sendable : Method → Bool
  | .trace | .connect => false
  | _ => true

/-- **A request, before a credential is attached.** -/
structure Request where
  method : Method
  userAgent : Http.UserAgent := .formalityTls
  headers : List Http.Header := []
  /-- Each header names a different field (RFC 9110 §5.3; `Http.Request.distinct`):
  with the builder's names reserved and the credential's `Authorization` the
  only one, every rendered request names each field once
  (`Draft.render_names_distinct`). -/
  distinct : (Http.names headers).Nodup := by decide
  body : Option ByteArray := none
  /-- The bounds, required: no default (`HttpClient.Limits`). -/
  limits : Limits
  contentAllowed : body.isSome = true → method.allowsRequestBody = true := by decide
  /-- No `Authorization` field: the credential is `prepare`'s to add. -/
  noCredential : ∀ h ∈ headers, h.name.value ≠ "authorization"
  /-- Not `TRACE`, not `CONNECT`. -/
  isSendable : sendable method = true := by decide

/-- Why a request was not prepared or not rendered: refused before any byte
was sent. No constructor echoes a secret. -/
inductive Refusal where
  /-- The builder refused an input (`Http.Refusal`). -/
  | http (r : Http.Refusal)
  /-- The endpoint's origin is not in the credential's audience. -/
  | outsideAudience (origin : Origin)
  /-- `TRACE` or `CONNECT`. -/
  | method (m : Method)
  /-- The rendered head is `size` bytes, more than the request's own
  `Limits.maxHeadBytes` (`limit`): this client would not read a response head
  that long, so it does not write a request head that long (RFC 9110 §2.3,
  `Draft.render_head_fits`). Sizes only — never the head, which may hold the
  credential. -/
  | headTooLarge (size limit : Nat)

def Refusal.toString : Refusal → String
  | .http r => r.toString
  | .outsideAudience o =>
    s!"the credential's audience does not include {repr o}: it is not sent there"
  | .method m => s!"this client does not send {m.render}"
  | .headTooLarge n l =>
    s!"the request head is {n} bytes, more than the {l} this client reads in a response head (RFC 9110 §2.3)"

instance : ToString Refusal := ⟨Refusal.toString⟩

namespace Request

/-- From strings: the one place a string becomes a header of a request.
Refused for anything `Http.Request.ofStrings` refuses — a name given twice
included (`Http.Refusal.repeated`, RFC 9110 §5.3) — for an `Authorization`
field (`Http.Refusal.credential`) and for `TRACE`/`CONNECT`. `Accept: */*` is
added unless the caller sent one (`Http.withDefaults`). -/
def ofStrings (method : Method) (headers : List (String × String)) (body : Option ByteArray)
    (limits : Limits) : Except Refusal Request := do
  let ⟨hs, hd⟩ ← (Http.distinctHeadersOf headers).mapError .http
  let hd := Http.withDefaults_distinct hd
  let hs := Http.withDefaults hs
  if hm : sendable method = true then
    if hb : body.isSome = true → method.allowsRequestBody = true then
      if hc : ∀ h ∈ hs, h.name.value ≠ "authorization" then
        pure { method, headers := hs, distinct := hd, body, limits, contentAllowed := hb, noCredential := hc
               isSendable := hm }
      else throw (.http .credential)
    else throw (.http (.content method))
  else throw (.method method)

end Request

/-- A request addressed to an endpoint, with the credential it would carry —
not yet known to be bound. -/
structure Draft where
  provenance : Provenance
  endpoint : Endpoint provenance
  request : Request
  credential : Option Credential

namespace Draft

/-- **Bound**: a credential it carries names its endpoint's origin. -/
def Bound (d : Draft) : Prop := ∀ c, d.credential = some c → d.endpoint.origin ∈ c.audience

/-- The header fields on the wire besides the builder's: the caller's, then
the credential's one field. -/
def headers (d : Draft) : List Http.Header :=
  d.request.headers ++ (d.credential.map (·.material.field)).toList

/-- **The caller's names and the credential's are distinct**: the request
names each field once, and holds no `Authorization` (`noCredential`), the
credential's one field. -/
theorem headers_distinct (d : Draft) : (Http.names d.headers).Nodup := by
  simp only [headers, Http.names, List.map_append]
  refine List.nodup_append.mpr ⟨d.request.distinct, ?_, ?_⟩
  · cases d.credential <;> simp
  · intro x hx y hy e
    subst e
    cases hc : d.credential with
    | none => rw [hc] at hy; cases hy
    | some c =>
      rw [hc] at hy
      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
        List.mem_singleton] at hy
      obtain ⟨h, hh, hn⟩ := List.mem_map.mp hx
      exact d.request.noCredential h hh (hn.trans (hy.trans c.material.named))

/-- The request the one builder (`Http.Request.render`) renders. -/
def toHttp (d : Draft) : Http.Request where
  method := d.request.method
  target := d.endpoint.target
  userAgent := d.request.userAgent
  headers := d.headers
  distinct := d.headers_distinct
  body := d.request.body
  contentAllowed := d.request.contentAllowed

/-- The `Host` value, from the endpoint. -/
def authority (d : Draft) : Except Http.Refusal Std.Http.Header.Value :=
  Http.authorityFor d.endpoint.peer.confidential.toTransport d.endpoint.host d.endpoint.port

/-- **The head bound**: a request whose head is at most `l.maxHeadBytes` is
rendered; a longer one is refused, with both sizes, before any byte is
written. -/
def fitHead (l : Limits) (w : Rfc9112.Request) : Except Refusal ByteArray :=
  if w.head.size ≤ l.maxHeadBytes then .ok w.render
  else .error (.headTooLarge w.head.size l.maxHeadBytes)

/-- The bytes of the request: the one builder's (`Http.Request.wire`, then
`render`), held to the request's own head bound. -/
def render (d : Draft) : Except Refusal ByteArray := do
  let a ← d.authority.mapError .http
  match d.toHttp.wire a with
  | .ok w => fitHead d.request.limits w
  | .error e => .error (.http (.limits e))

/-- **The credential is the only `Authorization` field**: exactly its field
when there is one, none otherwise. -/
theorem toHttp_credentials (d : Draft) :
    d.toHttp.headers.filter (·.name.value == "authorization")
      = (d.credential.map (·.material.field)).toList := by
  simp only [toHttp, headers, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr (fun h hh => by simpa using d.request.noCredential h hh)]
  cases d.credential with
  | none => rfl
  | some c => simp [c.material.named]

/-- **The credential changes the `Authorization` field and nothing else**:
two drafts that differ only in their credential agree on the method, the
target, the body and every other header. -/
theorem toHttp_independent (d : Draft) (c c' : Option Credential) :
    ({ d with credential := c }).toHttp.method = ({ d with credential := c' }).toHttp.method ∧
    ({ d with credential := c }).toHttp.target = ({ d with credential := c' }).toHttp.target ∧
    ({ d with credential := c }).toHttp.body = ({ d with credential := c' }).toHttp.body ∧
    ({ d with credential := c }).toHttp.headers.filter (fun h : Http.Header => h.name.value != "authorization")
      = ({ d with credential := c' }).toHttp.headers.filter
          (fun h : Http.Header => h.name.value != "authorization") := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases c <;> cases c' <;> simp [toHttp, headers, List.filter_append, Material.named]

/-- **On the wire**: whatever bytes the builder agrees to send read back,
under the RFC 9112 parser this tree's servers use, with the request's method,
target and body, and with exactly the credential's rendering as the
`Authorization` values — one, or none. -/
theorem render_wire (d : Draft) (a : Std.Http.Header.Value) (out : ByteArray)
    (h : d.toHttp.render a = .ok out) :
    ∃ w : Rfc9112.Request,
      out = w.render ∧ Rfc9112.parseRequestHead out = .ok w.expectedHead ∧
      w.method = d.request.method ∧ w.target = d.endpoint.target ∧ w.body = d.request.body ∧
      (w.fields.filter (·.name.value == "authorization")).map (·.value.value)
        = (d.credential.map fun c => AuthHeaders.Authorization.render c.material.credentials).toList := by
  obtain ⟨w, hout, hp, hm, ht, hf, hb⟩ := d.toHttp.render_reads_back a out h
  refine ⟨w, hout, hp, hm, ht, hb, ?_⟩
  rw [hf]
  have hc := toHttp_credentials d
  simp only [Http.Request.fields, List.filter_cons, List.filter_append]
  have hhost : ((Http.hostField a).name.value == "authorization") = false := by
    show ("host" == "authorization") = false; decide
  have hua : ((Http.userAgentField d.toHttp.userAgent).name.value == "authorization") = false := by
    show ("user-agent" == "authorization") = false; decide
  have hconn : (Http.connectionClose.name.value == "authorization") = false := by
    show ("connection" == "authorization") = false; decide
  rw [hhost, hua]
  simp only [Bool.false_eq_true, ↓reduceIte, hconn, List.filter_nil, List.append_nil]
  rw [List.filter_map]
  have : (d.toHttp.headers.filter
      ((fun f : Rfc9112.Field => f.name.value == "authorization") ∘ Http.Header.toField))
      = d.toHttp.headers.filter (·.name.value == "authorization") := rfl
  rw [this, hc]
  cases d.credential with
  | none => rfl
  | some c => simp [Http.Header.toField, c.material.renders]

/-- What `render` sends is the one builder's output for the endpoint's
authority — so `render_wire` is about the bytes `render` returns. -/
theorem render_builder (d : Draft) (out : ByteArray) (h : d.render = .ok out) :
    ∃ a, d.toHttp.render a = .ok out := by
  unfold render at h
  cases ha : d.authority with
  | error e => simp [ha, Except.mapError, bind, Except.bind] at h
  | ok a =>
    refine ⟨a, ?_⟩
    simp only [ha, Except.mapError, bind, Except.bind] at h
    unfold Http.Request.render
    split at h
    · rename_i w hw
      rw [hw]
      unfold fitHead at h
      split at h
      · cases h; rfl
      · cases h
    · cases h

/-- **rfc9110-2.3-2: every head this client writes is one it would read.**
Whatever `render` returns is a request whose head is at most the request's
own `Limits.maxHeadBytes` — the bound the reader holds a response head to —
so a response that echoes any element of it fits too. -/
theorem render_head_fits (d : Draft) (out : ByteArray) (h : d.render = .ok out) :
    ∃ w : Rfc9112.Request, out = w.render ∧ w.head.size ≤ d.request.limits.maxHeadBytes := by
  unfold render at h
  cases ha : d.authority with
  | error e => simp [ha, Except.mapError, bind, Except.bind] at h
  | ok a =>
    simp only [ha, Except.mapError, bind, Except.bind] at h
    split at h
    · rename_i w _
      unfold fitHead at h
      split at h
      · rename_i hle; cases h; exact ⟨w, rfl, hle⟩
      · cases h
    · cases h

/-- **rfc9110-5.3-3, client: every request this client sends names each
field once.** Whatever `render` returns is the one builder's rendering of a
request (`render_builder`) whose field lines — `Host`, `User-Agent`, the
caller's, the credential's `Authorization`, `Connection`, `Content-Length` —
have distinct names, which is what the RFC 9112 parser reads back
(`Http.Request.render_names_distinct`). A caller's list naming a field twice
was refused before this (`Http.Refusal.repeated`), and nothing was dialled. -/
theorem render_names_distinct (d : Draft) (out : ByteArray) (h : d.render = .ok out) :
    ∃ w : Rfc9112.Request,
      out = w.render ∧ Rfc9112.parseRequestHead out = .ok w.expectedHead ∧
      (w.wireFields.map (·.1)).Nodup := by
  obtain ⟨a, ha⟩ := d.render_builder out h
  exact d.toHttp.render_names_distinct a out ha

end Draft

/-! ## The head bound has teeth -/

/-- The last step of rendering: a built request to bytes, under a bound. -/
abbrev HeadFitter := Limits → Rfc9112.Request → Except Refusal ByteArray

/-- The property: what a fitter sends is the request's rendering, and its head
is within the bound. -/
def HeadBounded (f : HeadFitter) : Prop :=
  ∀ l w out, f l w = .ok out → out = w.render ∧ w.head.size ≤ l.maxHeadBytes

theorem fitHead_bounded : HeadBounded Draft.fitHead := by
  intro l w out h
  unfold Draft.fitHead at h
  split at h
  · rename_i hle; cases h; exact ⟨rfl, hle⟩
  · cases h

/-- **Until 2026-11-10**: render whatever was built. The reader was bounded,
the writer was not. -/
def renderUnbounded : HeadFitter := fun _ w => .ok w.render

/-- A head is never empty: the request line alone is at least `HTTP/1.1`
and its CRLF. -/
theorem head_size_pos (w : Rfc9112.Request) : 0 < w.head.size := by
  simp only [Rfc9112.Request.head, Rfc9112.requestLineBytes, Rfc9112.crlfB,
    ByteArray.size_append]
  have : (⟨#[Rfc9112.CR, Rfc9112.LF]⟩ : ByteArray).size = 2 := rfl
  omega

namespace HeadExample

/-- `GET / HTTP/1.1`, no fields. -/
def get : Rfc9112.Request :=
  { method := .get, target := ⟨"/", by decide⟩, fields := [], body := none
    fieldsBound := by decide, bodyBound := fun _ h => by cases h
    contentAllowed := fun h => by cases h }

end HeadExample

/-- **`Formality.Spec`: the client does not write a head it would refuse to
read** (RFC 9110 §2.3). The counter renders without the bound; under a bound
of zero it sends `GET / HTTP/1.1`, whose head is not empty. -/
def headSpec : Formality.Spec HeadFitter where
  prop := HeadBounded
  impl := Draft.fitHead
  satisfies := fitHead_bounded
  counter := renderUnbounded
  rejects := fun h => by
    have hle := (h ⟨0, 0, 0⟩ HeadExample.get _ rfl).2
    have hpos := head_size_pos HeadExample.get
    exact absurd hle (Nat.not_le.mpr hpos)

/-- **A request ready to send**: a draft, and the proof it is bound. -/
structure Wire where
  draft : Draft
  bound : draft.Bound

/-! ## Attaching: one function -/

/-- How a request and a credential become a draft. -/
abbrev Attacher := (p : Provenance) → Endpoint p → Request → Option Credential → Except Refusal Draft

/-- **The attacher**: the credential only when the endpoint's origin is in its
audience; otherwise the request is refused before anything is dialled. -/
def attach : Attacher := fun p e r c? =>
  match c? with
  | none => .ok ⟨p, e, r, none⟩
  | some c => if e.origin ∈ c.audience then .ok ⟨p, e, r, some c⟩ else .error (.outsideAudience e.origin)

/-- The property: every draft an attacher produces is bound. -/
def AudienceBound (f : Attacher) : Prop := ∀ p e r c? d, f p e r c? = .ok d → d.Bound

theorem attach_bound : AudienceBound attach := by
  intro p e r c? d h c hc
  cases c? with
  | none => cases h; cases hc
  | some c' =>
    simp only [attach] at h
    split at h
    · rename_i hin; cases h; cases hc; exact hin
    · cases h

/-- **Prepare a request**: attach, and carry the proof. The one way to a
`Wire`. -/
def prepare {p : Provenance} (e : Endpoint p) (r : Request) (c? : Option Credential) :
    Except Refusal Wire :=
  match h : attach p e r c? with
  | .ok d => .ok ⟨d, attach_bound p e r c? d h⟩
  | .error x => .error x

theorem prepare_draft {p : Provenance} {e : Endpoint p} {r : Request} {c? : Option Credential} {w : Wire}
    (h : prepare e r c? = .ok w) : attach p e r c? = .ok w.draft := by
  unfold prepare at h
  split at h
  · rename_i d hd; cases h; exact hd
  · cases h

/-- **Today's helper**: put the credential on whatever request is being made
(`Http.getWithAuthVia`, an OkHttp interceptor,
a `Send` that takes a header list). -/
def attachAny : Attacher := fun p e r c? => .ok ⟨p, e, r, c?⟩

namespace AudienceExample

/-- `https://api.example`. -/
def api : Endpoint .operator := .https { value := "api.example" } 443 ⟨"/v1", by decide⟩
/-- `https://api.example:8443` — the same host, another port. -/
def otherPort : Endpoint .operator := .https { value := "api.example" } 8443 ⟨"/v1", by decide⟩

def token : AuthHeaders.Authorization.BearerToken := ⟨"k", by decide⟩
/-- `api.example`'s key, minted for `api.example`: the only way a bearer token
becomes a credential (`Credential.forUpstream`). -/
def key : Credential := .forUpstream api (.minted api.origin token) rfl
def get : Request := { method := .get, limits := .metadata, noCredential := by simp }

end AudienceExample

open AudienceExample in
/-- **`Formality.Spec`: a credential goes only to its audience.** The counter
is the attach-to-anything helper; it sends `api.example`'s key to
`api.example:8443` — "same host" is not "same origin" (curl CVE-2022-27776). -/
def audienceSpec : Formality.Spec Attacher where
  prop := AudienceBound
  impl := attach
  satisfies := attach_bound
  counter := attachAny
  rejects := by
    intro h
    have := h .operator otherPort get (some key) _ rfl key rfl
    have hmem : otherPort.origin ∈ ([api.origin] : List Origin) := this
    rw [List.mem_singleton] at hmem
    exact absurd (congrArg Origin.port hmem) (by decide)

/-! ## Redirects: the follow-up is a new request, never a copied one -/

/-- How a follow-up to `e` is made from the redirected draft. -/
abbrev Follower := Draft → Endpoint .peer → Except Refusal Draft

/-- The property: a bound draft's follow-up is bound, to any peer endpoint. -/
def PreservesBinding (f : Follower) : Prop := ∀ d e d', d.Bound → f d e = .ok d' → d'.Bound

/-- **The follow-up**: `attach` again, on the new endpoint, with the same
request and credential — so the credential goes only where its audience says. -/
def follow : Follower := fun d e => attach .peer e d.request d.credential

theorem follow_preserves : PreservesBinding follow := fun d e d' _ h =>
  attach_bound .peer e d.request d.credential d' h

/-- **The CVE shape**: copy the request, headers and all, to the new location. -/
def copyHeaders : Follower := fun d e => .ok { d with provenance := .peer, endpoint := e }

/-- Build a follow-up wire: `prepare` on the new endpoint. -/
def Wire.retarget (w : Wire) (e : Endpoint .peer) : Except Refusal Wire :=
  prepare e w.draft.request w.draft.credential

theorem Wire.retarget_follow {w w' : Wire} {e : Endpoint .peer} (h : w.retarget e = .ok w') :
    follow w.draft e = .ok w'.draft := prepare_draft h

open AudienceExample in
/-- **`Formality.Spec`: a redirect never carries a credential out of its
audience.** The counter copies the request to `https://api.example:8443`; the
key for `https://api.example` goes with it, and is rejected. -/
def redirectSpec : Formality.Spec Follower where
  prop := PreservesBinding
  impl := follow
  satisfies := follow_preserves
  counter := copyHeaders
  rejects := by
    intro h
    let d : Draft := ⟨.operator, api, get, some key⟩
    have hb : d.Bound := by intro c hc; cases hc; exact List.mem_singleton.mpr rfl
    have := h d (.https { value := "api.example" } 8443 ⟨"/v1", by decide⟩) _ hb rfl key rfl
    have hmem : (Endpoint.https { value := "api.example" } 8443 ⟨"/v1", by decide⟩).origin
        ∈ ([api.origin] : List Origin) := this
    rw [List.mem_singleton] at hmem
    exact absurd (congrArg Origin.port hmem) (by decide)

end HttpClient
