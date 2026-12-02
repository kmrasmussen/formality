-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Http1
public import AuthHeaders.Authorization
public meta import HttpClient.Http1 -- shake: keep (the `#guard`s below render requests at build time)
public meta import AuthHeaders.Authorization -- shake: keep (likewise: a `BearerToken` literal)
public meta import Rfc9110 -- shake: keep (likewise: `Method.get`)

public section
@[expose] section

/-!
# `HttpClient.Bearer` — presenting a bearer token (RFC 6750 §2.1, §5)

formality-tls's `BearerCore` until 2026-11-19; declarations
unchanged.

**The one function the stack presents an OAuth bearer token with**: this
workspace's two callers — an MCP client's channel and a relying party's
UserInfo call — both send through `Http.Bearer.send`. Before this, each
wrote `"Bearer " ++ token` into a header list of its own over whatever
`Tls.Transport` it held — which for the MCP client was plaintext to any
`http://` host (RFC 6750 matrix, F1 and F3).

What a presentation is, by type:

* **The token** is a `AuthHeaders.Authorization.BearerToken` — a `token68`, RFC 6750
  §2.1's `b64token` — rendered by `AuthHeaders.Authorization.render (.bearer t)`, the
  function the guard's parser is proved against (`AuthHeaders.Authorization.parse_render`).
  `authorizationField_parses`: what the server reads back is this token.
* **The request** is a `BearerRequest`: method, target, headers and body,
  **built without the token**, and holding no `Authorization` field of its own
  (`noCredential`). `withToken` adds the one field; nothing else in the request
  is a function of the token.
* **The transport** is a `Tls.Confidential`: verifying TLS, or loopback.

What is proved, for whatever bytes `send` writes (`withToken_wire`): they read
back, under the RFC 9112 parser this tree's servers use, with exactly one
`Authorization` field, whose value is `render (.bearer t)`; and with the
request's own target and body, which `withToken_independent` says do not depend
on the token. So §2's "MUST NOT use more than one method", §2.2's and §2.3's
"SHOULD NOT" (the form body, the query) and §5.3's "Don't pass bearer tokens in
page URLs" are statements about this function, and `presenterSpec` shows they
have teeth: its counter also sends the token as `?access_token=` (§2.3's
method), and is rejected.

**Where it is sent.** This module is the presentation — the
field, the request, `presenterSpec` — and names no connection. `Bearer.lean`
sends it (`Http.Bearer.send`, over `Tls.connectConfidential`), and re-exports
this module, so every name is where it was.

**What the theorems do not reach.** A caller could build the `BearerRequest`
*from* the token — put it in the target by hand. `withToken_independent` is
about `withToken`, not about the caller; that the two callers build theirs from
the endpoint and the message alone is by reading two call sites. That is the
residue, and it is a call site, not a convention spread over N of them.
-/

namespace Http

open AuthHeaders.Authorization
open Rfc9112 (RequestTarget Field)

/-! ## The `Authorization` field, from a typed token -/

/-- Every character of a `token68` is a body character or the padding `=`. -/
theorem token68_chars {l : List Char} (h : isToken68 l = true) :
    ∀ c ∈ l, isToken68Char c = true ∨ c = '=' := by
  intro c hc
  simp only [isToken68, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq] at h
  rw [← List.takeWhile_append_dropWhile (p := isToken68Char) (l := l), List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl (List.all_eq_true.mp List.all_takeWhile c hc)
  · exact Or.inr (h.2 c hc)

theorem token68Char_vchar_ascii : ∀ n, n < 128 →
    (isToken68Char (Char.ofNat n) || Char.ofNat n == '=') = true →
    Std.Http.Internal.Char.fieldVchar (Char.ofNat n) = true := by
  decide

/-- **Every character of a bearer token is a `field-vchar`.** -/
theorem bearerToken_vchar (t : BearerToken) :
    ∀ c ∈ t.value.toList, Std.Http.Internal.Char.fieldVchar c = true := by
  intro c hc
  have hasc := token68_ascii t.valid c hc
  have hch : (isToken68Char c || c == '=') = true := by
    rcases token68_chars t.valid c hc with h | h
    · simp [h]
    · simp [h]
  have e : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  rw [← e] at hch ⊢
  exact token68Char_vchar_ascii c.toNat hasc hch

/-- A bearer token is never empty (a `token68` has at least one character). -/
theorem bearerToken_ne_nil (t : BearerToken) : t.value.toList ≠ [] := by
  intro h
  have := t.valid
  rw [h] at this
  simp [isToken68] at this

/-- **`Bearer <token>` is a valid field value**, for every token: `B…r`, one
space, then `field-vchar`s, so neither end is whitespace. -/
theorem bearer_render_valid (t : BearerToken) :
    Std.Http.Header.IsValidHeaderValue (render (.bearer t)) := by
  have hv := bearerToken_vchar t
  have hne := bearerToken_ne_nil t
  show Std.Http.Header.IsValidHeaderValue ("Bearer " ++ t.value)
  have hb : "Bearer ".toList = ['B', 'e', 'a', 'r', 'e', 'r', ' '] := rfl
  simp only [Std.Http.Header.IsValidHeaderValue, String.toList_append, hb]
  refine ⟨?_, by simp only [List.cons_append, List.head?_cons, Option.map_some, Option.getD_some]; decide, ?_⟩
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨by decide, ?_⟩
    rw [List.all_eq_true]
    intro c hc
    simp [Std.Http.Internal.Char.fieldContent, hv c hc]
  · rw [List.getLast?_append]
    cases hx : t.value.toList.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hx) hne
    | some c => simpa using hv c (List.mem_of_getLast? hx)

/-- The `Authorization` field for `t`: `AuthHeaders.Authorization.render (.bearer t)`. -/
def authorizationField (t : BearerToken) : Header where
  name := .mk "authorization"
  value := ⟨render (.bearer t), bearer_render_valid t⟩
  notReserved := by decide

/-- **The server reads back this token.** The field's value parses, under
the guard's own parser, as the bearer credential `t` — RFC 6750 §2.1's syntax
on the way out, not only on the way in. -/
theorem authorizationField_parses (t : BearerToken) :
    parse (authorizationField t).value.value = .ok (.bearer t) :=
  parse_render (.bearer t)

/-! ## The request, built without the token -/

/-- A request to which a bearer token will be added: everything but the
credential. It cannot hold an `Authorization` field of its own
(`noCredential`), so `withToken`'s is the only one. -/
structure BearerRequest where
  method : Rfc9110.Method
  target : RequestTarget
  userAgent : UserAgent := .formalityTls
  headers : List Header := []
  body : Option ByteArray := none
  /-- Each header names a different field (RFC 9110 §5.3, `Request.distinct`). -/
  distinct : (names headers).Nodup := by decide
  contentAllowed : body.isSome = true → method.allowsRequestBody = true := by decide
  noCredential : ∀ h ∈ headers, h.name.value ≠ "authorization"
  /-- …nor a `DPoP` field (RFC 9449 §4.1): a proof is the presentation's, made
  for this request (`withDPoP`), never one the request carries beside it — so
  a request presenting a DPoP-bound token carries exactly one proof (§4.3
  step 1: "There is not more than one DPoP HTTP request header field"). -/
  noProof : ∀ h ∈ headers, h.name.value ≠ "dpop" := by simp

namespace BearerRequest

/-- The token's field names no field the request already names: the request
holds no `Authorization` (`noCredential`). -/
theorem withToken_distinct (r : BearerRequest) (t : BearerToken) :
    (names (r.headers ++ [authorizationField t])).Nodup := by
  simp only [names, List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨r.distinct, nodup_one _, ?_⟩
  intro x hx y hy e
  simp only [List.mem_singleton] at hy
  subst hy; subst e
  obtain ⟨h, hh, hn⟩ := List.mem_map.mp hx
  exact r.noCredential h hh hn

/-- **The presentation**: the request, and one `Authorization: Bearer` field. -/
def withToken (r : BearerRequest) (t : BearerToken) : Request where
  method := r.method
  target := r.target
  userAgent := r.userAgent
  headers := r.headers ++ [authorizationField t]
  distinct := r.withToken_distinct t
  body := r.body
  contentAllowed := r.contentAllowed

/-- The request with no credential at all: the first request of an
authorization flow, before there is a token to present. -/
def withoutToken (r : BearerRequest) : Request where
  method := r.method
  target := r.target
  userAgent := r.userAgent
  headers := r.headers
  distinct := r.distinct
  body := r.body
  contentAllowed := r.contentAllowed

/-- The request to send: with the token if there is one. -/
def present (r : BearerRequest) : Option BearerToken → Request
  | some t => r.withToken t
  | none => r.withoutToken

/-- Without a token, no `Authorization` field at all. -/
theorem withoutToken_credentials (r : BearerRequest) :
    r.withoutToken.headers.filter (·.name.value == "authorization") = [] :=
  List.filter_eq_nil_iff.mpr (fun h hh => by simpa using r.noCredential h hh)

/-- Build one from strings, the one place a string becomes its target or a
header: refused, not sent, for anything `Request.ofStrings` refuses, and for an
`Authorization` field (`Refusal.credential`). `Accept: */*` is added unless the
caller sent an `Accept`, as `Http.requestVia` does (`withDefaults`). -/
def ofStrings (method : Rfc9110.Method) (target : String)
    (headers : List (String × String)) (body : Option ByteArray) :
    Except Refusal BearerRequest := do
  let r ← Request.ofStrings method target headers body
  let hs := withDefaults r.headers
  if hc : ∀ h ∈ hs, h.name.value ≠ "authorization" then
    if hp : ∀ h ∈ hs, h.name.value ≠ "dpop" then
      pure { method := r.method, target := r.target, userAgent := r.userAgent
             headers := hs, distinct := withDefaults_distinct r.distinct, body := r.body
             contentAllowed := r.contentAllowed
             noCredential := hc, noProof := hp }
    else throw .credential
  else throw .credential

/-- The token's field is the only `Authorization` field. -/
theorem withToken_credentials (r : BearerRequest) (t : BearerToken) :
    (r.withToken t).headers.filter (·.name.value == "authorization") = [authorizationField t] := by
  simp only [withToken, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr (fun h hh => by simpa using r.noCredential h hh)]
  rfl

/-- **The token changes the Authorization field and nothing else** (RFC 6750
§2, §2.2, §2.3, §5.3): for two tokens, the method, the target, the body and
every other header are the same. -/
theorem withToken_independent (r : BearerRequest) (t t' : BearerToken) :
    (r.withToken t).method = (r.withToken t').method ∧
    (r.withToken t).target = (r.withToken t').target ∧
    (r.withToken t).body = (r.withToken t').body ∧
    (r.withToken t).headers.filter (·.name.value != "authorization")
      = (r.withToken t').headers.filter (·.name.value != "authorization") := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [withToken, List.filter_append, authorizationField]

/-- **On the wire: one `Authorization` field, this token, and the request's own
target and body.** Whatever bytes the builder agrees to send for
`r.withToken t` read back, under the RFC 9112 parser, as a request with `r`'s
method, target and body, and exactly one `Authorization` field, whose value is
`render (.bearer t)`. The other fields the builder writes — `Host`,
`User-Agent`, `Connection` — are not `Authorization`. -/
theorem withToken_wire (a : Std.Http.Header.Value) (r : BearerRequest) (t : BearerToken)
    (out : ByteArray) (h : (r.withToken t).render a = .ok out) :
    ∃ w : Rfc9112.Request,
      out = w.render ∧ Rfc9112.parseRequestHead out = .ok w.expectedHead ∧
      w.method = r.method ∧ w.target = r.target ∧ w.body = r.body ∧
      (w.fields.filter (·.name.value == "authorization")).map (·.value.value)
        = [render (.bearer t)] := by
  obtain ⟨w, hout, hp, hm, ht, hf, hb⟩ := (r.withToken t).render_reads_back a out h
  refine ⟨w, hout, hp, hm, ht, hb, ?_⟩
  rw [hf]
  have hc := withToken_credentials r t
  simp only [Request.fields, List.filter_cons, List.filter_append]
  have hhost : ((hostField a).name.value == "authorization") = false := by
    show ("host" == "authorization") = false; decide
  have hua : ((userAgentField (r.withToken t).userAgent).name.value == "authorization") = false := by
    show ("user-agent" == "authorization") = false; decide
  have hconn : (connectionClose.name.value == "authorization") = false := by
    show ("connection" == "authorization") = false; decide
  rw [hhost, hua]
  simp only [Bool.false_eq_true, ↓reduceIte, hconn, List.filter_nil, List.append_nil]
  rw [List.filter_map]
  have : ((r.withToken t).headers.filter
      ((fun f : Field => f.name.value == "authorization") ∘ Header.toField))
      = (r.withToken t).headers.filter (·.name.value == "authorization") := rfl
  rw [this, hc]
  rfl

end BearerRequest

/-! ## The property has teeth: `Formality.Spec`

`withToken_independent` is true of `withToken`. The question `Spec` asks is
whether it says anything — whether there is a presenter someone would write
that it rejects. There is: a client that also puts the token in the query, for
servers that do not read headers (RFC 6750 §2.3's method, which §5.3 says not
to use). -/

/-- A presenter: a request and a token in, the request to send out. -/
abbrev Presenter := BearerRequest → BearerToken → Request

/-- The property: the token reaches the request only as its one
`Authorization` field. -/
def HeaderOnly (p : Presenter) : Prop :=
  ∀ r t t', (p r t).target = (p r t').target ∧ (p r t).body = (p r t').body ∧
    (p r t).headers.filter (·.name.value == "authorization") = [authorizationField t]

/-- The plausible wrong presenter: the header, **and** `?access_token=` on the
target "for servers that only read the query". -/
def queryToo : Presenter := fun r t =>
  let q := r.withToken t
  match RequestTarget.ofString? (r.target.value ++ "?access_token=" ++ t.value) with
  | some u => { q with target := u }
  | none => q

private def sampleRequest : BearerRequest :=
  { method := .get, target := ⟨"/p", by decide⟩, noCredential := by simp }
private def tokA : BearerToken := ⟨"a", by decide⟩
private def tokB : BearerToken := ⟨"b", by decide⟩

set_option maxRecDepth 100000 in
/-- **Header only, with teeth.** The impl is `withToken`; the counter adds
`?access_token=`, and two tokens then give two targets. -/
def presenterSpec : Formality.Spec Presenter where
  prop := HeaderOnly
  impl := BearerRequest.withToken
  satisfies := fun r t t' =>
    ⟨(r.withToken_independent t t').2.1, (r.withToken_independent t t').2.2.1, r.withToken_credentials t⟩
  counter := queryToo
  rejects := by
    intro h
    have ht := congrArg RequestTarget.value (h sampleRequest tokA tokB).1
    revert ht
    decide +kernel

/-! ### What the bytes look like -/

private def renderBearer (target : String) (headers : List (String × String))
    (t : BearerToken) : Option String := do
  let a ← Field.value? "h.example"
  let r ← (BearerRequest.ofStrings .get target headers none).toOption
  let bytes ← ((r.withToken t).render a).toOption
  String.fromUTF8? bytes

#guard renderBearer "/userinfo" [("accept", "application/json")] ⟨"mF_9.B5f-4.1JqM", by decide⟩ == some (
  "GET /userinfo HTTP/1.1\r\nhost: h.example\r\nuser-agent: formality-tls/0.1\r\n" ++
  "accept: application/json\r\nauthorization: Bearer mF_9.B5f-4.1JqM\r\n" ++
  "connection: close\r\n\r\n")
-- A second credential is refused, not sent (RFC 6750 §2).
#guard (BearerRequest.ofStrings .get "/p" [("Authorization", "Basic eDp5")] none).toOption.isNone

end Http
