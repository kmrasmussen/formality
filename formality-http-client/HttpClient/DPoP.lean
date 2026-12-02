-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Bearer

public section
@[expose] section

/-!
# `HttpClient.DPoP` — presenting a DPoP-bound access token (RFC 9449 §7.1)

`HttpClient.Bearer` presents a token as `Authorization: Bearer`. A token the
authorization server bound to a key (`token_type: DPoP`, RFC 9449 §5) is
presented differently, and this module is that presentation, written
2026-11-29 (v0.6.1, W5 of `RFC9449-MATRIX.md`):

* **`Authorization: DPoP <token>`** (§7.1) — `AuthHeaders.Authorization.render
  (.dpop t)`, the function the resource server's parser is proved against;
* **exactly one `DPoP` field**, the proof made for THIS request (§4.1; §4.3
  step 1: "not more than one DPoP HTTP request header field"). The request it
  is added to cannot hold one of its own (`BearerRequest.noProof`), as it
  cannot hold an `Authorization` field (`noCredential`).

The token and the proof change those two fields and nothing else
(`withDPoP_independent`): the target, method and body are the request's.

**What is NOT here: that the proof was made for this request.** A `ProofValue`
is a field value, not a `Proof` for `r.method` and `r.target`: this package
does not depend on formality-oauth, where proofs are made. The binding is the
caller's (formality-mcp's resource client, which makes the proof from the
same endpoint and method it builds the request from); a mismatched one is
refused by the server (`htm`, `htu`), so the failure is closed. Stated, not
hidden.
-/

namespace Http

open AuthHeaders.Authorization

/-- **A DPoP proof as a field value** (§4.1: the proof is "a JWT", a JWS
Compact Serialization — base64url segments and dots, visible ASCII). Checked
once, where the proof's text enters; a proof made by
`Oauth.DPoP.makeProofBy` always passes (its compact form is base64url and
`.`). -/
structure ProofValue where
  value : Std.Http.Header.Value

/-- Admit a proof's text as a field value; `none` for text no HTTP field can
carry. -/
def ProofValue.ofString? (s : String) : Option ProofValue :=
  if h : Std.Http.Header.IsValidHeaderValue s then some ⟨⟨s, h⟩⟩ else none

theorem dpop_render_valid (t : BearerToken) :
    Std.Http.Header.IsValidHeaderValue (render (.dpop t)) := by
  have hv := bearerToken_vchar t
  have hne := bearerToken_ne_nil t
  show Std.Http.Header.IsValidHeaderValue ("DPoP " ++ t.value)
  have hb : "DPoP ".toList = ['D', 'P', 'o', 'P', ' '] := rfl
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

/-- The `Authorization` field for a DPoP-bound token: `render (.dpop t)`. -/
def dpopAuthorizationField (t : BearerToken) : Header where
  name := .mk "authorization"
  value := ⟨render (.dpop t), dpop_render_valid t⟩
  notReserved := by decide

/-- **The server reads back this token, under the DPoP scheme.** -/
theorem dpopAuthorizationField_parses (t : BearerToken) :
    parse (dpopAuthorizationField t).value.value = .ok (.dpop t) :=
  parse_render (.dpop t)

/-- The `DPoP` field (§4.1). -/
def dpopField (p : ProofValue) : Header where
  name := .mk "dpop"
  value := p.value
  notReserved := by decide

namespace BearerRequest

theorem withDPoP_distinct (r : BearerRequest) (t : BearerToken) (p : ProofValue) :
    (names (r.headers ++ [dpopAuthorizationField t, dpopField p])).Nodup := by
  simp only [names, List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨r.distinct, ?_, ?_⟩
  · simp [dpopAuthorizationField, dpopField]
  · intro x hx y hy e
    obtain ⟨h, hh, hn⟩ := List.mem_map.mp hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl <;> subst e
    · exact r.noCredential h hh (by rw [hn]; rfl)
    · exact r.noProof h hh (by rw [hn]; rfl)

/-- **The presentation of a DPoP-bound token** (§7.1): the request, one
`Authorization: DPoP` field and one `DPoP` field. -/
def withDPoP (r : BearerRequest) (t : BearerToken) (p : ProofValue) : Request where
  method := r.method
  target := r.target
  userAgent := r.userAgent
  headers := r.headers ++ [dpopAuthorizationField t, dpopField p]
  distinct := r.withDPoP_distinct t p
  body := r.body
  contentAllowed := r.contentAllowed

/-- **One `Authorization` field, under the `DPoP` scheme.** -/
theorem withDPoP_credentials (r : BearerRequest) (t : BearerToken) (p : ProofValue) :
    (r.withDPoP t p).headers.filter (·.name.value == "authorization") = [dpopAuthorizationField t] := by
  simp only [withDPoP, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr (fun h hh => by simpa using r.noCredential h hh)]
  simp [dpopAuthorizationField, dpopField]

/-- **One `DPoP` field, this proof** (§4.3 step 1). -/
theorem withDPoP_proofs (r : BearerRequest) (t : BearerToken) (p : ProofValue) :
    (r.withDPoP t p).headers.filter (·.name.value == "dpop") = [dpopField p] := by
  simp only [withDPoP, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr (fun h hh => by simpa using r.noProof h hh)]
  simp [dpopAuthorizationField, dpopField]

/-- **The token and the proof change those two fields and nothing else**:
for any two tokens and proofs, the method, target, body and every other
header are the same. -/
theorem withDPoP_independent (r : BearerRequest) (t t' : BearerToken) (p p' : ProofValue) :
    (r.withDPoP t p).method = (r.withDPoP t' p').method ∧
    (r.withDPoP t p).target = (r.withDPoP t' p').target ∧
    (r.withDPoP t p).body = (r.withDPoP t' p').body ∧
    (r.withDPoP t p).headers.filter (fun h => h.name.value != "authorization" && h.name.value != "dpop")
      = (r.withDPoP t' p').headers.filter
          (fun h => h.name.value != "authorization" && h.name.value != "dpop") := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [withDPoP, List.filter_append, dpopAuthorizationField, dpopField]

end BearerRequest

end Http
