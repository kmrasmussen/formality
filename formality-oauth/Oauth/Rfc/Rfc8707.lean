-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9207
public import Oauth.Identifier
public import Oauth.Extension
public import Oauth.TokenEndpoint
import Std.Data.DTreeMap.Internal.Operations

public section
@[expose] section

/-!
# RFC 8707 — the authorization-code flow for a client calling a protected resource

The client half of OAuth 2.1 §4.1 as MCP 2026-07-28 profiles it: PKCE S256
(RFC 7636), a `resource` indicator on **both** the authorization and the token
request (RFC 8707 §2; MCP: "MUST be included in both authorization requests
and token requests"), optional Rich Authorization Requests (RFC 9396), and the
authorization response checked for its issuer (RFC 9207) before anything in it
is acted on.

`Oauth.Rfc6749`'s `AuthorizationRequest` is the relying party's (OIDC sign-in,
carrying a `nonce`); this one is the resource client's. Both are built on an
`AuthorizationEndpoint` — no fragment, its query retained (RFC 6749 §3.1),
naming none of the names every request of the family sends (`requiredKeys`) —
and each record additionally proves the endpoint names none of the parameters
**it** sends (`noClash`, the per-request rule). Both send through
`AuthorizationEndpoint.withParams`, so the URL theorems are instances of one,
not re-argued.

## One pending record, every request derived from it

`PendingAuthorization` is the per-attempt record MCP's "Authorization Response
Validation" asks for: the PKCE verifier, `state`, the redirect URI, the
resource, and — recorded from the **validated** AS metadata — the issuer the
response must name. The authorization request, the response check and the
token request are all functions of it, so

* the `resource` in the token request IS the one in the authorization request
  (`resource_consistent`, by `rfl`: the conformance suite's
  "resource-parameter-consistency" has no way to fail);
* the issuer a response is compared to is the one the request was sent to, not
  one read from the response's own context (`Oauth.bindingSpec`'s counter).

## The response is checked before anything in it is acted on

With the reader the relying party uses too (`Oauth.readCallback`, then
`Oauth.attributeResponse`; one reader since 2026-11-11):

1. Recognised parameters at most once — a repeat is refused, not resolved
   (HTTP parameter pollution) — and `state` present.
2. `state` equal to the one sent.
3. `iss` (RFC 9207 §2.4 with MCP's third-row local policy, `checkIssParam`) —
   **before** `error` is acted on: "on mismatch the client MUST NOT act on or
   display `error`, `error_description`, or `error_uri`". `readResponseSpec`
   has the reader that looks at `error` first as its counter.
4. Then `code` or `error` (the latter held to RFC 6749 §A.7's set).
-/

namespace Oauth

/-- How the client authenticates at the token endpoint. A public client (the
usual MCP client) proves possession of the PKCE verifier and nothing else. -/
inductive ClientAuth where
  | publicClient (clientId : String)
  /-- RFC 6749 §2.3.1, `client_secret_basic`. -/
  | basic (clientId : String) (secret : ClientSecret)
  /-- RFC 6749 §2.3.1, `client_secret_post`. -/
  | post (clientId : String) (secret : ClientSecret)

def ClientAuth.clientId : ClientAuth → String
  | .publicClient c | .basic c _ | .post c _ => c

/-- Every key a request can carry: the family. `Ext.fresh` keeps an extension
out of all of it, and `params_shape` shows the record sends nothing outside it.
What the endpoint must not preset is narrower — `requiredKeys` at
configuration time and `sentNames` for one record (the per-request collision rule). -/
def PendingAuthorization.keys : List String :=
  [ "response_type", "client_id", "redirect_uri", "state", "code_challenge"
  , "code_challenge_method", "resource", "scope", "acr_values", "max_age" ]

/-- **The names every record of this family sends**, whatever its shape: an
endpoint whose query already names one of them has no conforming request at
all, so it is refused where the endpoint is read (`AuthorizationEndpoint`,
`requiredKeys`). -/
def PendingAuthorization.requiredKeys : List String :=
  [ "response_type", "client_id", "redirect_uri", "state", "code_challenge"
  , "code_challenge_method", "resource" ]

/-- **The parameter names one record of this shape sends**: `requiredKeys`,
plus the optional ones this record carries — `scope`,
`acr_values`, `max_age` — and an extension's owned names. The argument to the
per-request collision check (`AuthorizationEndpoint.clashWith`). -/
def PendingAuthorization.sentNames (scopes : List String)
    (acrValues : List String) (maxAge : Option Nat) (extra : Ext PendingAuthorization.keys) :
    List String :=
  PendingAuthorization.requiredKeys
    ++ (if scopes.isEmpty then [] else ["scope"])
    ++ (if acrValues.isEmpty then [] else ["acr_values"])
    ++ (match maxAge with
        | some _ => ["max_age"]
        | none => [])
    ++ extra.owned.map (·.wire)

/-- `requiredKeys` is a prefix of what any record sends. -/
theorem PendingAuthorization.requiredKeys_subset_sentNames (scopes : List String)
    (acrValues : List String) (maxAge : Option Nat)
    (extra : Ext PendingAuthorization.keys) {k : String}
    (hk : k ∈ PendingAuthorization.requiredKeys) :
    k ∈ PendingAuthorization.sentNames scopes acrValues maxAge extra := by
  unfold PendingAuthorization.sentNames
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hk)))

/-- **One authorization attempt.** -/
structure PendingAuthorization where
  /-- The authorization server's issuer, from its VALIDATED metadata
  (`parseAsMetadata`, issuer bound). What the response's `iss` must equal.

  An `Oauth.Issuer`: the metadata's issuer
  already is one (`AsMetadata.issuer`), so the record takes it as it is rather
  than a string a caller re-derived (re-spelling it with `.toString` is the one
  place that could say something else). -/
  issuer : Issuer
  /-- Its `authorization_response_iss_parameter_supported`. -/
  issParameterSupported : Bool
  /-- The AS's `authorization_endpoint`, its query retained (RFC 6749 §3.1;
  RFC 8414 §2 publishes it as a URL that may carry one), naming none of the
  names every record of this family sends (`requiredKeys`). The names **this
  record** sends are `noClash`. -/
  endpoint : AuthorizationEndpoint PendingAuthorization.requiredKeys
  client : ClientAuth
  /-- Where the authorization response is sent: `https`, or `http` to this
  machine, absolute and without a fragment (`Oauth.RedirectUri`; RFC 6749
  §3.1.2, RFC 9700 §2.6, MCP's "MUST be either `localhost` or use HTTPS"). A
  `String` until 2026-11-10, filled from the client's typed configuration at
  one site. -/
  redirectUri : RedirectUri
  scopes : List String
  state : StateToken
  verifier : CodeVerifier
  /-- RFC 8707: the resource identifier exactly as its metadata published it
  — an absolute URI with no fragment (RFC 8707 §2's two MUSTs, by type:
  `Oauth.ResourceIndicator`), `https` or loopback `http`. Until 2026-11-10 a
  `String` the client never checked (MCP-AUTHORIZATION-MATRIX M5). -/
  resource : ResourceIndicator
  /-- RFC 9470 §4 / OIDC Core §3.1.2.1 `acr_values`: the authentication
  context classes a resource server's `insufficient_user_authentication`
  challenge named, passed on unchanged. Absent when empty. -/
  acrValues : List String := []
  /-- RFC 9470 §4 `max_age`, likewise. -/
  maxAge : Option Nat := none
  /-- **The parameters an extension adds** (RFC 6749 §8.2; the slot this
  record offers). `Ext.none keys`, the default,
  is a caller that uses no extension — byte-identical to the request this
  record sent before the field existed. `fresh` makes an extension that spells
  a base parameter (`state`, `code_challenge`, `resource`) unrepresentable,
  and `Ext.render` is the only place an extension's values are encoded. -/
  extra : Ext PendingAuthorization.keys := Ext.none PendingAuthorization.keys
  /-- **The per-request collision rule** (RFC 6749 §3.1): the
  endpoint's query names none of the parameters **this** record sends
  (`sentNames`). A preset optional parameter the record does not send is
  retained, not refused. The proof is what makes `nodup_url_iff`
  unconditional; the MCP client gets it from `clashWith` before it builds the
  record. -/
  noClash : ∀ kv ∈ endpoint.params,
    paramRefusal (PendingAuthorization.sentNames scopes acrValues maxAge extra)
      kv.1 = none

/-! ## The authorization request -/

/-- **The base's parameters**, in order, as sent (values `percentEncode`d) —
everything this record sent before it offered `extra`, unchanged. -/
def PendingAuthorization.baseParams [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    List (String × String) :=
  [ ("response_type", "code")
  , ("client_id", percentEncode p.client.clientId)
  , ("redirect_uri", percentEncode p.redirectUri.uri)
  , ("state", percentEncode p.state.value)
  , ("code_challenge", percentEncode (challengeOf p.verifier).value)
  , ("code_challenge_method", "S256")
  , ("resource", percentEncode p.resource.toString) ]
  ++ (if p.scopes.isEmpty then [] else [("scope", percentEncode (String.intercalate " " p.scopes))])
  ++ (if p.acrValues.isEmpty then [] else [("acr_values", percentEncode (String.intercalate " " p.acrValues))])
  ++ (match p.maxAge with
      | some n => [("max_age", percentEncode (toString n))]
      | none => [])

/-- **The request's parameters, as sent**: the base's, then the extension's,
in that order. Before `extra` existed this function was `baseParams`. -/
def PendingAuthorization.params [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    List (String × String) :=
  p.baseParams ++ p.extra.render

/-- **An extension cannot change what the base sends**: the base's pairs are a
prefix of the request's, in their original order — for every extension and
every record. PKCE, `state` and `resource` are therefore untouched by any
extension (`pkce_sent`, `resource_sent` restate it on the wire). -/
theorem PendingAuthorization.params_base [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ∃ rest, p.params = p.baseParams ++ rest :=
  ⟨_, rfl⟩

/-- **The base's names are among the ones the record sends**: the seven
required, plus the optional ones this shape carries — exactly `sentNames`'
base. -/
theorem PendingAuthorization.baseParams_names [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ∀ kv ∈ p.baseParams,
      kv.1 ∈ PendingAuthorization.sentNames p.scopes p.acrValues
        p.maxAge p.extra := by
  intro kv hkv
  unfold PendingAuthorization.baseParams at hkv
  simp only [List.mem_append] at hkv
  unfold PendingAuthorization.sentNames
  rcases hkv with (((hkv | hkv) | hkv) | hkv)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PendingAuthorization.requiredKeys]
  · split at hkv
    · simp at hkv
    · next h =>
      simp only [List.mem_singleton] at hkv; subst hkv; simp_all
  · split at hkv
    · simp at hkv
    · next h =>
      simp only [List.mem_singleton] at hkv; subst hkv; simp_all
  · split at hkv
    · next h =>
      simp only [List.mem_singleton] at hkv; subst hkv; simp
    · simp at hkv

/-- **Every name the record sends is in `sentNames`** — the completeness the
per-request collision proof rests on. -/
theorem PendingAuthorization.params_names [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ∀ kv ∈ p.params,
      kv.1 ∈ PendingAuthorization.sentNames p.scopes p.acrValues
        p.maxAge p.extra := by
  intro kv hkv
  rw [PendingAuthorization.params, List.mem_append] at hkv
  rcases hkv with h | h
  · exact p.baseParams_names kv h
  · obtain ⟨n, hn, hw⟩ := List.mem_map.mp (p.extra.render_keys kv h)
    unfold PendingAuthorization.sentNames
    exact List.mem_append_right _ (List.mem_map.mpr ⟨n, hn, hw⟩)

theorem PendingAuthorization.baseParams_shape [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ∀ kv ∈ p.baseParams, kv.1 ∈ PendingAuthorization.keys
      ∧ (kv.2 = "S256" ∨ kv.2 = "code" ∨ ∃ s, kv.2 = percentEncode s) := by
  intro kv hkv
  unfold PendingAuthorization.baseParams at hkv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with (((h | h | h | h | h | h | h) | h) | h) | h
  · subst h; exact ⟨by simp [keys], Or.inr (Or.inl rfl)⟩
  all_goals first
    | (subst h; exact ⟨by simp [keys], Or.inr (Or.inr ⟨_, rfl⟩)⟩)
    | (subst h; exact ⟨by simp [keys], Or.inl rfl⟩)
    | skip
  all_goals
    split at h
    all_goals first
      | (simp at h; done)
      | (simp only [List.mem_singleton] at h; subst h
         exact ⟨by simp [keys], Or.inr (Or.inr ⟨_, rfl⟩)⟩)

/-- **`authorization_details` is not the base's**. RFC 9396
is an extension on this base, so the name is the extension's to own:
`Ext.fresh` refuses an extension that spells a base name, and until
2026-11-29 this record sent it itself, as an `Option String` the base never
looked into (`[{}]`, an entry with no `type`, went out as it was). Now no
base pair is named so, and `Rfc9396.Oauth.parameter` is the one place that
sends it. -/
theorem PendingAuthorization.authorization_details_not_base :
    "authorization_details" ∉ PendingAuthorization.keys := by decide

/-- …and, as a statement about the wire: whatever the record, the base's own
pairs carry no `authorization_details`. -/
theorem PendingAuthorization.baseParams_no_authorization_details [Crypto.Sha256.Backend]
    (p : PendingAuthorization) : ∀ kv ∈ p.baseParams, kv.1 ≠ "authorization_details" := by
  intro kv hkv he
  exact PendingAuthorization.authorization_details_not_base
    (he ▸ (p.baseParams_shape kv hkv).1)

/-- **Every name on the wire is the base's or an owned one** — RFC 6749 §8.2:
"Extension grant types … MUST NOT … define parameters with the same name",
and `fresh` is what enforces it. -/
theorem PendingAuthorization.params_shape [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ∀ kv ∈ p.params, (kv.1 ∈ PendingAuthorization.keys
        ∨ ∃ n ∈ p.extra.owned, n.wire = kv.1)
      ∧ (kv.2 = "S256" ∨ kv.2 = "code" ∨ ∃ s, kv.2 = percentEncode s) := by
  intro kv hkv
  rw [PendingAuthorization.params, List.mem_append] at hkv
  rcases hkv with h | h
  · obtain ⟨hk, hv⟩ := p.baseParams_shape kv h
    exact ⟨Or.inl hk, hv⟩
  · have hown := p.extra.render_keys kv h
    obtain ⟨n, hn, hw⟩ := List.mem_map.mp hown
    exact ⟨Or.inr ⟨n, hn, hw⟩, Or.inr (Or.inr (p.extra.render_value h))⟩

/-- The URL the user agent is sent to: the endpoint, retained, with `params`
added (`AuthorizationEndpoint.withParams`). -/
def PendingAuthorization.url [Crypto.Sha256.Backend] (p : PendingAuthorization) : String :=
  p.endpoint.withParams p.params

/-- What `Url.queryParams_appendParams` asks of `params` — the base's pairs and
the extension's, each checked where they are made. -/
theorem PendingAuthorization.params_wellFormed [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    p.params ≠ []
    ∧ (∀ kv ∈ p.params, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    ∧ (∀ kv ∈ p.params, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) := by
  have henc : ∀ s : String, '&' ∉ (percentEncode s).toList ∧ '#' ∉ (percentEncode s).toList := by
    intro s
    unfold percentEncode
    exact ⟨fun h => (Url.percentEncodeStr_no_delims _ _ h).1 rfl,
           fun h => (Url.percentEncodeStr_no_delims _ _ h).2.2.1 rfl⟩
  have hkeys : ∀ k ∈ PendingAuthorization.keys,
      '&' ∉ k.toList ∧ '=' ∉ k.toList ∧ '#' ∉ k.toList := by decide
  have hbase : p.baseParams ≠ [] := by simp [PendingAuthorization.baseParams]
  refine ⟨by simp [PendingAuthorization.params, hbase], ?_, ?_⟩
  · intro kv hkv
    rw [PendingAuthorization.params, List.mem_append] at hkv
    rcases hkv with h | h
    · exact hkeys _ (p.baseParams_shape kv h).1
    · obtain ⟨n, _, hw⟩ := List.mem_map.mp (p.extra.render_keys kv h)
      rw [← hw]; exact n.no_delims
  · intro kv hkv
    rw [PendingAuthorization.params, List.mem_append] at hkv
    rcases hkv with h | h
    · rcases (p.baseParams_shape kv h).2 with hh | hh | ⟨s, hh⟩
      · rw [hh]; decide
      · rw [hh]; decide
      · rw [hh]; exact henc s
    · exact (p.extra.render_no_delims).2 kv h

/-- **What the authorization server reads is the endpoint's query, then what
the record says**, for every record (RFC 6749 §3.1). -/
theorem PendingAuthorization.queryParams_url [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    Url.queryParams p.url = p.endpoint.params ++ p.params :=
  let ⟨hne, hk, hv⟩ := p.params_wellFormed
  p.endpoint.queryParams_withParams p.params hne hk hv

/-- **…and the endpoint is a prefix of the URL, byte for byte.** -/
theorem PendingAuthorization.url_retains [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ∃ t, p.url = p.endpoint.url ++ t :=
  p.endpoint.withParams_retains p.params

/-- **Every name the record sends reads, on the wire, as the record's own**:
the endpoint's query contributes no occurrence of `k` — the per-request
collision proof, `noClash`, says so. -/
theorem PendingAuthorization.filter_url [Crypto.Sha256.Backend] (p : PendingAuthorization)
    {k : String}
    (hk : k ∈ PendingAuthorization.sentNames p.scopes p.acrValues
      p.maxAge p.extra) :
    (Url.queryParams p.url).filter (·.1 == k) = p.params.filter (·.1 == k) := by
  rw [p.queryParams_url, List.filter_append]
  have hnil : p.endpoint.params.filter (·.1 == k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro kv hkv he
    simp only [beq_iff_eq] at he
    have hnr := (paramRefusal_eq_none_iff _ _).mp (p.noClash kv hkv)
    exact hnr.1 (he ▸ hk)
  rw [hnil, List.nil_append]

/-- The base's own names are distinct. -/
theorem PendingAuthorization.baseParams_nodup [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    (p.baseParams.map (·.1)).Nodup := by
  unfold PendingAuthorization.baseParams
  cases p.maxAge <;>
    (by_cases h : p.scopes.isEmpty <;> by_cases ha : p.acrValues.isEmpty <;> simp [h, ha])

/-- **No name is on the wire twice** (RFC 6749 §3.1) — the base's own names
are distinct and no extension name is a base name (`Ext.fresh`), so the
extension's names cannot collide with the base's. -/
theorem PendingAuthorization.params_nodup [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    (p.params.map (·.1)).Nodup := by
  rw [PendingAuthorization.params, List.map_append, List.nodup_append]
  refine ⟨p.baseParams_nodup, p.extra.render_nodup, ?_⟩
  intro a ha b hb hab
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
  exact p.extra.render_names_fresh (hab ▸ hb) (p.baseParams_shape kv hkv).1

/-- **No parameter is included more than once** (RFC 6749 §3.1), unless the
endpoint's own query repeats one of its own.

Unconditional: the record's `noClash` proof says the
endpoint's query names none of the parameters this record sends — the
extension's included — so the disjointness `Ext.fresh` alone could not give is
a field of the type. -/
theorem PendingAuthorization.nodup_url_iff [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ((Url.queryParams p.url).map (·.1)).Nodup ↔ (p.endpoint.params.map (·.1)).Nodup := by
  have ⟨hne, hk, hv⟩ := p.params_wellFormed
  refine p.endpoint.nodup_withParams_iff_of_not_mem p.params hne hk hv ?_ p.params_nodup
  intro a ha hmem
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
  obtain ⟨kv', hkv', heq⟩ := List.mem_map.mp hmem
  have hnr := (paramRefusal_eq_none_iff _ _).mp (p.noClash kv' hkv')
  exact hnr.1 (heq ▸ p.params_names kv hkv)

/-- **RFC 8707 on the wire**: the authorization request names the resource. -/
theorem PendingAuthorization.resource_sent [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    ("resource", percentEncode p.resource.toString) ∈ Url.queryParams p.url := by
  rw [p.queryParams_url]
  exact List.mem_append_right _ (List.mem_append_left _ (by simp [PendingAuthorization.baseParams]))

/-- **PKCE S256 on the wire** (RFC 7636 §4.2, §4.3, §7.2): for every record, the
authorization request carries `code_challenge` exactly once — the S256
challenge of the record's verifier — and `code_challenge_method` exactly once,
as `S256`. There is no other method to send, and nothing to downgrade to. -/
theorem PendingAuthorization.pkce_sent [Crypto.Sha256.Backend] (p : PendingAuthorization) :
    (Url.queryParams p.url).filter (·.1 == "code_challenge")
        = [("code_challenge", percentEncode (challengeOf p.verifier).value)]
    ∧ (Url.queryParams p.url).filter (·.1 == "code_challenge_method")
        = [("code_challenge_method", "S256")] := by
  rw [p.filter_url (PendingAuthorization.requiredKeys_subset_sentNames _ _ _ _ (by decide)),
    p.filter_url (PendingAuthorization.requiredKeys_subset_sentNames _ _ _ _ (by decide))]
  have e1 : p.extra.render.filter (·.1 == "code_challenge") = [] :=
    p.extra.render_filter_base (k := "code_challenge") (by simp [PendingAuthorization.keys])
  have e2 : p.extra.render.filter (·.1 == "code_challenge_method") = [] :=
    p.extra.render_filter_base (k := "code_challenge_method") (by simp [PendingAuthorization.keys])
  rw [PendingAuthorization.params, List.filter_append, List.filter_append, e1, e2,
    List.append_nil, List.append_nil]
  unfold PendingAuthorization.baseParams
  constructor <;>
  · cases p.maxAge <;>
      (by_cases h : p.scopes.isEmpty <;> by_cases ha : p.acrValues.isEmpty <;> simp [h, ha])

/-- **RFC 9470 §4 on the wire**: a record carrying a step-up's `acr_values`
and `max_age` sends both, each once. -/
theorem PendingAuthorization.stepUp_sent [Crypto.Sha256.Backend] (p : PendingAuthorization) {n : Nat} (hm : p.maxAge = some n)
    (ha : p.acrValues ≠ []) :
    ("acr_values", percentEncode (String.intercalate " " p.acrValues)) ∈ Url.queryParams p.url ∧
      ("max_age", percentEncode (toString n)) ∈ Url.queryParams p.url := by
  rw [p.queryParams_url]
  have : p.acrValues.isEmpty = false := by cases h : p.acrValues <;> simp_all
  have hbase : ("acr_values", percentEncode (String.intercalate " " p.acrValues))
      ∈ p.baseParams ∧ ("max_age", percentEncode (toString n)) ∈ p.baseParams := by
    simp [PendingAuthorization.baseParams, hm, this]
  exact ⟨List.mem_append_right _ (List.mem_append_left _ hbase.1),
    List.mem_append_right _ (List.mem_append_left _ hbase.2)⟩

/-! ## The token request -/

/-- **Client authentication on a token request** (RFC 6749 §2.3.1, §3.2.1):
the grant's parameters `base`, with the client's identity added the one way
its kind allows — a public client's `client_id`, a `client_secret_post`
client's id and secret in the body, a `client_secret_basic` client's in
`Authorization` and nothing in the body. One function for every grant this
client sends (the code's redemption and the refresh, RFC 6749 §6: "the client
MUST authenticate with the authorization server as described in Section
3.2.1"), so the two cannot authenticate differently. -/
def ClientAuth.authenticate (c : ClientAuth) (base : List (String × String)) : TokenRequest :=
  match c with
  | .publicClient id => ⟨base ++ [("client_id", id)], []⟩
  | .post id s => ⟨base ++ [("client_id", id), ("client_secret", s.secret)], []⟩
  | .basic id s =>
    ⟨base, [("Authorization", "Basic " ++ String.ofList
      (AuthHeaders.Authorization.basicToken68Of (percentEncode id) (percentEncode s.secret)))]⟩

/-- **Authentication adds only its own parameters**: the grant's are all
there, and every other is `client_id` or `client_secret`. -/
theorem ClientAuth.authenticate_params (c : ClientAuth) (base : List (String × String)) :
    ∃ extra, (c.authenticate base).params = base ++ extra ∧
      ∀ kv ∈ extra, kv.1 = "client_id" ∨ kv.1 = "client_secret" := by
  cases c with
  | publicClient id => exact ⟨_, rfl, by simp⟩
  | post id s => exact ⟨_, rfl, by simp⟩
  | basic id s => exact ⟨[], by simp [authenticate], by simp⟩

/-- The token request redeeming `code`, from the pending record. -/
def PendingAuthorization.redeem (p : PendingAuthorization) (code : String) : TokenRequest :=
  p.client.authenticate
    [ ("grant_type", "authorization_code"), ("code", code), ("redirect_uri", p.redirectUri.uri)
    , ("code_verifier", p.verifier.secret), ("resource", p.resource.toString) ]

/-! ### The token request, with where it goes (`Oauth.TokenHttpRequest`) -/

/-- The token request redeeming `code` at `ep`. -/
def PendingAuthorization.redeemAt (p : PendingAuthorization) (ep : TokenEndpoint) (code : String) :
    TokenHttpRequest :=
  ⟨ep, p.redeem code⟩

theorem PendingAuthorization.redeemAt_uri (p : PendingAuthorization) (ep : TokenEndpoint) (code : String) :
    (p.redeemAt ep code).uri = ep.toString := rfl

/-- **§2.3.1 as non-interference**: however the client authenticates — no
secret, a secret in the body, a secret in `Authorization` — and whatever the
secret is, the URI is the same. -/
theorem PendingAuthorization.redeemAt_uri_client (p : PendingAuthorization) (c : ClientAuth)
    (ep : TokenEndpoint) (code : String) :
    ({ p with client := c }.redeemAt ep code).uri = (p.redeemAt ep code).uri := rfl

/-- Where a `client_secret_post` secret goes: the body. -/
theorem PendingAuthorization.redeemAt_post_body (p : PendingAuthorization) {c : String} {s : ClientSecret}
    (h : p.client = .post c s) (ep : TokenEndpoint) (code : String) :
    ("client_secret", s.secret) ∈ (p.redeemAt ep code).request.params := by
  simp [PendingAuthorization.redeemAt, PendingAuthorization.redeem, ClientAuth.authenticate, h]

/-- **The resource in the token request is the resource in the authorization
request** — one field of one record, for every client kind. -/
theorem resource_consistent (p : PendingAuthorization) (code : String) :
    ("resource", p.resource.toString) ∈ (p.redeem code).params := by
  unfold PendingAuthorization.redeem ClientAuth.authenticate
  cases p.client <;> simp

/-- **The verifier is sent at redemption** (RFC 7636 §4.5 "code_verifier
REQUIRED"): the record's own verifier — the one whose challenge the
authorization request carried (`pkce_sent`) — for every client kind. -/
theorem verifier_sent (p : PendingAuthorization) (code : String) :
    ("code_verifier", p.verifier.secret) ∈ (p.redeem code).params := by
  unfold PendingAuthorization.redeem ClientAuth.authenticate
  cases p.client <;> simp

/-- The redirect URI repeated at the token endpoint is the one sent (RFC 6749
§4.1.3 "MUST be identical"). -/
theorem redirect_consistent (p : PendingAuthorization) (code : String) :
    ("redirect_uri", p.redirectUri.uri) ∈ (p.redeem code).params := by
  unfold PendingAuthorization.redeem ClientAuth.authenticate
  cases p.client <;> simp

/-- **The redemption is the RFC 6749 §4.1.3 request**, for every client kind:
`grant_type=authorization_code` and the code. -/
theorem redeem_grant (p : PendingAuthorization) (code : String) :
    ("grant_type", "authorization_code") ∈ (p.redeem code).params ∧ ("code", code) ∈ (p.redeem code).params := by
  unfold PendingAuthorization.redeem ClientAuth.authenticate
  cases p.client <;> simp

/-- A Basic-authenticated redemption carries no secret in its body. -/
theorem basic_secret_not_in_body (p : PendingAuthorization) (c : String) (s : ClientSecret)
    (h : p.client = .basic c s) (code : String) :
    (p.redeem code).params.all (fun kv => kv.1 != "client_secret") = true := by
  unfold PendingAuthorization.redeem ClientAuth.authenticate; rw [h]; simp

/-! ## Refreshing (RFC 6749 §6, OAuth 2.1 §4.3)

The refresh request is the client's, built from what the client holds: its
authentication (the same `ClientAuth.authenticate` as the redemption), its
refresh token (opaque, `Oauth.ClientRefreshToken`, opened here and nowhere
else in this package), the scope it asks for, and the resource. Which scope
and when are the client's decisions (an MCP client's authorization machine, which
proves the scope it asks for is at most the granted one); this is the wire. -/

/-- **A refresh request** (RFC 6749 §6): `grant_type=refresh_token`, the
token, `scope` when the client names one — "if omitted is treated as equal to
the scope originally granted" — and `resource` (RFC 8707 §2.2; MCP: "MUST be
included in both authorization requests and token requests"). -/
def ClientAuth.refreshRequest (c : ClientAuth) (rt : ClientRefreshToken) (scope : List String)
    (resource : ResourceIndicator) : TokenRequest :=
  c.authenticate
    ([("grant_type", "refresh_token"), ("refresh_token", rt.presented)]
      ++ (if scope.isEmpty then [] else [("scope", String.intercalate " " scope)])
      ++ [("resource", resource.toString)])

/-- The refresh request, with where it goes (`Oauth.TokenHttpRequest`). -/
def ClientAuth.refreshAt (c : ClientAuth) (ep : TokenEndpoint) (rt : ClientRefreshToken)
    (scope : List String) (resource : ResourceIndicator) : TokenHttpRequest :=
  ⟨ep, c.refreshRequest rt scope resource⟩

/-- **It is RFC 6749 §6's request**: `grant_type=refresh_token`, and the token
the client holds. -/
theorem ClientAuth.refresh_grant (c : ClientAuth) (rt : ClientRefreshToken) (scope : List String)
    (resource : ResourceIndicator) :
    ("grant_type", "refresh_token") ∈ (c.refreshRequest rt scope resource).params ∧
      ("refresh_token", rt.presented) ∈ (c.refreshRequest rt scope resource).params := by
  obtain ⟨extra, he, _⟩ := c.authenticate_params
    ([("grant_type", "refresh_token"), ("refresh_token", rt.presented)]
      ++ (if scope.isEmpty then [] else [("scope", String.intercalate " " scope)])
      ++ [("resource", resource.toString)])
  simp only [refreshRequest, he]
  simp

/-- **The scope sent is the scope asked, and nothing else**: the request's
`scope` parameters are exactly the one naming `scope` (none when `scope` is
empty — the granted scope, §6). Authentication adds no `scope`. -/
theorem ClientAuth.refresh_scope (c : ClientAuth) (rt : ClientRefreshToken) (scope : List String)
    (resource : ResourceIndicator) :
    (c.refreshRequest rt scope resource).params.filter (·.1 == "scope")
      = if scope.isEmpty then [] else [("scope", String.intercalate " " scope)] := by
  obtain ⟨extra, he, hx⟩ := c.authenticate_params
    ([("grant_type", "refresh_token"), ("refresh_token", rt.presented)]
      ++ (if scope.isEmpty then [] else [("scope", String.intercalate " " scope)])
      ++ [("resource", resource.toString)])
  have hnone : extra.filter (·.1 == "scope") = [] := by
    rw [List.filter_eq_nil_iff]
    intro kv hkv
    rcases hx kv hkv with h | h <;> simp [h]
  simp only [refreshRequest, he, List.filter_append, hnone, List.append_nil]
  by_cases hs : scope.isEmpty <;> simp [hs]

/-- **The token is presented once** — one `refresh_token` parameter, the held
token's value. -/
theorem ClientAuth.refresh_token_once (c : ClientAuth) (rt : ClientRefreshToken) (scope : List String)
    (resource : ResourceIndicator) :
    (c.refreshRequest rt scope resource).params.filter (·.1 == "refresh_token")
      = [("refresh_token", rt.presented)] := by
  obtain ⟨extra, he, hx⟩ := c.authenticate_params
    ([("grant_type", "refresh_token"), ("refresh_token", rt.presented)]
      ++ (if scope.isEmpty then [] else [("scope", String.intercalate " " scope)])
      ++ [("resource", resource.toString)])
  have hnone : extra.filter (·.1 == "refresh_token") = [] := by
    rw [List.filter_eq_nil_iff]
    intro kv hkv
    rcases hx kv hkv with h | h <;> simp [h]
  simp only [refreshRequest, he, List.filter_append, hnone, List.append_nil]
  by_cases hs : scope.isEmpty <;> simp [hs]

/-- **RFC 8707 on the refresh**: the request names the resource. -/
theorem ClientAuth.refresh_resource (c : ClientAuth) (rt : ClientRefreshToken) (scope : List String)
    (resource : ResourceIndicator) :
    ("resource", resource.toString) ∈ (c.refreshRequest rt scope resource).params := by
  obtain ⟨extra, he, _⟩ := c.authenticate_params
    ([("grant_type", "refresh_token"), ("refresh_token", rt.presented)]
      ++ (if scope.isEmpty then [] else [("scope", String.intercalate " " scope)])
      ++ [("resource", resource.toString)])
  simp only [refreshRequest, he]
  simp

/-- **§2.3.1 on the refresh, as non-interference**: the URI is the endpoint's
for every client authentication, token and scope. -/
theorem ClientAuth.refreshAt_uri (c c' : ClientAuth) (ep : TokenEndpoint) (rt rt' : ClientRefreshToken)
    (s s' : List String) (r r' : ResourceIndicator) :
    (c.refreshAt ep rt s r).uri = (c'.refreshAt ep rt' s' r').uri := rfl

/-! ## The authorization response

Read by the one reader both clients share — `Oauth.readCallback`, then
`Oauth.attributeResponse` (`Oauth.Rfc9207`) — with this client's one pending
request as what `state` must find. Until 2026-11-11 this client had a reader
of its own (repeats, `iss`, `state`, then `code`/`error`); the relying party
had another, which read `error` first (RFC9207-MATRIX F1). The order is now
the shared one: repeats and `state` (`readCallback`), the request by `state`,
`iss` against its issuer — and only then `code` or `error`. -/

/-- This client's record, as what a response is checked against: the `state`
it sent, the issuer from the validated metadata, and that issuer's
`authorization_response_iss_parameter_supported`. -/
instance : RetainsRequest PendingAuthorization :=
  ⟨fun p => { state := p.state, issuer := p.issuer, issRequired := p.issParameterSupported }⟩

/-- The resource client has one pending request; a response's `state` finds
it or nothing. -/
def PendingAuthorization.find (p : PendingAuthorization) (st : StateToken) :
    Except Unit PendingAuthorization :=
  if st = p.state then .ok p else .error ()

/-- What an authorization response said, once it is safe to act on. -/
inductive AuthorizationResponse where
  | code (code : String)
  /-- RFC 6749 §4.1.2.1. Only reachable after `state` and `iss` checked; the
  code is §A.7's `1*NQSCHAR` (`NqsText`), the description too when given. -/
  | refused (error : NqsText) (description : Option String)
  deriving Repr, DecidableEq

inductive ResponseError where
  | repeated (name : String)
  /-- RFC 9207 §2.4 / MCP: the issuer did not match. `error` NOT read. -/
  | issuer (e : IssParamError)
  /-- No `state`, or not the one sent. -/
  | stateMismatch
  /-- Neither a code nor an error. -/
  | notAResponse
  /-- Not a well-formed authorization response (`Oauth.readCallback`: an
  `error` outside RFC 6749 §A.7's set). -/
  | malformed (e : CallbackError)
  deriving Repr, DecidableEq

/-- How many times a name occurs. -/
def countKey (ps : List (String × String)) (k : String) : Nat := (ps.filter (·.1 == k)).length

/-- First value of a name. -/
def valueOf (ps : List (String × String)) (k : String) : Option String := (ps.find? (·.1 == k)).map (·.2)

/-- What the shared reader's refusal means to this client. -/
def ResponseError.ofAttribution : AttributionError Unit → ResponseError
  | .unread (.repeated k) => .repeated k
  | .unread .missingState => .stateMismatch
  | .unread e => .malformed e
  | .unknownState () => .stateMismatch
  | .stateMismatch => .stateMismatch
  | .iss e => .issuer e

/-- **Read an authorization response** (already percent-decoded pairs) with the
shared reader: `readCallback`, then `attributeResponse` against this request —
and only then the `code` or the `error`. -/
def PendingAuthorization.readResponse (p : PendingAuthorization) (ps : List (String × String)) :
    Except ResponseError AuthorizationResponse :=
  match readAttributed p.find ps with
  | .error e => .error (.ofAttribution e)
  | .ok a =>
    match a.params with
    | .failure r => .ok (.refused r.error (r.description.map (·.value)))
    | .success r =>
      match r.code with
      | some c => .ok (.code c)
      | none => .error .notAResponse

theorem valueOf_eq_lookupParam (ps : List (String × String)) (k : String) :
    valueOf ps k = lookupParam ps k := rfl

theorem countKey_eq_countParam (ps : List (String × String)) (k : String) :
    countKey ps k = countParam ps k := (countParam_eq ps k).symm

/-- **Every response acted on passed the issuer check and named our state.** -/
theorem readResponse_ok {p : PendingAuthorization} {ps : List (String × String)}
    {r : AuthorizationResponse} (h : p.readResponse ps = .ok r) :
    checkIssParam p.issuer p.issParameterSupported (valueOf ps "iss") = .ok () ∧
      valueOf ps "state" = some p.state.value := by
  unfold PendingAuthorization.readResponse at h
  split at h
  · cases h
  · rename_i a ha
    have ⟨_, hf, hs, hi⟩ := readAttributed_ok ha
    have hp : a.pending = p := by
      unfold PendingAuthorization.find at hf
      split at hf
      · cases hf; rfl
      · cases hf
    subst hp
    exact ⟨hi, hs⟩

/-- A response reader, as an implementation. -/
abbrev ResponseReader :=
  PendingAuthorization → List (String × String) → Except ResponseError AuthorizationResponse

/-! ### Unrecognized response parameters (RFC 6749 §4.1.2)

"The client MUST ignore unrecognized response parameters." The reader is
`readCallback`'s, so a parameter it does not read — an `authuser`,
`prompt` or `session_state` — changes nothing, wherever it is inserted
(`readResponse_ignores`, from `readCallback_ignores`). -/

/-- The parameters `readResponse` reads: `readCallback`'s. -/
def PendingAuthorization.responseNames : List String := callbackNames

/-- **The reader ignores what it does not read.** -/
theorem PendingAuthorization.readResponse_ignores (p : PendingAuthorization)
    (ps₁ ps₂ : List (String × String)) {k : String} (v : String)
    (hk : k ∉ PendingAuthorization.responseNames) :
    p.readResponse (ps₁ ++ (k, v) :: ps₂) = p.readResponse (ps₁ ++ ps₂) := by
  simp only [PendingAuthorization.readResponse, readAttributed, readCallback_ignores ps₁ ps₂ v hk]

/-- A reader's tolerance of parameters outside `names`. -/
def IgnoresUnknownParams (names : List String) (rd : ResponseReader) : Prop :=
  ∀ p ps₁ ps₂ k v, k ∉ names → rd p (ps₁ ++ (k, v) :: ps₂) = rd p (ps₁ ++ ps₂)

/-- **The plausible wrong reader**: the strict one, which refuses a response
carrying any parameter it did not ask for. Against a provider whose authorization
responses carry `authuser` and `prompt` it refuses every login. -/
def readStrict : ResponseReader := fun p ps =>
  if ps.all (fun kv => decide (kv.1 ∈ PendingAuthorization.responseNames)) then p.readResponse ps
  else .error .notAResponse

/-- **The property**: a reader acts on nothing (code or error) from a response
whose issuer check fails. -/
def ChecksIssuerFirst (rd : ResponseReader) : Prop :=
  ∀ p ps r, rd p ps = .ok r → checkIssParam p.issuer p.issParameterSupported (valueOf ps "iss") = .ok ()

/-- **The plausible wrong reader**: it reports an `error` response as soon as
it reads one, and checks `iss` only on the success path ("an error is not a
credential, so why check who sent it?"). That is how a mix-up attacker gets the
client to display `error_description="please re-enter your password at …"` —
and it was the relying party's order until 2026-11-11 (`attributeErrorFirst`
is the same reader for a client that finds its request by `state`). -/
def readErrorFirst : ResponseReader := fun p ps =>
  match readCallback ps with
  | .ok (.failure r) => .ok (.refused r.error (r.description.map (·.value)))
  | _ => p.readResponse ps

private def samplePending : PendingAuthorization :=
  { issuer := .ofLiteral "https://as.example", issParameterSupported := true
    endpoint := ⟨.ofLiteral "https://as.example/authorize", by kernel_decide⟩
    client := .publicClient "c", redirectUri := .ofLiteral "http://127.0.0.1/cb", scopes := []
    state := ⟨"s"⟩, verifier := verifierOfOctets appendixBOctets, resource := .ofLiteral "https://rs.example/mcp"
    noClash := by kernel_decide }

/-- **RFC 6749 §4.1.2's "MUST ignore", with teeth**: the strict reader
refuses a response that also carries `authuser`; `readResponse` reads it as
the code. -/
def ignoreUnknownSpec : Formality.Spec ResponseReader where
  prop := IgnoresUnknownParams PendingAuthorization.responseNames
  impl := PendingAuthorization.readResponse
  satisfies := fun p ps₁ ps₂ _ v hk => p.readResponse_ignores ps₁ ps₂ v hk
  counter := readStrict
  rejects := by
    intro h
    have := h samplePending [("code", "k"), ("state", "s"), ("iss", "https://as.example")] [] "authuser" "0"
      (by decide)
    have hr : (samplePending.readResponse [("code", "k"), ("state", "s"), ("iss", "https://as.example")]).toOption
        = some (.code "k") := by kernel_decide
    revert this
    simp (config := { decide := true }) [readStrict]
    intro he
    rw [← he] at hr
    cases hr

/-- **MCP's "MUST NOT act on error" has teeth.** -/
def readResponseSpec : Formality.Spec ResponseReader where
  prop := ChecksIssuerFirst
  impl := PendingAuthorization.readResponse
  satisfies := fun _ _ _ h => (readResponse_ok h).1
  counter := readErrorFirst
  rejects := by
    intro h
    have := h samplePending [("error", "access_denied"), ("state", "s"), ("iss", "https://evil.example")]
      (.refused ⟨"access_denied", by decide, by decide⟩ none) (by
        simp (config := { decide := true }) [readErrorFirst, readCallback, callbackNames, countParam,
          lookupParam, NqsText.parse?])
    revert this
    simp (config := { decide := true }) [checkIssParam, bindToExpected, valueOf, samplePending]

/-! ## The token response

Read by `Oauth.readTokenResponse` (`Oauth.Rfc6749`, RFC 6749 §5.1), the reader
the relying party's `extractAccessToken` shares its §7.1 rule with. It lived
here until 2026-11-10. -/

end Oauth
