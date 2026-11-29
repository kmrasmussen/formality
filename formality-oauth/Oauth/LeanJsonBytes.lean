-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc8414
public import Oauth.Rfc.Rfc9728
public import Oauth.Rfc.Rfc7662
public import Oauth.Rfc.Cimd
public import Rfc8259.LeanPrint
import KernelDecide
-- Private: the byte-identity proofs have the kernel compare member names
-- (`String.compare`'s body is not exposed to modules), and unfold the CIMD
-- publisher (`@[no_expose]`).
import all Init.Data.Ord.String
import all Oauth.Rfc.Cimd

public section
@[expose] section

/-!
# The documents and tokens as `Lean.Json` wrote them — byte identity, proved

**Imported by no run-time module** (`Oauth.All` is its only importer in this
package; an authorization server's legacy-token module the other). That is a
build fact, not a note: `Oauth.All` walks both of the package's run-time roots,
`Oauth` and `Oauth.TokenSurface.Gate`, and refuses to reach this module — and
the manifest's `slim` declaration for `authtest` and `oauth-token-surface`
judges the same fact from the linked binary. Until
2026-11-11 formality-oauth's emitters built `Lean.Json` values
with `Json.mkObj` and printed them with formality-parse's `Lean.Json` printer
(`printD`); since then they build `Jose.JsonValue` member lists and print them
with the Lean-free printer (`JsonValue.printD`). Every one of these is on a
live wire or pinned by a verifier:

| emitter | where its bytes go |
|---|---|
| `AccessToken.AccessClaims.toJson` | the JWS payload of every access token an authorization server signs |
| `AccessToken.mintHeader`, `Introspection.jwtHeader` | the protected headers those tokens and signed answers carry (recorded by the token surface) |
| `Introspection.Response.toJson`, `jwtClaims` | the introspection answer, plain and signed (RFC 9701) |
| `AsMetadata.render`, `ResourceMetadata.render` | `/.well-known/oauth-authorization-server`, `…/oauth-protected-resource` |
| `Cimd.ClientMetadata.render` | the client ID metadata document an MCP client serves |

This module keeps each old definition **verbatim** (`legacy…`, from the tree
at `c329ad5f`) and proves the new printing is the old one, for every input:
the old `Json.mkObj` sorted its members, and every new emitter lists its
members in sorted order, so formality-parse's `printD_mkObj` makes the two
printers write one string. A route body still served as `Lean.Json` (a
framework route, through `JsonValue.toLean`) is the same tree member for member
(`AsMetadata.served_eq_legacy`, `ResourceMetadata.served_eq_legacy`).

What is not proved here: that `Lean.Json.compress` — a `partial def`, the
printer a framework's dispatcher runs on a route body — prints two trees with one
member listing alike. It walks the listing; with no equations, nothing can be
stated about it.

When `Lean.Json` leaves the tree these theorems have done their job and the
module goes with it: they pin a migration, not a behaviour.
-/

namespace Oauth.LeanJsonBytes

open Lean (Json)
open Jose (JsonValue)
open Rfc8259 (printD printD_mkObj PrintsAs printsAs_mkObj)
open Rfc8259.JsonValue (toLean toLeanMembers canonical canonicalMembers toLean_null toLean_bool
  toLean_num toLean_str toLean_arr toLean_obj toLeanMembers_nil toLeanMembers_cons)

/-! ## Access tokens (RFC 9068) -/

namespace AccessToken
open Oauth.AccessToken

/-- `AccessClaims.toJson` as it stood before the fields were typed, verbatim but for
the wire forms of the typed fields (`Issuer.toString`, `Subject.wire`,
`Audience.wire`), which are the strings the fields were. -/
def legacyClaims (c : AccessClaims) : Json :=
  Json.mkObj <|
    [ ("iss", .str c.iss.toString), ("sub", .str c.sub.wire), ("aud", .arr ((c.aud.map Audience.wire).map Json.str).toArray)
    , ("client_id", .str c.clientId.wire), ("iat", (c.iat : Json)), ("exp", (c.exp : Json))
    , ("jti", .str c.jti), ("grant_id", (c.grantId : Json)) ]
    ++ (if c.scope.toList.isEmpty then [] else [("scope", .str c.scope.render)])
    ++ (match c.acr with | some a => [("acr", .str a.wire)] | none => [])
    ++ (match c.authTime with | some t => [("auth_time", (t : Json))] | none => [])

/-- `mintHeader` as it stood until 2026-11-11, verbatim. -/
def legacyMintHeader (kid : String) : Json :=
  Json.mkObj [("alg", .str Jose.Alg.rs256.wire), ("typ", .str atJwtTyp), ("kid", .str kid)]

/-- **Every access token's payload is the string the old minter signed** — for
every claims set with no binding: `scope`, `acr` and `auth_time` present or
not. A bound token (`cnf`, RFC 9449, since 2026-11-12) has a member the old
minter never wrote, so its bytes are new by design; the authorization server
mints none yet (W1), so every token it mints is still the old bytes. -/
theorem printD_claims (c : AccessClaims) (hb : c.cnf = none) : printD (legacyClaims c) = c.toJson.printD := by
  obtain ⟨iss, sub, aud, cid, iat, exp, jti, gid, scope, acr, atm, cnf⟩ := c
  subst hb
  unfold legacyClaims AccessClaims.toJson AccessClaims.toJsonWith
  simp only [Oauth.Rfc8693.actClaim, optMember]
  cases acr <;> cases atm <;> by_cases hs : scope.toList.isEmpty <;>
    simp only [hs, ite_true, ite_false, Bool.false_eq_true, List.nil_append,
      List.cons_append, List.append_nil] <;>
    refine printD_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
      (by simp only [canonical, canonicalMembers, Rfc8259.JsonValue.canonicalItems_map_str,
            List.map_cons, List.map_nil, Bool.and_true]; kernel_decide)
      (fun x => by
        simp only [toLeanMembers_cons, toLeanMembers_nil, toLean_str, toLean_num, toLean_arr,
          Rfc8259.JsonValue.toLeanItems_map_str,
          Rfc8259.Decimal.toLean_ofNat, List.mem_cons, List.not_mem_nil, or_false]
        grind)

/-- **The access token's header is the old literal's bytes**, for every `kid`. -/
theorem printD_mintHeader (kid : String) : printD (legacyMintHeader kid) = (mintHeader kid).printD :=
  printD_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (by simp only [canonical, canonicalMembers, List.map_cons, List.map_nil, Bool.and_true]; kernel_decide)
    (fun x => by
      simp only [toLeanMembers_cons, toLeanMembers_nil, toLean_str, List.mem_cons,
        List.not_mem_nil, or_false]
      grind)

end AccessToken

/-! ## Introspection (RFC 7662, RFC 9701) -/

namespace Introspection
open Oauth.Introspection

/-- `Response.toJson` as it stood until 2026-11-11, verbatim — its details
encoder a `Lean.Json` one. -/
def legacyResponse {D : Type} (enc : D → Json) : Response D → Json
  | .inactive => Json.mkObj [("active", .bool false)]
  | .active c => Json.mkObj <|
      [ ("active", .bool true), ("iss", .str c.iss.toString), ("sub", .str c.sub.wire)
      , ("aud", .arr ((c.aud.map Audience.wire).map Json.str).toArray), ("client_id", .str c.clientId.wire)
      , ("token_type", .str "Bearer"), ("iat", (c.iat : Json)), ("exp", (c.exp : Json))
      , ("grant_id", (c.grantId : Json)), ("authorization_details", enc c.authorizationDetails)
      , ("grantor_iss", .str c.grantor.1), ("grantor_sub", .str c.grantor.2) ]
      ++ (if c.scope.toList.isEmpty then [] else [("scope", .str c.scope.render)])
      ++ (match c.acr with | some a => [("acr", .str a.wire)] | none => [])
      ++ (match c.authTime with | some t => [("auth_time", (t : Json))] | none => [])

/-- `jwtClaims` as it stood until 2026-11-11, verbatim. -/
def legacyJwtClaims (issuer : Issuer) (rs : ClientId) (iat : Nat) (response : Json) : Json :=
  Json.mkObj [("iss", .str issuer.toString), ("aud", .str rs.wire), ("iat", (iat : Json)),
              ("token_introspection", response)]

/-- `jwtHeader` as it stood until 2026-11-11, verbatim. -/
def legacyJwtHeader (kid : String) : Json :=
  Json.mkObj [("alg", .str Jose.Alg.rs256.wire), ("typ", .str jwtTyp), ("kid", .str kid)]

/-- An answer about a token with no binding (RFC 9449 §6.2's `cnf` absent) —
every answer the old writer could have written. -/
def Unbound {D : Type} : Response D → Prop
  | .inactive => True
  | .active c => c.cnf = none

/-- **The introspection answer prints as it did** — for every unbound answer
(a bound one has `cnf` and `token_type: DPoP`, which the old writer never
wrote), given
the details encoder prints as it did (`PrintsAs`: the old `Lean.Json` encoder
and the new one write one string at every depth; an authorization layer's registry
encoder is proved to). -/
theorem printsAs_response {D : Type} (enc : D → JsonValue) (encLean : D → Json)
    (he : ∀ d, PrintsAs (encLean d) (enc d)) (r : Response D) (hb : Unbound r) :
    PrintsAs (legacyResponse encLean r) (r.toJson enc) := by
  cases r with
  | inactive =>
    exact printsAs_mkObj (by kernel_decide) (by kernel_decide) (fun k => Iff.rfl)
      (by simp [List.lookup])
  | active c =>
    obtain ⟨iss, sub, aud, cid, iat, exp, scope, gid, det, grantor, acr, atm, cnf⟩ := c
    simp only [Unbound] at hb
    subst hb
    unfold legacyResponse Response.toJson
    cases acr <;> cases atm <;> by_cases hs : scope.toList.isEmpty <;>
      simp only [AccessToken.optMember, tokenTypeOf, hs, ite_true, ite_false, Bool.false_eq_true, List.nil_append,
        List.cons_append, List.append_nil] <;>
      refine printsAs_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
        (by simp only [List.map_cons, List.map_nil]; kernel_decide)
        (fun k => by simp only [List.map_cons, List.map_nil]; exact List.Perm.mem_iff (by decide))
        (by simp [List.lookup, he, -List.map_map])

/-- …so its bytes are the old ones. -/
theorem printD_response {D : Type} (enc : D → JsonValue) (encLean : D → Json)
    (he : ∀ d, PrintsAs (encLean d) (enc d)) (r : Response D) (hb : Unbound r) :
    printD (legacyResponse encLean r) = (r.toJson enc).printD :=
  (printsAs_response enc encLean he r hb).printD

/-- **The signed answer's claims print as they did**, around a response that
does (`printsAs_response`). -/
theorem printsAs_jwtClaims (issuer : Issuer) (rs : ClientId) (iat : Nat) {responseLean : Json}
    {response : JsonValue} (hr : PrintsAs responseLean response) :
    PrintsAs (legacyJwtClaims issuer rs iat responseLean) (jwtClaims issuer rs iat response) :=
  printsAs_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (fun k => by simp only [List.map_cons, List.map_nil]; exact List.Perm.mem_iff (by decide))
    (by simp [List.lookup, hr])

/-- **The signed answer's header is the old literal's bytes**, for every `kid`. -/
theorem printD_jwtHeader (kid : String) : printD (legacyJwtHeader kid) = (jwtHeader kid).printD :=
  printD_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (by simp only [canonical, canonicalMembers, List.map_cons, List.map_nil, Bool.and_true]; kernel_decide)
    (fun x => by
      simp only [toLeanMembers_cons, toLeanMembers_nil, toLean_str, List.mem_cons,
        List.not_mem_nil, or_false]
      grind)

end Introspection

/-! ## Client ID metadata documents -/

namespace Cimd
open Oauth.Cimd

/-- `ClientMetadata.toJson` as it stood until 2026-11-11, verbatim. -/
def legacyClientMetadata (m : ClientMetadata) : Json :=
  let strs (l : List String) : Json := .arr (l.map Json.str).toArray
  Json.mkObj <|
    ([ ("client_id", .str m.clientId)
     , ("client_name", .str m.clientName)
     , ("redirect_uris", strs m.redirectUris)
     , ("grant_types", strs m.grantTypes)
     , ("response_types", strs m.responseTypes)
     , ("token_endpoint_auth_method", .str m.authMethod.wire) ] : List (String × Json))
    ++ (match m.clientUri with | some u => [("client_uri", Json.str u)] | none => [])
    ++ (match m.logoUri with | some u => [("logo_uri", Json.str u)] | none => [])

/-- **A client's metadata document is the bytes it served before**, for every
document. -/
theorem render_eq_legacy (m : ClientMetadata) : m.render = printD (legacyClientMetadata m) := by
  obtain ⟨cid, name, redirects, curi, logo, grants, responses, auth⟩ := m
  unfold ClientMetadata.render ClientMetadata.toJson legacyClientMetadata
  cases curi <;> cases logo <;>
    simp only [optStr, strs, List.nil_append, List.cons_append, List.append_nil] <;>
    refine (printD_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
      (by simp only [canonical, canonicalMembers, Rfc8259.JsonValue.canonicalItems_map_str,
            List.map_cons, List.map_nil, Bool.and_true]; kernel_decide)
      (fun x => by
        simp only [toLeanMembers_cons, toLeanMembers_nil, toLean_str, toLean_arr,
          Rfc8259.JsonValue.toLeanItems_map_str,
          List.mem_cons, List.not_mem_nil, or_false]
        grind)).symm

end Cimd

/-! ## Metadata documents (RFC 8414, RFC 9728)

One argument for both: a document is a table of `Member`s; the old renderer
emitted each as `Lean.Json` and `Json.mkObj` sorted the result, the new one
emits each as `JsonValue` in the table's order, and the tables are now listed
sorted (`AsMetadata.names_sorted`, `ResourceMetadata.names_sorted`). -/

namespace Metadata
open Oauth.Metadata

/-- `Member.emit` as it stood until 2026-11-11, verbatim. -/
def legacyEmit : Member → Option (String × Json)
  | .str n v => some (n, .str v)
  | .flag n b => some (n, .bool b)
  | .opt n v => v.map fun s => (n, .str s)
  | .strs _ [] => none
  | .strs n (x :: xs) => some (n, .arr ((x :: xs).map Json.str).toArray)

/-- `document` as it stood until 2026-11-11, verbatim. -/
def legacyDocument (ms : List Member) : Json := Json.mkObj (ms.filterMap legacyEmit)

/-- The old emission is the new one, lowered. -/
theorem legacyEmit_eq (m : Member) : legacyEmit m = m.emit.map fun kv => (kv.1, toLean kv.2) := by
  cases m with
  | str n v => simp only [legacyEmit, Member.emit, Option.map_some, toLean_str]
  | flag n b => simp only [legacyEmit, Member.emit, Option.map_some, toLean_bool]
  | opt n o => cases o <;> simp only [legacyEmit, Member.emit, Option.map_some, Option.map_none,
      toLean_str]
  | strs n l =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [legacyEmit, Member.emit, strArray, Option.map_some, toLean_arr,
        Rfc8259.JsonValue.toLeanItems_map_str]

/-- Every published value is canonical: a string, a flag or an array of strings. -/
theorem canonicalMembers_emit : ∀ ms : List Member, canonicalMembers (ms.filterMap Member.emit) = true
  | [] => rfl
  | m :: ms => by
    rw [List.filterMap_cons]
    cases e : m.emit with
    | none => exact canonicalMembers_emit ms
    | some kv =>
      obtain ⟨k, v⟩ := kv
      simp only [canonicalMembers, canonicalMembers_emit ms, Bool.and_true]
      cases m with
      | str n s => cases e; rfl
      | flag n b => cases e; rfl
      | opt n o => cases o <;> simp [Member.emit] at e; rw [← e.2]; rfl
      | strs n l =>
        cases l with
        | nil => cases e
        | cons x xs =>
          simp only [Member.emit, Option.some.injEq, Prod.mk.injEq] at e
          rw [← e.2]; simp only [strArray, canonical, Rfc8259.JsonValue.canonicalItems_map_str]

private theorem keys_legacy (ms : List Member) :
    (ms.filterMap legacyEmit).map Prod.fst = (ms.filterMap Member.emit).map Prod.fst := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filterMap_cons, List.filterMap_cons, legacyEmit_eq]
    cases m.emit <;> simp [ih]

private theorem keys_sublist (ms : List Member) :
    List.Sublist ((ms.filterMap Member.emit).map Prod.fst) (ms.map Member.name) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.filterMap_cons, List.map_cons]
    cases e : m.emit with
    | none => exact ih.cons _
    | some kv =>
      obtain ⟨k, v⟩ := kv
      rw [List.map_cons, Member.emit_name e]
      exact ih.cons_cons _

/-- **A document prints as the old renderer printed it** — for any table `ms`
the old renderer was given, and the table `ms'` the new one is given, when
they hold the same rows, the names are distinct and `ms'` lists them sorted. -/
theorem printD_document {ms ms' : List Member} (hp : ∀ m, m ∈ ms ↔ m ∈ ms')
    (hnd : (ms.map Member.name).Nodup) (hs : Sorted (ms'.map Member.name)) :
    printD (legacyDocument ms) = (document ms').printD := by
  refine printD_mkObj ?_ ?_ ?_
  · rw [keys_legacy]; exact hnd.sublist (keys_sublist ms)
  · simp only [canonical, Bool.and_eq_true]
    exact ⟨Rfc8259.JsonValue.namesSorted_of_pairwise (document_sorted hs), canonicalMembers_emit ms'⟩
  · intro x
    rw [Rfc8259.JsonValue.toLeanMembers_eq_map]
    simp only [List.mem_filterMap, List.mem_map, legacyEmit_eq, Option.map_eq_some_iff, hp]
    constructor
    · rintro ⟨m, hm, kv, he, rfl⟩; exact ⟨kv, ⟨m, hm, he⟩, rfl⟩
    · rintro ⟨kv, ⟨m, hm, he⟩, rfl⟩; exact ⟨m, hm, kv, he, rfl⟩

/-- **The tree a framework route serves lists the old document's members**, in
order: `toLean` of the new document and `Json.mkObj` of the old emissions
are trees with one member listing. -/
theorem served_document {ms ms' : List Member} (hp : ∀ m, m ∈ ms ↔ m ∈ ms')
    (hnd : (ms.map Member.name).Nodup) (hs : Sorted (ms'.map Member.name)) :
    ∃ t t', toLean (document ms') = .obj t ∧ legacyDocument ms = .obj t' ∧ t.toList = t'.toList := by
  have hsorted : Rfc8259.JsonValue.namesSorted
      ((ms'.filterMap Member.emit).map (·.1)) = true :=
    Rfc8259.JsonValue.namesSorted_of_pairwise (document_sorted hs)
  obtain ⟨t, ht, hl⟩ := Rfc8259.JsonValue.toList_toLean_obj hsorted
  refine ⟨t, _, ht, Rfc8259.mkObj_eq_obj _, ?_⟩
  rw [hl]
  refine (Rfc8259.toList_ofList_of_mem_iff ?_ ?_ ?_).symm
  · rw [keys_legacy]; exact hnd.sublist (keys_sublist ms)
  · rw [Rfc8259.JsonValue.toLeanMembers_keys]; exact document_sorted hs
  · intro x
    rw [Rfc8259.JsonValue.toLeanMembers_eq_map]
    simp only [List.mem_filterMap, List.mem_map, legacyEmit_eq, Option.map_eq_some_iff, hp]
    constructor
    · rintro ⟨m, hm, kv, he, rfl⟩; exact ⟨kv, ⟨m, hm, he⟩, rfl⟩
    · rintro ⟨kv, ⟨m, hm, he⟩, rfl⟩; exact ⟨m, hm, kv, he, rfl⟩

end Metadata

namespace AsMetadata
open Oauth.Metadata Oauth.LeanJsonBytes.Metadata

/-- `AsMetadata.members` as it stood until 2026-11-11, verbatim: the same rows,
in the order the RFC lists them (its URL members written as their strings
since the record holds identifiers, 2026-11-21). -/
def legacyMembers (md : AsMetadata) : List Member :=
  [ .str "issuer" md.issuer.toString
  , .str "authorization_endpoint" md.authorizationEndpoint.toString
  , .str "token_endpoint" md.tokenEndpoint.toString
  , .opt "jwks_uri" (md.jwksUri.map (·.toString))
  , .opt "registration_endpoint" (md.registrationEndpoint.map (·.toString))
  , .strs "scopes_supported" md.scopesSupported
  , .strs "response_types_supported" md.responseTypes
  -- RFC 7009's rows, added to both tables: absent
  -- or empty they publish nothing, so every document served before them is
  -- unchanged, and with them the bytes are still `Lean.Json`'s.
  , .opt "revocation_endpoint" (md.revocationEndpoint.map (·.toString))
  , .strs "revocation_endpoint_auth_methods_supported" md.revocationAuthMethods
  , .strs "revocation_endpoint_auth_signing_alg_values_supported" md.revocationAuthSigningAlgs
  , .strs "grant_types_supported" md.grantTypes
  , .strs "code_challenge_methods_supported" md.codeChallengeMethods
  , .strs "token_endpoint_auth_methods_supported" md.tokenEndpointAuthMethods
  , .strs "token_endpoint_auth_signing_alg_values_supported" md.tokenEndpointAuthSigningAlgs
  , .strs "authorization_details_types_supported" md.authorizationDetailsTypes
  -- RFC 9449 §5.1's row, added to both tables as
  -- RFC 7009's were: empty it publishes nothing, so every document served
  -- before it is unchanged.
  , .strs "dpop_signing_alg_values_supported" (md.dpopSigningAlgs.map Jose.Alg.wire)
  , .flag "authorization_response_iss_parameter_supported" md.issParameterSupported
  , .flag "client_id_metadata_document_supported" md.clientIdMetadataDocumentSupported
  , .opt "introspection_endpoint" (md.introspectionEndpoint.map (·.toString))
  , .strs "introspection_endpoint_auth_methods_supported" md.introspectionAuthMethods
  , .strs "introspection_signing_alg_values_supported" md.introspectionSigningAlgs ]

/-- The old renderer: `AsMetadata.toJson` until 2026-11-11. -/
def legacyToJson (md : AsMetadata) : Json := legacyDocument (legacyMembers md)

private theorem rows (md : AsMetadata) : ∀ m, m ∈ (legacyMembers md) ↔ m ∈ md.members := by
  intro m
  simp only [legacyMembers, AsMetadata.members, List.mem_cons, List.not_mem_nil, or_false]
  grind

private theorem names_nodup (md : AsMetadata) : ((legacyMembers md).map Member.name).Nodup := by
  simp only [legacyMembers, List.map_cons, List.map_nil, Member.name]; decide

/-- The served member list of a record with no extension members is its table,
unchanged — the hypothesis `render_eq_legacy` names. -/
theorem merged_eq_members (md : AsMetadata) (h : md.extra.members = []) :
    md.merged = md.members := by
  rw [AsMetadata.merged, Metadata.Extra.append, h, List.append_nil]

/-- **The authorization server's metadata document is the bytes it served
before**, for every record that adds no extension member (`extra`'s default).
With an extension member the legacy renderer has nothing to compare against —
it never wrote one — which is why the hypothesis is there rather than a
weaker statement. -/
theorem render_eq_legacy (md : AsMetadata) (h : md.extra.members = []) :
    md.render = printD (legacyToJson md) := by
  have hm := merged_eq_members md h
  simp only [AsMetadata.render, AsMetadata.toJson, hm]
  exact (printD_document (rows md) (names_nodup md)
    (by rw [AsMetadata.members_names]; exact AsMetadata.names_sorted)).symm

/-- **…and the tree its route serves lists the old document's members, in
order** — what `Lean.Json.compress` walks. -/
theorem served_eq_legacy (md : AsMetadata) (h : md.extra.members = []) :
    ∃ t t', toLean md.toJson = .obj t ∧ (legacyToJson md) = .obj t' ∧ t.toList = t'.toList := by
  have hm := merged_eq_members md h
  simp only [AsMetadata.toJson, hm]
  exact served_document (rows md) (names_nodup md)
    (by rw [AsMetadata.members_names]; exact AsMetadata.names_sorted)

end AsMetadata

namespace ResourceMetadata
open Oauth.Metadata Oauth.LeanJsonBytes.Metadata

/-- `ResourceMetadata.members` as it stood until 2026-11-11, verbatim. -/
def legacyMembers (md : ResourceMetadata) : List Member :=
  [ .str "resource" md.resource.toString
  , .opt "resource_name" md.resourceName
  , .strs "authorization_servers" md.authorizationServers.toStrings
  , .strs "bearer_methods_supported" md.bearerMethods
  , .strs "authorization_details_types_supported" md.authorizationDetailsTypes
  , .strs "scopes_supported" md.scopesSupported ]

/-- The old renderer: `ResourceMetadata.toJson` until 2026-11-11. -/
def legacyToJson (md : ResourceMetadata) : Json := legacyDocument (legacyMembers md)

private theorem rows (md : ResourceMetadata) : ∀ m, m ∈ (legacyMembers md) ↔ m ∈ md.members := by
  intro m
  simp only [legacyMembers, ResourceMetadata.members, List.mem_cons, List.not_mem_nil, or_false]
  grind

private theorem names_nodup (md : ResourceMetadata) : ((legacyMembers md).map Member.name).Nodup := by
  simp only [legacyMembers, List.map_cons, List.map_nil, Member.name]; decide

/-- The served member list of a record with no extension members is its table. -/
theorem merged_eq_members (md : ResourceMetadata) (h : md.extra.members = []) :
    md.merged = md.members := by
  rw [ResourceMetadata.merged, Metadata.Extra.append, h, List.append_nil]

/-- **A resource server's metadata document is the bytes it served before**,
for every record that adds no extension member (`extra`'s default). -/
theorem render_eq_legacy (md : ResourceMetadata) (h : md.extra.members = []) :
    md.render = printD (legacyToJson md) := by
  have hm := merged_eq_members md h
  simp only [ResourceMetadata.render, ResourceMetadata.toJson, hm]
  exact (printD_document (rows md) (names_nodup md)
    (by rw [ResourceMetadata.members_names]; exact ResourceMetadata.names_sorted)).symm

/-- **…and the tree its route serves lists the old document's members, in order.** -/
theorem served_eq_legacy (md : ResourceMetadata) (h : md.extra.members = []) :
    ∃ t t', toLean md.toJson = .obj t ∧ (legacyToJson md) = .obj t' ∧ t.toList = t'.toList := by
  have hm := merged_eq_members md h
  simp only [ResourceMetadata.toJson, hm]
  exact served_document (rows md) (names_nodup md)
    (by rw [ResourceMetadata.members_names]; exact ResourceMetadata.names_sorted)

end ResourceMetadata

end Oauth.LeanJsonBytes
