-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc8414
import Jose.Json
public meta import KernelDecide
-- Private: `ResourceMetadata.names_sorted` has the kernel compare names.
import all Init.Data.Ord.String
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# RFC 9728 — OAuth 2.0 Protected Resource Metadata

A resource server's self-description at
`<origin>/.well-known/oauth-protected-resource<path>`: its resource identifier,
which authorization servers issue tokens for it, and (RFC 9396) which
`authorization_details` types it understands. MCP (2026-07-28) makes it a MUST
for an MCP server and the client's starting point for discovering the AS.

## The one security rule

§3.3: the `resource` value MUST be identical to the resource identifier the
client inserted the well-known suffix into. Without it, an attacker serving a
metadata document can name a *different* resource — and so a different
audience — than the one the client is about to send its token to. Checked by
`Oauth.bindToExpected`, the same function RFC 8414, OIDC Discovery and RFC 9207
go through; `parseResourceMetadata_resource` is the theorem.

## What is published, stated

As RFC 8414's document: the table of members through
`Oauth.Metadata.document`, so §3.2's "Parameters with zero values MUST be
omitted" holds by construction; `resourceMetadataSpec` states it over the
served object. `resource_name` (§2, RECOMMENDED) is published when the record
has one.

## Every identifier is an identifier, not a string

§1.2 defines the resource identifier as "a URL that uses the https scheme and
has no fragment component", and §2 defines each `authorization_servers` entry
as "an OAuth authorization server issuer identifier, as defined in
[RFC8414]". Until 2026-11-22 both were `String`s: a document served for
`https://rs.example/mcp` could say `"resource":"http://evil.example/mcp"` — and
the record's `resource` is what a caller turns into the audience
(`Oauth.Audience.ofResource`) — or name
`"authorization_servers":["http://evil.example"]`, and the MCP client would
re-parse that entry at use. This is the same defect a differential comparison
found in RFC 8414's reader, one document over.

`resource` is now an `Oauth.ResourceIndicator` (RFC 8707 §2 / §1.2:
`HttpsIdentifier`, no fragment, `https` or loopback `http`, a query allowed —
the decision in `Oauth.Identifier`) and `authorization_servers` an
`Oauth.AuthorizationServers` — one or more `Oauth.Issuer`s, the empty list
having no inhabitant (2026-11-28). The reader refuses a member that is not one
(`MetadataError.notIdentifier`, naming the member and why), so an `http://`
resource — or an issuer with a query — **has no inhabitant** in what
`parseResourceMetadata` returns. `parseResourceMetadata` takes the expected
resource as a `ResourceIndicator` too, and `parseResourceMetadata_resource`
is an equation of identifiers (`HttpsIdentifier.toString_injective`).
`identifiersSpec`'s counter is the `String` reader this replaced, rejected on
a document whose `resource` is plaintext to another host (kernel-decided).

The rule is correctness, not a strengthening: a document that names a
non-identifier resource or authorization server does not conform to §1.2 or
§2, and a client that refuses it refuses only a server that does not. The
loopback `http` arm is declared in `Oauth.Identifier`.

## Stricter than the RFC

`authorization_servers` is OPTIONAL in §2. A document without one tells a
client nothing it can act on, and MCP requires it, so the reader refuses it
(`ResourceMetadata.ofLookup_servers` states the member every accepted document
has). The one refusal of a conforming RS this reader makes, declared here;
MCP's "MUST include the `authorization_servers` field containing at least one
authorization server" is the reason. The record's field is an
`AuthorizationServers`, so the empty list has no inhabitant *in* the document
the reader returns; `authorizationServersSpec` is that refusal with teeth. The
same type is what a publisher hands `Oauth.ResourceServer.Endpoint.metadata`,
so no server built on this tree can publish the document the reader refuses.

## What it ignores

§3.2: "any metadata parameters that are not understood MUST be ignored", and
§2.2 lets a consumer ignore `signed_metadata`. The reader sees the document
through `Oauth.Metadata.Lookup` and reads exactly the parameters the renderer
writes (`ResourceMetadata.ofLookup_readsOnly`), so any other parameter,
`signed_metadata` included, changes nothing (`parseResourceMetadata_ignores`;
`resourceReaderToleranceSpec`, counter the strict reader).
-/

namespace Oauth

open Jose (JsonValue)

/-- The base document's member names, in wire order — **the names an
extension's members must not be** (`Oauth.Metadata.Extra.fresh`). Defined
before the record because the record's extension slot is indexed by it. §2's
`jwks_uri`, `resource_documentation`, `resource_policy_uri`, `resource_tos_uri`,
`resource_signing_alg_values_supported`, the mTLS and DPoP members and
`signed_metadata` are never published (`ResourceMetadata.toJson_unnamed`). -/
def ResourceMetadata.names : List String :=
  [ "authorization_details_types_supported", "authorization_servers", "bearer_methods_supported"
  , "resource", "resource_name", "scopes_supported" ]

/-- **The authorization servers a protected resource names** (RFC 9728 §2
`authorization_servers`), **at least one**: the list as a type whose only
constructor names an issuer. MCP (2026-07-28, "Authorization Server Location")
requires the document to "include the `authorization_servers` field containing
at least one authorization server", and a document naming none tells a client
nothing it can act on. `ofIssuer` is the only constructor and a list enters the
type through `ofList?`, which refuses the empty one, so **the empty list has no
inhabitant here** — where the record, the reader and every publisher all say
the same thing (2026-11-28).

Until 2026-11-22 the record held a `List Oauth.Issuer`: the reader refused `[]`
at its own arm and the publisher (`Oauth.ResourceServer.Endpoint.metadata`)
took a defaulted `≠ []` proof argument, so the rule lived at two call sites a
caller had to remember — and a third party building a `ResourceMetadata` by
hand could still publish the empty member. This is the same move as the
identifiers a month earlier: the defect's value is not ruled out by a theorem,
it has no inhabitant.

The order is §2's array order: `toList` is the wire order, and `head` is the
first — the one RFC 9728 §7.6 leaves a client to choose among several. -/
inductive AuthorizationServers where
  /-- One issuer, and the rest if the document named more. -/
  | ofIssuer (issuer : Issuer) (rest : List Issuer)
  deriving Repr, DecidableEq

namespace AuthorizationServers

/-- The issuers, in wire order. -/
def toList : AuthorizationServers → List Issuer
  | .ofIssuer i rest => i :: rest

/-- The list a document's member carried, when it names at least one server.
`[]` is `none` — **the reader's one way in**, so MCP's "at least one" is a
refusal at the single place a list can enter the type. -/
def ofList? : List Issuer → Option AuthorizationServers
  | [] => none
  | i :: rest => some (.ofIssuer i rest)

/-- A resource naming exactly one authorization server — the shape every
deployment in this tree has. -/
def singleton (i : Issuer) : AuthorizationServers := .ofIssuer i []

/-- The first issuer — the one a client that picks one picks (RFC 9728 §7.6). -/
def head : AuthorizationServers → Issuer
  | .ofIssuer i _ => i

/-- **No value of this type names no server** — MCP's "at least one", held by
the type rather than by a proof a caller passes. -/
theorem toList_ne_nil (s : AuthorizationServers) : s.toList ≠ [] := by
  cases s; simp [toList]

/-- The issuer a client picks is one the document named. -/
theorem head_mem (s : AuthorizationServers) : s.head ∈ s.toList := by
  cases s; simp [head, toList]

/-- Reading a list gives the value back. -/
theorem ofList?_toList (s : AuthorizationServers) : ofList? s.toList = some s := by
  cases s; rfl

/-- …and only the empty list is refused. -/
theorem ofList?_eq_none_iff (l : List Issuer) : ofList? l = none ↔ l = [] := by
  cases l <;> simp [ofList?]

/-- What an accepted `ofList?` read: its list is exactly the one it was given.
The reader's bridge from the wire list to the type. -/
theorem ofList?_some_toList {l : List Issuer} {s : AuthorizationServers}
    (h : ofList? l = some s) : s.toList = l := by
  cases l with
  | nil => simp [ofList?] at h
  | cons i rest => simp [ofList?] at h; cases h; rfl

/-- The member's value: each issuer's canonical string. -/
def toStrings (s : AuthorizationServers) : List String := s.toList.map Issuer.toString

/-- A published member is a non-empty array of strings. -/
theorem toStrings_ne_nil (s : AuthorizationServers) : s.toStrings ≠ [] := by
  cases s; simp [toStrings, toList]

end AuthorizationServers

/-- The subset of RFC 9728 §2 metadata this tree reads and writes. -/
structure ResourceMetadata where
  /-- The protected resource's identifier (§1.2: "a URL that uses the https
  scheme and has no fragment component"), as an `Oauth.ResourceIndicator` — an
  `HttpsIdentifier`, the type RFC 8707 §2 already had. A `String` until
  2026-11-22: every caller received whatever the document said, including
  `http://` to another host. -/
  resource : ResourceIndicator
  /-- §2 `resource_name`: "Human-readable name of the protected resource
  intended for display to the end user. It is RECOMMENDED that protected
  resource metadata include this field." Untagged (§2.1's language-tagged
  variants are not published, and the untagged one is what §2.1 RECOMMENDS
  always be present). -/
  resourceName : Option String
  /-- Issuer identifiers of the authorization servers that issue tokens for it
  (§2: "a list of OAuth authorization server issuer identifiers, as defined in
  [RFC8414]"), an `AuthorizationServers` — one or more `Oauth.Issuer`s, the
  empty list having no inhabitant (MCP's "at least one"). A `List String` until
  2026-11-22, then a `List Issuer`; the non-emptiness was the reader's refusal
  and the publisher's proof until 2026-11-28 made it the type. -/
  authorizationServers : AuthorizationServers
  /-- `bearer_methods_supported`. -/
  bearerMethods : List String
  /-- RFC 9396 `authorization_details_types_supported`. -/
  authorizationDetailsTypes : List String
  /-- §2 `scopes_supported`. MCP 2026-07-28 makes it the client's scope choice
  when the challenge names none. -/
  scopesSupported : List String
  /-- **The members an extension adds to the document** (RFC 6749 §8.2; the
  slot this record offers). `Extra.none`, the
  default, publishes exactly the base's table. `fresh` makes a member that
  redefines a base member (`resource`, `authorization_servers`)
  unrepresentable. -/
  extra : Metadata.Extra ResourceMetadata.names := Metadata.Extra.none ResourceMetadata.names
  deriving Repr, DecidableEq

open Metadata in
/-- **Read the fields from the members, without the identity check.** Every
member is consulted through `get`, by name (`ofLookup_readsOnly`): `resource`
is an identifier (`reqId`), `authorization_servers` an array of issuers
(`reqIssuers`) that must name at least one, which is `AuthorizationServers.ofList?`
— so an absent or empty member is `missingField`, the one refusal of a
conforming RS this reader makes (declared in the module docstring). -/
def ResourceMetadata.ofLookup (get : Lookup) : Except MetadataError ResourceMetadata := do
  let resource ← reqId get "resource"
  let resourceName ← optStr get "resource_name"
  let servers ← reqIssuers get "authorization_servers"
  let authorizationServers ← match AuthorizationServers.ofList? servers with
    | none => throw (.missingField "authorization_servers")
    | some s => pure s
  let bearerMethods ← optArr get "bearer_methods_supported"
  let authorizationDetailsTypes ← optArr get "authorization_details_types_supported"
  let scopesSupported ← optArr get "scopes_supported"
  return { resource, resourceName, authorizationServers, bearerMethods, authorizationDetailsTypes
         , scopesSupported }

/-- **The reader this change replaced**, as of 2026-11-26: every member read
through `get` by name, a document repeating a name resolved **first-wins**
(`Jose.lookup_obj_cons`). The counter of `resourceReaderDuplicateSpec`. -/
def ResourceMetadata.acceptsFirstWins (f : List (String × JsonValue)) :
    Except MetadataError ResourceMetadata :=
  ResourceMetadata.ofLookup (Metadata.Lookup.ofFields f)

/-- **The members of a document, read — unless they name a member twice** —
the rule `Oauth.AsMetadata.parseObject` applies, through the same one gate
(`Oauth.Metadata.distinctMembers`; module docstring of `Oauth.Rfc8414`, "A
document that names a member twice is refused"). -/
def ResourceMetadata.parseObject (f : List (String × JsonValue)) :
    Except MetadataError ResourceMetadata :=
  match Metadata.distinctMembers f with
  | .error n => .error (.duplicateMember n)
  | .ok f => ResourceMetadata.ofLookup (Metadata.Lookup.ofFields f)

/-- **A document whose members name a member twice is refused, naming it.** -/
theorem ResourceMetadata.parseObject_repeated {f : List (String × JsonValue)} {n : String}
    (h : Metadata.repeatedMember? f = some n) :
    ResourceMetadata.parseObject f = .error (.duplicateMember n) := by
  unfold ResourceMetadata.parseObject Metadata.distinctMembers
  rw [h]

/-- **Every accepted document names each member once.** -/
theorem ResourceMetadata.parseObject_ok_nodup {f : List (String × JsonValue)} {md : ResourceMetadata}
    (h : ResourceMetadata.parseObject f = .ok md) : (f.map (·.1)).Nodup := by
  unfold ResourceMetadata.parseObject at h
  cases hd : Metadata.distinctMembers f with
  | error n => rw [hd] at h; cases h
  | ok g =>
    obtain ⟨-, hnone⟩ := Metadata.distinctMembers_ok hd
    exact (Metadata.repeatedMember?_none_iff f).mp hnone

/-- **The rule, exactly**: accepted iff the members name each member once and
the first-wins reader accepts them, with the same record — so the rule only
ever refuses a document. -/
theorem ResourceMetadata.parseObject_iff {f : List (String × JsonValue)} {md : ResourceMetadata} :
    ResourceMetadata.parseObject f = .ok md ↔
      Metadata.repeatedMember? f = none ∧ ResourceMetadata.acceptsFirstWins f = .ok md := by
  unfold ResourceMetadata.parseObject ResourceMetadata.acceptsFirstWins
  cases hd : Metadata.distinctMembers f with
  | error n =>
    have hr := Metadata.distinctMembers_error hd
    simp [hr]
  | ok g =>
    obtain ⟨hg, hnone⟩ := Metadata.distinctMembers_ok hd
    cases hg
    simp [hnone]

/-- Read the fields, without the identity check; a document that names a
member twice is refused (`parseObject`). -/
@[no_expose] def ResourceMetadata.parseFields (body : String) : Except MetadataError ResourceMetadata :=
  match Jose.Json.parse body with
  | some (.obj f) => ResourceMetadata.parseObject f
  | _ => .error .badJson

/-- **A body whose document repeats a member is refused**, naming it. -/
theorem ResourceMetadata.parseFields_repeated {body : String} {f : List (String × JsonValue)}
    {n : String} (hb : Jose.Json.parse body = some (.obj f))
    (h : Metadata.repeatedMember? f = some n) :
    ResourceMetadata.parseFields body = .error (.duplicateMember n) := by
  unfold ResourceMetadata.parseFields
  rw [hb]
  exact ResourceMetadata.parseObject_repeated h

/-- **Read a protected-resource metadata document fetched for
`expectedResource`** (an identifier: a caller cannot ask for a document bound
to `http://evil.example`, because there is no such `ResourceIndicator`). -/
def parseResourceMetadata (expectedResource : ResourceIndicator) (body : String) :
    Except MetadataError ResourceMetadata := do
  let md ← ResourceMetadata.parseFields body
  (bindToExpected (·.resource.toString) expectedResource.toString md).mapError .identifierMismatch

/-- **RFC 9728 §3.3, as a theorem** — an equation of identifiers, not strings:
a matching document names the resource it was fetched for. -/
theorem parseResourceMetadata_resource {expected : ResourceIndicator} {body : String}
    {md : ResourceMetadata}
    (h : parseResourceMetadata expected body = .ok md) : md.resource = expected := by
  unfold parseResourceMetadata at h
  cases hf : ResourceMetadata.parseFields body with
  | error e => simp [hf, bind, Except.bind] at h
  | ok md₀ =>
    simp only [hf, bind, Except.bind] at h
    cases hb : bindToExpected (·.resource.toString) expected.toString md₀ with
    | error e => simp [hb, Except.mapError] at h
    | ok md₁ =>
      simp only [hb, Except.mapError] at h
      cases h
      obtain ⟨rfl, hstr⟩ := bindToExpected_ok hb
      exact HttpsIdentifier.toString_injective hstr

/-- **A document that names a member twice is refused before anything is read
from it** — the §3.3 identity comparison included. -/
theorem parseResourceMetadata_repeated {expected : ResourceIndicator} {body : String}
    {f : List (String × JsonValue)} {n : String}
    (hb : Jose.Json.parse body = some (.obj f)) (h : Metadata.repeatedMember? f = some n) :
    parseResourceMetadata expected body = .error (.duplicateMember n) := by
  unfold parseResourceMetadata
  rw [ResourceMetadata.parseFields_repeated hb h]
  rfl

/-- **No accepted protected-resource document names a member twice.** -/
theorem parseResourceMetadata_noRepeatedMember {expected : ResourceIndicator} {body : String}
    {md : ResourceMetadata} (h : parseResourceMetadata expected body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧ (f.map (·.1)).Nodup := by
  unfold parseResourceMetadata at h
  cases hf : ResourceMetadata.parseFields body with
  | error e => simp [hf, bind, Except.bind] at h
  | ok md₀ =>
    simp only [hf, bind, Except.bind] at h
    have hm : md = md₀ := by
      cases hb : bindToExpected (·.resource.toString) expected.toString md₀ with
      | error e => simp [hb, Except.mapError] at h
      | ok md₁ =>
        simp only [hb, Except.mapError] at h
        cases h; exact (bindToExpected_ok hb).1
    subst hm
    unfold ResourceMetadata.parseFields at hf
    split at hf
    · rename_i f hp
      exact ⟨f, hp, ResourceMetadata.parseObject_ok_nodup hf⟩
    · cases hf

/-- **The resource read is the document's `resource` member**, a JSON string
that is the identifier's. -/
theorem ResourceMetadata.ofLookup_resource {get : Metadata.Lookup} {md : ResourceMetadata}
    (h : ResourceMetadata.ofLookup get = .ok md) : get "resource" = some (.str md.resource.toString) := by
  unfold ResourceMetadata.ofLookup at h
  cases hi : Metadata.reqId get "resource" with
  | error e => simp [hi, bind, Except.bind] at h
  | ok i =>
    simp only [hi, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals (cases h; try exact Metadata.reqId_ok hi)

/-- **The authorization servers read are the document's
`authorization_servers` member**, an array of the issuers' strings, in order —
so no entry of a reader's list is one the document did not write as an issuer
identifier (`Metadata.reqIssuers_ok`). -/
theorem ResourceMetadata.ofLookup_authorizationServers {get : Metadata.Lookup} {md : ResourceMetadata}
    (h : ResourceMetadata.ofLookup get = .ok md) :
    get "authorization_servers" = some (.arr (md.authorizationServers.toStrings.map JsonValue.str)) := by
  unfold ResourceMetadata.ofLookup at h
  cases h1 : Metadata.reqId get "resource" with
  | error => simp [h1, bind, Except.bind] at h
  | ok r =>
  cases h2 : Metadata.optStr get "resource_name" with
  | error => simp [h1, h2, bind, Except.bind] at h
  | ok n =>
  cases h3 : Metadata.reqIssuers get "authorization_servers" with
  | error => simp [h1, h2, h3, bind, Except.bind] at h
  | ok servers =>
  cases h4 : AuthorizationServers.ofList? servers with
  | none => simp [h1, h2, h3, h4, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some s =>
    cases h5 : Metadata.optArr get "bearer_methods_supported" <;>
    cases h6 : Metadata.optArr get "authorization_details_types_supported" <;>
    cases h7 : Metadata.optArr get "scopes_supported" <;>
    simp [h1, h2, h3, h4, h5, h6, h7, bind, Except.bind, pure, Except.pure] at h
    subst h
    have hne : servers ≠ [] := by
      intro hs; rw [hs] at h4; cases h4
    rw [Metadata.reqIssuers_ok h3 hne]
    change some (JsonValue.arr (servers.map fun i => JsonValue.str i.toString))
      = some (JsonValue.arr ((s.toList.map Issuer.toString).map JsonValue.str))
    rw [AuthorizationServers.ofList?_some_toList h4]
    simp [List.map_map, Function.comp_def]

/-- **What an accepted document's resource comparison was made on**: the
`resource` member of the object `Jose.Json.parse` read from the body, a JSON
string whose value is the expected resource. In terms of the body's
characters (RFC 9728 §6): `Oauth.Metadata.parseResourceMetadata_resource_denotes`,
in `Oauth.All`. -/
theorem parseResourceMetadata_resourceMember {expected : ResourceIndicator} {body : String}
    {md : ResourceMetadata}
    (h : parseResourceMetadata expected body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧
      Metadata.Lookup.ofFields f "resource" = some (.str expected.toString) := by
  have he := parseResourceMetadata_resource h
  unfold parseResourceMetadata at h
  cases hf : ResourceMetadata.parseFields body with
  | error e => simp [hf, bind, Except.bind] at h
  | ok md₀ =>
    simp only [hf, bind, Except.bind] at h
    have hm : md = md₀ := by
      cases hb : bindToExpected (·.resource.toString) expected.toString md₀ with
      | error e => simp [hb, Except.mapError] at h
      | ok md₁ =>
        simp only [hb, Except.mapError] at h
        cases h; exact (bindToExpected_ok hb).1
    subst hm
    unfold ResourceMetadata.parseFields at hf
    split at hf
    · rename_i f hp
      exact ⟨f, hp, he ▸ ResourceMetadata.ofLookup_resource (ResourceMetadata.parseObject_iff.mp hf).2⟩
    · cases hf

/-- **The reader sees the body only through `Jose.Json.parse`.** -/
theorem parseResourceMetadata_congr {expected : ResourceIndicator} {body body' : String}
    (h : Jose.Json.parse body = Jose.Json.parse body') :
    parseResourceMetadata expected body = parseResourceMetadata expected body' := by
  simp only [parseResourceMetadata, ResourceMetadata.parseFields, h]

/-! ## Publishing

As RFC 8414's document (`Oauth.AsMetadata.members`): the table of members,
and `Oauth.Metadata.document` to turn it into the object — so §3.2's
"Parameters with zero values MUST be omitted" is the kind `strs`. -/

open Metadata

/-- **The document's members**: the RFC 9728 §2 members this tree publishes. -/
def ResourceMetadata.members (md : ResourceMetadata) : List Member :=
  [ .strs "authorization_details_types_supported" md.authorizationDetailsTypes
  , .strs "authorization_servers" md.authorizationServers.toStrings
  , .strs "bearer_methods_supported" md.bearerMethods
  , .str "resource" md.resource.toString
  , .opt "resource_name" md.resourceName
  , .strs "scopes_supported" md.scopesSupported ]

theorem ResourceMetadata.members_names (md : ResourceMetadata) :
    md.members.map Member.name = ResourceMetadata.names := rfl

theorem ResourceMetadata.names_nodup : ResourceMetadata.names.Nodup := by decide

/-- **The table is in wire order** — sorted by name, the order the document
was served in while it was a `Lean.Json.mkObj` (until 2026-11-11). -/
theorem ResourceMetadata.names_sorted : Sorted ResourceMetadata.names := by kernel_decide

/-- **The document's member list**: the base's table, then the extension's. -/
def ResourceMetadata.merged (md : ResourceMetadata) : List Member := md.extra.append md.members

/-- **The document a resource server publishes.** -/
def ResourceMetadata.toJson (md : ResourceMetadata) : JsonValue := document md.merged

/-- **What a client reading the document finds, for every record and key.** -/
theorem ResourceMetadata.toJson_faithful :
    Faithful ResourceMetadata.merged ResourceMetadata.toJson := fun md k =>
  document_faithful md.merged k

/-- **RFC 9728 §3.2**: no parameter of the published document is an empty array. -/
theorem ResourceMetadata.toJson_omitsEmpty (md : ResourceMetadata) : OmitsEmpty md.toJson :=
  ResourceMetadata.toJson_faithful.omitsEmpty md

private theorem members_names_sub (md : ResourceMetadata) :
    ∀ m ∈ md.members, m.name ∈ ResourceMetadata.names := by
  intro m hm
  rw [← ResourceMetadata.members_names md]
  exact List.mem_map_of_mem hm

/-- **A row of the base's table is found with its emission — whatever the
extension adds.** -/
theorem ResourceMetadata.toJson_member (md : ResourceMetadata) {m : Member}
    (hm : m ∈ md.members) : md.toJson.lookup m.name = m.emit.map Prod.snd := by
  rw [ResourceMetadata.toJson_faithful md]
  exact md.extra.published_base (by rw [ResourceMetadata.members_names]; exact ResourceMetadata.names_nodup)
    (members_names_sub md) hm

/-- An extension's own parameter is published as its emission. -/
theorem ResourceMetadata.toJson_extra (md : ResourceMetadata) {m : Member}
    (hm : m ∈ md.extra.members) : md.toJson.lookup m.name = m.emit.map Prod.snd := by
  rw [ResourceMetadata.toJson_faithful md]
  exact md.extra.published_extra (by rw [ResourceMetadata.members_names]; exact ResourceMetadata.names_nodup)
    (members_names_sub md) hm

/-- **Every name the document can carry**: the base's, then the extension's. -/
def ResourceMetadata.allNames (md : ResourceMetadata) : List String :=
  ResourceMetadata.names ++ md.extra.members.map Member.name

/-- **Nothing outside the base's table and the extension's is published.** -/
theorem ResourceMetadata.toJson_unnamed (md : ResourceMetadata) {k : String}
    (h : k ∉ md.allNames) : md.toJson.lookup k = none := by
  rw [ResourceMetadata.toJson_faithful md]
  refine md.extra.published_none (ms := md.members) ?_ ?_
  · rw [ResourceMetadata.members_names]
    exact fun hk => h (List.mem_append_left _ hk)
  · intro he
    exact h (List.mem_append_right _ he)

/-- **§2's REQUIRED `resource` is always published**, as the record's. -/
theorem ResourceMetadata.toJson_resource (md : ResourceMetadata) :
    md.toJson.lookup "resource" = some (.str md.resource.toString) :=
  md.toJson_member (m := .str "resource" md.resource.toString) (by simp [ResourceMetadata.members])

/-- An array parameter is published exactly when non-empty, with its values. -/
theorem ResourceMetadata.toJson_strs (md : ResourceMetadata) {n : String} {l : List String}
    (hm : Member.strs n l ∈ md.members) :
    md.toJson.lookup n = if l = [] then none else some (strArray l) := by
  have := md.toJson_member hm
  rw [Member.emit_strs] at this
  simp only [Member.name] at this
  rw [this]; split <;> rfl

/-- `resource_name` is published exactly when the record has one. -/
theorem ResourceMetadata.toJson_resourceName (md : ResourceMetadata) :
    md.toJson.lookup "resource_name" = md.resourceName.map JsonValue.str := by
  have := md.toJson_member (m := .opt "resource_name" md.resourceName) (by simp [ResourceMetadata.members])
  rw [Member.emit_opt] at this
  simp only [Member.name] at this
  rw [this]; cases md.resourceName <;> rfl

/-- Its serialisation, through `formality-parse`'s total printer — members in
the table's (sorted) order, the bytes `Lean.Json`'s printer wrote
(`Oauth.LeanJsonBytes`). -/
def ResourceMetadata.render (md : ResourceMetadata) : String := md.toJson.printD

/-! ### The regression this replaced

The renderer as it stood until 2026-11-07, the `Spec`'s counter: three of its
four array members written whatever their length. A resource server
enforcing no RAR type published `"authorization_details_types_supported":[]`
(RFC 9728 §2 allows such members to be omitted). -/

/-- The renderer that writes array parameters whether or not they are empty. -/
def ResourceMetadata.toJsonWritingEmpty (md : ResourceMetadata) : JsonValue :=
  .obj <| (
    [ ("resource", .str md.resource.toString)
    , ("authorization_servers", strArray md.authorizationServers.toStrings)
    , ("bearer_methods_supported", strArray md.bearerMethods)
    , ("authorization_details_types_supported", strArray md.authorizationDetailsTypes) ]
      : List (String × JsonValue))
    ++ (if md.scopesSupported.isEmpty then [] else [("scopes_supported", strArray md.scopesSupported)])

/-- A resource server enforcing no RAR type — the live seats document's shape. -/
def sampleResourceWithoutRar : ResourceMetadata :=
  { resource := .ofLiteral "https://rs.example/mcp", resourceName := none
  , authorizationServers := .singleton (.ofLiteral "https://as.example"), bearerMethods := ["header"]
  , authorizationDetailsTypes := [], scopesSupported := ["notes:read"] }

/-- **The published document says exactly what the record says, under §3.2 —
with teeth.** The counter is the renderer this replaced. -/
def resourceMetadataSpec : Formality.Spec (ResourceMetadata → JsonValue) where
  prop := Faithful ResourceMetadata.merged
  impl := ResourceMetadata.toJson
  satisfies := ResourceMetadata.toJson_faithful
  counter := ResourceMetadata.toJsonWritingEmpty
  rejects := by
    intro h
    have hc := h sampleResourceWithoutRar "authorization_details_types_supported"
    have hx : sampleResourceWithoutRar.extra = Metadata.Extra.none ResourceMetadata.names := rfl
    have hp : published sampleResourceWithoutRar.merged "authorization_details_types_supported" = none := by
      rw [ResourceMetadata.merged, hx, Metadata.Extra.append_none]
      rfl
    rw [hp] at hc
    -- The counter writes the member, as `[]`.
    have hw : (ResourceMetadata.toJsonWritingEmpty sampleResourceWithoutRar).lookup
        "authorization_details_types_supported" = some (.arr []) := by kernel_decide
    rw [hw] at hc
    cases hc


/-! ## What the reader ignores, and what it requires (RFC 9728 §2, §2.2, §3.2) -/

/-- **The reader consults exactly the members the publisher writes**
(`ResourceMetadata.names`) and nothing else. -/
theorem ResourceMetadata.ofLookup_readsOnly : ReadsOnly ResourceMetadata.names ResourceMetadata.ofLookup := by
  intro get get' h
  have e : ∀ n, n ∈ ResourceMetadata.names → get n = get' n := h
  simp (disch := decide) only [ResourceMetadata.ofLookup, Metadata.reqId, Metadata.reqIssuers,
    Metadata.reqStr, Metadata.optStr, Metadata.optArr, e]

/-- **§3.2: "any metadata parameters that are not understood MUST be
ignored"** — added to a document that names each parameter once, such a member
does not change what `parseResourceMetadata` returns, the §3.3 binding
included.

The `hd` premise is what the duplicate rule (2026-11-26) costs this theorem,
exactly as it does `Oauth.parseAsMetadata_ignores`: a parameter is ignored, but
the document it is added to must still name each member once — a second copy of
a name already there is not "an additional parameter"
(`parseResourceMetadata_repeated`). -/
theorem parseResourceMetadata_ignores {expected : ResourceIndicator} {body body' : String}
    {f₁ f₂ : List (String × JsonValue)}
    {k : String} {x : JsonValue} (hk : k ∉ ResourceMetadata.names)
    (hd : ((f₁ ++ (k, x) :: f₂).map (·.1)).Nodup)
    (hb : Jose.Json.parse body = some (.obj (f₁ ++ (k, x) :: f₂)))
    (hb' : Jose.Json.parse body' = some (.obj (f₁ ++ f₂))) :
    parseResourceMetadata expected body = parseResourceMetadata expected body' := by
  have hd' : ((f₁ ++ f₂).map (·.1)).Nodup := by
    refine List.Sublist.nodup ?_ hd
    simp only [List.map_append, List.map_cons]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self k (f₂.map (·.1)))
  have hnone : Metadata.repeatedMember? (f₁ ++ (k, x) :: f₂) = none :=
    (Metadata.repeatedMember?_none_iff _).mpr hd
  have hnone' : Metadata.repeatedMember? (f₁ ++ f₂) = none :=
    (Metadata.repeatedMember?_none_iff _).mpr hd'
  have hf : ResourceMetadata.parseFields body = ResourceMetadata.parseFields body' := by
    simp only [ResourceMetadata.parseFields, hb, hb', ResourceMetadata.parseObject,
      Metadata.distinctMembers, hnone, hnone']
    exact ResourceMetadata.ofLookup_readsOnly.ignores f₁ k x f₂ hk
  simp only [parseResourceMetadata, hf]

/-- **§2.2: `signed_metadata` is not read** — so it is ignored
(`parseResourceMetadata_ignores`), the option §2.2 gives a consumer that does
not support it. -/
theorem ResourceMetadata.signedMetadata_unread : "signed_metadata" ∉ ResourceMetadata.names := by decide

/-- **Every document the reader accepts names at least one authorization
server**: its `authorization_servers` member is a non-empty array of the
issuers' strings. That is the refusal of a conforming RS omitting the OPTIONAL
member (declared in the module docstring: MCP requires it), stated on the
*wire* — so a reader that defaulted a server when the member was absent (the
plausible shortcut: assume the resource's own origin) changes this equation.
The empty record itself has no inhabitant since 2026-11-28
(`AuthorizationServers.toList_ne_nil`); this is that carried to the member. -/
theorem ResourceMetadata.ofLookup_servers {get : Lookup} {md : ResourceMetadata}
    (h : ResourceMetadata.ofLookup get = .ok md) :
    ∃ l : List String, l ≠ [] ∧
      get "authorization_servers" = some (.arr (l.map JsonValue.str)) :=
  ⟨md.authorizationServers.toStrings, md.authorizationServers.toStrings_ne_nil,
    ResourceMetadata.ofLookup_authorizationServers h⟩

/-- **What an accepted document is**: the fields read, and the §3.3 binding. -/
theorem parseResourceMetadata_ok {expected : ResourceIndicator} {body : String} {md : ResourceMetadata}
    (h : parseResourceMetadata expected body = .ok md) :
    ResourceMetadata.parseFields body = .ok md ∧ md.resource = expected := by
  unfold parseResourceMetadata at h
  cases hf : ResourceMetadata.parseFields body with
  | error e => simp [hf, bind, Except.bind] at h
  | ok md₀ =>
    simp only [hf, bind, Except.bind] at h
    cases hb : bindToExpected (·.resource.toString) expected.toString md₀ with
    | error e => simp [hb, Except.mapError] at h
    | ok md₁ =>
      simp only [hb, Except.mapError] at h
      cases h
      obtain ⟨rfl, hstr⟩ := bindToExpected_ok hb
      exact ⟨rfl, HttpsIdentifier.toString_injective hstr⟩

/-- What an accepted body is: a JSON object that names each member once, read
by `ofLookup` — the first-wins reading, unchanged (`parseObject_iff`). -/
theorem ResourceMetadata.parseFields_ok {body : String} {md : ResourceMetadata}
    (h : ResourceMetadata.parseFields body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧
      ResourceMetadata.ofLookup (Metadata.Lookup.ofFields f) = .ok md := by
  unfold ResourceMetadata.parseFields at h
  split at h
  · rename_i f hp
    exact ⟨f, hp, (ResourceMetadata.parseObject_iff.mp h).2⟩
  · cases h

/-- **The authorization servers an accepted document names, over its body**:
the `authorization_servers` member is a **non-empty** array of the readers'
issuers' strings — no entry is a string `Issuer.parse` refuses, because the
reader refused the document first (`identifiersSpec`), and it has an entry
(MCP's "at least one"). -/
theorem parseResourceMetadata_servers {expected : ResourceIndicator} {body : String}
    {md : ResourceMetadata} (h : parseResourceMetadata expected body = .ok md) :
    ∃ f l, Jose.Json.parse body = some (.obj f) ∧ l ≠ [] ∧
      Metadata.Lookup.ofFields f "authorization_servers"
        = some (.arr (l.map JsonValue.str)) := by
  obtain ⟨hf, -⟩ := parseResourceMetadata_ok h
  obtain ⟨f, hp, hl⟩ := ResourceMetadata.parseFields_ok hf
  exact ⟨f, md.authorizationServers.toStrings, hp,
    md.authorizationServers.toStrings_ne_nil,
    ResourceMetadata.ofLookup_authorizationServers hl⟩

/-! ### The identifiers, as a property of the reader (2026-11-22)

`resource` and `authorization_servers` were `String`s: a document fetched for
`https://rs.example/mcp` could name `http://evil.example/mcp` — the value a
caller turns into the audience — and the authorization server entries were
strings the MCP client re-parsed at use. The record's types now carry the
rule; these are the same facts stated of the reader, and `identifiersSpec` is
the `Formality.Spec` whose counter is the `String` reader that was here. -/

/-- A member value that is a resource identifier: a JSON string
`HttpsIdentifier.parse` admits. -/
def IsResourceMember (x : JsonValue) : Prop :=
  ∃ s r, x = .str s ∧ HttpsIdentifier.parse s = .ok r

/-- **The property, over readers**: whatever it accepts has an identifier for
`resource`, and — when present — an array of issuer identifiers for
`authorization_servers`. -/
def IdentifiersRead (accepts : Lookup → Bool) : Prop :=
  ∀ get, accepts get = true →
    (∀ x, get "resource" = some x → IsResourceMember x) ∧
      (∀ x : JsonValue, get "authorization_servers" = some x →
        ∃ is : List Issuer, x = .arr (is.map fun i => .str i.toString))

theorem ResourceMetadata.ofLookup_identifiers :
    IdentifiersRead (fun get => (ResourceMetadata.ofLookup get).toBool) := by
  intro get hacc
  change (ResourceMetadata.ofLookup get).toBool = true at hacc
  cases hr : ResourceMetadata.ofLookup get with
  | error e => rw [hr] at hacc; cases hacc
  | ok md =>
    rw [hr] at hacc; cases hacc
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [ResourceMetadata.ofLookup_resource hr] at hx
      cases hx
      exact ⟨md.resource.toString, md.resource, rfl, HttpsIdentifier.parse_toString md.resource⟩
    · intro x hx
      rw [ResourceMetadata.ofLookup_authorizationServers hr] at hx
      cases hx
      exact ⟨md.authorizationServers.toList, by
        simp [AuthorizationServers.toStrings, List.map_map, Function.comp_def]⟩

/-- **The reader this replaced, as a verdict** (to 2026-11-22): every member
read as before — `resource` and `authorization_servers` as strings (`reqStr`,
`optArr`), whatever they say. The counter of `identifiersSpec`. -/
def ResourceMetadata.acceptsStrings (get : Lookup) : Bool :=
  (do
    let _ ← Metadata.reqStr get "resource"
    let _ ← Metadata.optStr get "resource_name"
    let _ ← Metadata.optArr get "authorization_servers"
    let _ ← Metadata.optArr get "bearer_methods_supported"
    let _ ← Metadata.optArr get "authorization_details_types_supported"
    let _ ← Metadata.optArr get "scopes_supported"
    pure () : Except MetadataError Unit).toBool

/-- The document a resource server configured in plaintext for another host
would publish. -/
def plaintextResourceFields : List (String × JsonValue) :=
  [ ("resource", .str "http://evil.example/mcp")
  , ("authorization_servers", .arr [.str "https://as.example"]) ]

/-- **M1/M2 over RFC 9728, with teeth.** The `String` reader accepts a document
whose `resource` is `http://evil.example/mcp`; the typed reader refuses it at
`resource` (`MetadataError.notIdentifier`) — so the value has no inhabitant in
what it returns. Kernel-decided on the document above. -/
def identifiersSpec : Formality.Spec (Lookup → Bool) where
  prop := IdentifiersRead
  impl := fun get => (ResourceMetadata.ofLookup get).toBool
  satisfies := ResourceMetadata.ofLookup_identifiers
  counter := ResourceMetadata.acceptsStrings
  rejects := by
    intro h
    have hacc : ResourceMetadata.acceptsStrings (Lookup.ofFields plaintextResourceFields) = true := by
      kernel_decide
    have hx : Lookup.ofFields plaintextResourceFields "resource"
        = some (.str "http://evil.example/mcp") := rfl
    obtain ⟨s, r, hs, hp⟩ := (h _ hacc).1 _ hx
    cases hs
    have hr : (HttpsIdentifier.parse "http://evil.example/mcp").toBool = false := by kernel_decide
    rw [hp] at hr
    cases hr

/-! ### MCP's "at least one authorization server", as a property of the reader

The record's field is an `AuthorizationServers`, so a **producer** that
publishes no server has no inhabitant — a `Formality.Spec` would need a counter
it cannot construct, which is the point. A **reader** is different: the wire
can still carry a document that names no server (no member at all, or an empty
array), and refusing it is this package's one declared refusal of a conforming
RS (RFC 9728 §2 makes the member OPTIONAL; MCP requires it). So the property is
stated over readers, where a plausible wrong one exists: `acceptsStrings`, the
reader this tree had before 2026-11-22, which read every member as a string
and accepted whatever it saw. -/

/-- **The property, over readers**: whenever it accepts, the document names at
least one authorization server, as a non-empty array of the issuers' strings
(MCP asd§authorization-server-location). -/
def NamesAuthorizationServers (accepts : Lookup → Bool) : Prop :=
  ∀ get, accepts get = true →
    ∃ l : List String, l ≠ [] ∧ get "authorization_servers" = some (.arr (l.map JsonValue.str))

theorem ResourceMetadata.ofLookup_namesServers :
    NamesAuthorizationServers (fun get => (ResourceMetadata.ofLookup get).toBool) := by
  intro get hacc
  change (ResourceMetadata.ofLookup get).toBool = true at hacc
  cases hr : ResourceMetadata.ofLookup get with
  | error e => rw [hr] at hacc; cases hacc
  | ok md =>
    rw [hr] at hacc; cases hacc
    exact ResourceMetadata.ofLookup_servers hr

/-- A document naming a resource and **no** authorization server — an empty
array is the wire form of "at least one" violated, and what an RS that treats
itself as its own authorization server would publish. -/
def noServersFields : List (String × JsonValue) :=
  [ ("resource", .str "https://rs.example/mcp")
  , ("authorization_servers", .arr []) ]

/-- **MCP asd§authorization-server-location, with teeth.** The counter is
`acceptsStrings`, the reader before 2026-11-22: it accepts the document above,
whose `authorization_servers` array is empty; the typed reader refuses it
(`missingField` `authorization_servers`). Kernel-decided on that document. -/
def authorizationServersSpec : Formality.Spec (Lookup → Bool) where
  prop := NamesAuthorizationServers
  impl := fun get => (ResourceMetadata.ofLookup get).toBool
  satisfies := ResourceMetadata.ofLookup_namesServers
  counter := ResourceMetadata.acceptsStrings
  rejects := by
    intro h
    have hacc : ResourceMetadata.acceptsStrings (Lookup.ofFields noServersFields) = true := by
      kernel_decide
    obtain ⟨l, hl, hx⟩ := h _ hacc
    have hempty : Lookup.ofFields noServersFields "authorization_servers" = some (.arr []) := by
      decide
    rw [hempty] at hx
    injection hx with harr
    injection harr with hnil
    cases l with
    | nil => exact hl rfl
    | cons a as => simp at hnil

/-- The members of a well-formed document (the live seats document's shape). -/
def sampleResourceFields : List (String × JsonValue) :=
  [ ("resource", .str "https://rs.example/mcp")
  , ("authorization_servers", .arr [.str "https://as.example"])
  , ("bearer_methods_supported", .arr [.str "header"]) ]

/-- **Unknown parameters ignored, with teeth.** The counter is the strict
reader: it refuses the document above once it also carries
`resource_documentation`, a §2 parameter this tree does not read. -/
def resourceReaderToleranceSpec :
    Formality.Spec (List (String × JsonValue) → Except MetadataError ResourceMetadata) where
  prop := IgnoresUnknown ResourceMetadata.names
  impl := fun f => ResourceMetadata.ofLookup (Lookup.ofFields f)
  satisfies := ResourceMetadata.ofLookup_readsOnly.ignores
  counter := refusesUnknown ResourceMetadata.names .badJson (fun f => ResourceMetadata.ofLookup (Lookup.ofFields f))
  rejects := by
    intro h
    have hc := h sampleResourceFields "resource_documentation" (.str "https://rs.example/docs") [] (by decide)
    have hall : (sampleResourceFields ++ [("resource_documentation", JsonValue.str "https://rs.example/docs")]).all
        (fun kv => decide (kv.1 ∈ ResourceMetadata.names)) = false := by kernel_decide
    have hall' : (sampleResourceFields ++ []).all (fun kv => decide (kv.1 ∈ ResourceMetadata.names)) = true := by
      kernel_decide
    have hok : (ResourceMetadata.ofLookup (Lookup.ofFields (sampleResourceFields ++ []))).toBool = true := by
      kernel_decide
    simp only [refusesUnknown, hall, hall', Bool.false_eq_true, ite_false, ite_true] at hc
    rw [← hc] at hok
    cases hok

/-- The duplicate-parameter case for a protected-resource document: a
well-formed one that names `resource` twice — the first occurrence the
resource this client asked about, the second another. An ECMAScript peer reads
the second. -/
def duplicateResourceFields : List (String × JsonValue) :=
  [ ("resource", .str "https://rs.example/mcp")
  , ("resource", .str "https://evil.example/mcp")
  , ("authorization_servers", .arr [.str "https://as.example"])
  , ("bearer_methods_supported", .arr [.str "header"]) ]

/-- The witness, by the detector's equations. -/
theorem duplicateResourceFields_repeated :
    Metadata.repeatedMember? duplicateResourceFields = some "resource" := by
  unfold duplicateResourceFields
  exact Metadata.repeatedMember?_cons_cons

/-- **A document that names a parameter twice is refused, with teeth.** The
counter is the reader this replaced (to 2026-11-26): it resolved the repeat
first-wins and accepted the document above, and the §3.3 binding then checked
the *first* `resource` while another reader of the same document would act on
the second. `parseObject_iff` says the rule refuses only. -/
def resourceReaderDuplicateSpec :
    Formality.Spec (List (String × JsonValue) → Except MetadataError ResourceMetadata) where
  prop := fun read => ∀ f n, Metadata.repeatedMember? f = some n → ∃ e, read f = .error e
  impl := ResourceMetadata.parseObject
  satisfies := fun f n h => ⟨.duplicateMember n, ResourceMetadata.parseObject_repeated h⟩
  counter := ResourceMetadata.acceptsFirstWins
  rejects := by
    intro h
    obtain ⟨e, he⟩ := h duplicateResourceFields "resource" duplicateResourceFields_repeated
    have hacc : (ResourceMetadata.acceptsFirstWins duplicateResourceFields).toBool = true := by
      kernel_decide
    rw [he] at hacc
    cases hacc

end Oauth
