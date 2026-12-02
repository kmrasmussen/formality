-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9728
public import Oauth.Scope
public import Oauth.Identifier
public meta import Oauth.Identifier -- shake: keep (the `#guard`s run `prmCandidates` and `asMetadataCandidates` on parsed identifiers)
public meta import Oauth.Scope -- shake: keep (the `#guard`s run `stepUpScopes`/`grantedScopes`, which call `ScopeSet.parse`)
public meta import Oauth.MetadataReader -- shake: keep (the `#guard`s build `OptionalMember`s for `grantedScopes`)

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpHttpClient.Discovery` — what an MCP client derives from a refusal, purely

MCP 2026-07-28, "Authorization Server Discovery" and "Scope Selection
Strategy", for the client. Everything here is a pure function of what the
client was told; the `IO` that fetches is `McpHttpClient.Auth`. Each function
is where one sentence of the spec lives:

| the spec | here |
|---|---|
| "use the resource metadata URL from the parsed `WWW-Authenticate` headers when present; otherwise … fall back to constructing and requesting the well-known URIs in the order listed" (path, then root) | `prmCandidates` |
| RFC 9728 §3.3: the document's `resource` MUST equal the request URL (header case) or the identifier the well-known URL was built from | `PrmCandidate.expected`, checked by `Oauth.parseResourceMetadata` (`bindToExpected`) |
| "clients MUST try endpoints in the following priority order" (RFC 8414 insertion, OIDC insertion, OIDC appending) | `asMetadataCandidates` |
| scope: the challenge's `scope`, else `scopes_supported`, else omit | `initialScopes` |
| step-up: "the union of the client's previously requested scope set and the scopes from the current challenge" | `stepUpScopes` — the union; that the channel's every re-authorization asks for it is a property of the machine the channel runs (`AuthMachine.keepsSpec`), not of this helper |
| RFC 6749 §5.1: the token response's `scope` is "OPTIONAL, if identical to the scope requested by the client; otherwise, REQUIRED" | `grantedScopes` |
-/

namespace McpHttpClient.Discovery

open Oauth

/-- Where to fetch an RFC 9728 document, and the `resource` it must declare —
a parsed identifier, so what the flow later sends as `resource` (RFC 8707) is
this value, absolute and without a fragment by type (MCP-AUTHORIZATION-MATRIX
M5). -/
structure PrmCandidate where
  url : String
  expected : ResourceIndicator
  /-- Who chose `url`: the server, in a challenge (`true`), or this client,
  by RFC 9728 §3.1's construction from the endpoint the operator configured
  (`false`). A server-chosen URL is dialled as a peer's (`Tls.Provenance.peer`). -/
  serverChosen : Bool
  deriving Repr, DecidableEq

/-- The endpoint has no path below its origin (`https://h` or `https://h/`)
and no query: its path candidate would be its root candidate. -/
def atOrigin (e : ResourceIndicator) : Bool :=
  dropTerminatingSlash e.path == "" && e.query.isNone

/-- The well-known candidate for an identifier: RFC 9728 §3.1's URL, and the
identifier it was built from. -/
def wellKnownCandidate (e : ResourceIndicator) : PrmCandidate :=
  ⟨e.wellKnownUrl "oauth-protected-resource", e, false⟩

/-- **Where to look for the protected-resource metadata, in order.**

* From the challenge: exactly that URL, and the document must name the URL the
  client sent the request to (RFC 9728 §3.3, second paragraph).
* Otherwise the path-based well-known URL (`resource` = the endpoint), then
  the root one (`resource` = its origin) — unless the endpoint is at its
  origin, where the two coincide. Both are `Oauth.HttpsIdentifier.wellKnownUrl`
  (`prmCandidates_wellKnown`); until 2026-11-10 the root one was a string
  written here and the path one went through `String.splitOn`. -/
def prmCandidates (endpoint : ResourceIndicator) (challenge : Option BearerChallenge) : List PrmCandidate :=
  match challenge.bind (·.resourceMetadata) with
  | some u => [⟨u, endpoint, true⟩]
  | none =>
    if atOrigin endpoint then [wellKnownCandidate endpoint.originId]
    else [wellKnownCandidate endpoint, wellKnownCandidate endpoint.originId]

/-- What a fallback candidate list must be: non-empty, every candidate the
RFC 9728 §3.1 URL of the identifier it expects, and that identifier the
endpoint or its origin. -/
def AtWellKnown (f : ResourceIndicator → List PrmCandidate) : Prop :=
  ∀ e, f e ≠ [] ∧ ∀ c ∈ f e, c.url = c.expected.wellKnownUrl "oauth-protected-resource"
    ∧ (c.expected = e ∨ c.expected = e.originId)

/-- **Without a challenge, every candidate is the well-known URL of what it
expects.** -/
theorem prmCandidates_wellKnown : AtWellKnown (prmCandidates · none) := by
  intro e
  simp only [prmCandidates, Option.bind_none]
  split
  · simp [wellKnownCandidate]
  · simp [wellKnownCandidate]

/-- **The endpoint's own candidate comes first** when it is below its origin,
expecting the endpoint itself — the identifier the flow then sends. -/
theorem prmCandidates_head {e : ResourceIndicator} (h : atOrigin e = false) :
    (prmCandidates e none).head? = some (wellKnownCandidate e) := by
  simp [prmCandidates, h]

/-- **With a challenge, the one candidate is its URL, expecting the endpoint**
(RFC 9728 §5.1, §3.3). -/
theorem prmCandidates_challenge {e : ResourceIndicator} {c : BearerChallenge} {u : String}
    (h : c.resourceMetadata = some u) : prmCandidates e (some c) = [⟨u, e, true⟩] := by
  simp [prmCandidates, h]

/-- **A URL the server chose is marked as the server's**: every candidate that
is not RFC 9728 §3.1's construction from the endpoint or its origin is
`serverChosen`, so the flow dials it as a peer's (SSRF; `Tls.vettedSpec`). -/
theorem prmCandidates_serverChosen {e : ResourceIndicator} {ch : Option BearerChallenge}
    {c : PrmCandidate} (hc : c ∈ prmCandidates e ch) (hs : c.serverChosen = false) :
    c.url = c.expected.wellKnownUrl "oauth-protected-resource" ∧ (c.expected = e ∨ c.expected = e.originId) := by
  unfold prmCandidates at hc
  split at hc
  · simp at hc; subst hc; cases hs
  · split at hc <;> simp [wellKnownCandidate] at hc <;> rcases hc with rfl | rfl <;> simp

/-- The plausible wrong construction: OpenID Connect Discovery's — the suffix
appended to the endpoint (`https://h/mcp/.well-known/oauth-protected-resource`),
which RFC 9728 §3.1 is explicit is not where the document is. -/
def appendingCandidates (e : ResourceIndicator) : List PrmCandidate :=
  [⟨e.toString ++ wellKnownPrefix "oauth-protected-resource", e, false⟩]

set_option maxRecDepth 100000 in
private theorem appending_differs :
    (HttpsIdentifier.ofLiteral "https://mcp.example.com/public/mcp").toString
        ++ wellKnownPrefix "oauth-protected-resource"
      ≠ (HttpsIdentifier.ofLiteral "https://mcp.example.com/public/mcp").wellKnownUrl "oauth-protected-resource" := by
  kernel_decide

/-- **The fallback is the RFC 9728 §3.1 construction, with teeth.** The
counter appends the suffix, as OIDC Discovery does; it is refused for any
endpoint with a path. -/
def prmWellKnownSpec : Formality.Spec (ResourceIndicator → List PrmCandidate) where
  prop := AtWellKnown
  impl := (prmCandidates · none)
  satisfies := prmCandidates_wellKnown
  counter := appendingCandidates
  rejects := by
    intro h
    have := (h (.ofLiteral "https://mcp.example.com/public/mcp")).2 _ (List.mem_singleton_self _)
    exact appending_differs this.1

/-- **The authorization server metadata URLs to try, in MCP's order**: RFC 8414
insertion, OpenID Connect Discovery 1.0 insertion, and — for an issuer with a
path — OIDC Discovery's appending. The first two are
`Oauth.HttpsIdentifier.wellKnownUrl`; until 2026-11-10 they were a hand copy
of it. -/
def asMetadataCandidates (issuer : Issuer) : List String :=
  [issuer.id.wellKnownUrl "oauth-authorization-server", issuer.id.wellKnownUrl "openid-configuration"]
    ++ (if dropTerminatingSlash issuer.id.path == "" then [] else [issuer.id.appendedUrl "openid-configuration"])

/-- **RFC 8414 §3.1 first**: the first URL tried is the one construction. -/
theorem asMetadataCandidates_head (issuer : Issuer) :
    (asMetadataCandidates issuer).head? = some (issuer.id.wellKnownUrl "oauth-authorization-server") := rfl

/-- **An issuer without a path: two URLs, RFC 8414 then OIDC Discovery** (MCP:
"For issuer URLs without path components … clients MUST try: 1. … 2. …"). -/
theorem asMetadataCandidates_root {issuer : Issuer} (h : dropTerminatingSlash issuer.id.path = "") :
    asMetadataCandidates issuer =
      [issuer.id.wellKnownUrl "oauth-authorization-server", issuer.id.wellKnownUrl "openid-configuration"] := by
  simp [asMetadataCandidates, h]

/-- **An issuer with a path: three URLs, in MCP's priority order** — RFC 8414
insertion, OIDC Discovery insertion, OIDC Discovery appending. -/
theorem asMetadataCandidates_path {issuer : Issuer} (h : dropTerminatingSlash issuer.id.path ≠ "") :
    asMetadataCandidates issuer =
      [issuer.id.wellKnownUrl "oauth-authorization-server", issuer.id.wellKnownUrl "openid-configuration",
       issuer.id.appendedUrl "openid-configuration"] := by
  simp [asMetadataCandidates, h]

/-- The scopes for the first authorization request. -/
def initialScopes (challenge : Option BearerChallenge) (prm : ResourceMetadata) : List String :=
  match challenge with
  | some c => if c.scope.isEmpty then prm.scopesSupported else c.scope
  | none => prm.scopesSupported

/-! ### MCP's initial scope selection, as theorems

"During the initial authorization handshake, MCP clients SHOULD follow this
priority order for scope selection: 1. Use `scope` parameter from the initial
`WWW-Authenticate` header in the 401 response, if provided 2. If `scope` is not
available, use all scopes defined in `scopes_supported` from the Protected
Resource Metadata document, omitting the `scope` parameter if
`scopes_supported` is undefined." -/

/-- **Step 1**: a challenge that names scopes is used, exactly. -/
theorem initialScopes_challenge {c : BearerChallenge} (prm : ResourceMetadata) (h : c.scope ≠ []) :
    initialScopes (some c) prm = c.scope := by
  simp [initialScopes, List.isEmpty_iff, h]

/-- **Step 2**: without a challenged `scope`, all of `scopes_supported`. -/
theorem initialScopes_supported {ch : Option BearerChallenge} (prm : ResourceMetadata)
    (h : ∀ c, ch = some c → c.scope = []) : initialScopes ch prm = prm.scopesSupported := by
  cases ch with
  | none => rfl
  | some c => simp [initialScopes, h c rfl]

/-- **Omitted when `scopes_supported` is undefined**: nothing challenged and
nothing supported is no scope at all, which the authorization request renders
as no `scope` parameter (`Oauth.PendingAuthorization`'s `scopes = []`). -/
theorem initialScopes_omitted {ch : Option BearerChallenge} {prm : ResourceMetadata}
    (h : ∀ c, ch = some c → c.scope = []) (hs : prm.scopesSupported = []) :
    initialScopes ch prm = [] := by
  rw [initialScopes_supported prm h, hs]

/-- **Nothing beyond the two sources**: every scope chosen is challenged or
supported (least privilege at the first step). -/
theorem initialScopes_sources (ch : Option BearerChallenge) (prm : ResourceMetadata) :
    ∀ s ∈ initialScopes ch prm, (∃ c, ch = some c ∧ s ∈ c.scope) ∨ s ∈ prm.scopesSupported := by
  intro s hs
  cases ch with
  | none => exact .inr hs
  | some c =>
    by_cases he : c.scope.isEmpty
    · simp only [initialScopes, he, ite_true] at hs; exact .inr hs
    · simp only [initialScopes, he, Bool.false_eq_true, ite_false] at hs; exact .inl ⟨c, rfl, hs⟩

/-- An implementation of the initial selection. -/
abbrev InitialSelection := Option BearerChallenge → ResourceMetadata → List String

/-- **MCP's priority order**, as a property of an implementation: a non-empty
challenged `scope` wins outright; otherwise `scopes_supported`. -/
def FollowsPriority (f : InitialSelection) : Prop :=
  (∀ c prm, c.scope ≠ [] → f (some c) prm = c.scope) ∧
  (∀ ch prm, (∀ c, ch = some c → c.scope = []) → f ch prm = prm.scopesSupported)

/-- **The plausible wrong one**: "ask for everything the server supports" —
the simplest client, which ignores the challenge and over-asks whenever the
operation needs less than the whole of `scopes_supported`. -/
def everythingSupported : InitialSelection := fun _ prm => prm.scopesSupported

/-- A server that supports read and write, and challenges for read only. -/
def readOnlyPrm : ResourceMetadata :=
  { resource := .ofLiteral "https://mcp.example.com/mcp", resourceName := none
    authorizationServers := .singleton (.ofLiteral "https://auth.example.com"), bearerMethods := ["header"]
    authorizationDetailsTypes := [], scopesSupported := ["files:read", "files:write"] }

def readChallenge : BearerChallenge :=
  { resourceMetadata := none, scope := ["files:read"], error := none, errorDescription := none }

/-- **The priority order, with teeth**: the counter asks for `files:write` when
the challenge named `files:read` only. -/
def initialScopesSpec : Formality.Spec InitialSelection where
  prop := FollowsPriority
  impl := initialScopes
  satisfies := ⟨fun _ prm h => initialScopes_challenge prm h, fun _ prm h => initialScopes_supported prm h⟩
  counter := everythingSupported
  rejects := by
    intro h
    have := h.1 readChallenge readOnlyPrm (by simp [readChallenge])
    simp [everythingSupported, readOnlyPrm, readChallenge] at this

/-- **Step-up**: what was requested before, then what the challenge adds,
without repeats. -/
def stepUpScopes (previous challenged : List String) : List String :=
  previous ++ challenged.filter (fun s => !previous.contains s)

/-- What a step-up scope set must keep: everything requested before, and
everything the challenge names. -/
def KeepsBoth (f : List String → List String → List String) : Prop :=
  ∀ prev ch, (∀ s ∈ prev, s ∈ f prev ch) ∧ (∀ s ∈ ch, s ∈ f prev ch)

theorem stepUpScopes_keeps : KeepsBoth stepUpScopes := by
  intro prev ch
  refine ⟨fun s hs => List.mem_append_left _ hs, fun s hs => ?_⟩
  by_cases h : prev.contains s
  · exact List.mem_append_left _ (List.contains_iff_mem.mp h)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hs, by simpa using h⟩)

/-- **What the token was granted** (RFC 6749 §5.1): the response's `scope`
when present, the request's when omitted ("OPTIONAL, if identical to the
scope requested"). A `scope` that is not a valid RFC 6749 §3.3 scope set
grants nothing as far as this client can tell — the conservative reading,
since a client that over-estimates its grant stops stepping up
(`AuthMachine.GiveUp.notScope`), while one that under-estimates it at worst
asks once more, within its retry limit.

A `scope` member that is not a JSON string at all is the same case one level
down, and gets the same reading: grants nothing. Until 2026-11-21 the token
reader handed it over as absent, so `"scope":1` read as "the scope
requested" — the over-estimate this function exists to avoid (the OAuth
farm's T2, `Oauth.Metadata.OptionalMember`). -/
def grantedScopes (requested : List String) : Metadata.OptionalMember String → List String
  | .absent => requested
  | .malformed _ => []
  | .value s => match Oauth.ScopeSet.parse s with
    | .ok ss => ss.strings
    | .error _ => []

theorem grantedScopes_omitted (requested : List String) : grantedScopes requested .absent = requested := rfl

/-- **A `scope` member the client cannot read grants nothing** — never the
scope requested. -/
theorem grantedScopes_malformed (requested : List String) (x : Jose.JsonValue) :
    grantedScopes requested (.malformed x) = [] := rfl

#guard prmCandidates (.ofLiteral "https://mcp.example.com/public/mcp") none ==
  [⟨"https://mcp.example.com/.well-known/oauth-protected-resource/public/mcp", .ofLiteral "https://mcp.example.com/public/mcp", false⟩,
   ⟨"https://mcp.example.com/.well-known/oauth-protected-resource", .ofLiteral "https://mcp.example.com", false⟩]
#guard prmCandidates (.ofLiteral "https://mcp.example.com") none ==
  [⟨"https://mcp.example.com/.well-known/oauth-protected-resource", .ofLiteral "https://mcp.example.com", false⟩]
#guard prmCandidates (.ofLiteral "https://mcp.example.com/api?tenant=1") none ==
  [⟨"https://mcp.example.com/.well-known/oauth-protected-resource/api?tenant=1", .ofLiteral "https://mcp.example.com/api?tenant=1", false⟩,
   ⟨"https://mcp.example.com/.well-known/oauth-protected-resource", .ofLiteral "https://mcp.example.com", false⟩]
#guard prmCandidates (.ofLiteral "http://localhost:3000/mcp")
    (some { resourceMetadata := some "http://localhost:3000/custom/m.json", scope := [], error := none, errorDescription := none }) ==
  [⟨"http://localhost:3000/custom/m.json", .ofLiteral "http://localhost:3000/mcp", true⟩]
#guard asMetadataCandidates (.ofLiteral "https://auth.example.com/tenant1") ==
  ["https://auth.example.com/.well-known/oauth-authorization-server/tenant1",
   "https://auth.example.com/.well-known/openid-configuration/tenant1",
   "https://auth.example.com/tenant1/.well-known/openid-configuration"]
#guard asMetadataCandidates (.ofLiteral "https://auth.example.com") ==
  ["https://auth.example.com/.well-known/oauth-authorization-server",
   "https://auth.example.com/.well-known/openid-configuration"]
#guard stepUpScopes ["a", "b"] ["b", "c"] == ["a", "b", "c"]
#guard grantedScopes ["a", "b"] (.value "a") == ["a"]
#guard grantedScopes ["a", "b"] (.value "a a") == []

end McpHttpClient.Discovery
