-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
public import Oauth.Rfc.Rfc8414
public import Spec

public section
@[expose] section

/-!
# `Oauth.AsKeys.Core` — the keys an authorization server provides (RFC 9068 §4)

**The certificate split, for the keys**: this
module is `AsKeys` and its laws over `Oauth.Rfc.Rfc9068.Core` and the
AS-metadata reader, linking no OpenSSL and no relying-party flow (pinned in
`Oauth.All`), so a resource server on a Cloudflare Worker can hold an
`AsKeys x.issuer`. `VerifiedAccess.verifyPublished` — the native check under
those keys — is `Oauth.AsKeys.Openssl`; `Oauth.AsKeys` gathers both, every
name unchanged.

RFC 9068 §4: "The resource server MUST use the keys provided by the
authorization server." `VerifiedAccess jwks x` says a token verified under
`jwks` — and where `jwks` came from was each deployment's: the co-hosted
resource server used the AS's own set, an introspecting resource server
fetched `<backchannel>/jwks`, a literal path, not the `jwks_uri` its
authorization server's metadata names. Nothing typed the set as the AS's.

## The type

`AsKeys issuer` is a JWK Set **with the metadata document it was published
by**: RFC 8414 metadata whose `issuer` is `issuer` (§3.3, `bound`), and the
`jwks_uri` member of that document, which is where the set is fetched from
(`published`). `VerifiedAccess.verifyPublished` takes an `AsKeys x.issuer` —
the index is the *expected* issuer, so a set published by one authorization
server cannot verify tokens a resource server expects from another: that
does not typecheck. Its certificate is the ordinary `VerifiedAccess k.keys x`,
so every theorem about `VerifiedAccess` holds of it.

`AsKeys.ofDocuments` is the pure constructor a resource server's boot uses:
the metadata body read through `parseAsMetadata` (the one self-identifier
rule), its `jwks_uri` chosen by `publishedJwksUri`, the key set's body read
through `Jose.parseJwks`.

## The rule, with the implementation it rejects

`KeySource` is "given the issuer a resource server expects and a metadata
document, where are the keys fetched from". `FromPublished` says: only from
the `jwks_uri` of a document bound to that issuer. The counter is the one this
tree had — `<issuer>/jwks`, a path the resource server guessed
(`literalJwksPath`).

## What is not proved

That the bytes handed to `ofDocuments` as the key set **were fetched from**
`jwksUri` is the network's; no Lean statement reaches it. The resource
server's boot is the one place that dials, and the URL it dials is
`k.jwksUri` by reading. That is the residue, and it is one line.
-/

namespace Oauth.AccessToken

/-- **The keys an authorization server provides**: a JWK Set and the RFC 8414
metadata, bound to `issuer`, whose `jwks_uri` names where it is published. -/
structure AsKeys (issuer : Issuer) where
  /-- The authorization server's metadata. -/
  metadata : AsMetadata
  /-- RFC 8414 §3.3: the document is the expected issuer's. An equation of
  `Issuer`s: the reader's output is typed. -/
  bound : metadata.issuer = issuer
  /-- Where the set is published: an `HttpsIdentifier`, so `https` (RFC 8414
  §2: "This URL MUST use the "https" scheme") or loopback `http` (`Oauth.Identifier`). -/
  jwksUri : HttpsIdentifier
  /-- …which is the document's own `jwks_uri` (RFC 8414 §2). -/
  published : metadata.jwksUri = some jwksUri
  /-- The set. -/
  keys : Jose.JwkSet

/-- Where a resource server fetches the keys it verifies with, given the
issuer it expects and a metadata document — or nowhere. -/
abbrev KeySource := Expected → AsMetadata → Option HttpsIdentifier

/-- **RFC 9068 §4, as a property of a key source**: keys are fetched only from
the `jwks_uri` of a document bound to the expected issuer. -/
def FromPublished (src : KeySource) : Prop :=
  ∀ x md u, src x md = some u → md.issuer = x.issuer ∧ md.jwksUri = some u

/-- The source this package uses: the document's `jwks_uri`, if the document
is the expected issuer's. -/
def publishedJwksUri : KeySource := fun x md =>
  if md.issuer = x.issuer then md.jwksUri else none

theorem publishedJwksUri_fromPublished : FromPublished publishedJwksUri := by
  intro x md u h
  unfold publishedJwksUri at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- **The source to refuse**: `<issuer>/jwks` — a path the resource
server guessed rather than the one the authorization server published
(an introspecting resource server fetched `<backchannel>/jwks`). -/
def literalJwksPath : KeySource := fun x _ => (HttpsIdentifier.parse (x.issuer.toString ++ "/jwks")).toOption

/-- A conforming document that publishes its keys somewhere else. -/
def keysElsewhere : AsMetadata :=
  { sampleAsWithoutRar with jwksUri := some (.ofLiteral "https://as.example/oauth2/keys") }

/-- **RFC 9068 §4, with teeth**: the published `jwks_uri` satisfies it; the
guessed `/jwks` path does not, against a document that publishes its keys at
`/oauth2/keys`. -/
def asKeysSpec : Formality.Spec KeySource where
  prop := FromPublished
  impl := publishedJwksUri
  satisfies := publishedJwksUri_fromPublished
  counter := literalJwksPath
  rejects := by
    intro h
    let x : Expected := .ofRemote (.ofLiteral "https://as.example") (.ofLiteral "https://rs.example")
    cases hc : literalJwksPath x keysElsewhere with
    | none =>
      have hs : (HttpsIdentifier.parse "https://as.example/jwks").toBool = true := by kernel_decide
      simp only [literalJwksPath, x, Expected.ofRemote, Issuer.toString_ofLiteral] at hc
      rw [show "https://as.example" ++ "/jwks" = "https://as.example/jwks" from rfl] at hc
      cases hp : HttpsIdentifier.parse "https://as.example/jwks" with
      | error e => rw [hp] at hs; cases hs
      | ok i => rw [hp] at hc; cases hc
    | some u =>
      have hu : u.toString = "https://as.example/jwks" := by
        simp only [literalJwksPath, x, Expected.ofRemote, Issuer.toString_ofLiteral] at hc
        rw [show "https://as.example" ++ "/jwks" = "https://as.example/jwks" from rfl] at hc
        cases hp : HttpsIdentifier.parse "https://as.example/jwks" with
        | error e => rw [hp] at hc; cases hc
        | ok i => rw [hp] at hc; cases hc; exact HttpsIdentifier.toString_parse hp
      have hj := (h x keysElsewhere u hc).2
      simp only [keysElsewhere, Option.some.injEq] at hj
      have := congrArg HttpsIdentifier.toString hj
      rw [HttpsIdentifier.toString_ofLiteral, hu] at this
      revert this; decide

/-- Why a resource server could not assemble its authorization server's keys. -/
inductive AsKeysError where
  /-- The metadata document was refused (RFC 8414 §3.2, §3.3). -/
  | metadata (e : MetadataError)
  /-- The document publishes no `jwks_uri`: there are no keys "provided by the
  authorization server" to use. -/
  | noJwksUri
  /-- The set at `jwks_uri` is not a JWK Set (RFC 7517 §5). -/
  | jwks (e : Jose.JwksError)

/-- The URL to fetch the keys from, for an expected issuer: the `jwks_uri` of
its metadata document, refused if the document is not that issuer's or names
none. -/
def jwksUriFor (x : Expected) (metadataBody : String) : Except AsKeysError (AsMetadata × HttpsIdentifier) := do
  let md ← (parseAsMetadata x.issuer metadataBody).mapError .metadata
  match publishedJwksUri x md with
  | some u => pure (md, u)
  | none => throw .noJwksUri

/-- **Assemble the keys**: the metadata body, and the body fetched from the
`jwks_uri` it names (`jwksUriFor`). -/
def AsKeys.ofDocuments (x : Expected) (metadataBody jwksBody : String) :
    Except AsKeysError (AsKeys x.issuer) :=
  match hm : parseAsMetadata x.issuer metadataBody with
  | .error e => .error (.metadata e)
  | .ok md =>
    match hu : md.jwksUri with
    | none => .error .noJwksUri
    | some u =>
      match Jose.parseJwks jwksBody with
      | .error e => .error (.jwks e)
      | .ok keys => .ok ⟨md, parseAsMetadata_issuer hm, u, hu, keys⟩

/-- `ofDocuments`' keys are published at the URL `jwksUriFor` names. -/
theorem AsKeys.ofDocuments_jwksUri {x : Expected} {mb jb : String} {k : AsKeys x.issuer}
    (h : AsKeys.ofDocuments x mb jb = .ok k) : jwksUriFor x mb = .ok (k.metadata, k.jwksUri) := by
  unfold AsKeys.ofDocuments at h
  split at h
  · cases h
  · rename_i md hm
    split at h
    · cases h
    · rename_i u hu
      split at h
      · cases h
      · cases h
        simp [jwksUriFor, hm, publishedJwksUri, parseAsMetadata_issuer hm, hu, Except.mapError, bind,
          Except.bind, pure, Except.pure]


namespace VerifiedAccess

/-- **RFC 9068 §4**: a token verified this way was issued by the authorization
server whose metadata published the keys it verified under. -/
theorem published_issuer {x : Expected} {k : AsKeys x.issuer} (v : VerifiedAccess k.keys x) :
    v.claims.iss = k.metadata.issuer :=
  (issuer v).trans k.bound.symm

end VerifiedAccess

end Oauth.AccessToken
