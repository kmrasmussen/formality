-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section
@[expose] section

/-!
# A self-declared identifier must equal the one it was fetched under

## One rule, written five times by four standards bodies

| where | the sentence |
|---|---|
| OIDC Discovery 1.0 §4.3 | "The `issuer` value returned MUST be identical to the Issuer URL that was directly used to retrieve the configuration information." |
| RFC 8414 §3.3 (AS metadata) | "The `issuer` value returned MUST be identical to the authorization server's issuer identifier value into which the well-known URI string was inserted to create the URL used to retrieve the metadata." |
| RFC 9728 §3.3 (protected-resource metadata) | "the `resource` value returned MUST be identical to the protected resource's resource identifier value into which the well-known URI path suffix was inserted to create the URL used to retrieve the metadata." |
| RFC 9207 §2.4 (authorization-response `iss`) | the client "MUST compare the `iss` parameter value … to the issuer identifier of the authorization server where the authorization request was sent", by simple string comparison. |
| draft-ietf-oauth-client-id-metadata-document-02 §4 | "MUST contain a `client_id` property whose value MUST match the Client Identifier URL … which MUST also match the URL that the authorization server used to fetch the document" — `Oauth.Cimd.validate`. |
| AuthZEN 1.0 §9.2.3 | the same shape, for a PDP's metadata (not built in this tree yet). |

Each is the same defence against the same attack: **a document that names
itself is believed only if the name is the one the reader already had.** A
reader that takes the identity *from the document* has made the check vacuous,
and then whoever serves a document nominates every endpoint and key after it —
"discovery as an open redirect for the whole protocol" (`Oauth.Oidc.Discovery`).

So the rule is stated **once**, here, and every metadata reader in the tree goes
through `bindToExpected`. A second copy of the comparison would be a second
place for the wrong argument to be passed.

## The shape that makes the wrong version hard to write

`bindToExpected declared expected doc` takes the expected identifier as an
argument that is **not** a function of `doc`. The plausible wrong version is not
"forgot to compare" — it is comparing against a value read out of the same
document (the issuer of the discovery document against itself, the `iss` of a
response against the issuer the response's own metadata named). `bindingSpec`
exhibits that version and proves the property rejects it.

The **second** plausible wrong version has the right argument and the wrong
*comparison*: normalise both sides before comparing. A URL normaliser
(RFC 3986 §6.2.2 case/dot-segments, §6.2.3 scheme-based) makes `…/client.json/`
and `…/client.json` the same URL, and this tree does compare one identifier that
way — a DPoP `htu`, because DPoP §4.3 asks for normalisation (`Oauth.Rfc9449`'s
`htuKey`). Every sentence in the table above says "identical" or "simple string
comparison" instead, so a reader built on the normaliser accepts a document that
names a different identifier. `normalising` is that binder, and the property
rejects it where the rule is applied to a real document —
`Oauth.Cimd.clientIdExactSpec` for the client ID metadata document (CIMD §3,
§4, MCP `reg/client-id-url`, `reg/client-document`).

## What this does not establish

That `expected` is right. It is whatever the caller started from — a
configured issuer, the resource URI the client is about to call. Choosing
which AS to trust is RFC 9728 §7.6's open question and stays the caller's;
this module guarantees only that the document cannot change the answer.
-/

namespace Oauth

/-- A document named itself something other than the identifier it was fetched
under. Carries both: the point is that they differ. -/
structure IdentifierMismatch where
  expected : String
  declared : String
  deriving Repr, DecidableEq

/-- `s` with its trailing `/`s removed — the comparison key a URL normaliser
would use, and the one the rule below must not. On `List Char`, so the kernel
computes it (`trimTrailingSlashes "https://a.example/c/" = "https://a.example/c"`
is `rfl`). Declared above the rule on purpose: the mutation that makes the rule
use it (`formality-oauth/tool/mutations.sh` C5) must be a well-formed program,
or it would be judged vacuous rather than refused. -/
def trimTrailingSlashes (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (· = '/')).reverse)

/-- **The rule.** Accept `doc` only if the identifier it declares for itself is
`expected` — byte-for-byte, as every one of the standards above requires
("identical", "simple string comparison"; no normalisation). -/
def bindToExpected {α : Type} (declared : α → String) (expected : String) (doc : α) :
    Except IdentifierMismatch α :=
  if declared doc = expected then .ok doc else .error ⟨expected, declared doc⟩

/-- **Whatever is accepted declares the expected identifier**, and is the
document that was offered — the binder does not substitute anything. -/
theorem bindToExpected_ok {α : Type} {declared : α → String} {expected : String} {doc d : α}
    (h : bindToExpected declared expected doc = .ok d) : d = doc ∧ declared d = expected := by
  unfold bindToExpected at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

/-- **A mismatch is refused, and reported with both names.** The negative
direction, so `bindToExpected_ok` is not satisfied by a binder that refuses
everything. -/
theorem bindToExpected_mismatch {α : Type} {declared : α → String} {expected : String} {doc : α}
    (h : declared doc ≠ expected) :
    bindToExpected declared expected doc = .error ⟨expected, declared doc⟩ := by
  simp [bindToExpected, h]

/-- A matching document is accepted unchanged. -/
theorem bindToExpected_match {α : Type} {declared : α → String} {expected : String} {doc : α}
    (h : declared doc = expected) : bindToExpected declared expected doc = .ok doc := by
  simp [bindToExpected, h]

/-! ## The property over implementations, and the wrong one it rejects -/

/-- A binder, as an implementation: given the identifier the reader started
from and the document, accept or refuse. -/
abbrev Binder (α : Type) := String → α → Except IdentifierMismatch α

/-- **The property.** Everything a binder accepts declares the identifier the
reader started from. -/
def BindsToExpected {α : Type} (declared : α → String) (b : Binder α) : Prop :=
  ∀ expected doc d, b expected doc = .ok d → declared d = expected

/-- **The plausible wrong binder**: it compares the document's identifier with
the document's identifier. This is what passing `md.issuer` where the fetched
URL belongs produces, and it is the mistake OIDC Discovery's own text warns
about. It compiles, it "checks", and it accepts everything. -/
def selfComparing {α : Type} (declared : α → String) : Binder α :=
  fun _ doc => bindToExpected declared (declared doc) doc

/-- **The plausible wrong binder, of the second shape**: the right argument,
compared with a normalising comparison — both identifiers trimmed of trailing
`/` first (`trimTrailingSlashes`). It is the shape a reader written on top of a
URL normaliser has (RFC 3986 §6.2.2, §6.2.3), and this tree already normalises
one identifier that way where its standard asks for it (a DPoP `htu`,
`Oauth.Rfc9449.htuKey`). Every standard above says "identical", "simple string
comparison" — a client ID with one more character is a different client — so
this binder "checks" an identity and accepts another one. -/
def normalising {α : Type} (declared : α → String) : Binder α :=
  fun expected doc =>
    if trimTrailingSlashes (declared doc) = trimTrailingSlashes expected then .ok doc
    else .error ⟨expected, declared doc⟩

/-- A two-identifier document type for the counterexample: a metadata document
reduced to the one field the rule is about. -/
structure NamedDoc where
  name : String
  deriving Repr, DecidableEq

/-- **The rule has teeth.** The real binder satisfies it; the self-comparing
binder does not — it accepts a document naming `https://evil.example` when the
reader expected `https://as.example`. -/
def bindingSpec : Formality.Spec (Binder NamedDoc) where
  prop := BindsToExpected NamedDoc.name
  impl := bindToExpected NamedDoc.name
  satisfies := fun _ _ _ h => (bindToExpected_ok h).2
  counter := selfComparing NamedDoc.name
  rejects := by
    intro h
    have := h "https://as.example" ⟨"https://evil.example"⟩ ⟨"https://evil.example"⟩
      (by simp [selfComparing, bindToExpected])
    simp at this

/-! ## Well-known URLs

The metadata URL an identifier is fetched under is built in one place,
over the parsed identifier: `Oauth.HttpsIdentifier.wellKnownUrl`
(`Oauth.Identifier`, RFC 8414 §3.1 / RFC 9728 §3.1, `wellKnownUrl_insert`).
Until 2026-11-10 it was built here over a `String` (`splitIdentifier`,
`String.splitOn "://"`), and three more times elsewhere. -/

end Oauth
