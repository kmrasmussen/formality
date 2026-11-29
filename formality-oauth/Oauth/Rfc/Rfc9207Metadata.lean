-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json

public section
@[expose] section

/-!
# `Oauth.Rfc.Rfc9207Metadata` — RFC 9207 §3, the `authorization_response_iss_parameter_supported` member

Named beside `Oauth.Rfc.Rfc9207`, not under it, for the reason `Crypto.RsaKey`
is: a closure pin forbidding `Oauth.Rfc.Rfc9207` compares name prefixes.

The one reader of RFC 9207's metadata member, apart from the rest of RFC 9207
(the client's comparison of `iss`, which lives with the relying party's flow
in `Oauth.Rfc.Rfc9207`). Split out on 2026-11-13 so that reading an authorization server's metadata
(`Oauth.Rfc8414`, and through it `Oauth.AsKeys`, `Oauth.Rfc9728`) does not
link the relying party's state store, PKCE and CSPRNG: a resource server on a
Cloudflare Worker reads metadata and never starts a login. Pinned in
`Oauth.All`. Every name unchanged.
-/

namespace Oauth

open Jose (JsonValue)


/-- `authorization_response_iss_parameter_supported` from an AS or OP metadata
document: `true` only when the member is present and is the JSON literal `true`.

§3: "Boolean parameter … If omitted, the default value is false." A member
present but not a boolean is not a promise to send `iss`, so it reads as the
default too — the direction in which a malformed document cannot *create* a
requirement it did not state. The one reader of the member: `Oauth.Rfc8414`'s
AS-metadata reader and `Oidc.Spec.Discovery1`'s both call it. -/
def issParameterSupportedIn (get : String → Option JsonValue) : Bool :=
  match get "authorization_response_iss_parameter_supported" with
  | some (.bool b) => b
  | _ => false

/-- `issParameterSupportedIn`, over a parsed document. Written out rather than
defined through it, so that a proof unfolding it (`Oidc.Spec.Discovery1`'s
`fieldsOf_publish`) meets the lookup directly; `issParameterSupported_eq` says
the two are one reader. -/
def issParameterSupported (metadata : JsonValue) : Bool :=
  match metadata.lookup "authorization_response_iss_parameter_supported" with
  | some (.bool b) => b
  | _ => false

/-- **One reader of the member**, in either form. -/
theorem issParameterSupported_eq (metadata : JsonValue) :
    issParameterSupported metadata = issParameterSupportedIn metadata.lookup := rfl

end Oauth
