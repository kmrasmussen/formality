-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Oauth.Rfc.Rfc6749 -- shake: keep
public import Oauth.Rfc.Rfc6749
import all Std.Http.Data.URI
import all Std.Http.Data.URI.Parser
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.ByteArray
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section

/-!
# Endpoint theorems (RFC 6749)

Separate from `Oauth.Theory` for a mundane reason worth writing down: importing
`Oauth.Rfc.Rfc6749` (and through it `Std.Http`) into that module pushes
`percentEncode_output_safe`'s `decide` past the heartbeat limit. More
definitions in scope means more for `whnf` to unfold, and a proof that was
comfortably inside the budget stops being so. Splitting the module is cheaper
and more honest than raising `maxHeartbeats` on an unrelated proof.
-/

/-! ### A note on `native_decide`

Four of the five theorems below use `native_decide` rather than `decide`, which
moves them from kernel-checked to compiler-trusted. That is a real weakening and
it is not a shortcut: `Std.Http.URI.parse?` does not reduce in the kernel on a
*successful* parse, so `decide` reports

```
its `Decidable` instance did not reduce to `isTrue` or `isFalse`
```

`no_authority_no_endpoint` is the exception and is left as `decide`, because a
URL with no authority fails early enough to reduce.

The alternative — reimplementing RFC 3986 authority parsing here so it reduces —
is the thing this package should not do twice, and would trade a compiler-trust
assumption for a correctness risk in a hand-rolled URL parser, which is a worse
trade. Recorded here rather than hidden behind a raised ratchet cap. -/

namespace Oauth.Theory

/-! ## Endpoints (RFC 6749, and the three-host problem)

The property that matters: an `Endpoint` is parsed from **one** URL, so its
host, port and path cannot be assembled from different sources. A client that
carries a single `providerHost` alongside separately-configured paths can send
a token request — with the client secret in it — to a host the provider never
named for that endpoint. -/

/-- A provider's token endpoint and its JWKS endpoint may be on **different hosts**
(a deployed provider's commonly are; the fixture is `idp.example`'s).
The provider package for a real one states its own endpoints' hosts.
This is the fact the single-`providerHost` design got wrong; asserting it here
means a regression that reintroduces one shared host has to delete a theorem
rather than quietly pass its tests. -/
theorem multiHost_token_and_jwks_differ :
    ((parseEndpoint? "https://api.idp.example/token").map Endpoint.host)
      ≠ ((parseEndpoint? "https://keys.idp.example/v3/certs").map Endpoint.host) := by
  native_decide

/-- An endpoint's host comes from its own URL. Stated on a token
endpoint, where getting it wrong means sending the client secret to
`login.idp.example` because that is what the client was configured with. -/
theorem multiHost_token_endpoint :
    parseEndpoint? "https://api.idp.example/token"
      = some { host := "api.idp.example", port := none, path := "/token" } := by
  native_decide

/-- A non-default port survives parsing. The conformance suite listens on 8443,
and a client defaulting to 443 fails at the token exchange *after* the
authorization leg has already succeeded — the most confusing possible place. -/
theorem conformance_port_preserved :
    (parseEndpoint? "https://localhost.emobix.co.uk:8443/test/a/formality/jwks").map
        Endpoint.dialPort = some 8443 := by
  native_decide

/-- With no explicit port, the dialled port is 443 — not 80, and not whatever
the previous endpoint used. -/
theorem default_port_is_443 :
    (parseEndpoint? "https://keys.idp.example/v3/certs").map Endpoint.dialPort
      = some 443 := by
  native_decide

/-- A URL with no authority yields no endpoint, rather than a guess. -/
theorem no_authority_no_endpoint :
    parseEndpoint? "/token" = none := by decide


/-! ### Regression theorems

Each of these pins a defect that actually happened. A regression theorem is the
theorem-driven equivalent of a regression test, and a return of the defect has
to delete one. -/

/-- **Regression.** `Main.lean` built the authorization URL by concatenating a
hardcoded `":8443"` — the conformance suite's port. Pointed at a deployed provider, `/login`
redirected the browser to `localhost.emobix.co.uk:8443` carrying that provider's
`client_id`: the authorization leg went to the wrong provider entirely, with the
client id of the right one.

The rule the accident violated: an endpoint's host *and port* come from the URL
the provider published, never from a literal in the client. Stated on an
authorization endpoint, whose port is implicit. -/
theorem multiHost_auth_endpoint_port_implicit :
    (parseEndpoint? "https://login.idp.example/o/v2/auth").map
      Endpoint.dialPort = some 443 := by
  native_decide

/-- **Regression.** The same URL's host, so that a hardcoded provider host is
also pinned — the authorization endpoint is on `login.idp.example`, which is
none of the three hosts serving token, JWKS and UserInfo. -/
theorem multiHost_auth_host :
    (parseEndpoint? "https://login.idp.example/o/v2/auth").map
      Endpoint.host = some "login.idp.example" := by
  native_decide

/-- **Regression.** All four of a multi-host provider's endpoints are on four *distinct*
hosts. This is the fact a single `providerHost` field cannot represent, stated
once so that any design collapsing them has to delete it. -/
theorem multiHost_four_distinct_hosts :
    let hosts := [ "https://login.idp.example/o/v2/auth"
                 , "https://api.idp.example/token"
                 , "https://keys.idp.example/v3/certs"
                 , "https://profile.idp.example/v1/userinfo" ].map
                 (fun u => (parseEndpoint? u).map Endpoint.host)
    hosts.eraseDups.length = 4 := by
  native_decide

end Oauth.Theory
