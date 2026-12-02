-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section
@[expose] section

/-!
# `Ndugueo.CacheControl` — a response's caching policy, as a closed set

`CacheControl` is a field of `Ndugueo.Envelope` (a success) and of
`Ndugueo.HttpErrorResponse` (a refusal). It lives in its own module, below
both, because `Ndugueo.Error` sits beneath `Ndugueo.ResponseFields` in the
import order (`ResponseFields` → `Reads` → `Error`): an error type cannot
reach a definition made in `ResponseFields`.

Moved here from `Ndugueo.ResponseFields` on 2026-11-10, when the token and
introspection endpoints of an authorization server needed `no-store` on their
refusals (RFC 6749 §5.1: "in any response containing tokens, credentials, or
other sensitive information") and the only channel a refusal had for it was
the untyped `headers` list — the channel `cache-control` was then to be
reserved from, and is since later that day (`reservedHeaderNames`). The name is
unchanged (`Ndugueo.CacheControl`).
-/

namespace Ndugueo

/-- **A response's caching policy** (RFC 9111 §5.2.2), as a closed set of
policies rather than a directive string.

Closed on purpose: each constructor renders to one well-formed
`#cache-directive` list, so a malformed or empty value (`Cache-Control: ` or
`no-store,,`) has no inhabitant. Two at first, because those were the two this
tree sent (`no-store` on pages and token responses that carry secrets,
`no-cache` on event streams and the passkey ceremony). A third is a
constructor, added when a route needs it — with its rendering, in one place.
The third, `immutable`, arrived that way: for a site's fingerprinted assets
(`Ndugueo.Site`, 2026-11-13). -/
inductive CacheControl where
  /-- `no-store` (§5.2.2.5): no cache may store any part of the response. -/
  | noStore
  /-- `no-cache` (§5.2.2.4): a cache may store it, but must revalidate before
  every reuse. -/
  | noCache
  /-- `max-age=31536000, immutable`: fresh for a year (§5.2.2.1; a year is the
  conventional ceiling, from RFC 2616 §14.21's advice not to send `Expires`
  more than a year ahead), and not revalidated
  while fresh, not even on reload (RFC 8246 §2). Only for a URL whose bytes can
  never change: `Ndugueo.Site` sends it for an asset request whose `v` is the
  fingerprint of the bytes sent, and nowhere else (`assetResponseSpec`).
  Added 2026-11-13. -/
  | immutable
  deriving DecidableEq, Repr, Inhabited

/-- The field value. -/
def CacheControl.render : CacheControl → String
  | .noStore => "no-store"
  | .noCache => "no-cache"
  | .immutable => "max-age=31536000, immutable"

end Ndugueo
