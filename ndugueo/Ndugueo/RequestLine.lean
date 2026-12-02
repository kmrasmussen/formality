-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
public import Std.Http.Data.Request

/-!
# `Ndugueo.RequestLine` — a request's head, read from its parsed line, for every host

`Ndugueo.Dispatch.respond` decides from a `RequestHead`, and the canonical-origin
gate from an `Admission`. Both are computed from the request's **parsed line** —
`Std.Http.Request.Head`: the method, the request target as `Std.Http` parses it,
the field lines — and from nothing else. This module is that computation, once.

Until 2026-11-12 it lived in `Ndugueo.Server`, over a whole `Std.Http.Request
Body.Stream`, although it reads only `req.line`. That put it out of reach of any
host but the native one: a second host (a Worker host)
that builds a `Request.Head` from what its platform hands it would have had to
re-implement the method map, the query decoding, the field lookup, the target and
the authority — and then a native/Worker differential would compare Ndugueo with
a copy of itself. Now both hosts call `RequestHead.ofLine` and `admittedLine`, so
"the two hosts read a request the same way" is one definition, not an agreement.

`Ndugueo.Server`'s functions over a `Request` are these, applied to `req.line`
(`Ndugueo.Server.RequestHead.of_eq_ofLine`, `admitted_eq_admittedLine`, by `rfl`).

Pure, like `Ndugueo.Dispatch`: no `Std.Http` server, protocol or transport
(`#forbid_runtime_imports` in `Ndugueo.All`).
-/

public section
@[expose] section
open Std Std.Http

namespace Ndugueo

/-- Map Std.Http's method onto ours. -/
def ofStdMethod : Std.Http.Method → Option Method
  | .get => some .get | .post => some .post | .put => some .put
  | .delete => some .delete | .patch => some .patch
  | .head => some .head | .options => some .options
  | _ => none

namespace RequestLine

/-- The request's query parameters, decoded.

**Deliberately not `Std.Http.URI.Query.find?`.** That function takes a *decoded*
key and re-encodes it internally to compare, and encoding is not the inverse of
decoding — so `?%6Fwner=victim` yields nothing for `owner`, silently erasing an
attacker-chosen filter. `Url` exists because of that bug; this routes
around it by decoding both sides and comparing bytes.

`PlusMode.space` because a browser submitting a form sends `+` for a space, and
the OAuth callback may arrive as `response_mode=form_post`.

The property is proved where it belongs rather than restated here:
`Url.overEncoded_key_found` and `plain_key_found` establish that an
over-encoded key and its plain spelling reach the same parameter, and
`bad_escape_rejected` that a malformed escape is refused rather than repaired.
Keys and values become text through `Url.textPairs`: UTF-8, and a
pair carrying `%00` is dropped (RFC 3986 §7.3; `Url.text?_nul`). -/
def queryParams (line : Request.Head) : Array (String × String) :=
  let raw := line.uri.query.foldl (init := "") fun acc (k, v) =>
    let pair := match v with
      | some val => toString k ++ "=" ++ toString val
      | none => toString k
    if acc.isEmpty then pair else acc ++ "&" ++ pair
  match Url.parseQueryPairs raw.toUTF8 .space with
  | .ok pairs => Url.textPairs pairs
  | .error _ => #[]

/-- Every field line the request carried under `n`, in order.

This is the *only* view of request headers the dispatcher hands a route, and it
hands it to `capture`, which applies it only to the names the route declared
(`Ndugueo.capture_congr`). So although this function could answer for any name,
nothing downstream can ask it about an undeclared one.

`Std.Http` lower-cases field names as it parses them (`Header.Name.ofString?`),
and `Header.Name` is stored lower-case, so the lookup is case-insensitive as RFC
9110 §5.1 requires. -/
def fieldLines (line : Request.Head) (n : Std.Http.Header.Name) : List String :=
  ((line.headers.getAll? n).getD #[]).toList.map (·.value)

/-- The request's path and query, which is all of it that reaches a
`Location`. The authority never does (`Ndugueo.admit`). -/
def target (line : Request.Head) : String :=
  let q := line.uri.query.toRawString
  toString line.uri.path ++ (if q.isEmpty then "" else "?" ++ q)

/-- The authority this request names. RFC 9110 §7.1, via
`RequestHost.of?`, from the `Host` field `Std.Http` has already validated. -/
def host? (line : Request.Head) : Option RequestHost :=
  RequestHost.of? line.uri ((line.headers.getAll? Header.Name.host).getD #[])

end RequestLine

/-- **The head of a request, from its parsed line** — what `respond` decides
from, at every host. -/
def RequestHead.ofLine (line : Request.Head) : RequestHead :=
  { method? := ofStdMethod line.method
  , path := toString line.uri.path
  , fieldLines := RequestLine.fieldLines line
  , query := RequestLine.queryParams line
  , target := RequestLine.target line }

/-- **The gate's verdict on a request, from its parsed line**: its origin
against the deployment (`Ndugueo.admit`). -/
def admittedLine {Env : Type} (app : App Env) (line : Request.Head) : Admission :=
  admit app.deployment (ofStdMethod line.method) (RequestLine.target line) (RequestLine.host? line)

end Ndugueo
