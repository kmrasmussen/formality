-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Ready
public import Ndugueo.OpenApi

public section
@[expose] section

/-!
# `Ndugueo.Deployment`: how a server is reached, as one stated fact

*Built 2026-10-11.*

## The defect

A login started at `http://localhost:19821` sets its state cookie on
`localhost`, sends the provider a `redirect_uri` on `127.0.0.1`, and fails with
*"no pending login for this state"*. Browsers scope cookies by origin, and those
are two origins. The fact that would have prevented it, *which origin is the
browser's*, lived as an opaque string in each app's config, and the dispatcher
never saw it.

## The decisions (2026-10-11)

1. **Every `App` states a `Deployment`.** There is no default, in line with
   `Ndugueo.Config`. A service with no browser-facing origin to canonicalise
   says so with `anyHost`, which takes a reason.
2. **`308` for `GET`/`HEAD` on a non-public origin, `421 Misdirected Request`
   for everything else** (RFC 9110 §15.4.9, §15.5.20). A navigation is
   redirected, so the page and any cookie it sets land on the public origin. An
   unsafe request is refused, not redirected. Fetch strips `Authorization` on a
   cross-origin redirect, so a bearer client would otherwise get a silent
   `401`. And a form `POST` on a non-public origin can only come from a page
   that the `GET` gate already stopped being served there.
3. **Internal origins are ACCEPTED, not redirected.** The deployment layer
   probes a node from inside its namespace with that node's real in-namespace
   `Host`, and peers reach each other the same way. Those requests come from
   no browser, carry no cookies a browser will later miss, and are served. The
   probe is not made to lie about where it stands.
4. **Proxied deployments are UNSTATABLE for now.** `HostSource` has one
   constructor, `direct`: the `Host` that reaches this process is the one the
   browser sent. That is true of compose's doors, which are L4 relays. It is
   false behind an nginx that rewrites `Host`, where this gate would loop.
   Rather than build `Forwarded`/PROXY-protocol support speculatively, the
   proxied case has no constructor. An operator cannot claim it, so cannot
   claim it wrongly.

## Naming: `anyHost`, not `internalOnly`

The decision was phrased as "an `.internalOnly` form for API-only services like
a service that sets no cookies. Such a service is not internal-only, though.
Its `/authorize` page is the
most browser-facing thing in the stack, reached at the published door, while
its back channel is reached at `localhost:9099`. What it actually is: **a
server that sets no cookies, so the origin a browser used strands nothing, and
that is legitimately reached under several names.** `anyHost reason` says that.
`internalOnly` would have been a false statement in a type, attached to the very
service the decision named. The substance of the decision (a form that does not
canonicalise, and must say why) is unchanged.

## What is provable, and what is not

Proved in `Ndugueo.OriginTheory`, kernel-checked:

* `admit` serves only a request naming an origin the deployment accepts. As a
  `Formality.Spec`, the counter is today's dispatcher, which serves every host.
* `Location` is `public.url target`, a function of the configuration and the
  path alone. **No request header reaches it**, so host-header injection into
  the redirect has no inhabitant.
* A request naming the public origin is served, so in a `direct` deployment
  the redirect converges in one hop.
* Only `GET`/`HEAD` are redirected.
* `handle` itself refuses before any handler. The dispatcher's *output* is the
  refusal value, the way `run_refuses_before_handler` constrains
  `AnyRoute.run`. It is not a fact about a helper the dispatcher might
  forget to call.
* A refusal's envelope carries no cookie.

Not provable, and stated as such:

* That the browser *follows* the `308` and then sends the public `Host`. That
  is the browser's behaviour. Covered by the live login a deployed site was
  measured with.
* That a deployment really is `direct`. That is a property of the network
  path, which no term can observe. It is why `HostSource` has no other
  constructor. A claim the code cannot check should at least be the only claim
  available.

TheoDD-comment-required: regression theorem added:
  `OriginTheory.handle_refuses_unnamed_origin` and `admitSpec`, whose counter
  is the pre-2026-10-11 serve-everything dispatcher. Checked by mutation.
-/

namespace Ndugueo

/-- **Whose `Host` reaches this process.** One constructor, deliberately
(decision 4 above). -/
inductive HostSource where
  /-- The `Host` this process receives is the one the browser sent. True of a
  browser talking to the socket, and of the deployment layer's published doors
  (L4 relays that do not touch HTTP). **False** behind any proxy that rewrites
  `Host`. Such a deployment cannot be stated, and the gate would loop under
  it. -/
  | direct
  deriving DecidableEq, Repr, Inhabited

/--
**How this server is reached.** Stated by the operator (or by
the deployment layer's wiring). Never invented.
-/
inductive Deployment where
  /--
  A browser-facing server.

  * `base`: the browser's origin. It is the redirect target, the base of every
    absolute URL (`redirect_uri` included), and through
    `Auth.Transport.ofPublic` it decides whether cookies are `Secure`.
  * `internal`: the origins in-instance callers use (health probes, peers).
    Accepted and served, never redirected. The deployment layer wires these from
    the canonical in-namespace port.
  -/
  | «public» (base : BaseUrl) (internal : List Origin) (hostSource : HostSource)
  /--
  Serves whatever `Host` it is reached by.

  `reason` is mandatory and greppable, following `Setting.derived` and
  `Tls.Policy.insecure`. It must say why serving every name strands nothing,
  which in practice means "this server sets no cookies".
  -/
  | anyHost (reason : String)

/-- Does a request naming `h` name an origin this deployment serves? A
request naming no authority names none, whatever the deployment
(rfc9110-7.4-1, below). -/
def Deployment.names : Deployment → Option RequestHost → Bool
  | _, none => false
  | .anyHost _, some _ => true
  | .public b internal _, some r => b.origin.namedBy r || internal.any (·.namedBy r)

/-- What the gate does with one request. -/
inductive Admission where
  /-- Named an origin we serve. Dispatch normally. -/
  | serve
  /-- A navigation to a non-public origin. `308` here. -/
  | redirect (location : String)
  /-- An unsafe request to a non-public origin. `421`, naming where to go. -/
  | misdirected (publicOrigin : String)
  /-- A request that names **no authority**: no absolute-form target, and no
  `Host` or an empty one (`RequestHost.of?` is `none`). `400`, whatever the
  deployment (rfc9110-7.4-1, below). -/
  | noAuthority
  deriving DecidableEq, Repr

/-- `GET` and `HEAD`: the navigations a browser makes when a person opens a
URL. These are the only ones redirected (decision 2). An unrecognised method
is `none` and is treated as unsafe. -/
def isNavigation : Option Method → Bool
  | some .get | some .head => true
  | _ => false

/-- The canonical URL for a request target: the public base plus the target's
path and query. A target that does not begin with `/` (the asterisk form) is
given one, so the authority in `Location` can only ever be the base's. -/
def canonicalLocation (b : BaseUrl) (target : String) : String :=
  b.url (if target.startsWith "/" then target else "/" ++ target)

/-! ## A request that names no authority (RFC 9110 §7.4, 2026-11-11)

"Unless the connection is from a trusted gateway, an origin server MUST reject
a request if any scheme-specific requirements for the target URI are not met"
(rfc9110-7.4-1). Ndugueo serves `http` and `https` only (`Scheme`), and both
schemes require a host: "A sender MUST NOT generate an "http" URI with an
empty host identifier. A recipient that processes such a URI reference MUST
reject it as invalid" (§4.2.1; §4.2.2 for `https`). A request whose target URI
has no authority — HTTP/1.0 without `Host`, or `Host:` with an empty value,
and no absolute-form target (RFC 9112 §3.3) — has an empty host.

Until 2026-11-11 a `public` deployment refused it only by accident (it names
no configured origin, so a `GET` was redirected and anything else got `421`)
and an `anyHost` deployment served it. Now `admit` answers `noAuthority` (`400`)
before it looks at the deployment, and `Deployment.names` holds of no
authority-less request, so `admit_serves_only_named` says it too. The scheme's
other requirement — `https` over a secured connection — is the operator's TLS
terminator in front of Ndugueo (`HostSource.direct`, the `operator` group of
`RFC9110-MATRIX.md`); a non-empty host is the one Ndugueo can check.

TheoDD-comment-required: regression theorem added — `admit_noAuthority` and
`OriginTheory.handle_noAuthority` (the dispatcher's own output), and it fails
under mutation (checked: the `none` clause of `admit` removed, `anyHost`
serves it again). -/

/--
**The gate.** Pure, and total over every input.

`target` is the request's path and query only, never its authority. That is
what makes `Location` independent of the request's headers: the only
request-derived input to `Location` is `target`, and the authority comes from
`b`.
-/
def admit : Deployment → Option Method → String → Option RequestHost → Admission
  | _, _, _, none => .noAuthority
  | .anyHost _, _, _, _ => .serve
  | .public b i s, m, target, h =>
      if (Deployment.public b i s).names h then .serve
      else if isNavigation m then .redirect (canonicalLocation b target)
      else .misdirected b.render

end Ndugueo
