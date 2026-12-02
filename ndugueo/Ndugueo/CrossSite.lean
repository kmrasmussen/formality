-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Reads
public import Ndugueo.Origin
public import Rfc9110
public import Spec

public section
@[expose] section

/-!
# `Ndugueo.CrossSite` — safe methods, and whether an unsafe request came from this site

Two facts every cookie-authenticated site needs, in the framework rather than
in each site.

## Safe methods (RFC 9110 §9.2.1)

`Method.isSafe` (in `Ndugueo.OpenApi`, beside `Method`) is §9.2.1's
classification restricted to the methods a route can have, and
`Method.isSafe_rfc9110` (also in `Ndugueo.OpenApi`) ties it to `Rfc9110.Method.isSafe`, the
whole standard's table, so the two are one fact.

A user agent sends a safe request speculatively and from anywhere: a prefetch,
a crawler, `<img src>` on another site. That is why §9.2.1 says an unsafe
action "MUST" be disallowed on one, and why a state change a user did not ask
for (signing them out, creating their account row) must not hang off `GET`.

## Did this unsafe request come from a page of this site?

An unsafe request (`POST`) carrying an ambient credential (a cookie) can be
sent by any page on the web, by a form it auto-submits: cross-site request
forgery. `SameSite=Lax` keeps the session cookie off a cross-site `POST`, which
is enough for a route that needs the session to act. It is **not** enough for a
route whose action does not need the cookie at all — `POST /logout` clears the
cookie without reading it, and a browser applies a `Set-Cookie` from the
response to a cross-site top-level form submission. So such a route must ask
the request where it came from.

A browser answers in two headers it sets itself, which a page cannot forge:

* **`Sec-Fetch-Site`** (W3C Fetch Metadata Request Headers §2.1): `same-origin`,
  `same-site`, `cross-site` or `none`. Sent to every potentially trustworthy
  URL (https, and loopback over http) by every current engine. It does not
  depend on the page's `Referrer-Policy`.
* **`Origin`** (RFC 6454 §7; the Fetch standard's "append a request `Origin`
  header"): sent on every `POST`, but serialised as `null` when the page that
  sent it has `Referrer-Policy: no-referrer` — which the sign-in pages do
  (`Auth.routes_pages_confined`). So `Origin` alone would refuse our own forms.

`sameOriginRequest` admits a request on **positive evidence only**:
`Sec-Fetch-Site: same-origin`, or — where the browser sent no `Sec-Fetch-Site`
(plain http to a non-loopback host, an engine that predates it) — an `Origin`
equal to the deployment's own. A request carrying neither is refused.

That last refusal is a **Formality strengthening** over the most common
published rule. Go's `net/http.CrossOriginProtection` (Go 1.25) and the OWASP
CSRF cheat sheet's Fetch-Metadata section both admit a request with neither
header, reasoning that it did not come from a browser and so carries no ambient
credential to abuse. That is true of curl, and it is also true of a request a
privacy proxy or an extension stripped. We refuse it because a route that
needs this guard is one a non-browser client has no reason to call (a
non-browser client signs out by forgetting its cookie). The `Spec` below has
exactly that permissive rule as its counter; a flashcard app's `originSpec` is
same strengthening for `Origin` alone, and could move onto this guard.

TheoDD-comment-required: not provable — that a browser sets these headers
truthfully, and that a page cannot set them, is the Fetch standard's promise
about user agents (forbidden request-header names), outside any Lean program.
Stated here as the assumption; what IS proved is that the decision admits
nothing but that evidence (`sameOriginSpec`).
-/

namespace Ndugueo

namespace CrossSite

/-- `Sec-Fetch-Site` (W3C Fetch Metadata Request Headers §2.1). -/
def fetchSiteHeader : Std.Http.Header.Name := ⟨"sec-fetch-site", by decide, by decide⟩

/-- `Origin` (RFC 6454 §7). -/
def originHeader : Std.Http.Header.Name := ⟨"origin", by decide, by decide⟩

/-- What a route declares to be judged by `sameOriginRequest`: both headers,
optional (an absent one is evidence of nothing, and the decision says what that
means), each a singleton (a repeated one is refused, never resolved). -/
def reads : Reads :=
  [ .plainHeader fetchSiteHeader
      (description := some "Set by the browser (W3C Fetch Metadata). A state change is admitted only when it is `same-origin`, or when it is absent and `Origin` is this site's.")
  , .plainHeader originHeader
      (description := some "Set by the browser (RFC 6454). Consulted only when `Sec-Fetch-Site` is absent; must equal this site's origin.") ]

/-- The value of `Sec-Fetch-Site` (Fetch Metadata §2.1: "cross-site",
"same-origin", "same-site", "none"). -/
inductive FetchSite where
  | crossSite
  | sameOrigin
  | sameSite
  /-- The user started it (the address bar, a bookmark), not a page. -/
  | userInitiated
  deriving DecidableEq, Repr

/-- The header's value, exactly as the standard spells it; anything else is
`none` and is refused like a cross-site request. -/
def FetchSite.parse? : String → Option FetchSite
  | "cross-site" => some .crossSite
  | "same-origin" => some .sameOrigin
  | "same-site" => some .sameSite
  | "none" => some .userInitiated
  | _ => none

/-- **Did this unsafe request come from a page of this site?**

`site` is the deployment's own origin, when the application has said what it
is; `none` means only `Sec-Fetch-Site` can admit. `fetchSite` and `origin` are
the two headers, as `RequestContext.header` reads them.

`same-site` is refused: a sibling subdomain is another site's code, and the
session cookie's `__Host-` prefix exists precisely so a sibling cannot speak
for this origin. `none` (user-initiated) is refused: a `POST` is not something
a user types into an address bar. -/
def sameOriginRequest (site : Option Origin) (fetchSite origin : Single String) : Bool :=
  match fetchSite with
  | .one v => FetchSite.parse? v == some .sameOrigin
  | .absent =>
    match site, origin with
    | some s, .one o => Origin.parse? o == some s
    | _, _ => false
  | _ => false

/-- What admitting a request requires: the browser's own word. -/
def Evidence (site : Option Origin) (fetchSite origin : Single String) : Prop :=
  FetchSite.parse? <$> fetchSite.toOption = some (some .sameOrigin)
  ∨ (fetchSite = .absent ∧ ∃ s v, site = some s ∧ origin = .one v ∧ Origin.parse? v = some s)

/-- **`sameOriginRequest` admits only on evidence.** -/
theorem sameOriginRequest_evidence (site : Option Origin) (fs o : Single String)
    (h : sameOriginRequest site fs o = true) : Evidence site fs o := by
  unfold sameOriginRequest at h
  cases fs with
  | one v =>
    left
    simp only [beq_iff_eq] at h
    simp [Single.toOption, h]
  | absent =>
    right
    refine ⟨rfl, ?_⟩
    cases site with
    | none => simp at h
    | some s =>
      cases o with
      | one v => exact ⟨s, v, rfl, rfl, by simpa using h⟩
      | _ => simp at h
  | _ => simp at h

/-- A cross-site request is refused, whatever `Origin` says. -/
theorem sameOriginRequest_crossSite (site : Option Origin) (o : Single String) :
    sameOriginRequest site (.one "cross-site") o = false := rfl

/-- A same-site (sibling subdomain) request is refused. -/
theorem sameOriginRequest_sameSite (site : Option Origin) (o : Single String) :
    sameOriginRequest site (.one "same-site") o = false := rfl

/-- **A request with neither header is refused.** -/
theorem sameOriginRequest_bare (site : Option Origin) :
    sameOriginRequest site .absent .absent = false := by
  cases site <;> rfl

/-- An `Origin` that is not an origin — `null`, which a `no-referrer` page or a
sandboxed frame sends — is refused when `Sec-Fetch-Site` is absent. -/
theorem sameOriginRequest_unparsed (site : Option Origin) (v : String)
    (h : Origin.parse? v = none) : sameOriginRequest site .absent (.one v) = false := by
  cases site <;> simp [sameOriginRequest, h]

/-- The plausible permissive rule: Go 1.25's `CrossOriginProtection` and OWASP's
Fetch-Metadata guidance admit a request carrying neither header, as "not from a
browser". -/
def admitsBare (site : Option Origin) (fetchSite origin : Single String) : Bool :=
  match fetchSite, origin with
  | .absent, .absent => true
  | _, _ => sameOriginRequest site fetchSite origin

/-- **The guard admits only on the browser's evidence.** Counter: the
permissive rule, which admits a request that says nothing about where it came
from. -/
def sameOriginSpec : Formality.Spec (Option Origin → Single String → Single String → Bool) where
  prop := fun f => ∀ site fs o, f site fs o = true → Evidence site fs o
  impl := sameOriginRequest
  satisfies := sameOriginRequest_evidence
  counter := admitsBare
  rejects := fun h => by
    have := h none .absent .absent rfl
    rcases this with h₁ | ⟨_, s, _, hs, _⟩
    · simp [Single.toOption] at h₁
    · cases hs

end CrossSite

end Ndugueo
