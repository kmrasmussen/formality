-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
import all Ndugueo.Async
import all Ndugueo.Deployment
import all Ndugueo.Diagnostics
import all Ndugueo.Error
import all Ndugueo.Event
import all Ndugueo.Observable
import all Ndugueo.OpenApi
import all Ndugueo.Origin
import all Ndugueo.Reads
import all Ndugueo.Ready
import all Ndugueo.Route
import all Ndugueo.Schema
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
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
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section

/-!
# `Ndugueo.OriginTheory`: what the canonical-origin gate guarantees

The theorems for `Ndugueo.Origin`, `Ndugueo.Deployment` and the gate's
verdict, `admit` (the native `handle`'s are in `ndugueo-native`'s
`NdugueoNative.Theory`). Each was broken once by mutation before it was
trusted. The mutations are listed in the commit that introduced this file.

Two kinds of statement appear here, and they are kept apart on purpose:

* **Quantified, kernel-checked** (§2–§4): about `admit` for every
  deployment, method, target and request host. These are the guarantees.
* **Concrete, `native_decide`** (§1): about how Std's parser normalises
  particular spellings. `Origin.parse?` runs Std's `Parsec`, which the kernel
  does not reduce — its loops (`Std.Internal.Parsec.manyCore`,
  `ByteArray.takeWhile`, …) are `partial def`s, which have no kernel body at
  all — so these rest on `Lean.ofReduceBool`. They pin the spellings that
  matter, the ones from the incidents, rather than claiming a general
  parser law. A general `parse ∘ render = id` over Std's parser is **not
  proved**: the obstacle is that Std's `Parsec` combinators are not stated with
  lemmas this tree could build on. (`parseIPv4` had the same status until
  2026-11-15, when it moved onto `formality-rfc3986`'s structurally recursive
  `IPv4address` matcher and its spot checks became `kernel_decide`; doing the
  same for `Origin.parse?` means parsing the authority with RFC 3986 rather
  than with the parser `Std.Http` validates requests with — a design choice,
  recorded as an open question.)
-/

namespace Ndugueo

/-! ## 1. Spellings: equal origins are equal values -/

/-- Host case and an explicit default port do not make a different origin
(RFC 3986 §3.2.2, §6.2.3). Before 2026-10-11 these compared as different
strings. -/
theorem origin_normalises_case_and_default_port :
    Origin.parse? "http://Example.COM" = Origin.parse? "http://example.com:80"
    ∧ (Origin.parse? "http://example.com").isSome = true
    ∧ Origin.parse? "https://h.example" = Origin.parse? "https://h.example:443" := by
  native_decide

/-- **The incident's two spellings are two origins**, which is the whole
reason the gate exists. -/
theorem localhost_is_not_127 :
    Origin.parse? "http://localhost:19821" ≠ Origin.parse? "http://127.0.0.1:19821" := by
  native_decide

/-- One spelling per configured origin: no trailing slash, no path, no empty
port, no userinfo, no query, and only `http`/`https`. -/
theorem origin_refuses_other_spellings :
    (Origin.parse? "http://h.example/").isNone = true
    ∧ (Origin.parse? "http://h.example/app").isNone = true
    ∧ (Origin.parse? "http://h.example:").isNone = true
    ∧ (Origin.parse? "http://u@h.example").isNone = true
    ∧ (Origin.parse? "http://h.example?x=1").isNone = true
    ∧ (Origin.parse? "ftp://h.example").isNone = true := by
  native_decide

/-- **Regression: the IPv6 `mismatchWarning?` defect.** `[::1]` against a
`127.0.0.1` bind is the incident in IPv6 clothing, and the old
`splitOn ":"` read its host as `"["` and said nothing. -/
theorem mismatch_warns_on_ipv6_loopback :
    ((BaseUrl.parse? "http://[::1]:19821").map
      (fun b => (BaseUrl.mismatchWarning? b (Bind.loopback 19821)).isSome)) = some true := by
  native_decide

/-- A `BaseUrl`'s written form parses back to its own origin. That is the
link between the string that goes into `Location`/`redirect_uri` and the value
the gate compares. Quantified over every `BaseUrl`, because `parse?` is the
only mint. -/
theorem baseUrl_written_parses_to_origin (s : String) (b : BaseUrl)
    (h : BaseUrl.parse? s = some b) : Origin.parse? b.render = some b.origin := by
  unfold BaseUrl.parse? at h
  cases ho : Origin.parse? s with
  | none => simp [ho] at h
  | some o =>
      simp [ho] at h
      subst h
      simp [BaseUrl.render, ho]

/-! ## 2. `admit`: the gate as a pure function -/

/-- **A request that names no origin we serve is never served.** This holds
for every deployment, method, target and host. It is the property; `admitSpec`
below shows it has teeth. -/
def ServesOnlyNamed
    (f : Deployment → Option Method → String → Option RequestHost → Admission) : Prop :=
  ∀ d m t h, f d m t h = .serve → d.names h = true

theorem admit_serves_only_named : ServesOnlyNamed admit := by
  intro d m t h hs
  cases h with
  | none => cases d <;> simp [admit] at hs
  | some r =>
  cases d with
  | anyHost x => rfl
  | «public» b i s =>
      simp only [admit] at hs
      by_cases hn : (Deployment.public b i s).names (some r) = true
      · exact hn
      · simp only [hn] at hs
        by_cases hv : isNavigation m = true <;> simp [hv] at hs

/-- The pre-2026-10-11 dispatcher, as an admission function: serve everything.
This is not a strawman. It is the framework as it shipped, and the reason
`localhost` broke login. -/
def serveEverything : Deployment → Option Method → String → Option RequestHost → Admission :=
  fun _ _ _ _ => .serve

/-- **The spec.** `admit` satisfies `ServesOnlyNamed`. Today's dispatcher does
not: a `public` deployment and a request naming no host at all are served. -/
def admitSpec : Formality.Spec
    (Deployment → Option Method → String → Option RequestHost → Admission) :=
  { prop := ServesOnlyNamed
  , impl := admit
  , satisfies := admit_serves_only_named
  , counter := serveEverything
  , rejects := by
      intro h
      have hb : (BaseUrl.parse? "http://127.0.0.1:19821").isSome = true := by native_decide
      match hp : BaseUrl.parse? "http://127.0.0.1:19821" with
      | none => rw [hp] at hb; simp at hb
      | some b =>
          have := h (.public b [] .direct) (some .get) "/" none rfl
          simp [Deployment.names] at this }

/-- **rfc9112-3.2.2-5: an absolute-form target's authority wins over `Host`.**
RFC 9112 §3.2.2: "When an origin server receives a request with an
absolute-form of request-target, the origin server MUST ignore the received
Host header field (if any) and instead use the host information of the
request-target." Whatever `Host` fields arrived, the authority Ndugueo's
origin gate judges is the target's. -/
theorem RequestHost.of?_absoluteForm (target : Std.Http.RequestTarget)
    (hostFields : Array Std.Http.Header.Value) (a : Std.Http.URI.Authority)
    (ha : target.authority? = some a) :
    RequestHost.of? target hostFields = some { host := .ofStd a.host, port := a.port } := by
  simp [RequestHost.of?, ha]

/-- **`Location` is the public base plus the target, and nothing else.** No
request header reaches it, so a forged `Host` or `X-Forwarded-Host` cannot
steer the redirect. Host-header injection has no inhabitant. -/
theorem admit_location (b : BaseUrl) (i : List Origin) (s : HostSource)
    (m : Option Method) (t : String) (h : Option RequestHost) (loc : String)
    (hr : admit (.public b i s) m t h = .redirect loc) :
    loc = canonicalLocation b t := by
  cases h with
  | none => simp [admit] at hr
  | some r =>
  simp only [admit] at hr
  by_cases hn : (Deployment.public b i s).names (some r) = true
  · simp [hn] at hr
  · by_cases hv : isNavigation m = true
    · simp [hn, hv] at hr; exact hr.symm
    · simp [hn, hv] at hr

/-- The same fact, phrased as independence: two requests differing only in
what host they name are redirected, if at all, to the same place. -/
theorem admit_location_independent_of_host (d : Deployment) (m : Option Method)
    (t : String) (h₁ h₂ : Option RequestHost) (l₁ l₂ : String)
    (r₁ : admit d m t h₁ = .redirect l₁) (r₂ : admit d m t h₂ = .redirect l₂) :
    l₁ = l₂ := by
  cases d with
  | anyHost r => cases h₁ <;> simp [admit] at r₁
  | «public» b i s =>
      rw [admit_location b i s m t h₁ l₁ r₁, admit_location b i s m t h₂ l₂ r₂]

/-- **One hop converges in a `direct` deployment.** A request naming the
public origin is served, so a browser that followed the `308` (and, `direct`,
whose `Host` arrives unchanged) is not redirected again. -/
theorem redirect_converges (b : BaseUrl) (i : List Origin)
    (m : Option Method) (t : String) :
    admit (.public b i .direct) m t (some b.origin.asRequestHost) = .serve := by
  simp [admit, Deployment.names, Origin.namedBy, Origin.asRequestHost, RequestHost.portFor]

/-- And the redirect points at the public origin: `Location` begins with the
base as written, which parses to `b.origin` (`baseUrl_written_parses_to_origin`). -/
theorem canonicalLocation_starts_with_base (b : BaseUrl) (t : String) :
    ∃ rest, canonicalLocation b t = b.render ++ rest :=
  ⟨_, rfl⟩

/-- **Internal origins are served, not redirected** (decision 3). A compose
probe that sends its real in-namespace `Host` gets the page. -/
theorem internal_origin_is_served (b : BaseUrl) (i : List Origin) (s : HostSource)
    (o : Origin) (ho : o ∈ i) (m : Option Method) (t : String) :
    admit (.public b i s) m t (some o.asRequestHost) = .serve := by
  have hn : o.namedBy o.asRequestHost = true := by
    simp [Origin.namedBy, Origin.asRequestHost, RequestHost.portFor]
  have hany : i.any (·.namedBy o.asRequestHost) = true :=
    List.any_eq_true.mpr ⟨o, ho, hn⟩
  simp [admit, Deployment.names, hany]

/-- **Only navigations are redirected** (decision 2). A `POST` to a non-public
origin is refused with `421`, never sent on a cross-origin redirect that would
strip its `Authorization`. -/
theorem only_navigations_redirect (d : Deployment) (m : Option Method) (t : String)
    (h : Option RequestHost) (loc : String) (hr : admit d m t h = .redirect loc) :
    isNavigation m = true := by
  cases h with
  | none => cases d <;> simp [admit] at hr
  | some x =>
  cases d with
  | anyHost r => simp [admit] at hr
  | «public» b i s =>
      simp only [admit] at hr
      by_cases hn : (Deployment.public b i s).names (some x) = true
      · simp [hn] at hr
      · by_cases hv : isNavigation m = true
        · exact hv
        · simp [hn, hv] at hr

/-- `anyHost` serves everything. That is the whole meaning of the
constructor, and why it demands a reason.

**An unfolding lemma, and `fl-vacuity` says so.** It restates `admit`'s first
clause and would hold of any body with that clause. It is kept as the written
statement of what the constructor means, not as a guarantee. The guarantees
are `admitSpec` and `respondGated_refused` (with the native host's
`handle_refuses_unnamed_origin`, in `NdugueoNative.Theory`). -/
theorem anyHost_serves (r : String) (m : Option Method) (t : String)
    (h : RequestHost) : admit (.anyHost r) m t (some h) = .serve := by
  simp [admit]

/-- **rfc9110-7.4-1: a request that names no authority is refused**, by every
deployment, whatever its method and target: an `http(s)` target URI with no
host breaks the scheme's requirement (§4.2.1, §4.2.2), and §7.4 says reject.
`anyHost` served it until 2026-11-11. -/
theorem admit_noAuthority (d : Deployment) (m : Option Method) (t : String) :
    admit d m t none = .noAuthority := by
  cases d <;> rfl

/-! ## 3. The dispatcher: `handle` itself refuses

For every host, `Ndugueo.Dispatch.respondGated_refused`: the gate's refusal is
the dispatcher's whole answer. The same three facts about the native host's
own `handle` (`handle_refuses_unnamed_origin`, `handle_admits_named`,
`handle_noAuthority`) moved with the native server to `ndugueo-native`
(`NdugueoNative.Theory`), since `handle` is that package's. -/

/-- The `noAuthority` refusal is a `400` (RFC 9110 §15.5.1). -/
theorem noAuthority_status : (refusalResult .noAuthority).envelope.status = some .badRequest := rfl

/-- **A refusal sets no cookie.** The envelope `handle` sends a refused request
has an empty `cookies` list, and `envelopeResponse` plans `Set-Cookie` only from
that list (`safeHeaders` drops any `set-cookie` written as a plain header, and
the refusal writes none). So the state cookie of the 2026-09-16 incident cannot
be set on a non-public origin. -/
theorem refusal_sets_no_cookie (a : Admission) :
    (refusalResult a).envelope.cookies = [] ∧ (refusalResult a).envelope.headers = [] := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- A redirect is a `308`, which preserves the method. A `302` or `303` here
would be harmless for `GET` but is the wrong claim, and the status is what a
client acts on. -/
theorem redirect_is_permanent (l : String) :
    (refusalResult (.redirect l)).envelope.status = some .permanentRedirect
    ∧ (refusalResult (.redirect l)).envelope.location = some l := ⟨rfl, rfl⟩

end Ndugueo
