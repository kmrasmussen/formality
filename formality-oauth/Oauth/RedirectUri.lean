-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.Loopback
public import Spec
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Oauth.RedirectUri` — a redirect URI is `https`, or `http` to this machine

## The rule, and who states it

* **RFC 9700 §2.6** (the Security BCP): "authorization servers MUST NOT allow
  redirection URIs that use the http scheme except for native clients that use
  loopback interface redirection as described in Section 7.3 of [RFC8252]."
* **MCP authorization** (security considerations, communication security):
  "All redirect URIs MUST be either `localhost` or use HTTPS."
* **OAuth 2.1** folds RFC 9700 into the core: the same rule.

It is protocol-level — it constrains what a redirect URI *is*, for every
authorization server and every client — so it lives here, in formality-oauth,
and an authorization server builds its registered-redirect type on it. Configured
clients, environment-supplied clients and client-metadata documents all reach
a redirect URI through `RedirectUri.parse` and nothing else: one rule, not
three.

## The type

`RedirectUri` is a string with a proof that `classify` admits it, and
`classify` has exactly two successes (`RedirectTarget`):

* **`https host`** — RFC 3986 parsed (formality-rfc3986), scheme `https`
  (case-insensitively, RFC 3986 §3.1), a non-empty host (RFC 9110 §4.2.2: "A
  sender MUST NOT generate an "https" URI with an empty host identifier"),
  never an IPvFuture literal (RFC 3986 §3.2.2, "address mechanism not
  supported");
* **`loopback host`** — scheme `http` and a host that `Url.LoopbackHost`
  classifies as this machine *by value* (RFC 3986 §7.4): `127.0.0.0/8`,
  `::1`, or the name `localhost`.

Both refuse a **fragment** (RFC 6749 §3.1.2: "The endpoint URI MUST NOT include
a fragment component") and a **userinfo** (see the strengthening below). The
property is stated a second time, independently of `classify`, as
`HttpsOrLoopback` — over the parsed components, in the RFCs' words — and
`classify_sound` proves every admitted string has it. `Oauth.redirectSpec`
pins it with a counter: a classifier that admits `http://` to any host, which
is the mistake an authorization server makes when it checks only for a
fragment and a query.

TheoDD-comment-required: made unrepresentable — a registered-redirect type
whose only conditions are no fragment and no query admits
`http://evil.example/cb`. A type that extends `Oauth.RedirectUri` has no
inhabitant for `http` to a non-loopback host; `redirectSpec` (counter: the
weaker acceptance) states it.

## Decision: the name `localhost` is admitted (declared, pending acceptance)

| | |
|---|---|
| **What the standards say** | RFC 8252 §7.3 describes loopback redirection with IP literals (`http://127.0.0.1:{port}/{path}`, `http://[::1]:{port}/{path}`); §8.3: "use of localhost is NOT RECOMMENDED" (a resolver, firewall or hosts file may map it elsewhere, and the client may then listen on a different interface than the browser reaches). RFC 9700 §2.1 and §4.1.3 nevertheless speak of "localhost redirection URIs". MCP authorization says "MUST be either `localhost` or use HTTPS", and its Client ID Metadata Document section expects `localhost` redirect URIs. |
| **What we do** | `http://localhost…` (any case) is admitted, as `RedirectTarget.loopback .localhost` — a separate constructor from the two IP literals (`Url.LoopbackHost.isAddress`), so it is visible by type and is one arm of `classify` to change. |
| **Why** | Refusing it would refuse a conforming MCP peer — and a live one: Claude Code's pre-registered callback is `http://localhost:29871/callback` (an authorization server's `claudeCode` preset; Claude Code sends the `localhost` spelling, and exact comparison cannot substitute `127.0.0.1`). RFC 8252 §8.3's "NOT RECOMMENDED" binds the *client's* choice; an AS that admits the name contradicts no MUST. |
| **What it costs** | The §8.3 risk is real and is the client's: a host whose `localhost` does not resolve to loopback sends the code there. Tightening is one line (`ofComponents`' `http` arm: admit only `l.isAddress`) and breaks the `claude-code` preset, which `RedirectUri.localhost_admitted` pins so the break is not silent. |
| **Kind** | Interoperability decision within the standards (no MUST is relaxed). |
| **Accepted by** | Pending (the project maintainer). |

## Strengthening: no userinfo (declared, pending acceptance)

| | |
|---|---|
| **What the standard permits** | RFC 6749 §3.1.2 requires an absolute URI; RFC 3986 §3.2.1 allows `userinfo@` in its authority. |
| **What we do** | A redirect URI with a userinfo — any, including an empty one (`https://@host/`) — is refused at registration (`RedirectRefusal.userinfo`). |
| **The attack it blocks** | RFC 3986 §7.6 (semantic attacks): `https://claude.ai@evil.example/cb` reads as claude.ai and is evil.example; MCP authorization requires the AS to "clearly display the redirect URI hostname during authorization", which a userinfo exists to confuse. RFC 3986 §7.5 already calls a password in the userinfo "an error". No redirect endpoint needs credentials in its URI. |
| **Refines, not contradicts** | `HttpsOrLoopback` (the standards' property) does not mention userinfo; `classify_sound` shows everything admitted has it, so the refusal only narrows. The cost — a client registering a userinfo is refused — is paid at registration, visibly. |
| **Accepted by** | Pending (the project maintainer). |

## Decision: no private-use or other schemes (declared, pending acceptance)

| | |
|---|---|
| **What the standards say** | RFC 8252 §7.1 lets a native app register a private-use URI scheme redirect (`com.example.app:/oauth2redirect`); RFC 9700 §2.6 forbids only `http` outside loopback, so it permits those. MCP authorization: "All redirect URIs MUST be either `localhost` or use HTTPS" — it does not. |
| **What we do** | Only `https` and loopback `http` (`RedirectRefusal.scheme`). This is exactly MCP's rule, which this AS serves; it is stricter than RFC 9700 for a non-MCP native app. |
| **The attack it blocks** | A private-use scheme is claimed by whichever app registers it on the device (RFC 8252 §8.4: "it is not possible to ensure that the same scheme is not registered by another app"); `https` is bound to a host by DNS and a certificate, loopback to this machine. Every other scheme (`javascript:`, `data:`) is a browser-side hazard with no redirect endpoint behind it. |
| **What it costs** | An RFC 8252 §7.1 native client (not an MCP client) is refused, visibly, at registration (`RedirectUri.Examples.refused`'s `com.example.app` case). No client of this AS uses one. Admitting them is a third `RedirectTarget` constructor, not an edit to the other two. |
| **Kind** | Correctness for MCP (its MUST); a Formality strengthening relative to RFC 9700 alone. Refines both: `HttpsOrLoopback` implies RFC 9700 §2.6's property. |
| **Accepted by** | Pending (the project maintainer). |

## What is not here

* **Variable loopback ports** (RFC 8252 §7.3, RFC 9700 §2.1's exception to
  exact matching) are a *matching* rule, not a registration rule; they belong
  to the AS's matcher (RFC 9700 matrix W2) and read `RedirectTarget.loopback`.
* **"Native clients" only.** RFC 9700 §2.6 admits loopback `http` "for native
  clients"; the AS has no notion of a client's kind, so loopback `http` is
  admitted for every client. A web client registering `http://127.0.0.1/cb`
  can only redirect its own user's browser to that user's machine.
* **The client side** is this type end to end: an MCP client's
  configuration and attempt
  (`Oauth.PendingAuthorization.redirectUri`); the relying party's
  configuration (`Oauth.OAuthConfig.redirectUri`), pending login
  (`Oauth.PendingLogin.redirectUri`) and request
  (`Oauth.AuthorizationRequest.redirectUri`). A string becomes one only
  through `RedirectUri.parse`, where a deployment builds its configuration.
-/

namespace Oauth

open Rfc3986 (HostValue Components Authority UriReference)

/-- Why a string is not a redirect URI this layer admits. -/
inductive RedirectRefusal where
  /-- A `#` anywhere: RFC 6749 §3.1.2, "MUST NOT include a fragment component". -/
  | fragment
  /-- Not an RFC 3986 URI reference. -/
  | notUri
  /-- No scheme: RFC 6749 §3.1.2, "MUST be an absolute URI". -/
  | relative
  /-- No authority (`https:/cb`, `urn:…`): nothing to send the browser to. -/
  | noAuthority
  /-- A userinfo (`https://claude.ai@evil.example/`): the declared strengthening. -/
  | userinfo
  /-- `https://` with an empty host: RFC 9110 §4.2.2. -/
  | emptyHost
  /-- An IPvFuture literal: RFC 3986 §3.2.2, "address mechanism not supported". -/
  | addressMechanismNotSupported
  /-- `http` to a host that is not this machine: RFC 9700 §2.6, MCP. -/
  | httpNotLoopback (host : String)
  /-- Neither `https` nor `http`. -/
  | scheme (scheme : String)
  deriving DecidableEq, Repr

/-- What a refusal says to an operator. -/
def RedirectRefusal.describe : RedirectRefusal → String
  | .fragment => "a redirect URI must not contain a fragment (RFC 6749 §3.1.2)"
  | .notUri => "not an RFC 3986 URI"
  | .relative => "a redirect URI must be absolute (RFC 6749 §3.1.2)"
  | .noAuthority => "a redirect URI must name a host"
  | .userinfo => "a redirect URI must not contain a userinfo (user@host)"
  | .emptyHost => "an https redirect URI must have a non-empty host (RFC 9110 §4.2.2)"
  | .addressMechanismNotSupported => "an IPvFuture host is not supported (RFC 3986 §3.2.2)"
  | .httpNotLoopback h => s!"http is allowed only to a loopback host (127.0.0.0/8, [::1], localhost), not '{h}' (RFC 9700 §2.6)"
  | .scheme s => s!"a redirect URI must be https, or http to a loopback host, not '{s}:'"

/-- **Where a redirect URI may send the browser.** Exactly two kinds; there is
no constructor for `http` to another machine. -/
inductive RedirectTarget where
  /-- `https` to any host that has a value (never empty, never IPvFuture). -/
  | https (host : HostValue)
  /-- `http` to this machine (RFC 8252 §7.3; `localhost` by the decision in
  this module's header). -/
  | loopback (host : Url.LoopbackHost)
  deriving DecidableEq, Repr

/-- Classify a parsed URI's components. -/
def RedirectTarget.ofComponents (c : Components) : Except RedirectRefusal RedirectTarget :=
  match c.fragment, c.scheme, c.authority with
  | some _, _, _ => .error .fragment
  | none, none, _ => .error .relative
  | none, some _, none => .error .noAuthority
  | none, some s, some a =>
    if a.userinfo.isSome then .error .userinfo
    else if Rfc3986.Normalize.lowerString s = "https" then
      match a.hostValue with
      | .ipvFuture _ => .error .addressMechanismNotSupported
      | hv => if a.host = "" then .error .emptyHost else .ok (.https hv)
    else if Rfc3986.Normalize.lowerString s = "http" then
      match Url.LoopbackHost.ofHostValue? a.hostValue with
      | some l => .ok (.loopback l)
      | none => .error (.httpNotLoopback a.host)
    else .error (.scheme s)

/-- **The one classifier.** A `#` anywhere is refused before parsing (so the
character-level fact `noFragment` needs no grammar lemma); otherwise the
string is parsed by formality-rfc3986 and its components classified. -/
def classify (s : String) : Except RedirectRefusal RedirectTarget :=
  if '#' ∈ s.toList then .error .fragment
  else match UriReference.parse? s with
    | none => .error .notUri
    | some u => RedirectTarget.ofComponents u.toComponents

/-! ## The property, stated without `classify` -/

/-- **RFC 9700 §2.6 / MCP, in their own terms**: the string is an RFC 3986 URI
with no fragment and an authority, and it is `https` with a non-empty host or
`http` with a loopback host. Says nothing of userinfo — that is ours. -/
def HttpsOrLoopback (s : String) : Prop :=
  ∃ u : UriReference, UriReference.parse? s = some u ∧ u.fragment = none ∧
    ∃ sch a, u.scheme = some sch ∧ u.authority = some a ∧
      ((Rfc3986.Normalize.lowerString sch = "https" ∧ a.host ≠ "") ∨
        (Rfc3986.Normalize.lowerString sch = "http" ∧ Url.LoopbackHost.isLoopback a.hostValue = true))

theorem ofComponents_sound {c : Components} {t : RedirectTarget}
    (h : RedirectTarget.ofComponents c = .ok t) :
    c.fragment = none ∧ ∃ sch a, c.scheme = some sch ∧ c.authority = some a ∧ a.userinfo = none ∧
      ((Rfc3986.Normalize.lowerString sch = "https" ∧ a.host ≠ "" ∧ t = .https a.hostValue) ∨
        (Rfc3986.Normalize.lowerString sch = "http" ∧ ∃ l, Url.LoopbackHost.ofHostValue? a.hostValue = some l ∧ t = .loopback l)) := by
  unfold RedirectTarget.ofComponents at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i hf hs ha
    refine ⟨hf, _, _, hs, ha, ?_⟩
    split at h
    · cases h
    · rename_i hu
      refine ⟨by simpa using hu, ?_⟩
      split at h
      · rename_i hsch
        split at h
        · cases h
        · rename_i hv _
          split at h
          · cases h
          · rename_i hne
            cases h
            exact .inl ⟨hsch, hne, rfl⟩
      · split at h
        · rename_i hsch
          split at h
          · rename_i l hl
            cases h
            exact .inr ⟨hsch, l, hl, rfl⟩
          · cases h
        · cases h

/-- **Everything `classify` admits has the standards' property.** -/
theorem classify_sound {s : String} {t : RedirectTarget} (h : classify s = .ok t) : HttpsOrLoopback s := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i u hu
      obtain ⟨hf, sch, a, hs, ha, _, hk⟩ := ofComponents_sound h
      refine ⟨u, hu, hf, sch, a, hs, ha, ?_⟩
      rcases hk with ⟨h1, h2, _⟩ | ⟨h1, l, hl, _⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, by simp [Url.LoopbackHost.isLoopback, hl]⟩

/-- `classify` refuses anything with a `#`. -/
theorem classify_noFragment {s : String} {t : RedirectTarget} (h : classify s = .ok t) : '#' ∉ s.toList := by
  unfold classify at h
  split at h
  · cases h
  · assumption

/-! ## The type -/

/-- **A redirect URI**: `https` with a host, or `http` to this machine; no
fragment, no userinfo. The proof field is `classify`'s verdict, so a literal
discharges it with `kernel_decide` (`RedirectUri.ofLiteral`). -/
structure RedirectUri where
  uri : String
  admissible : (classify uri).toBool = true

instance : Repr RedirectUri := ⟨fun r _ => repr r.uri⟩

/-- Equality is equality of the URI: the proof field is a proposition. -/
instance : DecidableEq RedirectUri := fun a b =>
  if h : a.uri = b.uri then isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

namespace RedirectUri

/-- **The one constructor from a string**: every path from configuration, the
environment or a metadata document goes through it. -/
def parse (s : String) : Except RedirectRefusal RedirectUri :=
  match h : classify s with
  | .ok _ => .ok ⟨s, by simp [h, Except.toBool]⟩
  | .error e => .error e

/-- A literal, checked by the kernel at elaboration.

**`kernel_decide`, not `decide +kernel`, is load-bearing.** When `decide
+kernel` fails — a literal `classify` refuses — Lean 4.35 explains the failure
by re-reducing the instance with `whnf` in `MetaM`; on the RFC 3986 parser that
grew one Lean process to 23 GB. `kernel_decide` (formality-core) reports the
kernel's error and stops, so a refused literal is a compile error, not an
outage. -/
def ofLiteral (s : String) (h : (classify s).toBool = true := by kernel_decide) :
    RedirectUri := ⟨s, h⟩

theorem parse_uri {s : String} {r : RedirectUri} (h : parse s = .ok r) : r.uri = s := by
  unfold parse at h
  split at h
  · cases h; rfl
  · cases h

/-- **`parse` reads back every redirect URI** — the round trip a carrier
(the sign-in layer's sealed pending-login cookie) writes `uri` and reads it
through `parse`. -/
theorem parse_uri_self (r : RedirectUri) : parse r.uri = .ok r := by
  unfold parse
  split
  · rfl
  · rename_i e h; exact absurd r.admissible (by simp [h, Except.toBool])

theorem parse_ok_iff {s : String} : (parse s).toBool = (classify s).toBool := by
  unfold parse
  split <;> rename_i h <;> simp [h, Except.toBool]

theorem admissible_ok (r : RedirectUri) : ∃ t, classify r.uri = .ok t := by
  have := r.admissible
  cases h : classify r.uri with
  | ok t => exact ⟨t, rfl⟩
  | error e => rw [h] at this; cases this

/-- Where it sends the browser. -/
def target (r : RedirectUri) : RedirectTarget :=
  match h : classify r.uri with
  | .ok t => t
  | .error _ => absurd r.admissible (by simp [h, Except.toBool])

theorem classify_target (r : RedirectUri) : classify r.uri = .ok r.target := by
  unfold target
  split
  · assumption
  · rename_i h; exact absurd r.admissible (by simp [h, Except.toBool])

/-- **Every redirect URI is `https` with a host, or `http` to this machine** —
the standards' property, for every value of the type. -/
theorem httpsOrLoopback (r : RedirectUri) : HttpsOrLoopback r.uri :=
  classify_sound r.classify_target

/-- **No fragment** (RFC 6749 §3.1.2), as a fact about the characters. -/
theorem noFragment (r : RedirectUri) : '#' ∉ r.uri.toList :=
  classify_noFragment r.classify_target

/-- **RFC 6749 §3.1.2's absolute URI**: a scheme, and no fragment component. -/
theorem absolute (r : RedirectUri) :
    ∃ u : Rfc3986.UriReference, Rfc3986.UriReference.parse? r.uri = some u ∧
      u.scheme.isSome ∧ u.fragment = none := by
  obtain ⟨u, hu, hf, sch, _, hs, _⟩ := r.httpsOrLoopback
  exact ⟨u, hu, by simp [hs], hf⟩

end RedirectUri

/-! ## With teeth -/

/-- A redirect-URI classifier: what a layer admits, from a string. -/
abbrev RedirectClassifier := String → Bool

/-- **The property**: everything admitted is `https` or loopback `http`. -/
def AdmitsOnlyHttpsOrLoopback (k : RedirectClassifier) : Prop :=
  ∀ s, k s = true → HttpsOrLoopback s

/-- **The weaker rule, the counter**: an authorization server that
admitted any string without a `#` or a `?`, so `http://evil.example/cb` —
an authorization code in the clear, to anyone on the path — was registrable. -/
def fragmentAndQueryOnly : RedirectClassifier := fun s => !('#' ∈ s.toList) && !('?' ∈ s.toList)

theorem not_httpsOrLoopback_evil : ¬ HttpsOrLoopback "http://evil.example/cb" := by
  rintro ⟨u, hu, -, sch, a, hs, ha, h⟩
  have hp : UriReference.parse? "http://evil.example/cb" = some u := hu
  have hsch : u.scheme = some "http" ∧ u.authority.map Authority.hostValue = some (.regName "evil.example")
      ∧ u.authority.map Authority.host = some "evil.example" := by
    have e : (UriReference.parse? "http://evil.example/cb").map
        (fun v => (v.scheme, v.authority.map Authority.hostValue, v.authority.map Authority.host))
        = some (some "http", some (.regName "evil.example"), some "evil.example") := by kernel_decide
    rw [hp] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact e
  obtain ⟨h1, h2, _⟩ := hsch
  rw [hs] at h1; cases h1
  rw [ha] at h2; simp only [Option.map_some, Option.some.injEq] at h2
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · exact absurd h (by kernel_decide)
  · rw [h2] at h; exact absurd h (by kernel_decide)

/-- **A redirect URI is `https` or loopback `http`, with teeth** (RFC 9700
§2.6, MCP authorization). The counter is the weaker rule above; `http://evil.example/cb` separates them. -/
def redirectSpec : Formality.Spec RedirectClassifier where
  prop := AdmitsOnlyHttpsOrLoopback
  impl := fun s => (classify s).toBool
  satisfies := by
    intro s h
    cases hc : classify s with
    | ok t => exact classify_sound hc
    | error e => simp only [hc, Except.toBool] at h; cases h
  counter := fragmentAndQueryOnly
  rejects := fun h => not_httpsOrLoopback_evil (h _ (by decide))

/-! ## Examples, evaluated by the kernel -/

namespace RedirectUri.Examples

/-! Every example is `kernel_decide`, not `decide +kernel`: a regression that
makes one false must be a compile error, and under `decide +kernel` it was a
16 GB OOM (measured 2026-11-09 by mutating `ofComponents`' `http` arm). -/

set_option maxRecDepth 100000

/-- `classify`'s verdict as a `Sum` (core has no `DecidableEq (Except ε α)`). -/
def verdict (s : String) : RedirectRefusal ⊕ RedirectTarget :=
  match classify s with
  | .ok t => .inr t
  | .error e => .inl e

/-- The live callbacks and the loopback spellings are admitted, each with the
target it is. -/
theorem admitted :
    verdict "https://claude.ai/api/mcp/auth_callback" = .inr (.https (.regName "claude.ai"))
      ∧ verdict "http://127.0.0.1:8080/callback" = .inr (.loopback (.ipv4 2130706433))
      ∧ verdict "http://[::1]:8080/callback" = .inr (.loopback .ipv6)
      ∧ verdict "HTTPS://Client.Example/cb" = .inr (.https (.regName "client.example"))
      ∧ verdict "https://127.0.0.1/cb" = .inr (.https (.ipv4 2130706433)) := by
  kernel_decide

/-- **The `localhost` decision, pinned**: Claude Code's fixed callback
(an authorization server's `claudeCode` preset) is admitted as the NAME
`localhost`, not as an address. Tightening to RFC 8252 §8.3's IP literals
breaks this theorem, and that preset with it. -/
theorem localhost_admitted :
    verdict "http://localhost:29871/callback" = .inr (.loopback .localhost) := by
  kernel_decide

/-- The refusals, each with its reason. -/
theorem refused :
    verdict "http://evil.example/cb" = .inl (.httpNotLoopback "evil.example")
      ∧ verdict "http://127.0.0.1.evil.example/cb" = .inl (.httpNotLoopback "127.0.0.1.evil.example")
      ∧ verdict "http://localhost.evil.example/cb" = .inl (.httpNotLoopback "localhost.evil.example")
      ∧ verdict "http://[::2]/cb" = .inl (.httpNotLoopback "[::2]")
      ∧ verdict "https://claude.ai/cb#x" = .inl .fragment
      ∧ verdict "https://claude.ai@evil.example/cb" = .inl .userinfo
      ∧ verdict "https://@claude.ai/cb" = .inl .userinfo
      ∧ verdict "https:///cb" = .inl .emptyHost
      ∧ verdict "https://[v1.x]/cb" = .inl .addressMechanismNotSupported
      ∧ verdict "/cb" = .inl .relative
      ∧ verdict "https:/cb" = .inl .noAuthority
      ∧ verdict "javascript://claude.ai/%0Aalert(1)" = .inl (.scheme "javascript")
      ∧ verdict "com.example.app://cb" = .inl (.scheme "com.example.app")
      ∧ verdict "https://claude.ai/a b" = .inl .notUri := by
  kernel_decide

end RedirectUri.Examples

end Oauth
