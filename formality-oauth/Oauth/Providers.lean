-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc6749

public section
@[expose] section

/-!
# Choosing between providers

A relying party that supports more than one identity provider has to decide,
per login, which one to send the user to. The decision comes from the request,
and that is the dangerous part.

## The rule: a parameter SELECTS, it never SUPPLIES

`/login?provider=mock` picks an entry from a list fixed in configuration.
`/login?authorization_endpoint=https://evil.test/auth` would let the caller
choose where the user is sent — an open redirect that also harvests the
`client_id` and `state`, and looks like a working login until someone reads the
URL.

The difference is not a coding style. It is the difference between a closed
enumeration and an unbounded one, and it is the property `selectionIsClosed`
below states: whatever a caller passes, the result is either an entry that was
already in the registry or nothing at all.

## Why the callback needs this too

The callback receives `code` and `state` and must exchange the code at **the
same provider the login started with**. Getting that wrong sends an
authorization code — and the client secret used to redeem it — to the wrong
party.

It cannot be re-derived from the request: the callback URL is the same for every
provider, and the `iss` parameter (RFC 9207) is optional and, where present,
something to check rather than something to trust. So the provider's *issuer*
travels in the signed pending-login cookie, which the callback already reads and
verifies before doing anything else: `PendingLogin.issuer` carries it, and
the sign-in layer's callback plan finds the provider by it.

(A docstring describing a defence the code does not have is the defect hiding
in plain sight: the provider is carried by `PendingLogin.issuer`, and by no
process-global cell.)
-/

namespace Oauth

/-- A named provider: an identifier the request may mention, and the
configuration it selects. -/
structure Provider where
  /-- The name a `?provider=` parameter may carry. Compared exactly — no
  case-folding, no trimming, no Unicode normalisation. Every one of those is a
  place where two strings that look different compare equal, and a registry
  lookup is exactly where that must not happen. -/
  name : String
  config : OAuthConfig
  -- No `Inhabited`: OAuthConfig holds a ClientSecret, and a default-constructed
  -- one would be an empty secret that looks like a configured provider.

/-- The providers this deployment offers, and which one an unqualified `/login`
uses.

A list rather than a map because it is short, ordered, and the order is the
answer to "which is the default" — `default` is stated separately rather than
being "the first", so a reordering cannot silently change behaviour. -/
structure Registry where
  providers : List Provider
  /-- The name used when the request does not ask. Must be present in
  `providers`; `wellFormed` states that. -/
  defaultName : String

/-- Look a name up. `none` for anything not registered — the closed half of the
rule. -/
def Registry.find? (r : Registry) (name : String) : Option Provider :=
  r.providers.find? (fun p => p.name == name)

/-- Resolve an optional request parameter to a provider.

`none` parameter means the default. A parameter naming something unregistered
yields `none` — **refused, not defaulted**. Falling back to the default on an
unknown name would mean a typo silently logs you in somewhere else, and a
probe for `?provider=` would look like it succeeded. -/
def Registry.resolve (r : Registry) : Option String → Option Provider
  | Option.none => r.find? r.defaultName
  | some n => r.find? n

/-- A registry whose default is actually registered. -/
def Registry.wellFormed (r : Registry) : Prop :=
  (r.find? r.defaultName).isSome

end Oauth

namespace Oauth

/-! ## What the registry guarantees

The property that matters is *closure*: whatever a caller sends, the outcome is
an entry that was already configured, or nothing. An open redirect is exactly
the failure of that property. -/

/-- **Selection is closed.** Anything `resolve` returns was already in the
registry — a request cannot introduce a provider.

This is the theorem that separates "the parameter selects" from "the parameter
supplies", and it holds for *every* input string, not for a list of ones we
thought to try. -/
theorem resolve_mem (r : Registry) (req : Option String) (p : Provider)
    (h : r.resolve req = some p) : p ∈ r.providers := by
  cases req with
  | none => exact List.mem_of_find?_eq_some h
  | some n => exact List.mem_of_find?_eq_some h

/-- **An unregistered name is refused, not defaulted.**

Stated as: if the name is not found, nothing is returned. Falling back to the
default here would mean a typo logs you in somewhere else, and would make a
probe for `?provider=` indistinguishable from a success. -/
theorem resolve_unknown_is_none (r : Registry) (n : String)
    (h : r.find? n = Option.none) : r.resolve (some n) = Option.none := h

/-- The resolved provider is the one named. No prefix matching, no fuzzy
lookup: `?provider=idp` does not reach `idp-prod`. -/
theorem resolve_name_matches (r : Registry) (n : String) (p : Provider)
    (h : r.resolve (some n) = some p) : p.name = n := by
  have := List.find?_some h
  simpa using this

/-- With no parameter, the default is used. -/
theorem resolve_none_is_default (r : Registry) :
    r.resolve Option.none = r.find? r.defaultName := rfl

/-- A well-formed registry always resolves an unqualified `/login`. -/
theorem resolve_none_isSome (r : Registry) (h : r.wellFormed) :
    (r.resolve Option.none).isSome := h

/-! ## The spec, with a counterexample

`resolve_mem` is true of the real implementation. It is also true of a
resolver that refuses everything, which would be useless — so the theorem alone
does not show the property has teeth.

`Formality.Spec` requires exhibiting an implementation the property *rejects*.
The one below is not a strawman: "if the name is not registered, fall back to
the default" is a kindness someone adds on purpose, to stop a typo in a link
returning an error page. It is also how a probe for `?provider=` becomes
indistinguishable from a success, and how a user who meant the mock silently
authenticates against production. -/

/-- The property, over resolvers: an unregistered name yields nothing. -/
def RefusesUnknown (f : Registry → Option String → Option Provider) : Prop :=
  ∀ (r : Registry) (n : String), r.find? n = Option.none → f r (some n) = Option.none

/-- The plausible wrong resolver: unknown names fall back to the default. -/
def lenientResolve (r : Registry) : Option String → Option Provider
  | Option.none => r.find? r.defaultName
  | some n => (r.find? n).orElse (fun _ => r.find? r.defaultName)

/-- A registry with one provider, to witness the counterexample. -/
private def oneProvider (cfg : OAuthConfig) : Registry :=
  { providers := [{ name := "idp-prod", config := cfg }], defaultName := "idp-prod" }

theorem lenient_violates (cfg : OAuthConfig) : ¬ RefusesUnknown lenientResolve := by
  intro h
  have hne : (oneProvider cfg).find? "mock" = Option.none := by
    simp [Registry.find?, oneProvider]
  have := h (oneProvider cfg) "mock" hne
  simp [lenientResolve, Registry.find?, oneProvider] at this

/-- Bundled: the property, the real resolver, and a wrong one it rejects. -/
def resolveSpec (cfg : OAuthConfig) :
    Formality.Spec (Registry → Option String → Option Provider) :=
  { prop := RefusesUnknown
  , impl := Registry.resolve
  , satisfies := fun _ _ h => h
  , counter := lenientResolve
  , rejects := lenient_violates cfg }

end Oauth
