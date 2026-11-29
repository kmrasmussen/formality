-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Oauth.Rfc.Cimd -- shake: keep
public import Oauth.Rfc.Cimd

public section
@[expose] section

/-!
# `Oauth.ClientId` — the one type a grant, a token and a code name a client by

RFC 6749 §2.2: "The client identifier is a string" — and in this tree it was
one, in four places (`OauthAs.Client.id`, the code row, `Authz.Grant.client`,
`Oauth.AccessToken.AccessClaims.clientId`), each a `String` that could be
compared with a tenant, a subject or a resource by mistake, and that said
nothing about *what kind* of identifier it was.

`ClientId` is the identifier with its shape known:

* `url u` — a client identifier URL (draft-ietf-oauth-client-id-metadata-document-02
  §3): the client registered itself by publishing the document at `u`;
* `opaque s` — anything else (pre-registered, RFC 6749 §2.2), carrying the proof
  that `s` is **not** a client identifier URL.

The proof field is what makes the wire form a bijection: every string reads as
exactly one `ClientId` (`ofWire`), and every `ClientId` prints as exactly one
string (`wire`), with `ofWire_wire` and `wire_ofWire`. So comparing two
`ClientId`s is comparing the strings the protocol carries (`wire_injective`)
— simple string comparison, as RFC 6749 and the draft (§3) require — and a
token's `client_id` claim decodes to the same value the grant was issued to.

## What it does not say

How the client was *established* at a given AS. A configured client whose
identifier happens to be URL-shaped reads as `url _` here; `OauthAs.classify`
decides that configuration wins over fetching. The type is about the
identifier, not the registration.
-/

namespace Oauth

open Oauth.Cimd

inductive ClientId where
  | url (u : ClientIdUrl)
  | opaque (s : String) (notUrl : isClientIdUrl s = false)

namespace ClientId

/-- The identifier as the protocol carries it. -/
def wire : ClientId → String
  | .url u => u.url
  | .opaque s _ => s

/-- **Read an identifier from the wire.** Total: every string is a client
identifier of exactly one shape. -/
def ofWire (s : String) : ClientId :=
  match h : ClientIdUrl.parse s with
  | .ok u => .url u
  | .error _ => .opaque s (by simp [isClientIdUrl, h, Except.toBool])

/-- **Not `https://`, not a client identifier URL** (CIMD §3 requires the
`https` scheme, as written: `ClientIdUrl.url_startsWith`). -/
theorem not_url_of_not_https {s : String} (h : s.startsWith "https://" = false) :
    isClientIdUrl s = false := by
  cases hp : ClientIdUrl.parse s with
  | error => simp [isClientIdUrl, hp, Except.toBool]
  | ok c =>
    have := ClientIdUrl.url_startsWith c
    rw [ClientIdUrl.url_parse hp, h] at this; cases this

/-- **A pre-registered (RFC 6749 §2.2) identifier**, with the proof that it is
not URL-shaped discharged on its prefix (`by simp`). The constructor for
configured clients and fixtures: unlike `ofWire`, its `wire` reduces in the
kernel, so a fixture's decisions can be `decide`d. `ofWire_ofOpaque` says it
is the identifier `ofWire` reads. -/
def ofOpaque (s : String) (h : s.startsWith "https://" = false := by simp) : ClientId :=
  .opaque s (not_url_of_not_https h)

theorem wire_ofWire (s : String) : (ofWire s).wire = s := by
  unfold ofWire
  split
  · rename_i u h; exact ClientIdUrl.url_parse h
  · rfl

theorem ofWire_wire : ∀ c : ClientId, ofWire c.wire = c
  | .url u => by
    simp only [wire, ofWire]
    split
    · rename_i u' h; rw [ClientIdUrl.parse_url] at h; cases h; rfl
    · rename_i e h; rw [ClientIdUrl.parse_url] at h; cases h
  | .opaque s h => by
    simp only [wire, ofWire]
    split
    · rename_i u' hp; simp [isClientIdUrl, hp, Except.toBool] at h
    · rfl

theorem ofWire_ofOpaque (s : String) (h : s.startsWith "https://" = false) :
    ofWire s = ofOpaque s h := by
  have := ofWire_wire (ofOpaque s h); simpa [wire, ofOpaque] using this

/-- **Equal identifiers are equal strings, and conversely.** -/
theorem wire_injective {a b : ClientId} (h : a.wire = b.wire) : a = b := by
  rw [← ofWire_wire a, ← ofWire_wire b, h]

instance : DecidableEq ClientId := fun a b =>
  if h : a.wire = b.wire then isTrue (wire_injective h) else isFalse (fun e => h (e ▸ rfl))

instance : Repr ClientId := ⟨fun c _ => repr c.wire⟩
instance : ToString ClientId := ⟨wire⟩

/-- Did this client register by publishing a metadata document? -/
def isDocument : ClientId → Bool
  | .url _ => true
  | .opaque _ _ => false

end ClientId

#guard (ClientId.ofWire "https://app.example.com/oauth/client-metadata.json").isDocument
#guard !(ClientId.ofWire "demo-agent").isDocument
#guard (ClientId.ofWire "demo-agent").wire == "demo-agent"

end Oauth
