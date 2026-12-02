-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.TransportCore
public import HttpClient.SpecialUse
public import Spec

public section
@[expose] section

/-!
# `HttpClient.Confidential` — a transport fit to carry a credential (RFC 6750 §5.2, §5.3)

formality-tls's `ConfidentialCore` until 2026-11-19, when the
HTTP client moved above the transport; declarations unchanged.

`Tls.Transport` says whether there is a handshake at all, and its `plaintext`
constructor takes any reason a caller writes. That is the right type for a
request that carries nothing secret. It is the wrong one for a request that
carries a bearer token, and RFC 6750 says so in four places:

* §5.3: "Clients MUST always use TLS [RFC5246] (https) or equivalent transport
  security when making requests with bearer tokens."
* §5.2: "confidentiality protection MUST be applied using TLS";
* §5.2 and §5.3: "the client MUST validate the TLS certificate chain when making
  requests to protected resources";
* §5.2: "the client MUST verify the identity of that resource server, as per
  Section 3.1 of \"HTTP Over TLS\" [RFC2818]".

So `Transport.plaintext` (any host, in the clear) is out, and so is
`Transport.tls (.insecure _)`: encrypted, but to whoever answered. **This type
has neither.** What it has:

* `verifiedTls` — `Tls.Policy.verifying`: chain and host name checked
  (`Tls.opensslVerifiesPeer`, the stated assumption about OpenSSL);
* `loopback` — plaintext, **to the loopback interface only**.

## The loopback decision, and where to change it

§5.3 allows "TLS … or equivalent transport security". Whether a peer on this
host's loopback interface is that is **an open decision**, taken provisionally
in favour of plaintext here. The
default built here says yes, on the argument that loopback traffic never leaves
the host, so there is no path for an attacker to be on that TLS would close;
and because the MCP client and the stack's mock providers are reached that way
in every test and compose instance. RFC 8252 §7.3 makes the same judgement for
native apps' redirect URIs (loopback over plain `http` is the recommended
form).

It is **one constructor**. Deleting `loopback` makes every place that relies on
it a compile error — a caller's `schemeTransport` `http` arm, and
`ofTransport?`'s `plaintext` arm — and nothing else changes.

## What "loopback" means here: every address the name resolved to

Not a spelling. A host name is resolved once (`Plain.resolve`), **every**
address is checked (`vetLoopback`: `127.0.0.0/8` or `::1`,
`Fetch.isLoopback`), and the connection is dialled to exactly those addresses
(`Plain.connectAddrs`), with no second lookup. So `localhost`, `127.0.0.1`
and a name whose only records are loopback are all admitted; a name with one
public record beside a loopback one is **refused, not filtered** (the same rule
`Fetch.SpecialUse.vet` follows, and for the same reason: "use the loopback
ones" would dial the public one the moment the loopback one refused). What is
proved is the decision (`vetLoopback_ok`); that the kernel routes a
`127.0.0.0/8` destination to the loopback interface is the operating system's,
outside the logic, like every socket.

## No fallback: the plan a connection runs is a value, and it is checked

A client that "tries https, and if that fails, http" is the classic way a
bearer token ends up in the clear, and so is "if the certificate does not
verify, retry without verifying". Both are a *second attempt*. So the connector
is written as running a plan — `Confidential.attempts`, a list of `Attempt`s
tried in order — and `fallbackSpec` states, with a counter, that every attempt
in every plan is confidential. The counter is exactly the fallback:
`attempts ++ [.via (.plaintext …)]`. `connectConfidential` is
`connectFirst c.attempts` by definition (`connectConfidential_eq`), so the
plan the Spec is about is the plan that runs.

## What dials, and where

This module is the type, the loopback and peer decisions (`vetLoopback`,
`vetPlan`) and the plan (`Confidential.attempts`, `fallbackSpec`): every one
pure. `Confidential.lean` runs them — `connectLoopback`, `connectFirst`,
`connectConfidential`, `connectVetted` — and states what the verifying dial
buys under `Tls.opensslVerifiesPeer`. A module that only names a credential's
transport (formality-http-client's endpoints, which a Worker links) imports
this one and links no socket.

TheoDD-comment-required: made unrepresentable — F1 of the RFC 6750 matrix
("the MCP client sends a bearer token over plaintext to any `http://` host"):
a bearer request takes a `Confidential`, which has no constructor for
plaintext to an arbitrary host and none for unverified TLS; the loopback
constructor's dial refuses any non-loopback address (`vetLoopback_ok`). The
no-fallback rule is pinned by `fallbackSpec`, whose counter is the http
fallback.
-/

namespace Tls

open Std.Net

/-- A transport a credential may travel over (RFC 6750 §5.2, §5.3). -/
inductive Confidential where
  /-- TLS under `Policy.verifying`: the chain and the host name are checked. -/
  | verifiedTls
  /-- Plaintext to the loopback interface, and nowhere else: the host's every
  resolved address must be loopback, or nothing is dialled. RFC 6750 §5.3's
  "equivalent transport security" — **an open question**, defaulted to
  yes; see the module note. -/
  | loopback
deriving Repr, DecidableEq, Inhabited

namespace Confidential

/-- The reason the loopback transport's plaintext carries. One string, written
by this module, not by each caller: the rule it names is enforced by the dial,
not by whoever wrote the reason. -/
def loopbackReason : String :=
  "loopback only (Tls.Confidential.loopback): every resolved address checked, RFC 6750 §5.3"

/-- The `Transport` this is: what `Http.hostHeader` reads the scheme's default
port from, and what a reader compares with the rest of the package. -/
def toTransport : Confidential → Transport
  | .verifiedTls => .tls .verifying
  | .loopback => .plaintext loopbackReason

/-- **A confidential transport is verifying TLS, or the loopback one.** There
is no `Confidential` whose transport is unverified TLS, or plaintext with a
reason someone else wrote. -/
theorem toTransport_cases (c : Confidential) :
    c.toTransport = .tls .verifying ∨ (c = .loopback ∧ c.toTransport = .plaintext loopbackReason) := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Encrypted means verified.** No confidential transport is TLS that does
not check its peer: RFC 6750 §5.2's "MUST validate the TLS certificate chain",
§5.3's "Validate TLS certificate chains", as a property of the type. -/
theorem encrypted_verifies (c : Confidential) (h : c.toTransport.encrypted = true) :
    c.toTransport.verifies = true := by
  cases c
  · rfl
  · cases h

/-- **Unencrypted means loopback.** -/
theorem unencrypted_loopback (c : Confidential) (h : c.toTransport.encrypted = false) :
    c = .loopback := by
  cases c
  · cases h
  · rfl

/-- The transport a configuration names, if a credential may travel over it:
verifying TLS as itself; plaintext as `loopback`, so the dial then refuses any
host that is not loopback; unverified TLS **not at all**.

Used where the transport is configuration rather than a URL's scheme (a
relying party's `ProviderConfig.transport`). -/
def ofTransport? : Transport → Option Confidential
  | .tls .verifying => some .verifiedTls
  | .tls (.insecure _) => none
  | .plaintext _ => some .loopback

/-- **Unverified TLS carries no credential.** A `Policy.insecure` transport —
which needs a `Tls.Waiver`, minted only by `Tls.Testing` (test-only by type,
2026-11-09) — has no confidential form: a bearer token is not sent over it,
even in a test that holds a waiver. -/
theorem ofTransport?_insecure (w : Waiver) : ofTransport? (.tls (.insecure w)) = none := rfl

/-- **`ofTransport?` never upgrades a claim**: what it returns is verifying
TLS exactly when it was given verifying TLS, and otherwise the loopback
transport, which only an unencrypted configuration becomes. -/
theorem ofTransport?_sound {t : Transport} {c : Confidential} (h : ofTransport? t = some c) :
    (c = .verifiedTls ∧ t = .tls .verifying) ∨ (c = .loopback ∧ t.encrypted = false) := by
  match t, h with
  | .tls .verifying, h => cases h; exact Or.inl ⟨rfl, rfl⟩
  | .plaintext _, h => cases h; exact Or.inr ⟨rfl, rfl⟩

end Confidential

/-! ## Loopback, decided over every resolved address -/

/-- Why a loopback dial was refused before connecting. -/
inductive LoopbackRefusal where
  /-- The resolver returned nothing. -/
  | noAddress
  /-- An address that is not `127.0.0.0/8` or `::1`. -/
  | notLoopback (address : String)
deriving Repr, DecidableEq

def LoopbackRefusal.toString : LoopbackRefusal → String
  | .noAddress => "the name resolved to no address"
  | .notLoopback a =>
    s!"{a} is not a loopback address: a credential over plaintext goes to loopback only (RFC 6750 §5.3)"

instance : ToString LoopbackRefusal := ⟨LoopbackRefusal.toString⟩

/-- **The loopback decision.** Every address, or none: a list with one
non-loopback address is refused whole, never filtered. -/
def vetLoopback (render : IPAddr → String) (addrs : List IPAddr) :
    Except LoopbackRefusal (List IPAddr) :=
  if addrs.isEmpty then .error .noAddress
  else match addrs.find? (fun a => !Fetch.isLoopback a) with
    | some a => .error (.notLoopback (render a))
    | none => .ok addrs

/-- **What the loopback dial may reach.** If `vetLoopback` admits a list, it
is the list it was given — nothing dropped, nothing added — it is not empty,
and every address in it is loopback. -/
theorem vetLoopback_ok {render : IPAddr → String} {addrs xs : List IPAddr}
    (h : vetLoopback render addrs = .ok xs) :
    xs = addrs ∧ xs ≠ [] ∧ ∀ a ∈ xs, Fetch.isLoopback a = true := by
  unfold vetLoopback at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · cases h
    · rename_i hf
      cases h
      refine ⟨rfl, fun e => hne (by simp [e]), fun a ha => ?_⟩
      have := List.find?_eq_none.mp hf a ha
      simpa using this

/-- **A list with one non-loopback address is refused**, wherever it is in
the list — not only when it comes first. -/
theorem vetLoopback_refuses {render : IPAddr → String} {addrs : List IPAddr} {a : IPAddr}
    (ha : a ∈ addrs) (hn : Fetch.isLoopback a = false) :
    ∀ xs, vetLoopback render addrs ≠ .ok xs := by
  intro xs h
  have := (vetLoopback_ok h).2.2 a ((vetLoopback_ok h).1 ▸ ha)
  rw [hn] at this
  cases this

/-- An address as text, for a refusal. -/
def showAddr : IPAddr → String
  | .v4 a => toString a
  | .v6 a => toString a

/-! ## The plan a connection runs, and why it has no fallback -/

/-- One way of reaching a peer. -/
inductive Attempt where
  /-- Over `t`, to whatever the host resolves to (`Tls.connectVia`). -/
  | via (t : Transport)
  /-- Plaintext, to loopback addresses only (`connectLoopback`). -/
  | loopbackOnly
deriving Repr, DecidableEq

namespace Attempt

/-- May a credential travel over this attempt? Verifying TLS, or loopback. -/
def confidential : Attempt → Bool
  | .via (.tls .verifying) => true
  | .via _ => false
  | .loopbackOnly => true

end Attempt

/-- The plan for a confidential transport: one attempt, and it is the
transport's own. -/
def Confidential.attempts : Confidential → List Attempt
  | .verifiedTls => [.via (.tls .verifying)]
  | .loopback => [.loopbackOnly]

/-- The property: **every attempt of every plan may carry a credential**. -/
def OnlyConfidential (plan : Confidential → List Attempt) : Prop :=
  ∀ c, ∀ a ∈ plan c, a.confidential = true

/-- The plausible wrong plan: "if https fails, try http". It is how a bearer
token reaches the network in the clear while every test passes, because the
fallback runs only when the TLS server is down. (Its sibling, "if the
certificate does not verify, retry without verifying", is
`.via (.tls (.insecure _))`, and `OnlyConfidential` rejects it the same way.) -/
def httpFallback : Confidential → List Attempt :=
  fun c => c.attempts ++ [.via (.plaintext "https failed; retrying over http")]

/-- **No fallback, with teeth.** The impl is the plan `connectConfidential`
runs; the counter is the http fallback, and it is rejected. -/
def fallbackSpec : Formality.Spec (Confidential → List Attempt) where
  prop := OnlyConfidential
  impl := Confidential.attempts
  satisfies := by
    intro c a ha
    cases c <;> simp [Confidential.attempts] at ha <;> subst ha <;> rfl
  counter := httpFallback
  rejects := by
    intro h
    have := h .verifiedTls (.via (.plaintext "https failed; retrying over http"))
      (by simp [httpFallback, Confidential.attempts])
    cases this

/-! ## Who chose the address: the operator, or a peer

A confidential transport says *how* a credential travels; it does not say
*where the client may be sent*. Everything above dials whatever the host
resolves to (over TLS) or any loopback address (in the clear). That is right
for a URL the **operator** configured. It is wrong for a URL a **peer** chose —
an OAuth client's next hop read from a server's document: the MCP client's
`resource_metadata` (from a `WWW-Authenticate` header), the authorization
server named by protected-resource metadata, and every endpoint in that
server's own metadata. Dereferencing those unvetted makes the client a
request-forgery primitive for whoever runs the server: a URL naming a
private-use address reaches the client's private network,
`http://127.0.0.1:<port>/…` its own loopback services, and the link-local
metadata address its cloud metadata service.

So a dial has a `Provenance`. An operator's URL is dialled as before
(`connectVetted_operator`: exactly `connectConfidential`). A peer's is resolved
once, **every** address vetted by a `Fetch.AddressPolicy` — the table
formality-tls already applies to the authorization server's Client ID Metadata
Document fetches (`Fetch.SpecialUse`, RFC 6890) — and dialled to exactly those
addresses: pinned TLS (`Tls.connectPinnedWith .verifying`, the certificate
still checked against the *name*), or the loopback dial (`Plain.connectAddrs`)
after `vetLoopback`. There is no second lookup for a rebinding attack to win.

The decision is the pure `vetPlan`; `vettedSpec` pins it with the counter that
is this tree's MCP client until 2026-11-10 — a peer's URL dialled like the
operator's, unvetted.

**Not here** (formality-http-client's design, which will absorb this): size and time bounds on a peer's response, and a `peer` endpoint type
that has no plaintext constructor at all. Under `allowLoopback`, a peer may
still name a loopback `http://` URL — the development relaxation the CIMD
draft itself grants (§8.6), here for the MCP conformance suite and the
in-process test drives; under `publicOnly` (the default) it cannot, since every
loopback address is special-use.

TheoDD-comment-required: regression theorem added — `vetPlan_peer_permitted`
and `vettedSpec` (counter: the operator's plan applied to a peer, refuted by
`127.0.0.1` under `publicOnly`); the MCP client's SSRF (formality-http-client
DESIGN H4) is closed by routing every peer-chosen URL through `connectVetted
(.peer _)`. That each call site passes `.peer` is not a theorem — that a
function is called with an argument is not statable about its result — so it
is made hard to forget instead: an MCP client's `get`/`post` take the
`Provenance` as a required argument with no default.
-/

/-- Who chose the URL a connection goes to. -/
inductive Provenance where
  /-- The operator's own configuration (the MCP endpoint, a configured
  authorization server): dialled as `connectConfidential` dials. -/
  | operator
  /-- A peer's choice, read from a response or a document: every resolved
  address must be admitted by `addresses`. -/
  | peer (addresses : Fetch.AddressPolicy)
deriving Repr, DecidableEq

/-- Why a vetted dial was refused before connecting. -/
inductive VetRefusal where
  | address (r : Fetch.AddressRefusal)
  | loopback (r : LoopbackRefusal)
deriving Repr, DecidableEq

def VetRefusal.toString : VetRefusal → String
  | .address r => s!"refused to connect to {r.address}, chosen by a peer: {r.block}"
  | .loopback r => r.toString

instance : ToString VetRefusal := ⟨VetRefusal.toString⟩

/-- **The addresses a peer-chosen dial may reach**, from what the name
resolved to: the policy's verdict over every address, then — for the loopback
transport — the loopback verdict over every address. Nothing is filtered: a
list with one refused address is refused whole. -/
def vetPlan (addresses : Fetch.AddressPolicy) (c : Confidential) (addrs : List IPAddr) :
    Except VetRefusal (List IPAddr) :=
  match Fetch.vet addresses showAddr addrs with
  | .error r => .error (.address r)
  | .ok xs =>
    match c with
    | .verifiedTls => .ok xs
    | .loopback =>
      match vetLoopback showAddr xs with
      | .error r => .error (.loopback r)
      | .ok ys => .ok ys

/-- **Everything a peer's dial may reach is admitted by its policy**, and it is
the resolver's list unchanged — nothing dropped, nothing added. -/
theorem vetPlan_peer_permitted {p : Fetch.AddressPolicy} {c : Confidential} {addrs xs : List IPAddr}
    (h : vetPlan p c addrs = .ok xs) : xs = addrs ∧ ∀ a ∈ xs, p.permits a = true := by
  unfold vetPlan at h
  split at h
  · cases h
  · rename_i ys hv
    have hp := Fetch.vet_permitted hv
    have hys : ys = addrs := by
      unfold Fetch.vet at hv
      split at hv
      · cases hv
      · split at hv
        · cases hv
        · cases hv; rfl
    subst hys
    cases c with
    | verifiedTls => cases h; exact ⟨rfl, hp⟩
    | loopback =>
      simp only at h
      split at h
      · cases h
      · rename_i zs hz
        cases h
        have := (vetLoopback_ok hz).1
        subst this
        exact ⟨rfl, hp⟩

/-- **Under the production policy a peer reaches no special-use address** —
not this host's loopback, not a private network, not a metadata service. -/
theorem vetPlan_publicOnly {c : Confidential} {addrs xs : List IPAddr}
    (h : vetPlan .publicOnly c addrs = .ok xs) : ∀ a ∈ xs, Fetch.specialUse a = none := by
  intro a ha
  have := (vetPlan_peer_permitted h).2 a ha
  unfold Fetch.AddressPolicy.permits at this
  split at this
  · assumption
  · cases this

/-- **A peer's plaintext dial is still loopback only.** -/
theorem vetPlan_loopback {p : Fetch.AddressPolicy} {addrs xs : List IPAddr}
    (h : vetPlan p .loopback addrs = .ok xs) : ∀ a ∈ xs, Fetch.isLoopback a = true := by
  unfold vetPlan at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i zs hz
      cases h
      exact (vetLoopback_ok hz).2.2

/-- An implementation of the peer decision. -/
abbrev PeerPlan := Fetch.AddressPolicy → Confidential → List IPAddr → Except VetRefusal (List IPAddr)

/-- **The property**: whatever a peer's dial is handed, its policy admits. -/
def AdmitsOnlyPermitted (f : PeerPlan) : Prop :=
  ∀ p c addrs xs, f p c addrs = .ok xs → ∀ a ∈ xs, p.permits a = true

/-- **The MCP client until 2026-11-10, the counter**: a peer's URL dialled as
the operator's — any address over TLS, any loopback address in the clear. -/
def operatorPlan : PeerPlan := fun _ c addrs =>
  match c with
  | .verifiedTls => if addrs.isEmpty then .error (.loopback .noAddress) else .ok addrs
  | .loopback =>
    match vetLoopback showAddr addrs with
    | .error r => .error (.loopback r)
    | .ok ys => .ok ys

/-- **A peer cannot choose a special-use address, with teeth.** The counter
dials a server-named `https://127.0.0.1/…` under the production policy; the
impl refuses it. -/
def vettedSpec : Formality.Spec PeerPlan where
  prop := AdmitsOnlyPermitted
  impl := vetPlan
  satisfies := fun _ _ _ _ h => (vetPlan_peer_permitted h).2
  counter := operatorPlan
  rejects := by
    intro h
    have := h .publicOnly .verifiedTls [.v4 (.ofParts 127 0 0 1)] [.v4 (.ofParts 127 0 0 1)] rfl
      (.v4 (.ofParts 127 0 0 1)) (List.mem_singleton_self _)
    revert this
    decide

end Tls
