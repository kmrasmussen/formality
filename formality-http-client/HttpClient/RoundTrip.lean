-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Endpoint

public section

/-!
# `HttpClient.RoundTrip` — an endpoint's URL parses back to the endpoint

**`Endpoint.parse_url : parse p e.url = .ok e`**, for every `Endpoint` and
both provenances. The declared `fetch`'s decoder
re-validates a URL through `parse`, and this round trip is what makes that
decoder lawful (`dec_enc`) — so a URL that crosses a host boundary is read
back by the same rules that admitted it, and nothing an endpoint can hold is
lost or refused on the way.

It was false until `portAdmitted`: an endpoint could hold a port `parse`
refuses. It is now proved, with no hypothesis, in three steps:

1. **The URL is an `Rfc3986.Uri`** built from the endpoint's parts with its
   validity proof (`Endpoint.uri`, `Endpoint.components_valid`), so
   `Rfc3986.Uri.parse?_toString` does the parse (`parse?_url`). The grammar
   lemmas it needs — `reg-name`, `port`, `path-abempty` and `query` over their
   character classes — are formality-rfc3986's (`Rfc3986.Classes`), and the
   bridge from RFC 9112's `origin-form` recognizer to RFC 3986's grammar is
   `HttpClient.OriginForm`.
2. **`Rfc3986.Uri.dereference`** on those components (`dereference_uri`): the
   host is an IPv4 literal or a `reg-name` (it holds no `[`), there is no
   password, and the port is the endpoint's, which `portAdmitted` makes one
   the empty `PortPolicy` permits.
3. **`Tls.Peer.requestTarget`** recombines the path and query into the
   endpoint's target (`requestTarget_uri`), so `Tls.Peer.parse` hands back the
   endpoint's peer and target (`peerParse_url`).
4. **Loopback**: `Tls.plaintextHost?` of a `LoopbackName`'s host is that name
   (`plaintextHost?_self`).
5. **`parts`, then `parse`** (`parts_url`, `parse_url`): no fragment, the
   target `origin-form`, the host one this client writes and TLS can name, the
   port admitted — each re-checked, each passing.

The converse does not hold and is not claimed: `parse` accepts spellings
`url` never writes (`https://h/x` without its port, an upper-case scheme), so
a strict decoder compares the parsed endpoint's `url` with what it read
(`HttpClient.Declared`).
-/

namespace HttpClient.Endpoint

open Rfc3986 Rfc9112

variable {p : Provenance}

theorem uri_scheme (e : Endpoint p) : e.uri.scheme = e.scheme.name := rfl

theorem parse?_url (e : Endpoint p) : Uri.parse? e.url = some e.uri := Uri.parse?_toString _

theorem hasFragment_url (e : Endpoint p) : hasFragment e.url = false := by
  simp [hasFragment, parse?_url, uri, components]

theorem host_no_bracket (e : Endpoint p) : '[' ∉ e.host.toList := fun hm => by
  have := hostOk_chars e.host_ok '[' hm
  rw [delimiters_not_hostChar '[' (by simp)] at this
  cases this

theorem host_no_percent (e : Endpoint p) : '%' ∉ e.host.toList := fun hm => by
  have := hostOk_chars e.host_ok '%' hm
  rw [delimiters_not_hostChar '%' (by simp)] at this
  cases this

theorem authority_hostKind (e : Endpoint p) :
    e.authority.hostKind = .ipv4 ∨ e.authority.hostKind = .regName := by
  have := Authority.hostKind_ne_ipLiteral (a := e.authority) e.host_no_bracket
  cases h : e.authority.hostKind
  · exact absurd h this
  · exact .inl rfl
  · exact .inr rfl

theorem authority_hostValue (e : Endpoint p) :
    (∃ n, e.authority.hostValue = .ipv4 n) ∨ (∃ n, e.authority.hostValue = .regName n) := by
  rcases e.authority_hostKind with h | h
  · exact .inl ⟨_, by simp only [Authority.hostValue, h]; rfl⟩
  · exact .inr ⟨_, by simp only [Authority.hostValue, h]; rfl⟩

theorem authority_port? (e : Endpoint p) : e.authority.port? = some e.port.toNat :=
  Authority.port?_toString { host := e.host } e.port.toNat

theorem authority_password? (e : Endpoint p) : e.authority.password? = none := rfl

theorem port_permits (e : Endpoint p) : PortPolicy.permits {} e.scheme.defaultPort e.port.toNat = true := by
  have := e.port_admitted
  simp only [portAdmitted, Bool.and_eq_true] at this
  exact this.2

/-- **What RFC 3986's dereference makes of an endpoint's URI**: its authority,
the port it carries, the path and query as written. -/
theorem dereference_uri (e : Endpoint p) :
    e.uri.dereference {} e.scheme.defaultPort =
      .ok { authority := e.authority, host := e.authority.hostValue, port := e.port.toNat,
            pathAndQuery := e.uri.pathAndQuery } := by
  have hpw : e.authority.password?.isSome = false := by rw [e.authority_password?]; rfl
  unfold Uri.dereference
  simp only [uri, components]
  rcases e.authority_hostValue with ⟨n, hn⟩ | ⟨n, hn⟩ <;>
  · simp only [hn, hpw, Bool.false_eq_true, ite_false, e.authority_port?, Option.getD_some,
      e.port_permits, ite_true]


/-- **The request target `Tls.Peer.parse` hands back is the endpoint's** —
the path and query as written (RFC 3986 §7.2), recombined. -/
theorem requestTarget_uri (e : Endpoint p) : Tls.Peer.requestTarget e.uri = e.target.value := by
  obtain ⟨x, hx⟩ := e.target.pathChars_head
  have hne : (e.uri.toComponents.path.isEmpty) = false := by
    simp [uri, components, hx]
  have hpq : e.uri.pathAndQuery = e.target.value := by
    rw [← String.toList_inj]
    simp only [Uri.pathAndQuery, String.toList_ofList, uri, components]
    exact e.target.toChars_split
  simp [Tls.Peer.requestTarget, hne, hpq]

/-- **A loopback name's host classifies as itself** (formality-tls's
`Tls.plaintextHost?`): the one place a `LoopbackName` is built from a string
gives back the one it was given. -/
theorem plaintextHost?_self (l : Tls.LoopbackName) : Tls.plaintextHost? l.host = some l := by
  obtain ⟨host, kind, written, dialable⟩ := l
  unfold Tls.plaintextHost?
  split
  · rename_i n h; rw [written] at h; cases h; rfl
  · rename_i h; rw [written] at h; cases h; rfl
  · rename_i h1 h2
    exfalso
    cases kind with
    | ipv4 n => exact h1 n written
    | localhost => exact h2 written
    | ipv6 => exact dialable rfl


theorem port_ne_zero (e : Endpoint p) : e.port.toNat ≠ 0 := by
  have := e.port_admitted
  simp only [portAdmitted, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact this.1

theorem lower_https : Normalize.lowerString "https" = "https" := by decide
theorem lower_http : Normalize.lowerString "http" = "http" := by decide
theorem http_ne_https : ("http" == "https") = false := by decide

/-- **`Tls.Peer.parse` reads an endpoint's URL as the endpoint's peer and
target.** -/
theorem peerParse_url (e : Endpoint p) : Tls.Peer.parse e.url = .ok (e.peer, e.target.value) := by
  have hd := e.dereference_uri
  have hrt := e.requestTarget_uri
  have hhv := e.authority_hostValue
  have hne : e.authority.host.isEmpty = false := String.isEmpty_eq_false_iff.mpr e.host_ne_empty
  have hah : e.authority.host = e.host := rfl
  have hpc : '%' ∉ e.authority.host.toList := e.host_no_percent
  have hp0 := e.port_ne_zero
  have hp1 : e.port.toNat < 65536 := e.port.toNat_lt
  have hui : e.authority.userinfo = none := rfl
  have hu16 : e.port.toNat.toUInt16 = e.port := UInt16.ofNat_toNat
  have hrange : ¬ (e.port.toNat = 0 ∨ 65535 < e.port.toNat) := by omega
  unfold Tls.Peer.parse
  rw [e.parse?_url]
  simp only [uri_scheme]
  cases e with
  | https h port t hp =>
    simp only [scheme, Scheme.name, Scheme.defaultPort, lower_https] at hd ⊢
    simp only [beq_self_eq_true, ite_true, hd, hui, Option.isSome_none, Bool.false_eq_true, ite_false,
      hne, hrange, hu16, hrt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rcases hhv with ⟨n, hn⟩ | ⟨n, hn⟩ <;> simp [hn, hpc]))]
    rfl
  | loopback l port t hl hn hp =>
    simp only [scheme, Scheme.name, Scheme.defaultPort, lower_http] at hd ⊢
    simp only [http_ne_https, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false, hd, hui,
      Option.isSome_none, hne, hrange, hu16, hrt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rcases hhv with ⟨n, hn⟩ | ⟨n, hn⟩ <;> simp [hn, hpc]))]
    have hl' : (loopback l port t hl hn hp).authority.host = l.host := rfl
    rw [hl', plaintextHost?_self]
    rfl


theorem ofString?_value (t : RequestTarget) : RequestTarget.ofString? t.value = some t := by
  simp [RequestTarget.ofString?, t.valid]

theorem peer_host (e : Endpoint p) : e.peer.host = e.host := by
  cases e <;> rfl

/-- **`parts` reads an endpoint's URL as its peer and target**: no fragment,
`Tls.Peer.parse`'s rules, an `origin-form` target, a host this client writes
and TLS can name. -/
theorem parts_url (e : Endpoint p) :
    ∃ hh hn, parts e.url = .ok (⟨e.peer, hh, hn⟩, e.target) := by
  have hh : hostOk e.peer.host = true := by rw [e.peer_host]; exact e.host_ok
  have hn : (Tls.ServerName.ofHost? e.peer.host).isSome = true := by
    rw [e.peer_host, e.ofHost?_host]; rfl
  refine ⟨hh, hn, ?_⟩
  simp only [parts, e.hasFragment_url, Bool.false_eq_true, ite_false, e.peerParse_url, ofString?_value,
    hh, hn, dite_true]

/-- **The round trip: an endpoint's URL parses back to the endpoint**, for
both provenances. What lets a decoder on another
host re-validate a URL through `parse` and lose nothing: every endpoint this
client can hold is one `parse` would have produced from its URL. -/
theorem parse_url (e : Endpoint p) : parse p e.url = .ok e := by
  obtain ⟨hh, hn, hparts⟩ := e.parts_url
  cases p with
  | operator =>
    simp only [parse, bind, Except.bind, hparts]
    cases e with
    | https h port t hp => simp only [peer, hp, dite_true]; rfl
    | loopback l port t hl hn' hp => simp only [peer, hp, dite_true]; rfl
  | peer =>
    simp only [parse, bind, Except.bind, Except.mapError, hparts]
    cases e with
    | https h port t hp => simp only [peer, hp, dite_true]; rfl

end HttpClient.Endpoint
