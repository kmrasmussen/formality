-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthHeaders.Authorization

public section
@[expose] section

/-!
# `Oauth.TypHeader` — a JOSE `typ` compared as the media type it names (RFC 7515 §4.1.9)

Two checks in this package decide on a JWS's `typ` header: the resource
server's RFC 9068 check (`at+jwt`, `Oauth.AccessToken.validate`) and the
RFC 9701 introspection envelope (`token-introspection+jwt`,
`Oauth.Introspection.checkEnvelope`). Both compared it as a string, against
the two spellings `x` and `application/x`. RFC 7515 §4.1.9 says what the
value *is*:

> "Per RFC 2045 [RFC2045], all media type values, subtype values, and
> parameter names are case insensitive. However, the `typ` value used
> SHOULD be the shortest one … A recipient using the media type value MUST
> treat it as if `application/` were prepended to any `typ` value not
> containing a '/'."

So `AT+JWT`, `at+JWT` and `Application/At+Jwt` are all the media type RFC 9068
names, and refusing them refused a conforming peer — **RFC 9068's own example
token** (§2.2, `{"typ":"at+JWT",…}`) was refused by the string comparison
(RFC7515-MATRIX T13, closed 2026-11-10, agent-time-policy-param).

`mediaType` is §4.1.9's reading — ASCII case folded (`AuthHeaders.Authorization.lowerAscii`:
only `A`–`Z` move, so no non-ASCII character folds onto an ASCII one), and
`application/` prepended when there is no `/` — and `is` compares two such
readings. **No attack is lost by folding case**: the confusions `typ` exists
to stop (an ID token, `typ: JWT`, replayed as an access token; an
introspection response replayed as an access token, RFC 9701 §8.1) are
between *different* media types, and two different media types have
different `mediaType`s. `AccessToken.typSpec` still refutes its
no-`typ`-check counter on `JWT`, and `AccessToken.typCaseSpec` refutes the
exact-case comparison on RFC 9068's own `at+JWT`. A value with media-type
parameters (`at+jwt; v=1`) is still refused: RFC 9068 §7.1.1 registers
`application/at+jwt` with "Optional parameters: N/A", so such a value is not
the registered type.

**Where it belongs.** This is RFC 7515's rule, and its home is
formality-jose (`Jose.Rfc7515`, beside `JoseHeader.typ`); it is here pending a move there.
-/

namespace Oauth.TypHeader

/-- **RFC 7515 §4.1.9's reading of a `typ` value**: ASCII lower-cased (RFC 2045:
media types are case-insensitive), with `application/` prepended when it
contains no `/`. -/
def mediaType (typ : String) : List Char :=
  let l := typ.toList.map AuthHeaders.Authorization.lowerAscii
  if l.contains '/' then l else "application/".toList ++ l

/-- **Is the header's `typ` the media type `expected`?** Absent is no. -/
def is (expected : String) : Option String → Bool
  | some t => decide (mediaType t = mediaType expected)
  | none => false

theorem is_iff {expected : String} {t : Option String} :
    is expected t = true ↔ ∃ s, t = some s ∧ mediaType s = mediaType expected := by
  cases t <;> simp [is]

/-- **The comparison depends on `typ` only through its media type.** -/
theorem is_congr {expected s s' : String} (h : mediaType s = mediaType s') :
    is expected (some s) = is expected (some s') := by
  simp [is, h]

/-- The expected spelling itself is accepted. -/
theorem is_self (expected : String) : is expected (some expected) = true := by
  simp [is]

/-- **Every `typ` the string comparison before 2026-11-10 accepted, this one
accepts** — `x` and `application/x`, for an `x` with no `/`: it only widens,
never narrows. -/
theorem is_of_legacy {expected : String} {t : Option String}
    (h : t = some expected ∨ t = some ("application/" ++ expected))
    (hslash : '/' ∉ expected.toList.map AuthHeaders.Authorization.lowerAscii)
    (happ : "application/".toList.map AuthHeaders.Authorization.lowerAscii = "application/".toList) :
    is expected t = true := by
  rcases h with rfl | rfl
  · simp [is]
  · simp only [is, decide_eq_true_eq, mediaType, String.toList_append, List.map_append, happ]
    simp [hslash]

end Oauth.TypHeader
