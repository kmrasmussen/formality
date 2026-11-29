-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthHeaders.Authorization
public import Url.Query
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.ClientSecretBasic` — a client's id and secret as `Basic` credentials (RFC 6749 §2.3.1)

RFC 6749 §2.3.1: the client id and secret are form-urlencoded (Appendix B),
then used as the RFC 7617 `user-id` and `password`. Every OAuth client
authenticating with `client_secret_basic` does this — a relying party at the
token endpoint (`Oauth.basicAuthCredentials`), a resource server at the
introspection endpoint (RFC 7662 §2.1, `Oauth.Introspection.requestCredentials`).

**Why a module of its own**. `percentEncode` and the
two theorems below stood in `Oauth.Rfc.Rfc6749`, which reaches the relying
party's state store (`Oauth.State`), PKCE and the CSPRNG. A resource server on
a Cloudflare Worker asks the authorization server's introspection endpoint
with these credentials and links none of that (an import guard forbids `Oauth.Rfc.Rfc6749` from the Worker's admission).
`Oauth.Rfc.Rfc6749` imports this.

The theorems are about RFC 6749's encoding step, not about RFC 7617's grammar,
so they are stated in this package rather than in `AuthHeaders.Authorization`, where
they stood until 2026-11-12 with nothing there using them.
-/

namespace Oauth

/-- Percent-encode for a query string.

Delegates to `Url.percentEncodeStr`. This package previously carried
its own byte-loop implementation; it is gone, because a second percent codec is
exactly where the non-inversion class of bug re-enters — and `Url`
exists because of one such bug in `Std.Http`.

Encodes everything outside RFC 3986 §2.3 unreserved (`ALPHA / DIGIT / - . _ ~`),
operating on UTF-8 bytes rather than characters, which is what the standard
requires for non-ASCII. Space becomes `%20`, never `+`: `%20` is correct in any
URI position, while `+` means space only in `application/x-www-form-urlencoded`,
and using one rule everywhere removes a class of "worked in the URL, broke in
the POST body" bugs. -/
def percentEncode (s : String) : String :=
  Url.percentEncodeStr s.toUTF8

/-! ## Percent-encoded values are valid `Basic` halves

`Url.percentEncodeStr_chars` says what form-encoding emits; these
say it is always a legal RFC 7617 `user-id` and `password`: no `':'` (which
would move the split) and no control character (which RFC 7617 forbids). -/

set_option maxRecDepth 8000 in
private theorem encodedOutput_safe_all :
    (List.range 128).all (fun n =>
      !Url.isEncodedOutput (UInt8.ofNat n)
      || (Char.ofNat n != ':' && !AuthHeaders.Authorization.isCtl (Char.ofNat n))) = true := by decide

private theorem encodedOutput_safe (c : Char) (h : c.toNat < 128)
    (he : Url.isEncodedOutput (UInt8.ofNat c.toNat) = true) :
    (c != ':' && !AuthHeaders.Authorization.isCtl c) = true := by
  have := List.all_eq_true.mp encodedOutput_safe_all c.toNat (by simp [List.mem_range]; exact h)
  simp only [he, Bool.not_true, Bool.false_or, Char.ofNat_toNat] at this
  exact this

/-- A percent-encoded value is a valid RFC 7617 `user-id`: no `':'`, no control. -/
theorem percentEncoded_userIdOk (b : ByteArray) :
    AuthHeaders.Authorization.userIdOk (Url.percentEncodeStr b).toList = true := by
  unfold AuthHeaders.Authorization.userIdOk
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨h1, h2⟩ := Url.percentEncodeStr_chars b c hc
  exact encodedOutput_safe c h1 h2

/-- A percent-encoded value is a valid RFC 7617 `password`: no control. -/
theorem percentEncoded_passwordOk (b : ByteArray) :
    AuthHeaders.Authorization.passwordOk (Url.percentEncodeStr b).toList = true := by
  unfold AuthHeaders.Authorization.passwordOk
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨h1, h2⟩ := Url.percentEncodeStr_chars b c hc
  have := encodedOutput_safe c h1 h2
  simp only [Bool.and_eq_true] at this
  exact this.2


/-- **`client_secret_basic` (RFC 6749 §2.3.1)**: the form-encoded id and secret
as RFC 7617 credentials. Always constructible — percent-encoding never emits a
`':'` or a control character (`percentEncoded_userIdOk`/`_passwordOk`). -/
def clientSecretBasic (clientId secret : String) : AuthHeaders.Authorization.BasicCredentials :=
  { userId := percentEncode clientId
  , password := percentEncode secret
  , userId_ok := percentEncoded_userIdOk _
  , password_ok := percentEncoded_passwordOk _ }

/-- **The server reads back the credentials the client sends**, for every id
and secret: the rendered `Authorization` value parses, under the strict
RFC 7617 parser the framework's typed `Authorization` uses, to these credentials. -/
theorem clientSecretBasic_parses (clientId secret : String) :
    AuthHeaders.Authorization.parse (AuthHeaders.Authorization.render (.basic (clientSecretBasic clientId secret)))
      = .ok (.basic (clientSecretBasic clientId secret)) :=
  AuthHeaders.Authorization.parse_render _

end Oauth
