-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section
@[expose] section

/-!
# RFC 6749 Appendix A — the character sets the protocol's values are drawn from

The text is `spec/rfc6749-oauth2.txt`, Appendix A:

```
VSCHAR     = %x20-7E
NQSCHAR    = %x20-21 / %x23-5B / %x5D-7E
```

and §A.7, the `error` value of every error response the protocol defines
(§4.1.2.1, §4.2.2.1, §5.2):

```
error             = 1*NQSCHAR
error-description = 1*NQSCHAR
```

and §4.1.2.1 in prose: "Values for the "error" parameter MUST NOT include
characters outside the set %x20-21 / %x23-5B / %x5D-7E."

A module of its own because both sides read it and neither should import the
other to get it: RFC 6750 §3's `Bearer` challenge (`Oauth.Rfc6750`, which a
resource server renders) uses the same set, and the client's reader of an
authorization response (`Oauth.Rfc6749`) holds an error response to it. Until
2026-11-11 `nqsChar` lived in `Oauth.Rfc6750` and the client side did not use
it at all: an error response's `error` reached the relying party's page as
whatever bytes the sender chose (RFC9207-MATRIX F1).
-/

namespace Oauth

/-- `NQSCHAR` (RFC 6749 Appendix A): `%x20-21 / %x23-5B / %x5D-7E` — printable
ASCII without `"` and `\`. The set of `error`, `error_description` and
`scope` values, and of RFC 6750 §3's challenge parameters. -/
def nqsChar (c : Char) : Bool :=
  c == ' ' || c == '!' || ('#' ≤ c && c ≤ '[') || (']' ≤ c && c ≤ '~')

/-- `VSCHAR` (RFC 6749 Appendix A): `%x20-7E` — printable ASCII, the space
included. The set of `client_id`, `state`, `code` and (§A.17) refresh-token
values. -/
def vsChar (c : Char) : Bool := ' ' ≤ c && c ≤ '~'

/-- **§A.7's `1*NQSCHAR`**: an `error` or `error_description` value as RFC
6749 permits one on the wire — non-empty, every character in `NQSCHAR`.

A type rather than a check, so that the place an error is shown (a sign-in layer's
callback page, an MCP client's refusal) receives a value that has
already been held to the set, and a reader that forgets to check cannot hand it
one. The `error` vocabulary itself is open: RFC 6749 §4.1.2.1 lists codes, and
§8.5 lets extensions register more, so `server_error` and OIDC Core
§3.1.2.6's `interaction_required` are both values of this type; the set is
what is closed. -/
structure NqsText where
  value : String
  nonempty : value ≠ ""
  inSet : value.toList.all nqsChar = true

instance : DecidableEq NqsText := fun a b =>
  if h : a.value = b.value then .isTrue (by cases a; cases b; simp_all)
  else .isFalse (fun e => h (e ▸ rfl))

instance : Repr NqsText := ⟨fun e _ => repr e.value⟩
instance : ToString NqsText := ⟨NqsText.value⟩
instance : Coe NqsText String := ⟨NqsText.value⟩

/-- Read an `error` or `error_description` value as §A.7 permits it: `none`
for the empty string or any character outside `NQSCHAR`. -/
def NqsText.parse? (s : String) : Option NqsText :=
  if h : s ≠ "" ∧ s.toList.all nqsChar = true then some ⟨s, h.1, h.2⟩ else none

/-- **What `parse?` accepts, exactly**: a non-empty string of `NQSCHAR`s, as
itself. -/
theorem NqsText.parse?_eq_some {s : String} {e : NqsText} :
    NqsText.parse? s = some e ↔ s ≠ "" ∧ s.toList.all nqsChar = true ∧ e.value = s := by
  unfold NqsText.parse?
  constructor
  · intro h
    split at h
    · rename_i hs; cases h; exact ⟨hs.1, hs.2, rfl⟩
    · cases h
  · rintro ⟨h₁, h₂, rfl⟩
    simp [h₁, h₂]

/-- A value with a `"` is refused — the character that would end a quoted
string in a challenge, and the first a page-injection payload reaches for. -/
theorem NqsText.parse?_quote : NqsText.parse? "access_denied\"<script>" = none := by
  decide

/-- …and so is the empty value (`1*NQSCHAR`). -/
theorem NqsText.parse?_empty : NqsText.parse? "" = none := by decide

/-- A registered code reads as itself. -/
theorem NqsText.parse?_access_denied :
    (NqsText.parse? "access_denied").map (·.value) = some "access_denied" := by decide

end Oauth
