-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthHeaders.Authorization

public section

/-!
# `AuthHeaders.Presentation` — an `Authorization` field, classified

What a request's `Authorization` lines come to once the receiver has said
which schemes it takes: none, one credential under a declared scheme, one that
does not parse, one under a scheme not declared, or several. The *type* lives
here, beside the credentials it is made of, so that code which decides on a
presented credential — a resource server's bearer rules (RFC 6750 §3.1) — can
be stated without a web framework; the framework's function that builds a
value from a request's fields stays the framework's.

A module of its own rather than a section of `AuthHeaders.Authorization`, so
that code needing only the credentials' grammar does not import it.
-/

namespace AuthHeaders.Authorization

/-- An `Authorization` field, classified: the four ways a request can fail to
present one credential, and the credential when it does. -/
inductive Presentation where
  /-- No `Authorization` field. -/
  | absent
  /-- Exactly one, under a scheme the receiver declared. -/
  | present (c : Credentials)
  /-- Exactly one, that does not parse. -/
  | invalid (e : Error)
  /-- Exactly one, well-formed, under a scheme the receiver did not declare. -/
  | undeclaredScheme (s : Scheme)
  /-- Two or more (RFC 9110 §5.3: a recipient cannot choose between them). -/
  | repeated (count : Nat)

/-- The credential, when the field presented one. -/
@[expose] def Presentation.credentials? : Presentation → Option Credentials
  | .present c => some c
  | _ => none

end AuthHeaders.Authorization
