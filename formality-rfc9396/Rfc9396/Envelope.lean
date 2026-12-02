-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json

public section
@[expose] section

/-!
# `Rfc9396.Envelope` — why Rich Authorization Requests were refused

RFC 9396 fixes the *envelope* of Rich Authorization Requests: the
`authorization_details` parameter is a non-empty JSON array of objects, each
with a REQUIRED `type` (§2) that "determines the allowable contents of the
object", the common fields of §2.2, and "the AS MUST refuse to process any
unknown authorization details type" (§5).

This module is the RFC's *refusal* vocabulary and the three readers every
detail type needs — nothing about OAuth's wire format (that is `Rfc9396.Oauth`
once the binding lands), nothing about a platform's grant model (that is
`formality-authz`), and nothing about HTML.

**Every case of `RarError` is §5's `invalid_authorization_details`.** The RFC
gives one error code and leaves the reason to the server's log; the case says
which rule of §2/§5 the message broke, so a refusal can be explained without a
second vocabulary.

This package is a *copy* of the RFC half of `formality-authz`'s `Authz.Rar`
(step 4 of `formality-oauth/EXTENSIONS-DESIGN.md`): the names and
the theorem statements are unchanged, so `git diff` on the extracted lines is
the oracle and no proof is re-argued. What stayed behind is named there: the
consent screen, narrowing and the ledger keying are a platform's, and the
OAuth bindings (`decodeRequest` from the parameter string, the token response
member, the introspection member, the metadata member) are the `Oauth` module's.
-/

namespace Rfc9396

open Jose (JsonValue)

/-! ## Why `authorization_details` were refused -/

/-- Why `authorization_details` were refused. Every case is RFC 9396 §5's
`invalid_authorization_details`; the case says which rule. -/
inductive RarError where
  | notJson
  | notArray
  /-- An empty array: a request for nothing is not a RAR request. -/
  | empty
  | notObject
  | missingType
  | unknownType (t : String)
  | unknownMember (name : String)
  | repeatedMember (name : String)
  | missingMember (name : String)
  | badValue (name : String)
  deriving DecidableEq, Repr

def RarError.describe : RarError → String
  | .notJson => "authorization_details is not JSON"
  | .notArray => "authorization_details is not a JSON array"
  | .empty => "authorization_details is empty"
  | .notObject => "an authorization_details entry is not an object"
  | .missingType => "an authorization_details entry has no type"
  | .unknownType t => s!"unknown authorization_details type {t}"
  | .unknownMember n => s!"unknown member {n}"
  | .repeatedMember n => s!"member {n} appears more than once"
  | .missingMember n => s!"missing member {n}"
  | .badValue n => s!"member {n} has an invalid value"

/-! ## Decoding an entry's members — shared by every registry

A registry's `decodeMembers` reads named members of one JSON object; these
are the three readers every registry needs, each refusing as RFC 9396 §5
says (`missingMember`, `badValue`). -/

namespace Members

/-- The member `name`, or `missingMember`. -/
def field (fields : List (String × JsonValue)) (name : String) : Except RarError JsonValue :=
  match (JsonValue.obj fields).lookup name with
  | some v => .ok v
  | none => .error (.missingMember name)

/-- A JSON array of strings, or `badValue name`. -/
def strings (name : String) : JsonValue → Except RarError (List String)
  | .arr items => match items.mapM JsonValue.asString? with
    | some l => .ok l
    | none => .error (.badValue name)
  | _ => .error (.badValue name)

/-- A non-negative integer, or `badValue name`. -/
def nat (name : String) (v : JsonValue) : Except RarError Nat :=
  match v.asNat? with
  | some n => .ok n
  | none => .error (.badValue name)

end Members

end Rfc9396
