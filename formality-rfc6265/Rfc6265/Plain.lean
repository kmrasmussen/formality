-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc6265

/-! Theorems of `Rfc6265` whose proofs reduce bodies a module does not
export; they live in this plain file, imported by `Rfc6265.All` (the audit root). -/

open Parse.Parser

namespace Rfc6265
open Parse

/-- The bytes, for one concrete cookie. -/
theorem default_renders :
    ({ name := "sid", value := "abc" } : SetCookie).render?
      = some "sid=abc; Secure; HttpOnly; SameSite=Lax" := by decide +kernel

/-- A `;` in an attribute value would start a second attribute. Refused. -/
theorem attr_semicolon_refused :
    ({ name := "sid", value := "x", path := some "/; Domain=evil.example" } : SetCookie).check
      = Option.none := by decide +kernel

/-- So is a control character, which `hasForbidden` let through unless it was
CR, LF or NUL. -/
theorem attr_ctl_refused :
    ({ name := "sid", value := "x", domain := some "a\x01b" } : SetCookie).check
      = Option.none := by decide +kernel

/-- A `Domain` that is not an RFC 1034 `<subdomain>` is refused: it held only
`isAttrValueByte` until 2026-11-07, and `Domain=a b` rendered. -/
theorem domain_not_subdomain_refused :
    ({ name := "sid", value := "x", domain := some "a b" } : SetCookie).check
      = Option.none := by decide +kernel

/-- …and a leading dot, an empty label, a hyphen at a label's edge. -/
theorem domain_malformed_refused :
    (({ name := "sid", value := "x", domain := some ".example.com" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", domain := some "a..b" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", domain := some "-a.example" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", domain := some "a-.example" } : SetCookie).check.isNone)
      = true := by decide +kernel

/-- A host name is accepted, a digit first included (RFC 1123 §2.1). -/
theorem domain_subdomain_accepted :
    ({ name := "sid", value := "x", domain := some "1a.example.com" } : SetCookie).render?
      = some "sid=x; Domain=1a.example.com; Secure; HttpOnly; SameSite=Lax" := by decide +kernel

/-- **CK1.** A `Path` with leading or trailing whitespace is
refused: a user agent trims it (RFC 6265 §5.2), so the browser would store a
path the server did not name. Interior spaces stay (they are not trimmed).

TheoDD-comment-required: regression theorem added — `path_edge_space_refused`;
  its revert (`isPathAttr` without the edge test) is mutation CK1 in
  tool/mutations.sh (checked to be killed). -/
theorem path_edge_space_refused :
    (({ name := "sid", value := "x", path := some " /a" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", path := some "/a " } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", path := some " " } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", path := some "/a b" } : SetCookie).check.isSome)
      = true := by decide +kernel

/-- **CK2.** A `Domain` whose top label is all digits is refused
(RFC 1123 §2.1: a host name's top label is alphabetic); a digit-first label
elsewhere, and a top label containing a letter, stay accepted.

TheoDD-comment-required: regression theorem added — `domain_numeric_tld_refused`;
  its revert is mutation CK2 in tool/mutations.sh (checked to be killed). -/
theorem domain_numeric_tld_refused :
    (({ name := "sid", value := "x", domain := some "1.2" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", domain := some "example.123" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", domain := some "1" } : SetCookie).check.isNone
      && ({ name := "sid", value := "x", domain := some "a.1b" } : SetCookie).check.isSome
      && ({ name := "sid", value := "x", domain := some "1.example" } : SetCookie).check.isSome)
      = true := by decide +kernel

end Rfc6265
