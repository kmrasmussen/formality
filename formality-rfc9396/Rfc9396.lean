-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9396.Envelope
public import Rfc9396.Registry
public import Rfc9396.Oauth
public import Rfc9396.Theory

public section
@[expose] section

/-!
# `formality-rfc9396` — OAuth 2.0 Rich Authorization Requests

RFC 9396's `authorization_details` as typed values: the envelope (§2, §5), the
registry of a party's types and the dispatch by `type` (§2, §10), the
attenuation preorder (§6.1), and the stored-decoding rule of §7/§9.2.

`Rfc9396` is this package's umbrella. It is a **copy** of the RFC half of
`formality-authz`'s `Authz.Rar` (`formality-oauth`'s
`EXTENSIONS-DESIGN.md` step 4): the names and the theorem statements are
unchanged, so the oracle for the move is `git diff` on the extracted lines.
The consent screen, narrowing, `admitsUsed`, `implied` and the ledger's keying
stayed in `formality-authz` — they are a platform's, not the RFC's — and the
OAuth bindings (the parameter as a string, the token response member, the
introspection member, the metadata member) are `Rfc9396.Oauth`, which lands
with the base's remaining slots.

**The layering is a fact of the build graph**: this package requires
`formality-oauth`, and `formality-oauth` does not require this one, so
`import Rfc9396` in the base does not resolve.
-/
