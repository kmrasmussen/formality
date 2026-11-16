-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc4648.Digits
public import Rfc4648.Alphabet
public import Rfc4648.Codec
public import Rfc4648.Encoding
public import Rfc4648.Vectors

/-!
# `Rfc4648` — The Base16, Base32, and Base64 Data Encodings

All of RFC 4648, one implementation, strict and canonical, proved. Start at
`Rfc4648.Encoding` (the API: `Rfc4648.encode`, `Rfc4648.decode`, `Text e`); the proofs are in
`Rfc4648.Codec`; the RFC's tables are `Rfc4648.Alphabet`; its §10 vectors are
`Rfc4648.Vectors`. README.md is the account.

Imports nothing outside Lean core.
-/
