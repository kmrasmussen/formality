-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The library: the wire-shape model, the checker and its soundness, adapters,
-- the translation from a published schema, a surface's `Wire`, a change in
-- words (`Report`), the executable `Accept`, and the theorems in one place. `ApiCompat.All` adds the audits.
public import ApiCompat.Shape
public import ApiCompat.Compatible
public import ApiCompat.Translate
public import ApiCompat.Wire
public import ApiCompat.Report
public import ApiCompat.Adapter
public import ApiCompat.Oracle
public import ApiCompat.Theory
