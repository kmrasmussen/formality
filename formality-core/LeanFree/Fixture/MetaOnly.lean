-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The same import behind `meta`: compile time only.
meta import Lean.Exception
meta import LeanFree

/-! Positive control: a `meta` import of a `Lean*` module is `comptime` and
costs nothing at run time. Its emitted C calls
`lean_initialize_runtime_module()`. -/

#lean_free_at_runtime
