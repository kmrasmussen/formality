-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
@[expose] section
open Lean

structure RouteInfo where
    decl: Name
    method: String
    path: String
deriving Inhabited, Repr