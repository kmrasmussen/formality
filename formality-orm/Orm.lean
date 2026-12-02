-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Schema
public import Orm.Table
public import Orm.Constraint
public import Orm.Query
public import Orm.Write
public import Orm.Statement
public import Orm.Txn
public import Orm.Reads
public import Orm.Rows
public import Orm.Wire
public import Orm.RowBackend
public import Orm.TableFootprint
public import Orm.Answers
public import Orm.Cost
public import Orm.Row
public import Orm.ReadPlan
public import Orm.Drift.Portable
public import Orm.Theory
public import Orm.TxnTheory
public import Orm.ConstraintTheory
public import Orm.Key
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section
