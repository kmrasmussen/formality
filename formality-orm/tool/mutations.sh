#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-orm's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the `Orm` library, where the theorems and checks that rule it out are
# stated. Run under a memory cap: a mutant can make elaboration unbounded. The
# driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and
# `retire` are formality-core/tool/mutation-driver.sh's; the gate runs the
# table's own `--check`.
#
# Started 2026-11-11 with the run-time Lean-free audit. R2–R4 were first written
# against a migration tool's compat/rollback questions, before this package had
# a table; they live here because the files they mutate are here. X12 and X18,
# which also mutate `Orm/Drift/Portable.lean`, stay in that tool's table, which
# is not part of this package. The package's earlier hand-run mutations are not
# yet transcribed here.
# `Orm` has `Orm.All` among its roots, so its `#forbid_runtime_imports` is built.
MUT_LIBS=(Orm)
mutations() {
# --- run-time Lean-free elaborators (2026-11-11) — each killed by the
# module's own `#lean_free_at_runtime` (formality-core/LeanFree.lean). The
# mutant is the regression itself: the line `lake shake --fix` added, or a
# `meta` import turned run-time.
mutate "R2 lake shake's run-time import Lean.Exception back in Orm.Table" \
  Orm/Table.lean \
  "public meta import Lean.Elab.SyntheticMVars" \
  $'public meta import Lean.Elab.SyntheticMVars\nimport Lean.Exception' breaks
mutate "R3 lake shake's run-time import Lean.Exception back in Orm.Statement" \
  Orm/Statement.lean \
  "public meta import Orm.Table" \
  $'public meta import Orm.Table\nimport Lean.Exception' breaks
mutate "R4 Orm.Row's elaborator import made run-time (meta dropped)" \
  Orm/Row.lean \
  "public meta import Lean.Elab.Command" \
  "public import Lean.Elab.Command" breaks
# --- every run-time module pinned (2026-11-12). The mutant is a
# private run-time `import Lean.Exception`, the shape `lake shake --fix` writes.
# P-*: a module carrying its own guard (it already `meta`-imports Lean, so the
# guard's `meta import LeanFree` costs no importer anything) — killed by that
# module's `#lean_free_at_runtime`.
local pin='meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)'
local m
for m in Orm Orm/Query Orm/Write Orm/Txn Orm/Rows Orm/Cost Orm/Reads \
         Orm/Drift/Portable Orm/Theory Orm/TxnTheory Orm/ConstraintTheory; do
  mutate "P-${m//\//.} a run-time import Lean.Exception in ${m//\//.}" \
    "$m.lean" "$pin" "$pin"$'\nimport Lean.Exception' breaks
done
# W-*: a module with NO guard of its own (its all-phase closure is Lean-free;
# the guard would make every legacy importer link libLean, which
# formality-core's `LeanFree` explains). No module's guard sees the import — a
# private import is invisible to importers — so only `Orm.All`'s
# `#forbid_runtime_imports` walk, which reads every header, can kill it.
local walk="-- Run-time Lean-free: pinned by \`Orm.All\`'s \`#forbid_runtime_imports\` walk"
for m in Orm/Schema Orm/Constraint Orm/Table/Analysis Orm/ReadPlan Orm/Key; do
  mutate "W-${m//\//.} a run-time import Lean.Exception in ${m//\//.} (Orm.All's walk)" \
    "$m.lean" "$walk" $'import Lean.Exception\n'"$walk" breaks
done
# --- the drift check without leansqlite (2026-11-13). S1/S2 planted
# `import Orm.Async` / `import SQLite.LowLevel` into `Orm.Drift.Portable`,
# killed by `Orm.All`'s walk; each `retire` below records why the split took
# that kill away.
#
# THE REPLACEMENT LIVES WHERE THE PIN HAS TEETH (2026-11-23). A forbidden
# module must RESOLVE for `#forbid_imports` to be what refuses a planted
# import, and in this package none does — that is the point of the split. In
# the Workers storage package (this package's sibling for a Durable Object's
# SQLite) the native package is a `require`, because its test executable
# compares the two backends: there `OrmSqlite` and `SQLite` resolve from a
# library file, and only that package's `OrmWorkers.All` pin refuses them. Its
# S3/S4 are that pair, each seen failing on 2026-11-23 through the build
# service. This package's pin remains the second belt behind its manifest, and
# the honest limit stands: it cannot be exercised HERE.
#
# TheoDD-comment-required: not provable — "the walk, not the manifest, refused
#   this mutant" is module resolution in two build engines, not a Lean
#   proposition. Covered by that package's S3/S4, each seen failing.
retire "S1 the drift check's portable module imports Orm.Async again" \
  "after the split formality-orm holds no Orm.Async and requires no leansqlite, so the mutant dies of 'unknown module' before Orm.All's pin: the manifest, not the walk, kills it (2026-11-23). The pin's kill is that package's S3, where the native package resolves"
retire "S2 the drift check's portable module imports SQLite.LowLevel again" \
  "same as S1: SQLite.LowLevel does not resolve from the C-free core, so the manifest kills the mutant before Orm.All's pin (2026-11-23). The pin's kill is that package's S4, where the binding resolves"
# --- the database operation's model semantics and the wire (2026-11-12)
mutate "DB1 the row model's rollback keeps the rows it should restore — transact_rowBackend" \
  Orm/RowBackend.lean \
  "  rollback := modify fun st => { rows := st.saved.getD st.rows, saved := none }" \
  "  rollback := modify fun st => { st with saved := none }" breaks:transact_rowBackend
mutate "DB2 the value decoder forgets NULL: a nullable column's NULL is an error — decodeColumn_paramOfColumn" \
  Orm/Wire.lean \
  "    | .null => .ok none
    | p => (decodeValue t p).map some" \
  "    | p => (decodeValue t p).map some" breaks:decodeColumn_paramOfColumn
mutate "DB3 an UPDATE asks its store for rows instead of a count — shape_encodeResult" \
  Orm/Wire.lean \
  "  | .update u => ⟨u.toSql, u.params, .changes⟩" \
  "  | .update u => ⟨u.toSql, u.params, .rows⟩" breaks:shape_encodeResult
# --- complete and exact SELECT answers (2026-11-28). Judged by
# hand through `fbz-service build //formality-orm:Orm.Answers` (the remote
# mutant verb has no slot yet); each was seen killed, request ids recorded
# with the package's design notes.
mutate "AN1 completeness weakened to 'a sub-multiset of the slice' (no count) — firstOnly_not_complete" \
  Orm/Answers.lean \
  "    SubBag (ps.map Prod.fst) xs.toList ∧
    SubBag (ps.map Prod.snd) (s.slice db) ∧
    ps.length = s.cap (s.slice db).length ∧" \
  "    SubBag (ps.map Prod.fst) xs.toList ∧
    SubBag (ps.map Prod.snd) (s.slice db) ∧
    True ∧" breaks:firstOnly_not_complete
mutate "AN2 exactness without 'once': a duplicated row counts as exact" \
  Orm/Answers.lean \
  "  once : ∀ {t : Table} (s : Select t), s.Fits db → (ans (.select s)).size ≤ s.cap (s.slice db).length" \
  "  once : True" breaks
mutate "AN3 completeness claimed of every SELECT, fitting or not — exactAnswers_exact" \
  Orm/Answers.lean \
  "  select : ∀ {t : Table} (s : Select t), s.Fits db → s.CompleteAnswer db (ans (.select s))" \
  "  select : ∀ {t : Table} (s : Select t), s.CompleteAnswer db (ans (.select s))" breaks:exactAnswers_exact
# DB4 (the U+0000 guard in `Orm.Run`) and DR1 (the pragma decoder, suite
# `driftwrite`) moved to formality-orm-sqlite's table with the files and the suite
# they test.
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
