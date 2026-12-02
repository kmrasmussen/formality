-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Orm
import ImportGuard

/-!
# `Orm.All`: what the ORM needs at run time, pinned

Plain on purpose: `#forbid_runtime_imports` refuses inside a `module`,
whose environment is built at the exported level and so does not
hold a module's private imports — exactly the shape `lake shake --fix` adds
(`import Lean.Exception`, the run-time import the audit below rules out).

**Two checks, two blind spots covered.** Each run-time module whose closure
already holds `Lean` at the `meta` phase carries `#lean_free_at_runtime`: the
compiler's own rule, run on that module's environment, which sees the module's
own private imports but not an imported module's. Five do not — `Orm.Schema`,
`Orm.Constraint`, `Orm.Table.Analysis`, `Orm.ReadPlan`, `Orm.Key`: their closure
is Lean-free in every phase, and the guard's `meta import LeanFree` would make
every legacy (non-`module`) importer link libLean (formality-core/CoreAll.lean
has the measurement). The pin below walks the whole run-time import closure of
the umbrella from each module's own header, private imports included: no
`Lean*` module is in it, so the ORM's metaprograms — `col%`, `unique%`,
`derive_row%`, the `read_only` tactic — are compile-time only, and
an executable using the ORM does not link libLean through it.
-/

/-- info: run-time import closure of Orm clear of [Lean, Lake] -/
#guard_msgs in
#forbid_runtime_imports from Orm : Lean Lake

/-!
## The core links no C

Before the split `formality-orm` required leansqlite, so a Cloudflare Worker
build — which runs `Orm.transact` over a Durable Object's SQLite through a JS
driver and never opens a database — still resolved a C dependency it never
links, and the release refused the package for its `git` require. The native
backend (a `Stmt` decoder, `Conn`, the async bridge, the drift check against a
file) is now formality-orm-sqlite's. The pin below is the whole package's IMPORT closure,
`meta` imports included: no `SQLite` module, no native-backend module.

It is the second belt, behind the manifest: leansqlite is not required here, so
a planted `import SQLite.LowLevel` dies of "unknown module" before it reaches
the pin. It has therefore not been seen failing here as a pin; the manifest is
the first belt, and `tool/mutations.sh` records why S1/S2 were retired. The
same pin IS seen failing in the Workers storage package, where the native
package is a test-only require and so resolves from a library file (S3/S4,
2026-11-23); that package's README has the record.
-/

/-- info: import closure clear of [SQLite, OrmSqlite] -/
#guard_msgs in
#forbid_imports SQLite OrmSqlite

/-!
## The drift check without leansqlite

`Orm.Drift.Portable` is the check a Cloudflare Durable Object runs through its
own `exec` — the form a migration runner hands a store's statement executor. A
Worker's wasm module cannot link leansqlite, so the check's run-time closure
must not reach it. Before the first split `Orm.Drift` held both halves and its
closure was `Orm.Async` → `Orm.Run` → `SQLite`; since the split those modules
are not in this package at all, and the pin names the module paths they have now.
-/

/-- info: run-time import closure of Orm.Drift.Portable clear of [SQLite, OrmSqlite.Run, OrmSqlite.Async] -/
#guard_msgs in
#forbid_runtime_imports from Orm.Drift.Portable : SQLite OrmSqlite.Run OrmSqlite.Async

/-!
## The axiom footprint of `Orm.Answers`

Complete and exact SELECT answers, the satisfiability witness, a read's value
at the rows, and the worked example with its `Formality.Spec`. Pinned here
because `#print axioms` inside a `module` reads only the exported summary.
`Classical.choice` is expected: `Rows.exactAnswers` CHOOSES the typed
row projecting each matching row, and the counter-witness `Rows.answering`
decides statement equality classically. No `sorryAx`, no `Lean.ofReduceBool`.
-/

/-- info: 'Orm.perm_map_fst_of_perm_map_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Orm.perm_map_fst_of_perm_map_snd

/-- info: 'Orm.Select.projects_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.projects_inj

/-- info: 'Orm.Select.exactAnswer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.exactAnswer_iff

/-- info: 'Orm.Select.ExactAnswer.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.sound

/-- info: 'Orm.Select.ExactAnswer.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.perm

/-- info: 'Orm.Select.ExactAnswer.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.fits

/-- info: 'Orm.Select.ExactAnswer.execAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.execAll

/-- info: 'Orm.Select.ExactAnswer.execAll_of_not_mem_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.execAll_of_not_mem_names

/-- info: 'Orm.Select.ExactAnswer.onRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.onRows

/-- info: 'Orm.Select.ExactAnswer.commitOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Select.ExactAnswer.commitOn

/-- info: 'Orm.Rows.AnswersExactly.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Rows.AnswersExactly.select

/-- info: 'Orm.Rows.AnswersExactly.returning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Rows.AnswersExactly.returning

/-- info: 'Orm.Rows.AnswersExactly.execAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Rows.AnswersExactly.execAll

/-- info: 'Orm.Rows.exactAnswers_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Rows.exactAnswers_exact

/-- info: 'Orm.Reads.value_eq_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Reads.value_eq_of_exact

/-- info: 'Orm.Reads.value_eq_valueOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Reads.value_eq_valueOn

/-- info: 'Orm.Reads.onRows_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Reads.onRows_exact

/-- info: 'Orm.Txn.onRows_bind_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.Txn.onRows_bind_reads

/-- info: 'Orm.AnswersExample.notesAll_exact_after_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.notesAll_exact_after_log

/-- info: 'Orm.AnswersExample.notesAll_not_exact_after_note' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.notesAll_not_exact_after_note

/-- info: 'Orm.AnswersExample.firstOnly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.firstOnly_sound

/-- info: 'Orm.AnswersExample.firstOnly_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.firstOnly_not_complete

/-- info: 'Orm.AnswersExample.dupAnswer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.dupAnswer_complete

/-- info: 'Orm.AnswersExample.dupAnswer_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.dupAnswer_not_exact

/-- info: 'Orm.AnswersExample.answersExactlySpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Orm.AnswersExample.answersExactlySpec
