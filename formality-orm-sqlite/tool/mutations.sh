#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-orm-sqlite's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# (or, for `builds` and `suite:`, be seen to survive/fail where it says). The
# driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and
# `retire` are formality-core/tool/mutation-driver.sh's; the gate runs the
# table's own `--check`.
#
# Moved from formality-orm's table with the files they mutate (2026-11-22): the P-* and W-*
# run-time Lean-free entries for the modules that moved, and DB4. The text of each entry is unchanged; only paths and the audit
# root's name (`OrmSqlite.All`) moved. They were MOVED, not re-run: `--check`
# verifies each old text still occurs where it says; whether each still breaks
# the build is as last recorded.
#
# DR1 left with `driftwrite` on 2026-11-23: the table
# was STALE — "suite 'driftwrite' is not a lean_exe of .'s lakefile" — because
# the suite is the `examples` package's now, and a `suite:` entry is resolved
# against the package that holds it. It is re-targeted, not retired: the entry
# lives in `examples/tool/mutations.sh`, checking the same property against the
# same suite.
# `OrmSqlite` has `OrmSqlite.All` among its roots, so its
# `#forbid_runtime_imports` is built.
MUT_LIBS=(OrmSqlite)
mutations() {
# P-*: a module carrying its own guard — killed by that module's
# `#lean_free_at_runtime` (formality-core/LeanFree.lean). The mutant is a
# private run-time `import Lean.Exception`, the shape `lake shake --fix` writes.
local pin='meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)'
local m
for m in OrmSqlite/Run OrmSqlite/Async OrmSqlite/Drift OrmSqlite/Theory; do
  mutate "P-${m//\//.} a run-time import Lean.Exception in ${m//\//.}" \
    "$m.lean" "$pin" "$pin"$'\nimport Lean.Exception' breaks
done
# W-*: a module with NO guard of its own — only `OrmSqlite.All`'s walk, which
# reads every header, private imports included, can kill it.
local walk="-- Run-time Lean-free: pinned by \`OrmSqlite.All\`'s \`#forbid_runtime_imports\` walk"
for m in OrmSqlite/Decode; do
  mutate "W-${m//\//.} a run-time import Lean.Exception in ${m//\//.} (OrmSqlite.All's walk)" \
    "$m.lean" "$walk" $'import Lean.Exception\n'"$walk" breaks
done
mutate "DB4 the U+0000 guard removed: leansqlite truncates at the NUL again (FFI wall; a Worker host's differential test, note-create-nul)" \
  OrmSqlite/Run.lean \
  "    if v.contains (Char.ofNat 0) then" \
  "    if false then" builds
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
