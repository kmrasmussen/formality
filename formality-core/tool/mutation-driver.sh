# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0

# mutation-driver.sh — the one driver every package's hand-mutation table runs on.
#
# SOURCED, never run. A package's `tool/mutations*.sh` is a DATA TABLE plus
# one call:
#
#   #!/usr/bin/env bash
#   MUT_LIBS=(Authz AuthzExample)          # what `lake build` must build
#   mutations() {
#     mutate "G1 PEP lets a call through without deciding its need" Authz/Prog.lean \
#       "  if NeedHeld g ctx d e then" "  if True then" breaks
#     retire "G9 …" "why the property no longer exists, and since when"
#   }
#   . "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
#   mutation_main "$@"
#
# Each `mutate NAME FILE OLD NEW EXPECT` is a plausible wrong implementation:
# replace the one occurrence of OLD in FILE (relative to the package) by NEW,
# build MUT_LIBS, restore. EXPECT is one of
#
#   breaks           a PROPERTY must refuse it: a theorem, a `#guard`, a
#                    `#guard_msgs`/`#mints`/`#uses` check, a proof the mutant owes
#   breaks:KILLER    the same, and KILLER (a declaration name, a suffix of its
#                    full name) must be among what refused it; otherwise the run
#                    says KILLED ELSEWHERE (informational, not a failure). The
#                    preflight checks KILLER is still declared somewhere.
#   unrepresentable  the TYPE refuses it at its own site (TheoDD's "made
#                    unrepresentable": a missing proof field, a private
#                    constructor). A claim the reader must check, like `builds`.
#   builds           on purpose: an IO wall, a negative control — say why.
#   suite:EXE        the build must SUCCEED, and the test executable EXE (a
#                    `lean_exe` of the package that builds) must then FAIL.
#
# WHAT REFUSED IT (2026-11-11). A failed build is no longer a
# kill by itself. `mutation-classify.py`, beside this file, reads every located
# error and decides KILLED or VACUOUS — the mutant was never a well-formed
# program (an unknown identifier, a parse error, a type error at the edit), or
# nothing located refused it (an OOM, a link error). Its header is THE RULE and
# where it can misclassify. Measured on its first day: an entry in a downstream
# table "broke" on an unknown identifier and had been counted a kill.
#
# SUITE MODE. For a property only a test can see — a call site in an `IO`
# driver. The suite runs from THIS build only: its binary must have been
# written after the build started, and must differ from the baseline's (else
# the mutation never reached it, and the suite would run unmutated code: an old
# test binary was once run, and its pass believed, after the library build had
# failed elsewhere). Each suite named is built and must PASS at the baseline.
# It runs from its package directory with a fresh FL_SCRATCH, bounded by
# MUT_SUITE_TIMEOUT (default 900 s); a timeout or signal is not a kill.
#
# An entry may take a SIXTH argument, a BUILD TARGET `DIR:LIB[,LIB…]` — the
# package directory (relative to this package) and the libraries to build
# there instead of MUT_LIBS. For a theorem stated in a library this package
# does not import: a table may pin a theorem in a dependency's library that
# none of its own libraries imports, and building MUT_LIBS would then report
# every such mutant as a survivor. Every target an entry names is built at the
# baseline too, so its `breaks` cannot be vacuous. (Added 2026-11-10.)
#
# `retire NAME REASON` keeps a mutation whose property was REDESIGNED AWAY in
# the table, with the reason, instead of deleting it: it is printed on every
# run and counted, and never applied. A retire's label counts for uniqueness
# too: a tombstone that reuses a live entry's label would answer `ONLY=` twice.
#
# `equivalent FILE OLD NEW REASON` declares a mutation NO property can refuse
# (the mutant computes the same function), for a mutation discovery scan to
# skip. Never applied; a stale one is
# informational. See `equivalent()` below. The scan's confirmation stage is
# this driver's PROBE MODE, at the end of this file.
#
#   tool/mutations.sh           preflight, baseline build, every mutation
#   tool/mutations.sh --check   preflight only: every pattern applies and every
#                               label names one entry (seconds, no build)
#   tool/mutations.sh --equivalents   the `equivalent` entries as JSON lines (the scan's reader)
#   tool/mutations.sh --bazel   the same run through Bazel (below, ENGINES)
#   tool/mutations.sh --service the same run through the build service: ONE
#                               request per mutant, the agent worktree's
#                               engine (below, ENGINES)
#   ONLY=B1 tool/mutations.sh   just the entry whose LABEL is B1 — exactly, so
#                               B10 is not selected; ONLY='B1*' is the prefix
#                               form (quote it: the shell would glob it)
#   ONLY=@3f2a91c0 tool/…       just the entry with that content id (below)
#
# ENGINES (2026-11-20; the service, 2026-11-23). A run needs a build engine.
# The preflight (`--check`) never builds, so it is the same under all three.
#
#   (default)  `lake build MUT_LIBS` in each package — the Lake gate's engine.
#   --bazel    formality-bazel/bin/fbz: `fbz build //PKG/...`, and
#              `fbz test //suites:PKG.EXE` for a `suite:` entry. The actions
#              run on the executor (`FBZ_REMOTE=exec`, `FBZ_ROLE=agent`; both
#              are defaulted here, and `FBZ_REMOTE=off` is refused, never
#              worked around). `MUT_ENGINE=bazel` selects the same engine for a
#              caller that cannot add an argument. Since 2026-11-22 `fbz`
#              refuses a local Bazel in an agent worktree (`fbz`'s region "fbz
#              agent guard"), so this engine is a MAIN checkout's.
#   --service  formality-bazel/bin/fbz-service: ONE `fbz-service mutant`
#              REQUEST per mutant, on this worktree's content (HEAD plus the
#              tree `git add -A` would commit). The driver NEVER writes the
#              mutated source: the client applies the patch to a scratch index,
#              names the mutant's tree, and asks an ordinary `fbz build` (a
#              `breaks`/`builds` entry) or `fbz test` (a `suite:` entry) of that
#              tree, which any slot serves, a slot pod included (since
#              2026-11-29; before, a local-only `request.v7`, unservable once
#              there were no local slots). The client's exit is the
#              verdict: 0 MUTANT KILLED, 1 MUTANT SURVIVED, 2 REFUSED, 75 NOT
#              JUDGED (fbz-service's header). A REFUSED or NOT JUDGED is never a
#              kill, so a service outage cannot look like a property with teeth;
#              at the baseline it stops the run. This is the AGENT WORKTREE's
#              engine since 2026-11-22: `lake build` is refused there and so is a
#              local `fbz`, and the request is what the worktree may ask. It
#              builds a PACKAGE (like `--bazel`; `MUT_LIBS` is not named) and it
#              JUDGES a `suite:` entry too. One request per mutant costs one
#              `fbz` route and generation in the slot, so it is a run to
#              schedule, not the merge gate's.
#
# What each name means under `--bazel` and `--service`:
#
#   MUT_LIBS     not named: the engine builds the PACKAGE (`//PKG/...`),
#                which is a superset of `lake build MUT_LIBS`. Building more
#                can refuse more mutants, never fewer; a `builds` entry is a
#                mutant that compiles wherever it is compiled.
#   DIR:LIBS     `//DIR/...` — the sixth argument's package.
#   suite:EXE    `//suites:PKG.EXE`, fbgen's test for the suite
#                (`Fbgen.Suites` names it `PKG.EXE`). A suite the generator
#                refused is no target: the baseline says so, nothing is judged.
#                `--service` judges it too (its mutant request runs `fbz test`).
#
# WHAT "THE MUTATION REACHED THE SUITE" MEANS. Lake's evidence is a binary
# written after the build started and different from the baseline's. Bazel's
# is its own test-result cache: a suite whose executable (and every other
# input) is byte-identical to the baseline's is `(cached) PASSED`, and the
# driver reports VACUOUS — the same statement in the engine's own terms, with
# no timestamp that can lie. A test that RAN and passed is a survivor. The
# service engine reads the same line out of the request's log.
#
# WHAT IT DOES NOT DO. There is no "is this file compiled by a target?" guard:
# a tree whose modules the generator cannot generate is REFUSED by fbz (exit 1,
# the refusals printed; `--allow-refusals` is the gate's flag, never passed
# here), so such a tree fails at the baseline and nothing is judged; an entry
# naming a file nothing compiles is a table defect and the run reports it in
# its own word, SURVIVED. Probe mode is the Lake engine's alone: its
# `_mut_module_built` reads Lake's `.lake/build`, and the scan that generates
# probe tables is not part of this release (`probe_main` says so).
#
# TheoDD-comment-required: not provable — "a mutant was compiled by this
#   engine and refused by that property" is the behaviour of Lake, Bazel, Lean
#   and a process, which no Lean proposition here describes. The pure parts
#   ARE checked in formality-core/test/CoreTest.lean, "the mutation driver:
#   what refused a mutant": Lean's own `FILE:LINE:COL: error:` line is a
#   fixture log there (without it every Bazel `breaks` reads VACUOUS), and a
#   stale table is refused under `--bazel` too. The SERVICE engine's half is a
#   fixture there as well, with a fake client (`MUT_SERVICE_BIN`) whose exit is
#   the request's contract (`fbz-service`: 0 MUTANT KILLED, 1 MUTANT SURVIVED,
#   2 REFUSED, 75 NOT JUDGED): a killed answer whose log holds Lean's own error
#   line must be KILLED by the named theorem; a survived one must be a
#   SURVIVOR; and a client that answers REFUSED or NOT JUDGED must be VACUOUS —
#   never a kill, so a service outage cannot look like a property with teeth.
#   The fixture also sees the mutation in the REQUEST (the patch the client was
#   handed names the edit) and the worktree unedited.
#   The verdicts of real runs are shown by hand: formality-crypto's 30 entries
#   through the service on 2026-11-23, every one as its entry declares.
#
# AN ENTRY'S IDENTITY IS ITS CONTENT; ITS LABEL NAMES EXACTLY ONE ENTRY
# (2026-11-11; exact selection and the duplicate refusal 2026-11-21).
# The first word of NAME ("G1", "R1") is the entry's LABEL: what notes and
# reviews cite and what `ONLY=` selects by. `ONLY=R1` matches the label, not a
# string prefix, so R10–R15 are not run with it; `ONLY='R1*'` asks for the
# prefix on purpose. Two entries may not share a label: the preflight prints
# DUPLICATE LABEL with both table lines and the commit that wrote each (`git
# blame`), and exits 3 — "nothing was tested" — because `ONLY=<label>` would
# otherwise name two entries. The workspace gate's `fl-mutations` refuses a
# table on that exit, so a branch that adds a label already taken is corrected
# by a RENAME before it merges.
#
# The entry's identity, though, is its CONTENT ID: `@` and the first 8 hex
# digits of SHA-256 over FILE, OLD, NEW and the build target, NUL-separated —
# the mutation itself, which two branches cannot pick by accident. It is
# printed beside the label on every line, so `ONLY=@<id>` still selects one
# entry and a rename changes nothing else. (On 2026-11-11 two branches each
# added `R1` to one package's table; the behaviour chosen then was to report
# the collision and run both. Exact-label selection makes that ambiguous —
# `ONLY=R1` would mean two different mutants — so the refusal is back, now
# with the content id as the stable identity and with the two lines named.)
#
# Still STALE (exit 2, not 3): the SAME mutation twice with CONTRADICTING
# expectations (one says `breaks`, the other `builds`) — two claims about one
# edit, of which one is false. The same mutation twice with the same
# expectation is reported (SAME MUTATION) and run twice; harmless.
#
# TheoDD-comment-required: not provable — "ONLY selects exactly the entry it
#   names" is how bash compares a string, and a table's labels are text, so no
#   Lean proposition describes either. What IS proved is the gate's reading of
#   the refusal: `Mutations.ofExit_three` and `ofExit_passes_iff` (exit 3 is
#   `duplicateLabel`, never a pass).
#   Seen to fail: `fltest`'s "mutation driver: exact labels and the R1/R1
#   merge" does a real `git merge` of two branches that each add `R1`,
#   requires exit 3 naming both lines, then renames one and requires exit 0;
#   `formality-core/test/CoreTest.lean` runs `ONLY=R1` against a table holding
#   R1 and R10 and requires one entry, and `ONLY='R1*'` requires two.
#
# EXIT STATUS — four outcomes, kept apart on purpose (CI reads them):
#   0  every mutation did what it is expected to (killed, or built where marked);
#      VACUOUS entries are REPORTED but do not change the code, unless
#      MUT_VACUOUS=fail (below)
#   1  a MUTANT SURVIVED (or an expected-to-build edit broke): a theorem lost its
#      teeth — or, under MUT_VACUOUS=fail, an entry was VACUOUS: its theorem was
#      never shown to have any
#   2  the SCRIPT IS STALE, or could not be judged: a pattern no longer occurs
#      exactly once in its file, an entry is malformed, a named killer or suite
#      no longer exists, or the unmutated tree (or a named suite) does not
#      build or pass. NOTHING WAS TESTED.
#   3  a DUPLICATE LABEL: two entries of the table answer the same `ONLY=`.
#      A table defect, fixed by renaming one — not by re-targeting code.
#      NOTHING WAS TESTED. (`fl-mutations` reports it as its own finding.)
#
# MUT_VACUOUS=report (the default) | fail. Report-only is a policy choice, not
# a judgement that vacuous entries are fine: the tables carried them unseen
# until 2026-11-11, and failing every full run on the day the classifier
# arrived would block the tables that still hold them. Proposed: `fail` as
# the default once each table is clean. CI runs only `--check`, which builds
# nothing and so cannot see vacuity at all; the flag governs full runs.
#
# WHY IT EXISTS (2026-11-10). Three packages carried a copy of the same
# driver, word for word, and in each a pattern that no longer matched printed
# one line among forty and the run went on. Measured that day: 6 of one
# package's entries, 7 of another's 36 and 10 of a third's 51 had silently
# stopped checking anything when their code moved. A stale entry is a defect of the TABLE, not a surviving mutant,
# so it is reported before any build, with its own exit code. A pattern must
# occur EXACTLY once: two occurrences would mutate whichever comes first, which
# may not be the code the entry names. And the baseline must build, or every
# `breaks` would pass vacuously.
#
# The driver came from the most improved of those copies; this is now the only
# copy.
#
# TheoDD-comment-required: regression check added — the preflight (exit 2 on a
#   pattern that does not occur exactly once) is run by the workspace's CI for
#   every declared script, which first runs a planted stale table and refuses
#   to judge anything if that control does not fail. Not a theorem: "this text
#   still names the code a theorem pins" is a fact about two files' bytes, not
#   a Lean proposition.

# Sanctioned Lake caller: the mutation driver builds each mutant with Lake. Its lake runs are logged and run in the capped slice.
export FORMALITY_LAKE_ALLOWED=${FORMALITY_LAKE_ALLOWED:-mutation-driver}
set -u

# This driver's own directory (its classifier sits beside it), before the cd.
_mut_driver_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# The tree root, from the driver's own place (`<root>/formality-core/tool`):
# the Bazel workspace's root IS the checkout (formality-bazel/bin/fbz). Not
# `git rev-parse`: a scratch tree (CoreTest's) has no git and no fbz, and the
# engine then says so by name instead of guessing a root.
_mut_root=$(cd "$_mut_driver_dir/../.." 2>/dev/null && pwd -P) || _mut_root=$_mut_driver_dir
_mut_fbz="$_mut_root/formality-bazel/bin/fbz"
# The build service's client (the third engine, `--service`). `MUT_SERVICE_BIN`
# lets a test drive the engine with a fake client: the engine's contract is the
# client's exit code and its streamed log, not the service.
_mut_service=${MUT_SERVICE_BIN:-$_mut_root/formality-bazel/bin/fbz-service}
# The build engine (header, ENGINES): `lake` unless asked otherwise.
_mut_engine=${MUT_ENGINE:-lake}
# The package directory is the parent of the calling script's directory, or
# MUT_PACKAGE_DIR when the caller says so (a probe table generated outside the
# package by a mutation scan; see PROBE MODE).
cd "${MUT_PACKAGE_DIR:-$(dirname "$0")/..}" || { echo "mutation-driver: cannot enter the package directory" >&2; exit 2; }
MUT_SCRIPT="$(basename "$0")"

_mut_mode=run
_mut_stale=0 _mut_survived=0 _mut_ran=0 _mut_retired=0 _mut_entries=0 _mut_dup=0
_mut_vacuous=0 _mut_elsewhere=0
_mut_equivalents=0 _mut_eq_stale=0
_mut_suites=""    # newline-separated distinct DIR<TAB>EXE named by `suite:` entries
declare -A _mut_suite_hash=()   # DIR<TAB>EXE -> the baseline binary's SHA-256
# Preflight's record of every entry seen, one per line, TAB-separated:
#   LABEL  CONTENT-ID-or-"retired"  EXPECT  TABLE-LINE
_mut_seen=""
_mut_targets=""   # newline-separated distinct DIR:LIBS targets named by entries
_mut_pending=""
# Where a mutation's backup lives: OUTSIDE the checkout (2026-11-20). It used
# to be `<file>.mutbak` beside the file, and under the Bazel engine that is a
# file in the package: `fl-key sources` records every file of a package, so the
# backup became an INPUT of the generator — it forced a regeneration each time
# one appeared and vanished, and a generation that had recorded one crashed
# when the driver removed it ("uncaught exception: no such file or directory",
# seen twice after a killed run). A backup is not a source; it belongs where no
# walk looks. A run that is killed now leaves the mutation in the tree and no
# stray file beside it: `git status` names it, and `git checkout -- FILE` is
# the restore.
_mut_backup_dir=""
_mut_backup_of() { printf '%s/%s' "$_mut_backup_dir" "$(printf '%s' "$1" | tr '/' '_')"; }
_mut_restore() {
  if [ -n "$_mut_pending" ] && [ -n "$_mut_backup_dir" ] &&
     [ -f "$(_mut_backup_of "$_mut_pending")" ]; then
    cp -p "$(_mut_backup_of "$_mut_pending")" "$_mut_pending"
  fi
  _mut_pending=""
}
_mut_cleanup() { _mut_restore; [ -z "$_mut_backup_dir" ] || rm -rf "$_mut_backup_dir"; }
trap '_mut_cleanup' EXIT
trap '_mut_cleanup; exit 130' INT TERM

_mut_occurrences() {
  python3 -I -c '
import sys
print(open(sys.argv[1], encoding="utf-8").read().count(sys.argv[2]))' "$1" "$2"
}

# `_mut_selected NAME [CONTENT-ID]`: the label EXACTLY, `ONLY='<label>*'` for a
# prefix (the `*` is what asks for one), or `ONLY=@<content id prefix>`. The
# comparison is against the first word of NAME, so `ONLY=R1` cannot select
# `R10`; before 2026-11-21 it was a prefix match on the whole name, and it did.
_mut_selected() {
  [ -z "${ONLY:-}" ] && return 0
  local label=${1%% *}
  case "$ONLY" in
    @*) [ -n "${2:-}" ] && [[ "$2" == "${ONLY#@}"* ]] ;;
    *'*') [[ "$label" == "${ONLY%'*'}"* ]] ;;
    *) [[ "$label" == "$ONLY" ]] ;;
  esac
}

# The content id of `mutate NAME FILE OLD NEW EXPECT [TARGET]`: 8 hex digits
# of SHA-256 over FILE, OLD, NEW, TARGET, NUL-separated. Not EXPECT: the same
# edit with two expectations is ONE mutation claimed two ways (see the header).
_mut_cid() {
  printf '%s\0%s\0%s\0%s' "$1" "$2" "$3" "$4" | sha256sum | cut -c1-8
}

# What an EXPECT word claims about the BUILD: `breaks`, `breaks:KILLER` and
# `unrepresentable` say it fails; `builds` and `suite:EXE` say it succeeds.
# Two entries for one mutation contradict when these differ.
_mut_claim() {
  case "$1" in
    breaks|breaks:*|unrepresentable) echo fails ;;
    *) echo succeeds ;;
  esac
}

# Where a table line came from: `tool/<table>:<line>`, and the commit that
# last wrote it when git can say (best effort — provenance, never a verdict).
_mut_where() {
  local line=$1 c
  c=$(git blame -L "$line,$line" --porcelain -- "tool/$MUT_SCRIPT" 2>/dev/null |
      awk 'NR==1 { sha=substr($1,1,10) } /^summary / { sub(/^summary /,""); print sha " " $0; exit }')
  case "$c" in
    0000000000*) c="not committed yet" ;;
  esac
  echo "tool/$MUT_SCRIPT:$line${c:+ ($c)}"
}

# Record one entry in the preflight; report a duplicate label or a repeated
# mutation against every entry seen before it. A label is the name's first
# word ("G1", "A14"). A duplicate label is a table defect (exit 3): with
# exact-label selection, ALSO a duplicate would run two different mutants.
_mut_note() {   # _mut_note NAME CID-or-retired EXPECT LINE
  local label=${1%% *} cid=$2 expect=$3 line=$4 l c e n
  while IFS=$'\t' read -r l c e n; do
    [ -n "$l" ] || continue
    if [ "$cid" != retired ] && [ "$c" = "$cid" ]; then
      if [ "$(_mut_claim "$e")" != "$(_mut_claim "$expect")" ]; then
        echo "STALE $1: the same mutation @$cid as $(_mut_where "$n") ('$l'), which expects $e — one of the two claims is false"
        _mut_stale=$((_mut_stale+1))
      else
        echo "SAME MUTATION @$cid — $(_mut_where "$line") ('$label') and $(_mut_where "$n") ('$l'): run twice, harmless; delete one"
      fi
    elif [ "$l" = "$label" ]; then
      echo "DUPLICATE LABEL $label — $(_mut_where "$n") (@$c) and $(_mut_where "$line") (@$cid): ONLY=$label would run two entries; rename one (the content id need not change)"
      _mut_dup=$((_mut_dup+1))
    fi
  done <<< "$_mut_seen"
  _mut_seen="$_mut_seen$label"$'\t'"$cid"$'\t'"$expect"$'\t'"$line"$'\n'
}

# ---------------------------------------------------------------------------
# THE ENGINES. Two functions carry every engine difference — `_mut_build` (a
# build, the log on stdout, the exit code) and `_mut_suite_outcome` (a suite
# run, one `STATUS<TAB>DETAIL` line). Everything above and below them (the
# table, the preflight, the classifier's verdict, the exit codes) is one
# implementation for both.
#
# The Lake engine is the one every table was written for; the Bazel engine's
# names and what they mean are the header's ENGINES section.

# Build MUT_LIBS here, or a `DIR:LIB,LIB` target; any further arguments are
# more targets to build in the same invocation (a suite's executable).
_mut_build() {
  if [ "$_mut_engine" = bazel ]; then _mut_build_bazel "$@"; return; fi
  if [ "$_mut_engine" = service ]; then _mut_build_service "$@"; return; fi
  local target=${1:-}; shift
  if [ -z "$target" ]; then lake build "${MUT_LIBS[@]}" "$@"; return; fi
  local dir=${target%%:*} libs=${target#*:}
  ( cd "$dir" && IFS=, && set -- $libs "$@" && unset IFS && lake build "$@" )
}

# The directory a target builds in: the package, or a target's DIR.
_mut_dir() { if [ -z "${1:-}" ]; then echo .; else echo "${1%%:*}"; fi; }

_mut_classifier() { echo "$_mut_driver_dir/mutation-classify.py"; }

# The directory a log's file paths start from (the classifier's
# `package_roots`): the package being built, as Lake prints a module's path
# relative to its own package; the TREE ROOT under Bazel and the service, which
# print paths relative to the workspace (`PKG/Module.lean`).
_mut_classify_dir() {
  if [ "$_mut_engine" = bazel ] || [ "$_mut_engine" = service ]; then
    echo "$_mut_root"
  else
    echo "$1"
  fi
}

# `_mut_suite_bin DIR EXE`: the executable's path, as Lake reports it (it is
# built already; `lake query` builds nothing new then).
_mut_suite_bin() {
  ( cd "$1" && lake query "$2" 2>/dev/null | tail -n1 )
}

_mut_hash() { sha256sum "$1" 2>/dev/null | cut -c1-64; }

# `_mut_suite_run DIR BIN`: run a suite binary from its package directory,
# with its own fresh scratch directory (Check.Scratch refuses to run without
# one) and a bound (MUT_SUITE_TIMEOUT seconds, default 900).
# Prints nothing; returns the suite's exit code (124: the bound).
# `ONLY` is this driver's selector, not the suite's: unset for the suite, or a
# suite that itself runs a mutation table (coretest's driver checks) selects
# nothing under `ONLY=B` and fails on the unmutated tree (seen 2026-11-12).
_mut_suite_run() {
  local scratch rc
  scratch=$(mktemp -d) || return 125
  ( cd "$1" && env -u ONLY FL_SCRATCH="$scratch" timeout "${MUT_SUITE_TIMEOUT:-900}" "$2" ) >/dev/null 2>&1
  rc=$?
  rm -rf "$scratch"
  return $rc
}

# `_mut_suite_outcome DIR EXE T0NS` — RUN the suite and say what happened, one
# line, `STATUS<TAB>DETAIL`, STATUS one of
#
#   FAILED    the suite ran and failed: the mutant was killed by it
#   PASSED    the suite ran (an unmutated run, or a survivor) and passed
#   UNJUDGED  no verdict: the executable does not exist, is not this build's,
#             the mutation does not reach it, or it did not finish
#
# The two engines answer "did the mutation reach it" differently, and each by
# its own mark rather than by trust (header, ENGINES): Lake by the binary's
# time and hash, Bazel by its test-result cache.
_mut_suite_outcome() {
  if [ "$_mut_engine" = bazel ]; then _mut_suite_outcome_bazel "$@"; return; fi
  if [ "$_mut_engine" = service ]; then
    # Unreachable: the preflight refuses a `suite:` entry under this engine
    # (nothing is built then). Kept so a caller that bypasses the preflight
    # gets "not judged", never a pass.
    printf 'UNJUDGED\tthe service engine does not run a suite: a request builds, it does not test\n'; return
  fi
  local dir=$1 exe=$2 t0=$3 bin
  bin=$(_mut_suite_bin "$dir" "$exe")
  if [ -z "$bin" ] || [ ! -x "$bin" ]; then
    printf 'UNJUDGED\tLake names no executable for %s\n' "$exe"; return
  fi
  if [ -n "$t0" ] && [ "$(stat -c %.9Y "$bin" | tr -d .)" -lt "$t0" ]; then
    printf 'UNJUDGED\t%s\n' "$exe's binary predates this build: the mutation does not reach it"; return
  fi
  if [ -n "$t0" ] && [ "$(_mut_hash "$bin")" = "${_mut_suite_hash[$dir$'\t'$exe]:-}" ]; then
    printf 'UNJUDGED\t%s\n' "$exe's binary is byte-identical to the baseline's: the mutation does not reach it"; return
  fi
  local src
  _mut_suite_run "$dir" "$bin"; src=$?
  case $src in
    0) printf 'PASSED\texit 0\n' ;;
    124|125|126|127|13[0-9]|14[0-9])
      printf 'UNJUDGED\tsuite %s did not finish (exit %s: timeout, signal or not runnable) — not judged\n' "$exe" "$src" ;;
    *) printf 'FAILED\texit %s, from this build%s binary\n' "$src" "'s" ;;
  esac
}

# --- the Bazel engine (header, ENGINES) -----------------------------------

# `_mut_bazel_pkg DIR`: DIR (relative to the package) as a Bazel package path
# relative to the tree root. Fails when DIR is not below the root.
_mut_bazel_pkg() {
  local d
  d=$( cd "$1" 2>/dev/null && pwd -P ) || return 1
  case "$d" in
    "$_mut_root"/*) printf '%s\n' "${d#"$_mut_root"/}" ;;
    *) return 1 ;;
  esac
}

# `_mut_bazel_build DIR`: build the package of DIR (its `//DIR/...`): every
# target fbgen generated for it, which is the superset of `lake build
# MUT_LIBS` and includes the package's suites' executables.
_mut_build_bazel() {
  local dir pkg
  dir=$(_mut_dir "${1:-}")
  if ! pkg=$(_mut_bazel_pkg "$dir"); then
    echo "mutation-driver: $dir is not a package below the tree root — nothing built"
    return 2
  fi
  ( cd "$_mut_root" && "$_mut_fbz" build "//$pkg/..." 2>&1 )
}

# --- the service engine (header, ENGINES) ----------------------------------
# `_mut_build_service DIR`: ONE `fbz-service build` REQUEST for the package of
# DIR. The client names this worktree's content (HEAD + every uncommitted edit),
# a slot reproduces it and builds, and the client streams the slot's log back —
# the same `FILE:LINE:COL: error:` lines the Bazel engine reads, so the
# classifier is unchanged. Its exit is the build's: 0 compiled, 1 did not.
# Anything else (2 REFUSED, 75 NOT JUDGED, an older protocol's 34, …) is the
# SERVICE's, not a failed build: a log line is printed so the classifier's
# VACUOUS detail says so, and an entry can never be counted killed because the
# service was down.
_mut_build_service() {
  local dir pkg rc
  dir=$(_mut_dir "${1:-}")
  if [ $# -gt 1 ]; then
    echo "mutation-driver: the service engine builds a package, not an executable ($2) — nothing built"
    return 2
  fi
  if ! pkg=$(_mut_bazel_pkg "$dir"); then
    echo "mutation-driver: $dir is not a package below the tree root — nothing built"
    return 2
  fi
  ( cd "$_mut_root" && "$_mut_service" build --targets "//$pkg/..." "$_mut_root" 2>&1 )
  rc=$?
  # The client's exit is 0 compiled or 1 did not; everything else is about the
  # SERVICE (2 REFUSED, 75 NOT JUDGED, 34 no answer from an older protocol, …),
  # and a log line names it so the classifier's VACUOUS detail says so.
  case $rc in
    0|1) ;;
    2)  printf 'error: mutation-driver: the build service REFUSED this request — the tree was not judged\n' ;;
    75) printf 'error: mutation-driver: the build service did NOT JUDGE this request (no slot, no daemon, or no answer in time) — the tree was not judged\n' ;;
    *)  printf 'error: mutation-driver: the build service did not judge this request (client exit %s) — the tree was not judged\n' "$rc" ;;
  esac
  return $rc
}

# `_mut_service_mutant TARGETS PATCH [--test]`: ONE `fbz-service mutant`
# REQUEST on this worktree's content, the client's log on stdout and its exit
# (0 MUTANT KILLED, 1 MUTANT SURVIVED, 2 REFUSED, 75 NOT JUDGED). The mutation
# travels as the request's patch; nothing of this worktree is edited.
_mut_service_mutant() { # TARGETS PATCH [--test]
  local targets=$1 patch=$2; shift 2
  ( cd "$_mut_root" && "$_mut_service" mutant --mutation "$patch" "$@" --targets "$targets" "$_mut_root" 2>&1 )
}

# `_mut_service_test TARGETS`: ONE `fbz-service test` request — the baseline a
# `suite:` entry needs (the suite PASSES before the mutation, or nothing is
# judged). Exit 0 passed, 1 failed, 2 REFUSED (no test named), 75 NOT JUDGED.
_mut_service_test() { # TARGETS
  ( cd "$_mut_root" && "$_mut_service" test --targets "$1" "$_mut_root" 2>&1 )
}

# What a service engine call's non-verdict exit says, in one phrase.
_mut_service_note() { # EXIT
  case $1 in
    2)  printf 'REFUSED — the request is wrong, not the mutant' ;;
    75) printf 'NOT JUDGED — no slot, no daemon, or no answer in time' ;;
    *)  printf 'client exit %s' "$1" ;;
  esac
}

# `_mut_judge_service FILE OLD NEW EXPECT TARGET EXE MODE KILLER NAME CID` —
# one mutation under the service engine: the patch, the request, and the entry's
# line. The client's exit IS the verdict (its contract), so a REFUSED or NOT
# JUDGED can never be counted as a kill; the classifier is asked only to NAME
# what refused a build, and the request's log answers the suite's three ways.
_mut_judge_service() {
  local f=$1 old=$2 new=$3 expect=$4 target=$5 exe=$6 mode=$7 killer=$8 name=$9 cid=${10}
  local own ownrel pkg label log rc status why verdict detail tag
  tag="$name @$cid"
  own=$(pwd -P)
  case "$own" in
    "$_mut_root"/*) ownrel=${own#"$_mut_root"/};;
    *) echo "VACUOUS $tag: $_mut_root is not the tree of this package, and the service names a tree — nothing was judged"
       _mut_vacuous=$((_mut_vacuous+1)); return;;
  esac
  if ! pkg=$(_mut_bazel_pkg "$(_mut_dir "$target")"); then
    echo "VACUOUS $tag: $(_mut_dir "$target") is not a package below the tree root"
    _mut_vacuous=$((_mut_vacuous+1)); return
  fi
  if [ -n "$exe" ]; then label="//suites:$pkg.$exe"; else label="//$pkg/..."; fi
  if ! _mut_patch "$f" "$old" "$new" "$ownrel/$f"; then
    echo "VACUOUS $tag: could not write the mutation patch"
    _mut_vacuous=$((_mut_vacuous+1)); return
  fi
  local first=$_mut_first last=$_mut_last
  if [ -n "$exe" ]; then
    log=$(_mut_service_mutant "$label" "$_mut_patch_file" --test); rc=$?
  else
    log=$(_mut_service_mutant "$label" "$_mut_patch_file"); rc=$?
  fi
  _mut_ran=$((_mut_ran+1))
  # A suite entry: killed by the suite (its line FAILED), or at the build before
  # it (a located Lean error — stronger than declared); a `(cached) PASSED` is
  # the mutation not reaching the executable, never a survivor.
  if [ -n "$exe" ]; then
    if [ "$rc" != 0 ] && [ "$rc" != 1 ]; then
      echo "VACUOUS $tag: the service did not judge it ($(_mut_service_note "$rc"))"
      _mut_vacuous=$((_mut_vacuous+1)); return
    fi
    # The LOG decides which way: killed by the suite (its line FAILED), at the
    # build before it (a located Lean error — stronger than declared), or not
    # reached at all (`(cached) PASSED`, never a survivor).
    IFS=$'\t' read -r status why < <(printf '%s\n' "$log" | _mut_bazel_verdict "$label")
    [ -n "$status" ] || { status=UNJUDGED; why="the engine gave no verdict"; }
    case "$status" in
      FAILED)
        if [ "$rc" = 0 ]; then echo "ok   $tag (killed by suite $exe, $why)"
        else echo "VACUOUS $tag: the log says $why, the client says survived"; _mut_vacuous=$((_mut_vacuous+1)); fi;;
      CACHED) echo "VACUOUS $tag: $why"; _mut_vacuous=$((_mut_vacuous+1));;
      PASSED)
        if [ "$rc" = 1 ]; then
          echo "FAIL $tag: expected suite $exe to fail, it passed (SURVIVED)"
          _mut_survived=$((_mut_survived+1))
        else echo "VACUOUS $tag: the log says $why, the client says killed"; _mut_vacuous=$((_mut_vacuous+1)); fi;;
      *)
        if [ "$rc" != 0 ]; then echo "VACUOUS $tag: $why"; _mut_vacuous=$((_mut_vacuous+1)); return; fi
        IFS=$'\t' read -r verdict detail < <(printf '%s\n' "$log" |
          python3 -I "$(_mut_classifier)" classify "$_mut_root" "$f" "$first" "$last" "$mode" "$killer")
        [ -n "$verdict" ] || { verdict=VACUOUS; detail="the classifier gave no verdict"; }
        case "$verdict" in
          KILLED) echo "ok   $tag (killed at the build, before suite $exe — stronger than declared; make it \`breaks\`) — $detail";;
          ELSEWHERE) echo "ok   $tag (KILLED ELSEWHERE at the build, before suite $exe: $detail)"; _mut_elsewhere=$((_mut_elsewhere+1));;
          *) echo "VACUOUS $tag: $why; $detail"; _mut_vacuous=$((_mut_vacuous+1));;
        esac;;
    esac
    return
  fi
  # A build entry: `builds` expects the mutant to compile (SURVIVED, exit 1);
  # `breaks`/`unrepresentable` expect a judged failure (KILLED, exit 0).
  if [ "$expect" = builds ]; then
    if [ "$rc" = 1 ]; then echo "ok   $tag (builds, as declared)"
    elif [ "$rc" = 0 ]; then
      echo "FAIL $tag: expected builds, got breaks (SURVIVED)"; _mut_survived=$((_mut_survived+1))
    else echo "VACUOUS $tag: the service did not judge it ($(_mut_service_note "$rc"))"; _mut_vacuous=$((_mut_vacuous+1)); fi
    return
  fi
  if [ "$rc" = 1 ]; then
    echo "FAIL $tag: expected $expect, got builds (SURVIVED)"
    _mut_survived=$((_mut_survived+1)); return
  fi
  if [ "$rc" != 0 ]; then
    echo "VACUOUS $tag: the service did not judge it ($(_mut_service_note "$rc"))"
    _mut_vacuous=$((_mut_vacuous+1)); return
  fi
  IFS=$'\t' read -r verdict detail < <(printf '%s\n' "$log" |
    python3 -I "$(_mut_classifier)" classify "$_mut_root" "$f" "$first" "$last" "$mode" "$killer")
  [ -n "$verdict" ] || { verdict=VACUOUS; detail="the classifier gave no verdict"; }
  case "$verdict" in
    KILLED) echo "ok   $tag (killed $detail)";;
    ELSEWHERE) echo "ok   $tag (KILLED ELSEWHERE: $detail)"; _mut_elsewhere=$((_mut_elsewhere+1));;
    *) echo "VACUOUS $tag: $detail"; _mut_vacuous=$((_mut_vacuous+1));;
  esac
}

# one `STATUS<TAB>DETAIL` line: `FAILED`, `PASSED`, `CACHED` (the test-result
# cache's `(cached) PASSED`) or `UNJUDGED`. A pure function of the text, so
# CoreTest checks it on fixture output (`Fbgen.Suites` names the test
# `PKG.EXE`); only `_mut_suite_outcome_bazel` runs fbz around it.
_mut_bazel_verdict() {
  local label=$1 out line="" l rest
  out=$(cat)
  # The summary line the label starts: `//suites:x  PASSED in 0.7s`,
  # `(cached) PASSED`, `FAILED in 0.6s`, `TIMEOUT in 900.1s`. The last wins (a
  # retry prints its own).
  while IFS= read -r l; do
    case "$l" in
      "$label "[[:space:]]*) line=$l ;;
    esac
  done <<< "$out"
  if [ -z "$line" ]; then
    l=$( printf '%s\n' "$out" | grep -m1 '^ERROR: ' )
    printf 'UNJUDGED\t%s did not run (%s)\n' "$label" "${l:-no test line and no ERROR: line}"
    return
  fi
  rest=${line#"$label"}
  rest=${rest#"${rest%%[![:space:]]*}"}
  case "$rest" in
    *"(cached)"*PASSED*)
      printf 'CACHED\t%s: Bazel reports (cached) PASSED — the executable is byte-identical to the baseline, so the mutation does not reach it\n' "${label##*.}" ;;
    *TIMEOUT*|*"NO STATUS"*|*"FAILED TO BUILD"*)
      printf 'UNJUDGED\t%s did not finish (%s) — not judged\n' "$label" "${rest# }" ;;
    *FAILED*) printf 'FAILED\t%s, from this build%s binary\n' "${rest# }" "'s" ;;
    *PASSED*) printf 'PASSED\t%s\n' "${rest# }" ;;
    *) printf 'UNJUDGED\t%s: %s\n' "$label" "${rest# }" ;;
  esac
}

# `_mut_suite_outcome_bazel DIR EXE T0NS`: `fbz test //suites:PKG.EXE`, and
# what Bazel said about it. `(cached)` is the mutation-did-not-reach-it mark:
# Bazel caches a test by the content of everything it read (its executable
# included), so a cached PASS is the baseline's PASS. T0NS is not used: Bazel
# has no stale binary to date.
_mut_suite_outcome_bazel() {
  local dir=$1 exe=$2 pkg label out
  if ! pkg=$(_mut_bazel_pkg "$dir"); then
    printf 'UNJUDGED\t%s is not a package below the tree root\n' "$dir"; return
  fi
  label="//suites:$pkg.$exe"
  out=$( cd "$_mut_root" && "$_mut_fbz" test "$label" 2>&1 )
  printf '%s\n' "$out" | _mut_bazel_verdict "$label"
}

# There is no "is this file a source of a target?" guard, on purpose. It would
# have to read the generated `BUILD.bazel`'s `srcs` spelling, and a change in
# that spelling would turn every entry VACUOUS — the quiet direction — where a
# missing module cannot happen silently: `fbz` REFUSES a tree whose modules it
# cannot generate (exit 1, the refusals printed; `--allow-refusals` is the
# gate's flag and the driver never passes it), so such a tree fails at the
# baseline and nothing is judged. An entry naming a file nothing compiles is a
# table defect, and the run says so in its own words: SURVIVED.

# A target is well formed: `DIR:LIBS`, DIR a Lake package, LIBS non-empty.
_mut_target_ok() {
  local dir=${1%%:*} libs=${1#*:}
  [ "$dir" != "$1" ] && [ -n "$dir" ] && [ -n "$libs" ] &&
    { [ -f "$dir/lakefile.lean" ] || [ -f "$dir/lakefile.toml" ]; }
}

# `_mut_apply FILE OLD NEW`: back FILE up (restored by the trap, or by
# `_mut_restore`), replace the one occurrence of OLD by NEW, and set
# `_mut_first`/`_mut_last` to the lines of the mutated file the EDIT occupies — the part of NEW that differs
# from OLD, their common prefix and suffix left out, since a pattern often
# carries context to be unique: errors there are the mutant's own (the
# classifier's REGION `site`).
# The backup is OUTSIDE the checkout (`_mut_backup_dir`, above): a file beside
# the source is a file of the package to every walk, and under the Bazel engine
# it is a generation input. Called in THIS shell, never in `$(…)`: the
# backup's name must reach the trap, and a subshell's `_mut_pending` dies with
# it (the file then stays mutated — seen once, in this refactor's first run).
# A temporary directory OUTSIDE the checkout, made once per run: the backup
# `_mut_apply` keeps and the patch `--service` sends both live here, where no
# walk of any engine can see them (`_mut_cleanup` removes it).
_mut_tmpdir() {
  [ -n "$_mut_backup_dir" ] || _mut_backup_dir=$(mktemp -d) ||
    { echo "mutation-driver: no temporary directory" >&2; exit 2; }
  printf '%s\n' "$_mut_backup_dir"
}

# `_mut_patch FILE OLD NEW TREE-RELATIVE-FILE` — the mutation as a patch from
# the content it names to the mutant, written to `_mut_patch_file`, and the
# lines the edit occupies in `_mut_first`/`_mut_last` (the classifier's site).
# The REQUESTER's tree is not written: under `--service` the edit exists only in
# the request, and the slot applies it to its own checkout. The diff's paths are
# the TREE ROOT's (`a/F` … `b/F`, which `git apply -p1` reads from the root),
# not the package's.
_mut_patch() { # FILE OLD NEW TREE-RELATIVE-FILE
  local d span
  d=$(_mut_tmpdir)
  _mut_patch_file="$d/mutation.diff"
  span=$(python3 -I -c '
import sys, difflib
f, old, new, rel, out = sys.argv[1:6]
s = open(f, encoding="utf-8").read()
at = s.index(old)
t = s.replace(old, new, 1)
diff = list(difflib.unified_diff(s.splitlines(True), t.splitlines(True),
                                 fromfile="a/" + rel, tofile="b/" + rel, n=3))
if not diff:
    sys.exit(3)
open(out, "w", encoding="utf-8").writelines(diff)
p = 0
while p < min(len(old), len(new)) and old[p] == new[p]:
    p += 1
q = 0
while q < min(len(old), len(new)) - p and old[-1 - q] == new[-1 - q]:
    q += 1
changed_end = max(p, len(new) - q)
first = s[:at].count("\n") + new[:p].count("\n") + 1
last = s[:at].count("\n") + new[:changed_end].count("\n") + 1
if changed_end > p and new[changed_end - 1] == "\n":
    last -= 1
print(first, max(first, last))' "$1" "$2" "$3" "$4" "$_mut_patch_file") || return 1
  read -r _mut_first _mut_last <<< "$span"
}

_mut_apply() {
  [ -n "$_mut_backup_dir" ] || _mut_backup_dir=$(mktemp -d) || { echo "mutation-driver: no temporary directory for a backup" >&2; exit 2; }
  cp -p "$1" "$(_mut_backup_of "$1")"; _mut_pending=$1
  local span
  span=$(python3 -I -c 'import sys
f, o, n = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(f, encoding="utf-8").read()
at = s.index(o)
open(f, "w", encoding="utf-8").write(s.replace(o, n, 1))
p = 0
while p < min(len(o), len(n)) and o[p] == n[p]:
    p += 1
q = 0
while q < min(len(o), len(n)) - p and o[-1 - q] == n[-1 - q]:
    q += 1
changed_end = max(p, len(n) - q)
first = s[:at].count("\n") + n[:p].count("\n") + 1
last = s[:at].count("\n") + n[:changed_end].count("\n") + 1
if changed_end > p and n[changed_end - 1] == "\n":
    last -= 1
print(first, max(first, last))' "$1" "$2" "$3")
  read -r _mut_first _mut_last <<< "$span"
}

mutate() {
  if [ $# -ne 5 ] && [ $# -ne 6 ]; then
    echo "STALE ${1:-?}: mutate takes NAME FILE OLD NEW EXPECT [DIR:LIBS], got $# argument(s)"; _mut_stale=$((_mut_stale+1)); return
  fi
  [ "$_mut_mode" = equivalents ] && return 0
  local name=$1 f=$2 old=$3 new=$4 expect=$5 target=${6:-} line=${BASH_LINENO[0]}
  local cid; cid=$(_mut_cid "$f" "$old" "$new" "$target")
  _mut_selected "$name" "$cid" || return 0
  local dir; dir=$(_mut_dir "$target")
  if [ "$_mut_mode" = preflight ]; then
    _mut_entries=$((_mut_entries+1))
    case "$expect" in
      breaks|builds|unrepresentable) ;;
      breaks:?*)
        # The named killer must still exist: a renamed theorem would make
        # every run of this entry "killed elsewhere", silently.
        if ! python3 -I "$(_mut_classifier)" find-decl "${expect#breaks:}" . "$dir" "$f"; then
          echo "STALE $name: its killer '${expect#breaks:}' is declared in no .lean file of this package, its target or the mutated file's package"
          _mut_stale=$((_mut_stale+1)); return
        fi ;;
      suite:?*)
        local exe=${expect#suite:}
        # The service engine judges a suite too (the mutation request runs
        # `fbz test`). The lakefile check below is the table's.
        if ! grep -Eq "(name[[:space:]]*=[[:space:]]*\"$exe\"|lean_exe[[:space:]]+«?$exe»?([[:space:]]|$))" "$dir"/lakefile.* 2>/dev/null; then
          echo "STALE $name: suite '$exe' is not a lean_exe of $dir's lakefile"; _mut_stale=$((_mut_stale+1)); return
        fi
        case $'\n'"$_mut_suites"$'\n' in
          *$'\n'"$dir"$'\t'"$exe"$'\n'*) ;;
          *) _mut_suites="$_mut_suites${_mut_suites:+$'\n'}$dir"$'\t'"$exe" ;;
        esac ;;
      *) echo "STALE $name: expectation '$expect' is none of breaks, breaks:KILLER, unrepresentable, builds, suite:EXE"; _mut_stale=$((_mut_stale+1)); return ;;
    esac
    _mut_note "$name" "$cid" "$expect" "$line"
    if [ -n "$target" ]; then
      if ! _mut_target_ok "$target"; then
        echo "STALE $name: build target '$target' is not DIR:LIBS with DIR a Lake package"; _mut_stale=$((_mut_stale+1)); return
      fi
      case $'\n'"$_mut_targets"$'\n' in
        *$'\n'"$target"$'\n'*) ;;
        *) _mut_targets="$_mut_targets${_mut_targets:+$'\n'}$target" ;;
      esac
    fi
    if [ "$old" = "$new" ]; then
      echo "STALE $name: the mutation changes nothing"; _mut_stale=$((_mut_stale+1)); return
    fi
    if [ ! -f "$f" ]; then
      echo "STALE $name: $f does not exist"; _mut_stale=$((_mut_stale+1)); return
    fi
    local n
    n=$(_mut_occurrences "$f" "$old") || { echo "STALE $name: could not read $f"; _mut_stale=$((_mut_stale+1)); return; }
    if [ "$n" != 1 ]; then
      echo "STALE $name: pattern occurs $n times in $f (must be exactly 1)"; _mut_stale=$((_mut_stale+1))
    fi
    return 0
  fi
  # --- run ---
  local exe="" mode=breaks killer=""
  case "$expect" in
    suite:*) exe=${expect#suite:} ;;
    breaks:*) killer=${expect#breaks:} ;;
    unrepresentable) mode=unrepresentable ;;
  esac
  # The service engine carries the mutation in the REQUEST: the driver writes
  # nothing here (`_mut_judge_service` makes the patch, asks, and reads the
  # answer). It has its own verdict vocabulary (killed/survived) and its own
  # baseline, so it does not share the apply/build/classify path below.
  if [ "$_mut_engine" = service ]; then
    _mut_judge_service "$f" "$old" "$new" "$expect" "$target" "$exe" "$mode" "$killer" "$name" "$cid"
    return 0
  fi
  _mut_apply "$f" "$old" "$new"
  local first=$_mut_first last=$_mut_last
  local log rc t0
  t0=$(date +%s%N)
  if [ -n "$exe" ]; then log=$(_mut_build "$target" "$exe" 2>&1); rc=$?
  else log=$(_mut_build "$target" 2>&1); rc=$?; fi
  local verdict="" detail=""
  if [ $rc -ne 0 ]; then
    IFS=$'\t' read -r verdict detail < <(printf '%s\n' "$log" |
      python3 -I "$(_mut_classifier)" classify "$(_mut_classify_dir "$dir")" "$f" "$first" "$last" "$mode" "$killer")
    [ -n "$verdict" ] || { verdict=VACUOUS; detail="the classifier gave no verdict"; }
  fi
  # A suite's verdict is the engine's (header, ENGINES): Lake's binary must come
  # from THIS build and differ from the baseline's; Bazel's test-result cache
  # says the same about its executable. Else the suite would run code the
  # mutation never reached (an old test binary once ran, and passed, after the
  # library build had failed elsewhere).
  local status="" why=""
  if [ -n "$exe" ] && [ $rc -eq 0 ]; then
    IFS=$'\t' read -r status why < <(_mut_suite_outcome "$dir" "$exe" "$t0")
    [ -n "$status" ] || { status=UNJUDGED; why="the engine gave no verdict"; }
  fi
  _mut_restore
  _mut_ran=$((_mut_ran+1))
  local tag="$name @$cid"
  if [ -n "$exe" ]; then
    if [ $rc -ne 0 ]; then
      case "$verdict" in
        VACUOUS) echo "VACUOUS $tag: the build failed before suite $exe could run — $detail"; _mut_vacuous=$((_mut_vacuous+1)) ;;
        *) echo "ok   $tag (killed at the build, before suite $exe — stronger than declared; make it \`breaks\`) — $detail" ;;
      esac
    else
      case "$status" in
        FAILED) echo "ok   $tag (killed by suite $exe, $why)" ;;
        PASSED) echo "FAIL $tag: expected suite $exe to fail, it passed (SURVIVED)"; _mut_survived=$((_mut_survived+1)) ;;
        *) echo "VACUOUS $tag: $why"; _mut_vacuous=$((_mut_vacuous+1)) ;;
      esac
    fi
    return 0
  fi
  if [ "$expect" = builds ]; then
    if [ $rc -eq 0 ]; then echo "ok   $tag (builds, as declared)"
    else echo "FAIL $tag: expected builds, got breaks ($verdict) — $detail"; _mut_survived=$((_mut_survived+1)); fi
    return 0
  fi
  if [ $rc -eq 0 ]; then
    echo "FAIL $tag: expected $expect, got builds (SURVIVED)"; _mut_survived=$((_mut_survived+1)); return 0
  fi
  case "$verdict" in
    KILLED) echo "ok   $tag (killed $detail)" ;;
    ELSEWHERE) echo "ok   $tag (KILLED ELSEWHERE: $detail)"; _mut_elsewhere=$((_mut_elsewhere+1)) ;;
    *) echo "VACUOUS $tag: $detail"; _mut_vacuous=$((_mut_vacuous+1)) ;;
  esac
}

# `equivalent FILE OLD NEW REASON`: a mutation that NO property can refuse,
# because the mutant computes the same function (an `n * 1` for `n`, a bound
# the type already enforces), with the reason. A mutation discovery scan
# reads these and does not report the mutant as a gap; nothing else does anything with it. It is never applied.
#
# Keyed by CONTENT: the entry's content id is the one a `mutate` entry with the
# same FILE, OLD and NEW has (`_mut_cid`), which is how the scan matches a
# survivor to it. So a `mutate … breaks` and an `equivalent` of the same edit
# contradict each other (one says a property refuses it, the other that none
# can), and the preflight says STALE. A pattern that no longer occurs exactly
# once is reported, `stale equivalent (informational)`, and NEVER fails a run:
# it can only make the scan report a mutant it would otherwise have skipped,
# which is the permissive-for-nobody direction (a reviewer reads it again).
equivalent() {
  if [ $# -ne 4 ] || [ -z "$4" ]; then
    echo "STALE ${2:-?}: equivalent takes FILE OLD NEW and a non-empty REASON, got $# argument(s)"
    _mut_stale=$((_mut_stale+1)); return
  fi
  local f=$1 old=$2 new=$3 reason=$4 line=${BASH_LINENO[0]}
  local cid; cid=$(_mut_cid "$f" "$old" "$new" "")
  local n=0
  [ -f "$f" ] && n=$(_mut_occurrences "$f" "$old")
  case "$_mut_mode" in
    preflight)
      [ -z "${ONLY:-}" ] || return 0
      _mut_equivalents=$((_mut_equivalents+1))
      if [ "$old" = "$new" ]; then
        echo "STALE equivalent @$cid ($(_mut_where "$line")): the mutation changes nothing"; _mut_stale=$((_mut_stale+1)); return
      fi
      _mut_note "equivalent@$line" "$cid" equivalent "$line"
      if [ "$n" != 1 ]; then
        echo "stale equivalent (informational) @$cid — $(_mut_where "$line"): pattern occurs $n time(s) in $f; it matches no mutant until re-targeted"
        _mut_eq_stale=$((_mut_eq_stale+1))
      fi ;;
    equivalents)
      python3 -I -c '
import json, sys
f, old, new, reason, cid, n, where = sys.argv[1:8]
print(json.dumps({"cid": cid, "file": f, "old": old, "new": new, "reason": reason,
                  "applies": n == "1", "where": where}, ensure_ascii=False))' \
        "$f" "$old" "$new" "$reason" "$cid" "$n" "$(_mut_where "$line")" ;;
  esac
  return 0
}

retire() {
  if [ $# -ne 2 ] || [ -z "$2" ]; then
    echo "STALE ${1:-?}: retire takes NAME and a non-empty REASON"; _mut_stale=$((_mut_stale+1)); return
  fi
  _mut_selected "$1" || return 0
  if [ "$_mut_mode" = preflight ]; then
    _mut_note "$1" retired retired "${BASH_LINENO[0]}"
    _mut_retired=$((_mut_retired+1))
    echo "retired $1 — $2"
  fi
  return 0
}

# `_mut_prereqs`: the tools the driver uses, checked before anything runs.
# Without this, a missing tool surfaced as every suite "did not finish (exit
# 127)" with stderr discarded — on a stock macOS (bash 3.2, no GNU `timeout`,
# no `sha256sum`) the whole table came back unjudged with no reason given.
# Exit 2 is "could not be judged; NOTHING WAS TESTED", as for a stale table.
# What each engine needs beyond that is `_mut_engine_prereqs`', asked only
# when something will be BUILT: `--check` builds nothing, so it asks nothing.
_mut_prereqs() {
  local missing=() t
  if [ "${BASH_VERSINFO[0]:-0}" -lt 4 ]; then missing+=("bash >= 4 (this is bash $BASH_VERSION)"); fi
  for t in timeout sha256sum mktemp python3; do
    command -v "$t" >/dev/null 2>&1 || missing+=("$t")
  done
  if [ ${#missing[@]} -gt 0 ]; then
    echo "mutation-driver: cannot run (engine $_mut_engine); missing: ${missing[*]}" >&2
    echo "  It needs a Linux userland (GNU coreutils: timeout, sha256sum), bash >= 4 and python3." >&2
    echo "  On macOS: brew install bash coreutils, and put coreutils' gnubin directory first on PATH." >&2
    exit 2
  fi
}

# `_mut_engine_prereqs`: the engine's own tool, and the executor it must use.
_mut_engine_prereqs() {
  local missing=()
  case "$_mut_engine" in
    bazel)
      [ -x "$_mut_fbz" ] || missing+=("formality-bazel/bin/fbz (at $_mut_fbz)")
      case "${FBZ_REMOTE:-exec}" in
        off) echo "mutation-driver: FBZ_REMOTE=off — refusing a local \`//...\` build; a mutation run judges on the executor (FBZ_REMOTE=exec) or not at all." >&2
             exit 2 ;;
      esac
      export FBZ_REMOTE="${FBZ_REMOTE:-exec}"
      export FBZ_ROLE="${FBZ_ROLE:-agent}" ;;
    lake)
      command -v lake >/dev/null 2>&1 || missing+=("lake on PATH") ;;
    service)
      [ -x "$_mut_service" ] || missing+=("formality-bazel/bin/fbz-service (at $_mut_service; MUT_SERVICE_BIN overrides it)")
      # A mutation request carries a PATCH, so the driver makes one (`_mut_patch`,
      # python3 — already a prereq) with the tree-root paths only a checkout can
      # name (`git rev-parse`/`git apply` are the client's).
      command -v git >/dev/null 2>&1 || missing+=("git on PATH (the service engine's patch names the tree)") ;;
  esac
  if [ ${#missing[@]} -gt 0 ]; then
    echo "mutation-driver: the $_mut_engine engine cannot run; missing: ${missing[*]}" >&2
    echo "  Without Lake's \`lake\`, use --bazel (formality-bazel/bin/fbz, on the executor) or --service (formality-bazel/bin/fbz-service, the agent worktree's)." >&2
    exit 2
  fi
}

# `_mut_engine_select WORD`: `lake`, `bazel` or `service` (the header, ENGINES).
_mut_engine_select() {
  case "$1" in
    lake|bazel|service) _mut_engine=$1 ;;
    *) echo "mutation-driver: MUT_ENGINE must be lake, bazel or service, not '$1'." >&2; exit 2 ;;
  esac
}

mutation_main() {
  _mut_engine_select "$_mut_engine"
  # `--bazel` and `--service` are the engine flags; `--check`/`--equivalents`
  # keep their meaning (neither builds, so both are the same under every
  # engine).
  local args=()
  while [ $# -gt 0 ]; do
    case "$1" in
      --bazel) _mut_engine=bazel; shift ;;
      --service) _mut_engine=service; shift ;;
      *) args+=("$1"); shift ;;
    esac
  done
  set -- ${args[@]+"${args[@]}"}
  _mut_prereqs
  case "${1:-}" in
    "") ;;
    --check) ;;
    --equivalents)
      # The scan's reader: one JSON line per `equivalent` entry, nothing built.
      declare -F mutations >/dev/null || exit 0
      _mut_mode=equivalents
      mutations
      exit 0 ;;
    *) echo "usage: $MUT_SCRIPT [--bazel | --service] [--check | --equivalents]   (ONLY=<label>, exactly; ONLY='<prefix>*'; or ONLY=@<content id prefix>)" >&2; exit 2 ;;
  esac
  if ! declare -F mutations >/dev/null; then
    echo "$MUT_SCRIPT: defines no \`mutations\` table — nothing to check." >&2; exit 2
  fi
  if [ "${MUT_LIBS+set}" != set ] || [ ${#MUT_LIBS[@]} -eq 0 ]; then
    echo "$MUT_SCRIPT: MUT_LIBS names no library to build — every verdict would be vacuous." >&2; exit 2
  fi
  # 1. Preflight: every entry applies, before anything is built.
  _mut_mode=preflight
  mutations
  if [ $_mut_entries -eq 0 ] && { [ -n "${ONLY:-}" ] || [ $_mut_equivalents -eq 0 ]; }; then
    echo "$MUT_SCRIPT: no entry selected${ONLY:+ by ONLY=$ONLY} — nothing would be tested." >&2; exit 2
  fi
  if [ $_mut_stale -gt 0 ]; then
    echo "$MUT_SCRIPT: SCRIPT STALE — $_mut_stale entr$([ $_mut_stale = 1 ] && echo "y no longer applies" || echo "ies no longer apply"); nothing was tested. Re-target them at the code where the property now lives." >&2
    exit 2
  fi
  if [ $_mut_dup -gt 0 ]; then
    echo "$MUT_SCRIPT: DUPLICATE LABEL — $_mut_dup colliding entr$([ $_mut_dup = 1 ] && echo y || echo ies); nothing was tested. Rename one entry of each pair (a label names exactly one entry; the content id is unchanged by the rename)." >&2
    exit 3
  fi
  echo "preflight: $_mut_entries entr$([ $_mut_entries = 1 ] && echo y || echo ies), every pattern occurs exactly once and every label names one entry; $_mut_retired retired$([ $_mut_equivalents -gt 0 ] && echo "; $_mut_equivalents equivalent(s)$([ $_mut_eq_stale -gt 0 ] && echo ", $_mut_eq_stale stale (informational)")")"
  [ "${1:-}" = --check ] && exit 0
  if [ $_mut_entries -eq 0 ]; then
    echo "$MUT_SCRIPT: no \`mutate\` entry, only equivalents — nothing to build."; exit 0
  fi
  # Something will be built now: the engine's own prereqs, never before.
  _mut_engine_prereqs
  # 2. Baseline: the unmutated tree builds, so a `breaks` means the mutation broke it.
  local blog brc
  if [ "$_mut_engine" = lake ]; then
    if ! blog=$(lake build "${MUT_LIBS[@]}" 2>&1); then
      echo "$MUT_SCRIPT: the UNMUTATED tree does not build — every 'breaks' would be vacuous; nothing was tested." >&2
      printf '%s\n' "$blog" | grep -m3 -E '^(error|ERROR)' >&2
      [ -x "$_mut_fbz" ] && echo "  (In an agent worktree \`lake build\` is refused, and since 2026-11-22 \`fbz\` refuses a local Bazel there too: run this table with --service, or in the main checkout.)" >&2
      exit 2
    fi
  else
    blog=$(_mut_build "" 2>&1); brc=$?
    if [ $brc -ne 0 ]; then
      # A REFUSAL or a NOT JUDGED is not the tree's: the service did not look
      # at it (no slot, no daemon, no answer, a request it refuses), and
      # "the package does not build" would be a lie about this tree. The
      # client's one "did not compile" code is 1.
      if [ "$_mut_engine" = service ] && [ $brc -ne 1 ]; then
        echo "$MUT_SCRIPT: the UNMUTATED package was NOT JUDGED by the build service (exit $brc) — every 'breaks' would be vacuous; nothing was tested." >&2
        printf '%s\n' "$blog" | grep -m2 -E 'NOT JUDGED|REFUSED|mutation-driver:' >&2
        exit 2
      fi
      # `--bazel`: the package (`//PKG/...`) is MUT_LIBS' superset (header).
      # fbz refuses a local Bazel in an agent worktree (2026-11-22).
      case "$blog" in *"REFUSED — an agent runs no Bazel"*)
        echo "$MUT_SCRIPT: REFUSED — fbz refused a local Bazel here (an agent worktree): nothing was built and nothing was tested. Run the table with --service, or in the main checkout." >&2
        exit 2 ;;
      esac
      echo "$MUT_SCRIPT: the UNMUTATED package does not build under $_mut_engine — every 'breaks' would be vacuous; nothing was tested." >&2
      printf '%s\n' "$blog" | grep -m3 -E '^(error|ERROR)' >&2
      exit 2
    fi
  fi
  local t
  while IFS= read -r t; do
    [ -n "$t" ] || continue
    blog=$(_mut_build "$t" 2>&1); brc=$?
    if [ $brc -ne 0 ]; then
      if [ "$_mut_engine" = service ] && [ $brc -ne 1 ]; then
        echo "$MUT_SCRIPT: the UNMUTATED target $t was NOT JUDGED by the build service (exit $brc) — its entries' 'breaks' would be vacuous; nothing was tested." >&2
        printf '%s\n' "$blog" | grep -m2 -E 'NOT JUDGED|REFUSED|mutation-driver:' >&2
        exit 2
      fi
      echo "$MUT_SCRIPT: the UNMUTATED target $t does not build — its entries' 'breaks' would be vacuous; nothing was tested." >&2
      printf '%s\n' "$blog" | grep -m3 -E '^(error|ERROR)' >&2
      exit 2
    fi
  done <<< "$_mut_targets"
  # Each suite an entry names: built, and PASSING on the unmutated tree, or
  # every suite kill would be vacuous. Under Lake its binary's hash is what a
  # mutant's binary must differ from; under Bazel the pass itself is the
  # baseline (its test-result cache is the engine's own mark, header ENGINES).
  local d e bin src st wy pkg sblog
  while IFS=$'\t' read -r d e; do
    [ -n "$e" ] || continue
    if [ "$_mut_engine" = service ]; then
      if ! pkg=$(_mut_bazel_pkg "$d"); then
        echo "$MUT_SCRIPT: suite $e's package $d is not below the tree root; nothing was tested." >&2; exit 2
      fi
      sblog=$(_mut_service_test "//suites:$pkg.$e"); src=$?
      case $src in
        0) ;;
        1) echo "$MUT_SCRIPT: suite $e FAILS on the UNMUTATED tree — every suite kill would be vacuous; nothing was tested." >&2
           printf '%s\n' "$sblog" | grep -m3 -E 'FAILED|Test output' >&2
           exit 2 ;;
        *) echo "$MUT_SCRIPT: suite $e was NOT JUDGED by the build service on the UNMUTATED tree (exit $src) — every suite kill would be vacuous; nothing was tested." >&2
           printf '%s\n' "$sblog" | grep -m2 -E 'NOT JUDGED|REFUSED|no slot' >&2
           exit 2 ;;
      esac
      continue
    fi
    if [ "$_mut_engine" = bazel ]; then
      IFS=$'\t' read -r st wy < <(_mut_suite_outcome "$d" "$e" "")
      case "$st" in
        PASSED|CACHED) ;;   # ran and passed, or the identical executable's pass
        *) echo "$MUT_SCRIPT: suite $e on the UNMUTATED tree: $st $wy — every suite kill would be vacuous; nothing was tested." >&2
           exit 2 ;;
      esac
      continue
    fi
    if ! blog=$( (cd "$d" && lake build "$e") 2>&1); then
      echo "$MUT_SCRIPT: suite $e does not build on the UNMUTATED tree; nothing was tested." >&2
      printf '%s\n' "$blog" | grep -m3 -E '^(error|ERROR)' >&2
      exit 2
    fi
    bin=$(_mut_suite_bin "$d" "$e")
    if [ -z "$bin" ] || [ ! -x "$bin" ]; then
      echo "$MUT_SCRIPT: Lake names no executable for suite $e in $d; nothing was tested." >&2; exit 2
    fi
    _mut_suite_run "$d" "$bin"; src=$?
    if [ $src -ne 0 ]; then
      echo "$MUT_SCRIPT: suite $e FAILS on the UNMUTATED tree (exit $src) — every suite kill would be vacuous; nothing was tested." >&2
      exit 2
    fi
    _mut_suite_hash[$d$'\t'$e]=$(_mut_hash "$bin")
  done <<< "$_mut_suites"
  echo "baseline: builds${_mut_targets:+ (and $(printf '%s\n' "$_mut_targets" | grep -c .) other target(s))}${_mut_suites:+; $(printf '%s\n' "$_mut_suites" | grep -c .) suite(s) pass}"
  # 3. The mutations.
  _mut_mode=run
  mutations
  local ok=$((_mut_ran-_mut_survived-_mut_vacuous))
  echo "$MUT_SCRIPT: $_mut_ran run — $ok as expected ($_mut_elsewhere of them killed elsewhere than named), $_mut_survived not, $_mut_vacuous VACUOUS; $_mut_retired retired"
  [ $_mut_survived -eq 0 ] || exit 1
  if [ $_mut_vacuous -gt 0 ]; then
    case "${MUT_VACUOUS:-report}" in
      fail) echo "$MUT_SCRIPT: MUT_VACUOUS=fail — $_mut_vacuous vacuous entr$([ $_mut_vacuous = 1 ] && echo y || echo ies) count as unpinned." >&2; exit 1 ;;
      *) echo "$MUT_SCRIPT: $_mut_vacuous VACUOUS entr$([ $_mut_vacuous = 1 ] && echo y || echo ies) reported, not failed (MUT_VACUOUS=fail makes them fail)." ;;
    esac
  fi
  exit 0
}

# ---------------------------------------------------------------------------
# PROBE MODE (2026-11-14) — a mutation scan's confirmation stage.
#
# A table entry is a CLAIM ("this mutant must die"); a probe is a QUESTION:
# what, if anything, notices this mutant? The workspace's mutation scan
# (not part of this release) finds candidate survivors fast with Mutate.lean, which elaborates one concatenated, non-module source in
# process; each candidate is then asked here, against the real tree: the real
# file edited, the real `lake build` of every package named, the real test
# executables run. A probe table is GENERATED by the scan, never written by
# hand, and is never a gate: its exit code says only whether it could judge.
#
#   MUT_PACKAGE_DIR=/abs/pkg           the package the FILEs are relative to
#   MUT_PROBE_BUILDS=(DIR…)            `lake build` (default targets) in each,
#                                      in order — the THEOREM phase
#   MUT_PROBE_SUITES=(DIR:EXE…)        test executables — the TEST phase
#   probes() { probe FILE OLD NEW; … }
#   . …/mutation-driver.sh; probe_main
#
# Each probe prints one line, `PROBE <TAB> @CID <TAB> VERDICT <TAB> SECONDS
# <TAB> DETAIL`, VERDICT one of
#   theorem    a build failed and the classifier calls it KILLED: a theorem,
#              `#guard`, `#guard_msgs` or proof obligation refused it
#   test       every build passed, and a suite whose binary the mutation
#              reached (it differs from the baseline's) failed
#   survived   every build passed, every reached suite passed
#   stillborn  a build failed and the classifier calls it VACUOUS: the mutant
#              is not a well-formed program here (the fast stage's
#              concatenated, non-module source accepted it; the module system
#              did not), so it says nothing about any property
#   unjudged   no verdict: a build or suite exceeded its bound or its memory
#              cap, the deadline passed, or no build compiled the mutated file
#              (a file in no library the builds reach — "survived" would be
#              a lie about code that never ran)
# The theorem phase runs every build before any suite, so `test` means NO
# theorem in any build refused it: the theorem candidate.
#
# Bounds, all optional: MUT_BUILD_TIMEOUT (seconds per build), MUT_SUITE_TIMEOUT
# (as above), MUT_PROBE_DEADLINE (epoch seconds; later probes are unjudged),
# MUT_BUILD_WRAP (an array prefixed to each build, e.g. a memory cap).
#
# TheoDD-comment-required: not provable — what a build and a test binary do
#   with a mutant is the behaviour of Lake, Lean and a process, which no Lean
#   proposition here describes. Covered by coretest's "mutation driver: probe"
#   controls (a scratch package with one mutant of each verdict, run through
#   this driver for real) and by the scan's own control, which it runs first,
#   refusing to judge anything unless it sees each verdict.

_mut_nsuites() { if [ "${MUT_PROBE_SUITES+set}" = set ]; then echo ${#MUT_PROBE_SUITES[@]}; else echo 0; fi; }

_mut_probe_suites_of() {   # the EXEs MUT_PROBE_SUITES names in DIR, one per line
  local s
  for s in ${MUT_PROBE_SUITES[@]+"${MUT_PROBE_SUITES[@]}"}; do
    [ "${s%%:*}" = "$1" ] && echo "${s#*:}"
  done
  return 0
}

# `_mut_probe_build DIR`: the default targets, then DIR's suites, bounded.
_mut_probe_build() {
  local d=$1 exes
  mapfile -t exes < <(_mut_probe_suites_of "$d")
  local bound=()
  [ -n "${MUT_BUILD_TIMEOUT:-}" ] && bound=(timeout --kill-after=60 "$MUT_BUILD_TIMEOUT")
  ( cd "$d" && ${MUT_BUILD_WRAP[@]+"${MUT_BUILD_WRAP[@]}"} ${bound[@]+"${bound[@]}"} \
      bash -c 'set -o pipefail; lake build && { [ $# -eq 0 ] || lake build "$@"; }' _ \
      ${exes[@]+"${exes[@]}"} )
}

# `_mut_module_built FILE T0NS`: some build output of FILE's module was
# written after T0NS (nanoseconds since the epoch). Lake writes a module's
# `.olean`/`.ilean`/`.trace` under its package's `.lake/build/lib/lean/` at
# the module's path below its source directory, so every suffix of FILE's path
# is tried. The artifact cache is off in probe builds (probe_main), so a
# rebuilt module is always WRITTEN, never restored with an old time.
_mut_module_built() {
  python3 -I -c '
import os, sys
f, t0 = os.path.realpath(sys.argv[1]), int(sys.argv[2])
d = os.path.dirname(f)
while d != "/" and not any(os.path.exists(os.path.join(d, x)) for x in ("lakefile.toml", "lakefile.lean")):
    d = os.path.dirname(d)
rel = os.path.relpath(f, d)[:-len(".lean")].split(os.sep)
out = os.path.join(d, ".lake", "build", "lib", "lean")
for i in range(len(rel)):
    stem = os.path.join(out, *rel[i:])
    for ext in (".olean", ".ilean", ".trace"):
        try:
            if os.stat(stem + ext).st_mtime_ns >= t0:
                sys.exit(0)
        except OSError:
            pass
sys.exit(1)' "$1" "$2"
}

probe() {
  local f=${1:-} old=${2:-} new=${3:-}
  local cid; cid=$(_mut_cid "$f" "$old" "$new" "")
  if [ "$_mut_mode" = preflight ]; then
    _mut_entries=$((_mut_entries+1))
    if [ $# -ne 3 ]; then echo "STALE probe @$cid: probe takes FILE OLD NEW, got $# argument(s)"; _mut_stale=$((_mut_stale+1)); return 0; fi
    if [ "$old" = "$new" ]; then echo "STALE probe @$cid: the mutation changes nothing"; _mut_stale=$((_mut_stale+1)); return 0; fi
    if [ ! -f "$f" ]; then echo "STALE probe @$cid: $f does not exist"; _mut_stale=$((_mut_stale+1)); return 0; fi
    local n; n=$(_mut_occurrences "$f" "$old")
    [ "$n" = 1 ] || { echo "STALE probe @$cid: pattern occurs $n times in $f (must be exactly 1)"; _mut_stale=$((_mut_stale+1)); }
    return 0
  fi
  local start; start=$(date +%s)
  if [ -n "${MUT_PROBE_DEADLINE:-}" ] && [ "$start" -ge "$MUT_PROBE_DEADLINE" ]; then
    printf 'PROBE\t@%s\tunjudged\t0\tthe deadline passed before this probe ran\n' "$cid"; return 0
  fi
  _mut_apply "$f" "$old" "$new"
  local first=$_mut_first last=$_mut_last
  local t0 verdict="" detail="" d log rc v why
  t0=$(date +%s%N)
  # 1. Theorems: every build, in order; the first refusal decides.
  for d in "${MUT_PROBE_BUILDS[@]}"; do
    log=$(_mut_probe_build "$d" 2>&1); rc=$?
    [ $rc -eq 0 ] && continue
    if [ $rc -eq 124 ] || [ $rc -eq 137 ]; then
      verdict=unjudged; detail="the build in $d exceeded its bound (exit $rc, MUT_BUILD_TIMEOUT=${MUT_BUILD_TIMEOUT:-none})"
    elif printf '%s\n' "$log" | grep -q 'exceeded the memory cap\|BELOW its memory cap'; then
      verdict=unjudged; detail="the build in $d was killed at a memory cap"
    else
      IFS=$'\t' read -r v why < <(printf '%s\n' "$log" |
        python3 -I "$(_mut_classifier)" classify "$d" "$f" "$first" "$last" breaks "")
      case "$v" in
        KILLED) verdict=theorem; detail="$why (building $d)" ;;
        *) verdict=stillborn; detail="${why:-the classifier gave no verdict} (building $d)" ;;
      esac
    fi
    break
  done
  if [ -z "$verdict" ] && ! _mut_module_built "$f" "$t0"; then
    verdict=unjudged; detail="no build compiled $f: it is in no library the probe builds reach"
  fi
  # 2. Tests: every suite the mutation reached; the first failure decides.
  if [ -z "$verdict" ]; then
    local s exe bin src reached=0 unfinished=""
    for s in ${MUT_PROBE_SUITES[@]+"${MUT_PROBE_SUITES[@]}"}; do
      d=${s%%:*}; exe=${s#*:}
      bin=$(_mut_suite_bin "$d" "$exe")
      [ -n "$bin" ] && [ -x "$bin" ] || { unfinished="Lake names no executable for $exe in $d"; continue; }
      # Byte-identical to the baseline's: the mutation does not reach it.
      [ "$(_mut_hash "$bin")" = "${_mut_suite_hash[$d$'\t'$exe]:-}" ] && continue
      reached=$((reached+1))
      _mut_suite_run "$d" "$bin"; src=$?
      case $src in
        0) ;;
        124|125|126|127|13[0-9]|14[0-9]) unfinished="suite $exe ($d) did not finish (exit $src)" ;;
        *) verdict=test; detail="suite $exe ($d) failed, exit $src, from this build's binary"; break ;;
      esac
    done
    if [ -z "$verdict" ]; then
      if [ -n "$unfinished" ]; then verdict=unjudged; detail=$unfinished
      else verdict=survived; detail="${#MUT_PROBE_BUILDS[@]} build(s) passed; $reached of $(_mut_nsuites) suite(s) reached by the mutation, all passed"
      fi
    fi
  fi
  _mut_restore
  _mut_ran=$((_mut_ran+1))
  printf 'PROBE\t@%s\t%s\t%s\t%s\n' "$cid" "$verdict" "$(( $(date +%s) - start ))" "${detail//$'\n'/ }"
  return 0
}

probe_main() {
  if [ "$_mut_engine" != lake ]; then
    echo "$MUT_SCRIPT: probe mode is the Lake engine's (its \`_mut_module_built\` reads Lake's .lake/build, and the scan that generates probe tables is not part of this release). --bazel judges tables, not probes: nothing was judged." >&2
    exit 2
  fi
  if ! declare -F probes >/dev/null; then echo "$MUT_SCRIPT: defines no \`probes\` table" >&2; exit 2; fi
  if [ "${MUT_PROBE_BUILDS+set}" != set ] || [ ${#MUT_PROBE_BUILDS[@]} -eq 0 ]; then
    echo "$MUT_SCRIPT: MUT_PROBE_BUILDS names no package to build" >&2; exit 2
  fi
  # Probe builds never read or write Lake's artifact cache: a mutant's
  # artifacts are garbage to every later build, and a module RESTORED from a
  # cache keeps the cache file's time, which `_mut_module_built` would misread.
  export LAKE_ARTIFACT_CACHE=false
  unset LAKE_RESTORE_ARTIFACTS
  _mut_mode=preflight
  probes
  [ $_mut_entries -gt 0 ] || { echo "$MUT_SCRIPT: no probe — nothing to judge" >&2; exit 2; }
  if [ $_mut_stale -gt 0 ]; then echo "$MUT_SCRIPT: $_mut_stale probe(s) do not apply; nothing was judged" >&2; exit 2; fi
  # Baseline: every build and suite must pass unmutated, or its failure would
  # be read as the mutant's. The build of the mutated package itself must; a
  # DEPENDENT whose build or suite already fails (a broken package elsewhere,
  # a suite that needs a service this machine lacks) is EXCLUDED, printed
  # `EXCLUDED <TAB> build|suite <TAB> WHAT <TAB> WHY`, and the probes run
  # without it: one broken dependent of fifty-five must not leave every probe
  # unjudged, and an exclusion that is printed is one the reader can weigh
  # (a survivor's "nothing noticed" did not ask it).
  local d s exe bin src blog own keep=() keeps=()
  own=$(pwd -P)
  for d in "${MUT_PROBE_BUILDS[@]}"; do
    if blog=$(_mut_probe_build "$d" 2>&1); then keep+=("$d"); continue; fi
    if [ "$(cd "$d" && pwd -P)" = "$own" ]; then
      echo "$MUT_SCRIPT: the UNMUTATED build of the mutated package ($d) fails; nothing was judged." >&2
      printf '%s\n' "$blog" | grep -m3 'error' >&2
      exit 2
    fi
    printf 'EXCLUDED\tbuild\t%s\t%s\n' "$d" "$(printf '%s\n' "$blog" | grep -m1 'error' | cut -c1-200)"
  done
  [ ${#keep[@]} -gt 0 ] || { echo "$MUT_SCRIPT: no build passes unmutated; nothing was judged." >&2; exit 2; }
  for s in ${MUT_PROBE_SUITES[@]+"${MUT_PROBE_SUITES[@]}"}; do
    d=${s%%:*}; exe=${s#*:}
    case " ${keep[*]} " in *" $d "*) ;; *) printf 'EXCLUDED\tsuite\t%s\t%s\n' "$s" "its package's build is excluded"; continue ;; esac
    bin=$(_mut_suite_bin "$d" "$exe")
    if [ -z "$bin" ] || [ ! -x "$bin" ]; then printf 'EXCLUDED\tsuite\t%s\t%s\n' "$s" "Lake names no executable for it"; continue; fi
    _mut_suite_run "$d" "$bin"; src=$?
    if [ $src -ne 0 ]; then printf 'EXCLUDED\tsuite\t%s\t%s\n' "$s" "fails on the UNMUTATED tree (exit $src)"; continue; fi
    _mut_suite_hash[$d$'\t'$exe]=$(_mut_hash "$bin")
    keeps+=("$s")
  done
  MUT_PROBE_BUILDS=("${keep[@]}")
  MUT_PROBE_SUITES=(${keeps[@]+"${keeps[@]}"})
  echo "baseline: ${#MUT_PROBE_BUILDS[@]} build(s) pass; $(_mut_nsuites) suite(s) pass"
  _mut_mode=run
  probes
  echo "$MUT_SCRIPT: $_mut_ran probe(s) judged"
  exit 0
}
