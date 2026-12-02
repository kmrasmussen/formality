#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-program.sh — the seal-less dispatcher and the PEP as a program
# (2026-11-12), repeatable.
#
# U1–U3 are wrong decisions about state at a server with no seal, refused by
# `Mcp.Principal`/`Mcp.Unsealed`'s theorems; P1 is a PEP program that does more
# than its one transaction, refused by `McpAuthz.execLoaded_eq` (and in the binding by `programExec_eq`/`_trace`); C1
# is the dispatcher's closure reaching OpenSSL again, refused by `McpGuards`'
# `#forbid_runtime_imports` pins. Each was run once by hand before this script
# (every one broke the build).
#
# R1–R7 (2026-11-13): the guarded program
# route. R1/R2 are closure regressions (`McpGuards` pins); R3–R6 wrong routes
# or admissions refused by `McpProgram.Route`'s and `McpHttp.Program`'s
# theorems; R7 a defect no theorem reaches (the program route reading the
# wrong header into the endpoint's request), killed by the differential drive
# `mcptest` runs (`McpProgramDriveChecks`). Run from formality-mcp/ inside `nix develop`,
# under a memory cap.
#
#   tool/mutations-program.sh           preflight, baseline build, every mutation
#   tool/mutations-program.sh --check   preflight only (seconds, no build)
#   ONLY=U1 tool/mutations-program.sh   just U1
#
# The driver is formality-core/tool/mutation-driver.sh.
# Split 2026-11-20: R1–R7, W1, W2, W4–W7 and I1–I8 — the
# program route, the Worker's admissions and their closures — are
# ndugueo-mcp's tool/mutations-program.sh. P1 is now refused here, by
# the core's own `execLoaded_eq`, rather than only by the binding's
# `programExec_eq`.
MUT_LIBS=(Mcp McpAuthz McpGuards)
mutations() {
# U1: the Worker shortcut — no key, so drop the token and serve a first round.
mutate "U1 unissued state is dropped, not refused" Mcp/Server.lean \
  '    | none => .error (.invalidParams StateError.unissued.describe)' \
  '    | none => .ok none' breaks:openState_unissued
# U2: no key, so trust the token as the state.
mutate "U2 unissued state is trusted as plaintext" Mcp/Server.lean \
  '    | none => .error (.invalidParams StateError.unissued.describe)' \
  '    | none => .ok (some token)' breaks:openState_unissued
# U3: parked state on a server with no seal is silently dropped.
mutate "U3 parked state is dropped without a seal" Mcp/Server.lean \
  '    | some _, none => .error unsealedState' \
  '    | some _, none => .inputRequired ir.requests none' breaks:finishInput_parked_unsealed
# P1: a verified call reads the clock before its transaction.
# (The PEP's one definition is `McpAuthz.execLoaded`, over `PepOps` in the core;
# the theorem that refuses the mutation is the binding's `programExec_eq`.)
mutate "P1 the verified PEP program performs a second operation" McpAuthz/Core.lean \
  '    (v : VerifiedAccess jwks x) : Exec A m := fun body =>
  ofTxn <$> ops.write (B.txnLoaded v body)' \
  '    (v : VerifiedAccess jwks x) : Exec A m := fun body => do
  let _ ← ops.now
  ofTxn <$> ops.write (B.txnLoaded v body)' breaks:execLoaded_eq
# N1/N2: the protocol core names a web framework again — a private
# import of Ndugueo's route, and the deriving handler that re-exports it. Refused by
# `McpGuards`' run-time closure walk (`#forbid_runtime_imports … : Ndugueo`, an
# allowlist walk before; the public-closure `#forbid_imports` alone misses N1).
mutate "N1 Mcp.Respond privately imports Ndugueo.Route" Mcp/Respond.lean \
  'public import Mcp.Unsealed' \
  'public import Mcp.Unsealed
import Ndugueo.Route' breaks
mutate "N2 Mcp.Types imports Ndugueo.Deriving again" Mcp/Types.lean \
  'public import Mcp.Derive -- shake: keep (`deriving Json.Encode, …` runs its handlers)' \
  'public import Mcp.Derive
public import Ndugueo.Deriving' breaks
# C1: the protocol core imports the OpenSSL AEAD again.
mutate "C1 Mcp.State links OpenSSL" Mcp/State.lean \
  'public import Crypto.Aead.Core' \
  'public import Crypto.Aead' breaks
retire "W3 the PEP-as-program core links the connection runner" "2026-11-22: McpAuthz.Core names no database — its PEP runs over Authz.StoreBinding — and this package's manifest requires neither formality-orm nor formality-authz-sqlite, so a planted import of Orm.Run does not resolve (fbgen refuses it). That is the manifest's refusal, not the McpGuards pin's, and a mutation that dies of an unresolved module proves nothing about the pin; the pin stays as the second belt and has not been seen failing here"
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
