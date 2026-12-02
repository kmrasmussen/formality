#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — ndugueo-native's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation of the native host; each must
# BREAK the build of `NdugueoNative` (roots `NdugueoNative`, `NdugueoNative.All`),
# where the theorems that rule it out are stated — or is marked `builds` with
# the reason no theorem can see it (the IO wall: a line of `ContextAsync` that
# a wire suite — `methodtest`, `statustest`, `streamtest` — checks on the wire,
# which this driver does not run). Run under a memory cap: a mutation builds
# the library, and two of those at once have taken a small machine down. The
# driver, its exit codes and `retire` are formality-core's
# `tool/mutation-driver.sh`, sourced at the end of this file.
#
# The labels M12, W7, X6, DF9 and DF10 came with the server when it moved out
# of `ndugueo` on 2026-11-11; NN, LF, SB and EW were added here.
MUT_LIBS=(NdugueoNative)
mutations() {
# --- The send: the one place a response meets Std.Http ---------------------
# The IO wall: `send` runs in ContextAsync; that it adds no field to the plan
# is read, not proved. statustest fails (two Content-Types on every
# response); the build cannot. A suite entry since 2026-11-11: it was
# `builds`, and the claim that statustest catches it was a comment.
mutate "M12 send adds a Content-Type of its own, as Std.Http's .text did (IO wall: statustest catches it)" NdugueoNative/Server.lean \
  "  | .bytes _ text => w.head.fromBytes text.toUTF8" \
  "  | .bytes _ text => (w.head.header (.mk \"content-type\") (.mk \"text/plain\")).fromBytes text.toUTF8" suite:statustest
# The IO wall: `WireResponse.send` is ContextAsync. streamtest's "the 503 is
# dated by the dispatcher" catches it; the build cannot.
mutate "DF9 send refuses a stream with the undated 503 (IO wall: streamtest catches it)" NdugueoNative/Server.lean \
  "  | .stream s => s.respond w.head ((w.busyFor s).head.fromBytes streamBusyBody.toUTF8)" \
  "  | .stream s => s.respond w.head (s.busyResponse.head.fromBytes streamBusyBody.toUTF8)" builds

# --- The Std.Http configuration (RFC 9112 §3; `serverConfig_*`) -------------
mutate "W7 serverConfig is Std.Http's default (the 400-or-414 race back)" NdugueoNative/Server.lean \
  "  { d with maxStartLineLength := longestStartLine d + 1, generateDate := false }" \
  "  { d with generateDate := false }" breaks
mutate "DF10 Std.Http writes its own Date again" NdugueoNative/Server.lean \
  "  { d with maxStartLineLength := longestStartLine d + 1, generateDate := false }" \
  "  { d with maxStartLineLength := longestStartLine d + 1 }" breaks

# --- The native host's catch -------------------------------------------------
# The IO wall, still: the native host's `protect` is a line of ContextAsync.
# The mid-flight key-deletion test (Ndugueo.Theory.recoverySpec) catches it.
mutate "X6 the native host's protect does not catch (IO wall: no theorem sees the native catch)" NdugueoNative/Server.lean \
  "  protect body recovery := try body catch ioErr => recovery (toString ioErr)" \
  "  protect body _ := body" builds

# --- The gate on a live request (`NdugueoNative.Theory`, moved from
# `Ndugueo.OriginTheory` §3) -------------------------------------------------
mutate "NN1 handle skips the canonical-origin gate (handle_refuses_unnamed_origin)" NdugueoNative/Server.lean \
  "  respondGated (nativeHost app rec req) app (admitted app req) (RequestHead.of req)" \
  "  respond (nativeHost app rec req) app (RequestHead.of req)" breaks
mutate "NN2 the native gate reads no authority (admitted passes none: every request refused)" NdugueoNative/Server.lean \
  "  admit app.deployment (ofStdMethod req.line.method) (requestTarget req) (requestHost? req)" \
  "  admit app.deployment (ofStdMethod req.line.method) (requestTarget req) none" breaks

# --- The log before the port (2026-11-18) -----------------------------------
# The IO wall: an ordering of a flush and a bind. methodtest's check 10 (a
# child that prints, then serves with a silent sink) fails without it, every
# time — checked by hand on 2026-11-18.
mutate "LF1 serveOn binds without flushing what the app printed (IO wall: methodtest catches it)" NdugueoNative/Server.lean \
  "    flushBeforeListening" \
  "    pure ()" suite:methodtest

# --- The stream budget (2026-11-21) -----------------------------------------
# The IO wall: `tryAcquire` and `release` are lines of `ContextAsync` in
# ndugueo's Stream.lean, which no theorem reaches; streamtest's
# check 3 is what sees them, on the wire. Its two streams are held by a latch
# the suite releases, so the third request is refused by the budget and by
# nothing else — each of these must turn its checks red, and each was run by
# hand on 2026-11-21 to see that it does.
mutate "SB1 a server without the budget: every stream admitted (IO wall: streamtest catches it)" ../ndugueo/Ndugueo/Stream.lean \
  "    if n < b.limit then set (n + 1); return true else return false" \
  "    set (n + 1); return true" suite:streamtest
mutate "SB2 the budget admits one stream too many (IO wall: streamtest catches it)" ../ndugueo/Ndugueo/Stream.lean \
  "    if n < b.limit then set (n + 1); return true else return false" \
  "    if n ≤ b.limit then set (n + 1); return true else return false" suite:streamtest
mutate "SB3 an ended stream keeps its slot (IO wall: streamtest catches it)" ../ndugueo/Ndugueo/Stream.lean \
  "    rs.budget.release" \
  "    pure ()" suite:streamtest

# 2026-11-21: a stream the budget refuses tells its producer.
mutate "EW1 a refused stream's producer is never told (IO wall: streamtest's refused-stream check catches it)" ../ndugueo/Ndugueo/Stream.lean \
  "    rs.abandon
    return ← refuse" \
  "    return ← refuse" suite:streamtest
mutate "EW2 a deadline cancels the work instead of asking it to finish: its answer is dropped (IO wall: streamtest's events-deadline check catches it)" ../ndugueo/Ndugueo/EventsThen.lean \
  "      | .finishWork => liftM (m := BaseIO) (work.cancel .deadline)" \
  "      | .finishWork => liftM (m := BaseIO) do gone.cancel .cancel; work.cancel .cancel" suite:streamtest
mutate "N0 (negative control) a docstring-only edit" NdugueoNative/Server.lean \
  "/-- A recorder that records nothing. -/" \
  "/-- A recorder that records nothing at all. -/" builds
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
