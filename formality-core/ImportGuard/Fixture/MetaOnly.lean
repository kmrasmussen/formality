-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

meta import Std.Http.Server

/-! A module that loads the native HTTP server only at compile time, as a
metaprogram's `meta import` does: in its file's `moduleNames`, but not in its
run-time closure (`ImportGuard.SelfTest`). -/
