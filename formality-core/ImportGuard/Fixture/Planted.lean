-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Std.Http.Server

/-! A module that needs the native HTTP server at run time: the planted
violation `#forbid_runtime_imports` must refuse (`ImportGuard.SelfTest`). -/
