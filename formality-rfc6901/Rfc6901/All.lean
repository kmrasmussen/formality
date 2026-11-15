-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc6901
import Rfc6901.Vectors

/-!
# `Rfc6901.All` — everything formality-rfc6901 declares, for the gate's audit

The census root. `Rfc6901` is a module and cannot import a plain file;
`Rfc6901.Vectors` (RFC 6901's §5 and §6 examples, evaluated by `decide
+kernel`) is one, because the kernel unfolds `String` bodies a module does not
export. This file imports both.
-/
