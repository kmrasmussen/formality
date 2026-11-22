-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Url
import Url.QueryKernel
import Url.OriginPlain

/-!
# `Url.All` — everything formality-url declares, for the audit

The census root. `Url` is a module and cannot import a plain file;
`Url.QueryKernel` (the query codec's corpus and round-trip claims, `decide
+kernel` on the real parser) and `Url.OriginPlain` are plain, because the
kernel unfolds bodies a module importing them may not. This file imports all
three.
-/
