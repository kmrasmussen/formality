-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import ApiCompat

/-!
# `ApiCompat.All`: the audit root

Plain, not a `module`: the import audits refuse to run inside one. The census
(`fl-audit`) is rooted here. It adds no declaration of its own — importing it
is importing the library.

**The package names no web framework.** Its requires are the JSON and parser
libraries only, and a library that needs this model — a tool protocol's core,
another framework's API gate — therefore does not depend on one. The compiled
pin on the run-time import closure belongs to the framework that depends on this
package, where its name is one a reader can follow.
-/
