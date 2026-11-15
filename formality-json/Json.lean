-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Instances
public import Json.Tagged
public import Json.Text
public import Json.Recursive
public import Json.Depth
public import Json.Derive
public import Json.LeanPrettyLayout
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The run-time umbrella: codecs, text, and the (meta-only) deriving handler.
-- No `Lean*` module at run time; the bridge and the refinement are `Json.All`'s.
#lean_free_at_runtime
