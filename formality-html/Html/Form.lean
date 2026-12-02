-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Form.Path
public import Html.Form.Browser
public import Html.Form.Core
public import Html.Form.Controls
public import Html.Form.Derive
public import Html.Form.Theory
public import Html.Form.Spec

public section
@[expose] section

/-!
# `Html.Form` — how a browser constructs a route's typed input

See `Html.Form.Core` for the design, `Html.Form.Theory` for the law and
`Html.Form.Spec` for its teeth. A separate root from `Html` because
`Html.Form.Derive` imports `Lean` (it is a command), which a page that only
renders HTML should not pay for.
-/
