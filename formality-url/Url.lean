-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.Query
public import Url.Origin
public import Url.LocalPath
public import Url.Loopback

/-!
# formality-url

The URL questions a web server asks of untrusted input, on top of
formality-rfc3986: `Url.Query` (decode once, never re-encode during a lookup),
`Url.Origin` (does a reference keep the base's origin, as a browser resolves
it), `Url.LocalPath` (a redirect target that cannot leave the site) and
`Url.Loopback` (which hosts name this machine, by value).
-/
