-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.TokenFormats
public import Oauth.TokenSurface.Gate

public section

/-!
# `oauth-token-surface` — formality-oauth's token formats, recorded per release

```
lake exe oauth-token-surface                          # check (the gate runs this)
lake exe oauth-token-surface write                    # regenerate token-surface.json
lake exe oauth-token-surface release NAME             # record today's surface as released (NAME = the deployed commit)
lake exe oauth-token-surface backfill NAME legacy HOW # record a release that predates the files, from the Legacy readers
lake exe oauth-token-surface retire NAME WHY          # every token NAME minted has expired
```

Run from `formality-oauth/`. The surface and the checks are
`Oauth.TokenFormats`; the relation and the files `Oauth.TokenSurface`.
The deploy permit reads `token-surface.json` of both trees.
-/

def main (args : List String) : IO UInt32 :=
  Oauth.TokenSurface.Gate.main "oauth-token-surface" Oauth.TokenFormats.surface
    (Oauth.TokenFormats.selfChecks ++
      Oauth.TokenFormats.legacySelfChecks.map fun (w, ok) => (s!"[legacy, the 0b450230 readers] {w}", ok))
    [("legacy", Oauth.TokenFormats.legacySurface), ("current", Oauth.TokenFormats.surface)]
    "token-surface.json" "token-surface.released.json" args
