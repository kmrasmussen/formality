-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Url.Origin

/-! Theorems of `Url.Origin` whose proofs reduce bodies a module does not
export; they live in this plain file, imported by `Url.All` (the audit root). -/



namespace Url
open Parse

example : paramValues "https://as.example/authorize?a=1&b=2&a=3#frag" "a" = ["1", "3"] := by decide

example : paramValues "/x?code_challenge_method=S256" "code_challenge_method" = ["S256"] := by decide

end Url
