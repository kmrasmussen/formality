-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo
import KernelDecide

/-!
# `Ndugueo.KernelChecked`: closed kernel evaluations through other packages' parsers

Plain, not a `module`, on purpose. A closed `kernel_decide` of a
parser runs the body of every combinator it is built from, so it cannot cite
laws, and the bodies here are another package's (formality-url's
`parseFormBody`, formality-parse's combinators), which their modules do not
expose. Until 2026-11-17 this theorem sat in `Ndugueo.Theory` behind
`import all Url.Query`, `import all Parse.Core` and `import all
Rfc3986.Percent`: a module reaching past three packages' interfaces, which the
gate now refuses (`BuildGraph.ImportAll`). This is the arrangement
formality-parse uses for closed kernel evaluations
(formality-rfc9112's `Rfc9112.KernelChecked`, formality-url's
`Url.QueryKernel`): a plain leaf, imported only by the audit root
`Ndugueo.All`, whose result depends on what the parser computes, not on how
its body is written. Same name, same namespace.
-/

namespace Ndugueo

/-- **A form body decodes `+` as a space.** The rule that distinguishes
`application/x-www-form-urlencoded` from a generic URI query, checked here at
the framework boundary because that is where a handler would otherwise read a
corrupted value: `state=a b` compared against `a+b` fails for no visible reason.
Delegates to `Url.parseFormBody`, whose
`formBody_differs_from_query` witnesses the difference. -/
theorem form_decodes_plus_as_space :
    (capture [] #[] (fun _ => []) "state=a+b").formParam? "state" = some "a b" := by
  kernel_decide

end Ndugueo
