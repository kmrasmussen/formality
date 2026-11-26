-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.Policy
import all Tls.Core

public section

/-!
# `Tls.Testing` — the one place a `Tls.Waiver` is minted

RFC 9110 §4.3.4: "Automated clients MAY provide a configuration setting that
disables this check, but MUST provide a setting which enables it"
(rfc9110-4.3.4-7). Kasper, 2026-11-09: the setting stays, **test-only by
type**. This library is the setting.

**Who imports it:** the network probes of this package (`nocacheck`,
`insecurecheck`, `localcert`, `hangprobe`, `readprobe`), an HTTP client's
transport check, and harnesses that talk to a peer whose certificate is
deliberately not trusted — a relying party run against an OpenID conformance
suite's self-signed certificate. **Who must not:** anything deployed. The packages
with an audit root state that as `#forbid_imports Tls.Testing`, so a
production module importing this fails their build.

`Tls.Waiver`'s constructor is `private` (`Tls/Core.lean`); this file reaches
it through `import all Tls.Core`, the
module system's way to read a module's private level, and re-exports nothing
but `waive`. `PolicyAudit` pins `#mints
Tls.Waiver` to it.
-/

namespace Tls.Testing

/-- **Waive peer verification**, for a test, a loopback mock or a
conformance harness. `reason` names the situation ("the conformance suite's
self-signed certificate on loopback"), never just "testing". -/
def waive (reason : String) : Tls.Waiver := ⟨reason⟩

/-- The insecure policy, with its reason. -/
@[expose] def insecure (reason : String) : Tls.Policy := .insecure (waive reason)

theorem insecure_not_verifies (reason : String) : (insecure reason).verifies = false := rfl

end Tls.Testing
