-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo.Observable

/-!
# `runProbed_noop`, outside the module system

Plain on purpose. The proof is `rfl` through `ContextAsync`'s bind on
`pure ()`, which reduces only by unfolding `BaseIO`'s `Monad` instance; its
auxiliary definitions (`instMonadBaseIO._aux_*`) are not unfoldable from a
`module`, even with `import all Init.System.IO`. Imported by `Ndugueo.All`, the
audit root, so the census keeps it.
-/

open Std.Async

namespace Ndugueo.AnyRoute

variable {Env : Type}

/-- **With the probe erased, the timed dispatcher is `run`.** See
`Ndugueo.Observable` for what this makes a claim rather than a hope. -/
theorem runProbed_noop (route : AnyRoute Env) (env : Env) (caps : Ndugueo.Effect.Caps)
    (req : RawRequest) :
    route.runProbed (fun _ => pure ()) env caps req = route.run env caps req := by
  rw [run_factors]
  unfold runProbed runVia
  split <;> rfl

end Ndugueo.AnyRoute
