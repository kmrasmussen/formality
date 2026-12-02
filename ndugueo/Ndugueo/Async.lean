-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Async.Basic

public section
@[expose] section
open Std.Async

namespace Ndugueo

def spawnBlocking (act : IO α) : Async α :=
    Async.ofPromise do
        let p <- IO.Promise.new
        let _ <- IO.asTask (prio := Task.Priority.dedicated) do
            p.resolve (<- act.toBaseIO)
        pure p

end Ndugueo