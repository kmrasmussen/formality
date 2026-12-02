-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

/-
EffectsExample.Negative — the most important file in this project.

Modelled directly on the negative-control file the project keeps for its other
capability types, and for the same reason. The claim of this package is "a
route typed read-only cannot write or open a socket". This file proves it, and the proof is checked by `lake build`:
every block below uses `#guard_msgs`, which asserts the EXACT compiler output.
If a check ever stopped failing — or started failing differently — the build
would break here.

`#guard_msgs in` swallows the error it matched, so this file compiles cleanly
while still containing code that must not compile.

**Read the positive controls at the bottom too.** A type system that rejects
everything is not a discipline, it is a wall. The controls are what show the
correct programs still elaborate.
-/
import Effects
import EffectsExample.Handler
import Substitutions.Control -- the planted control #audit_no_laundering runs first

namespace EffectsExample.Negative

open Effects Effects.Eff Effects.Prim EffectsExample.Handler

/-! ## 1. A read-only handler cannot WRITE

THE HEADLINE. `getConfig` in `Example/Handler.lean` is typed
`EffRoute [Cap.readsFS] ...`. Adding a `writeFile` to it is a type error, and
the message names both the capability the code needs and the one the signature
permits. -/

/--
error: Type mismatch
  writeFile { toString := "evil.txt" } "x"
has type
  Eff [Cap.writesFS] Unit
but is expected to have type
  Eff [Cap.readsFS] Unit
-/
#guard_msgs in
example /- badWrite -/ : EffRoute [Cap.readsFS] ConfigReq ConfigResp where
  method := "GET"
  path := "/x"
  handler _ := do
    writeFile "evil.txt" "x"
    return .error "no"

/-! ## 2. A read-only handler cannot open a SOCKET

The second half of the headline claim. A `net`-capability primitive is
rejected from a `readsFS`-only handler. -/

/-- A stand-in network primitive. `unsafeAssume` here rather than a real socket
    call because this file must not link a network stack to make its point —
    and because it demonstrates the intended use of the escape hatch: binding a
    primitive the package has not classified, in one reviewed place. -/
def fetchUrl (_url : String) : Eff [Cap.net] String :=
  unsafeAssume _ (Pure.pure "response")

/--
error: Type mismatch
  fetchUrl "http://example.com"
has type
  Eff [Cap.net] String
but is expected to have type
  Eff [Cap.readsFS] ?m.7
-/
#guard_msgs in
example /- badNet -/ : EffRoute [Cap.readsFS] ConfigReq ConfigResp where
  method := "GET"
  path := "/y"
  handler _ := do
    let s ← fetchUrl "http://example.com"
    return .ok { value := s }

/-! ## 3. Raw `IO` cannot be smuggled in

This is the check that makes the whole thing more than a naming convention. If
`Eff` were `def Eff ε α := IO α`, this would typecheck by unfolding and every
other test in this file would be theatre. It is a `structure` with a private
constructor, so `IO Unit` and `Eff [] Unit` are genuinely different types. -/

/--
error: Type mismatch
  IO.FS.writeFile { toString := "evil.txt" } "x"
has type
  IO Unit
but is expected to have type
  Eff [] Unit
-/
#guard_msgs in
example /- badIO -/ : Eff [] Unit := IO.FS.writeFile "evil.txt" "x"

/-! ### 3b. The private constructor cannot be named

`Eff.mk` does not exist outside `Effects.Core`. Note the message is
"Unknown constant" — not "private" — which is Lean declining to admit the
constructor is there at all. -/

/--
error: Unknown constant `Effects.Eff.mk`
-/
#guard_msgs in
example /- badMk -/ : Eff [] Unit := Eff.mk (IO.FS.writeFile "evil.txt" "x")

/-! ### 3c. Anonymous-constructor notation is blocked too

The obvious way around a private `mk`. Blocked with a message that says exactly
why. -/

/--
error: Invalid `⟨...⟩` notation: Constructor for `Effects.Eff` is marked as private
-/
#guard_msgs in
example /- badAnon -/ : Eff [] Unit := ⟨IO.FS.writeFile "evil.txt" "x"⟩

/-! ### 3d. The payload cannot be projected back out

Unwrap-and-rewrap is the other half of forging: if `act` were public, anyone
could take an `Eff [.writesFS]`, extract the `IO`, and wrap it as `Eff []`. -/

/--
error: Field `act` from structure `Effects.Eff` is private
-/
#guard_msgs in
example /- badProject -/ (x : Eff [Cap.writesFS] Unit) : IO Unit := x.act

/-! ## 4. A PURE handler cannot read

`Eff []` is the type a web framework's `pureRoute` wants and cannot express
today: its handler type is `ContextAsync (...)`, so a later edit can silently
add a file read and nothing complains. Here it does not compile. -/

/--
error: Type mismatch
  readFile { toString := "a" }
has type
  Eff [Cap.readsFS] String
but is expected to have type
  Eff [] ?m.6
-/
#guard_msgs in
example /- badPure -/ : EffRoute [] ConfigReq ConfigResp where
  method := "GET"
  path := "/z"
  handler _ := do
    let b ← readFile "a"
    return .ok { value := b }

/-! ## 5. A server granted too little cannot dispatch a route needing more

Discharge is checked, not merely documented. A server holding only a `readsFS`
grant cannot serve the read-and-write route. The message is unusually good: the
`by decide` default does not merely fail to find a proof, it reports that it
**proved the proposition false**, and prints the exact two capability sets. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  Subsumes [Cap.readsFS, Cap.writesFS] [Cap.readsFS]
is false
-/
#guard_msgs in
example /- badGrant -/ : IO (Except String ConfigResp) :=
  serveWith (Eff.Grant.root [Cap.readsFS]) getConfigLogged { key := "k" }

/-! ## 6. `weaken` cannot SHRINK a capability set

Weakening is the only rule that changes the index, and it only goes one way.
Trying to use it to drop a capability fails the same way — `decide` refutes it
outright. -/

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: Tactic `decide` proved that the proposition
  Subsumes [Cap.writesFS] []
is false
-/
#guard_msgs in
example /- badShrink -/ (x : Eff [Cap.writesFS] Unit) : Eff [] Unit := x.weaken

/-! ## 7. A `ReadHandle` has no write operation

The resource-safety claim — "Lean has no linear types, but a bracketed
capability discipline can enforce correct release by construction" — is here
discharged. `Prim.openRead` fixes the mode to `.read` in Lean, so the handle it
returns is a `ReadHandle`, and no write exists for it. -/

/--
error: Invalid field `write`: The environment does not contain `Effects.Eff.ReadHandle.write`, so it is not possible to project the field `write` from an expression
  h
of type `ReadHandle`
-/
#guard_msgs in
example /- badHandleWrite -/ (h : Eff.ReadHandle) : Eff [Cap.writesFS] Unit := h.write "x"

/-! ## What still compiles — THE POSITIVE CONTROLS

Everything above shows the layer rejects. These show it does not reject too
much. If the discipline became so strict that ordinary handlers stopped
elaborating, THESE would break — which is the negative control on the negative
tests. -/

/-- A read-only handler doing read-only things. -/
def goodRead : Eff [Cap.readsFS] String := do
  let _ ← pathExists "a"
  readFile "a"

/-- A pure computation inhabits every capability set — `pure` needs no
    weakening, which is what keeps `return` from being noisy. -/
def goodPure : Eff [] Nat := Pure.pure 42
def goodPureAnywhere : Eff [Cap.net] Nat := Pure.pure 42

/-- A `readsFS` computation used where `readsFS + net` is permitted. One
    `.weaken`, proof discharged silently. -/
def goodWeaken : Eff [Cap.readsFS, Cap.net] String := goodRead.weaken

/-- Order does not matter: `Subsumes` is membership-based, so a set written in a
    different order still weakens. This is why `CapSet` needs no normalisation
    pass. -/
def goodWeakenReordered : Eff [Cap.net, Cap.readsFS] String := goodRead.weaken

/-- Duplicates do not matter either. -/
def goodWeakenDuplicated : Eff [Cap.readsFS, Cap.readsFS] String := goodRead.weaken

/-- Weakening into `CapSet.all` always works — the top of the lattice. -/
def goodWeakenAll : Eff CapSet.all String := goodRead.weaken

/-- A genuinely mixed handler, written the way one would in practice. -/
def goodMixed : Eff [Cap.readsFS, Cap.writesFS, Cap.time] Unit := do
  let body ← (readFile "in.txt").weaken
  let t ← monoMsNow.weaken
  (writeFile "out.txt" s!"{t}: {body}").weaken

/-- Discharge with a sufficient grant. -/
def goodServe : IO (Except String ConfigResp) :=
  serveWith (Eff.Grant.root [Cap.readsFS, Cap.writesFS]) getConfigLogged { key := "k" }

/-- A grant can be narrowed, and the narrowed grant still serves a route it
    covers. -/
def goodRestrict : IO (Except String ConfigResp) :=
  serveWith ((Eff.Grant.root CapSet.all).restrict [Cap.readsFS]) getConfig { key := "k" }

/-- Reading through a `ReadHandle` — the operations that DO exist. -/
def goodHandleRead : Eff [Cap.readsFS] ByteArray := do
  let h ← Eff.ReadHandle.openRead "a"
  h.readToEnd

/-! ## The audit gate on this file

This namespace DOES use `unsafeAssume` (in `fetchUrl`, deliberately, as the
documented way to bind an unclassified primitive), so the strict check would
fail here — and that is correct behaviour, demonstrated rather than hidden. See
`test/Test.lean`, which negative-controls exactly this. -/

#audit_no_laundering EffectsExample.Negative
#audit_report EffectsExample.Negative

end EffectsExample.Negative
