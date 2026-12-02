-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import Ndugueo.SafeMethods

public section
@[expose] section

/-!
# The safe-method gate

**Building this file IS running the check**, like `test/UndeclaredRead.lean`.
RFC 9110 §9.2.1: a route on GET, HEAD or OPTIONS does not change state the
client did not ask to change. Since 2026-11-10 a route's handler may be a
program under a declared footprint (`Route.footprint`, `Route.program`), and the
route's type carries the rule (`Route.safeOk`). `#guard_msgs` pins the exact
error a developer sees, so if the mechanism ever stops refusing, this file
stops building.

TheoDD-comment-required: made unrepresentable — a program route on a safe
  method whose footprint holds a mutating kind has no inhabitant (`safeOk`, by
  `decide`), and an operation outside the declared footprint has no well-typed
  form (the `op` constructor carries the membership proof). This file shows
  both refusals fire. The theorem the type buys is
  `Ndugueo.SafeMethods.safe_invisible`; its teeth, `safeSpec`.
-/

namespace Ndugueo.Test.SafeMethod

open Ndugueo

/-- A table to read and write. -/
@[reducible] def messages : Orm.Table :=
  { name := "messages"
    columns := [{ name := "id", type := .int, primaryKey := true }, { name := "read", type := .int }] }

@[reducible] def readCol : Orm.ColRef messages := ⟨{ name := "read", type := .int }, by decide⟩

def markAllRead : Orm.Txn String Nat :=
  Orm.Txn.update { set := [{ col := readCol, value := (1 : Int64) }] }

def countAll : Orm.Reads Nat := do
  return (← Orm.Reads.rows ({ project := [readCol] } : Orm.Select messages)).size

/-! ## What compiles -/

/-- A GET that reads. -/
def listInbox : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/inbox"
  footprint := [.dbRead, .clock]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.read countAll
    let _ ← Effect.now
    return .ok {}

/-- A POST that writes. -/
def markRead : Route Unit NoBody NoBody Empty where
  method := .post
  path := "/inbox/read"
  footprint := [.dbWrite]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.write markAllRead
    return .ok {}

/-- A GET that writes, under the one reviewed exemption: the OAuth redirection
endpoint (RFC 6749 §4.1.2). -/
def callback : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/callback"
  footprint := [.dbWrite]
  exemption := some .oauthRedirection
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.write markAllRead
    return .ok {}

/-! ## What does not -/

-- The mistake: "opening the inbox marks it read", shipped on GET.
/--
error: could not synthesize default value for field 'safeOk' of 'Ndugueo.Route' using tactics
---
error: this route is on a safe method (GET, HEAD or OPTIONS: RFC 9110 §9.2.1) and its footprint holds a mutating kind (Ndugueo.Effect.safety); a state change belongs on POST, PUT, PATCH or DELETE, or — only where a protocol mandates it — under a reviewed Ndugueo.Effect.Exemption
⊢ Method.get.isSafe = true → none = none → Effects.NoMutate Effect.safety [Effect.Kind.dbRead, Effect.Kind.dbWrite]
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/inbox"
  footprint := [.dbRead, .dbWrite]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.read countAll
    let _ ← Effect.write markAllRead
    return .ok {}

-- HEAD is safe too (RFC 9110 §9.3.2: it is GET without content).
/--
error: could not synthesize default value for field 'safeOk' of 'Ndugueo.Route' using tactics
---
error: this route is on a safe method (GET, HEAD or OPTIONS: RFC 9110 §9.2.1) and its footprint holds a mutating kind (Ndugueo.Effect.safety); a state change belongs on POST, PUT, PATCH or DELETE, or — only where a protocol mandates it — under a reviewed Ndugueo.Effect.Exemption
⊢ Method.head.isSafe = true → none = none → Effects.NoMutate Effect.safety [Effect.Kind.dbWrite]
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty where
  method := .head
  path := "/inbox"
  footprint := [.dbWrite]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.write markAllRead
    return .ok {}

/-! And the footprint cannot be understated to get past `safeOk`: a write
under `[dbRead]` is refused at the operation itself. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  Effect.Kind.dbWrite ∈ [Effect.Kind.dbRead]
is false
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/inbox"
  footprint := [.dbRead]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.write markAllRead
    return .ok {}

/-! A program cannot reach `IO` either: there is no constructor holding an
action, and no lift — an `IO` action where a program step is expected is a
type error, not a review finding. -/

/--
error: Type mismatch
  IO.FS.writeFile { toString := "x" } ""
has type
  IO Unit
of sort `Type` but is expected to have type
  Effect.Program [Effect.Kind.dbRead] Unit
of sort `Type 1`
-/
#guard_msgs in
example : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/inbox"
  footprint := [.dbRead]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    IO.FS.writeFile "x" ""
    return .ok {}

/-! ## Registered primitives (the registered-primitive rule)

An operation of a primitive another package registered — outbound HTTP is the
HTTP client layer's — is checked like the framework's own: its kind is in
the footprint, and its kind carries its class, so a GET whose footprint holds
a mutating registered kind is refused by the same `safeOk`. The stand-in
`SafeMethods.Remote` has `peek` (`net-observe`) and `bump` (`net-mutate`); the
registration is a variable, so no mint is added to anyone's pin. -/

open SafeMethods in
/-- A GET that asks a peer for a value: compiles. -/
example (r : Effects.Registration Remote.primitive) : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/peek"
  footprint := [.registered ⟨.net, .observe⟩]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.call r Remote.Op.peek
    return .ok {}

-- The mistake: a page view that tells a peer to change something.
/--
error: could not synthesize default value for field 'safeOk' of 'Ndugueo.Route' using tactics
---
error: this route is on a safe method (GET, HEAD or OPTIONS: RFC 9110 §9.2.1) and its footprint holds a mutating kind (Ndugueo.Effect.safety); a state change belongs on POST, PUT, PATCH or DELETE, or — only where a protocol mandates it — under a reviewed Ndugueo.Effect.Exemption
r : Effects.Registration Remote.primitive
⊢ Method.get.isSafe = true →
    none = none →
      Effects.NoMutate Effect.safety
        [Effect.Kind.registered { cap := Effects.Cap.net, safety := Effects.Safety.mutate }]
-/
#guard_msgs in
open SafeMethods in
example (r : Effects.Registration Remote.primitive) : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/unsubscribe"
  footprint := [.registered ⟨.net, .mutate⟩]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.call r Remote.Op.bump
    return .ok {}

-- And the footprint cannot be understated: `bump` under `net-observe` is
-- refused at the operation, because its kind is the primitive's, not the
-- caller's.
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  Effect.Kind.registered (Remote.primitive.kind Remote.Op.bump) ∈
    [Effect.Kind.registered { cap := Effects.Cap.net, safety := Effects.Safety.observe }]
is false
-/
#guard_msgs in
open SafeMethods in
example (r : Effects.Registration Remote.primitive) : Route Unit NoBody NoBody Empty where
  method := .get
  path := "/peek"
  footprint := [.registered ⟨.net, .observe⟩]
  handler := Route.noAmbient
  program := some fun _ _ _ => do
    let _ ← Effect.call r Remote.Op.bump
    return .ok {}

end Ndugueo.Test.SafeMethod
