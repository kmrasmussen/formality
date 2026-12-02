-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Authz

/-!
# Compile-time refusals — "nothing else" as type errors

Each block pins the EXACT error, so a change that made one of these compile —
an escape hatch added to `Prog`, a grant-independent `Intent` — fails the
build here rather than going unnoticed. `lake build` elaborates this module
(it is a default target).
-/

namespace Authz.Example

/-- A grant the tenant gave with NO contact-landlord entry. -/
def noConsent : Grant ContactLandlord := { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "agent", scopes := ∅, details := [] }

/-! ## 1. A handler body cannot perform IO

The irreversible side effect inside an authorized body — an e-mail, an S3 copy,
a call to another API — is not a `Prog`. Same refusal as the ORM's
transaction body: an `IO` action is not a step of it. -/

/--
error: Unknown constant `Authz.Prog.io`

Note: Inferred this name from the expected resulting type of `.io`:
  Prog roomie [Effect.send] noConsent Unit
-/
#guard_msgs in
example : Prog roomie [.send] noConsent Unit := .io (IO.println "send an email too")

/-! ## 2. A handler body cannot write anything the grant type does not speak about

There is no listing write, no account write, no raw statement. -/

/--
error: Unknown constant `Authz.Prog.insertListing`

Note: Inferred this name from the expected resulting type of `.insertListing`:
  Prog roomie [Effect.send] g Unit
-/
#guard_msgs in
example (g : Grant ContactLandlord) : Prog roomie [.send] g Unit := .insertListing ⟨7, 20, .norrebro, 100⟩ (.done ())

/-! ## 3. Without a consented entry, the write capability has no inhabitant

`Intent g` indexes INTO the grant's entries. For a grant with none, the index
`0 < 0` is false — the elaborator says so. Not a refusal at runtime: there is
no value to refuse. -/

/--
error: Tactic `decide` proved that the proposition
  0 < noConsent.details.length
is false
-/
#guard_msgs in
example : Intent noConsent := ⟨⟨0, by decide⟩, 7, "hi"⟩

/-! ## 4. The PEP runs under a VERIFIED TOKEN, never under a grant value (F11)

Until 2026-10-14 the runner was `run (g : Grant) (ctx : Ctx) …`, so a handler
could run a body under a grant it built itself — any tenant, any entries.
Now its first argument is `VerifiedAccess jwks x`, whose `certified` field is
a proof that RS256 verification produced the claims; the grant is the row
those claims name, loaded by the runner; the context is the certificate's.
Passing a grant is a type error. -/

/--
error: Application type mismatch: The argument
  g
has type
  Grant ContactLandlord
but is expected to have type
  Oauth.AccessToken.VerifiedAccess ?m.7 ?m.8
in the application
  run g
-/
#guard_msgs in
example (g : Grant ContactLandlord) (ctx : Ctx) (s : Store roomie) (body : Prog roomie [.send] g Unit) :=
  run g ctx s body

/-! ## 5. A body cannot perform an effect outside its footprint (K1)

The footprint is the operation's declared reach; the PEP checks it against
the grant before the first effect (`run_footprint_refused`). A body that
tries to read under a send-only footprint does not elaborate: `perform`'s
membership proof is `decide`d, and it is false. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  Effect.readListing ∈ [Effect.send]
is false
-/
#guard_msgs in
example (g : Grant ContactLandlord) : Prog roomie [.send] g (Option Listing) := readListing 7

end Authz.Example

/-! ## The policy is REQUIRED: an app that states none does not compile

Design decision, 2026-10-18: "defaults are not good". `App.policy` has no default, so
the first application's declaration with the policy line deleted is refused — there is
no owner-only, allow-all or deny-all an app gets by saying nothing. -/

namespace NoPolicy
open Authz

/--
error: Fields missing: `policy`
-/
#guard_msgs in
example /- roomieWithoutPolicy -/ : App where
  Detail := ContactLandlord
  Data := Tables
  Kind := Effect
  kinds := Effect.all
  mem_kinds := Effect.mem_all
  need := Effect.need
  scopeOrder := .flat
  Eff := Call
  kind := Call.kind
  Ret := Call.Ret
  Req := Req
  request := fun _ ctx e => e.request ctx
  Covered := fun g s q => q.Covered g s
  Write := Message
  apply := Tables.insert
  denote := Call.denote

end NoPolicy

/-! ## The scope hierarchy is REQUIRED too (D2, 2026-10-20)

An application with no hierarchy must SAY so (`ScopeOrder.flat`): saying
nothing does not elaborate, so "this app's scopes imply nothing" is a
decision someone wrote down, never a default nobody noticed. -/

namespace NoScopeOrder
open Authz

/--
error: Fields missing: `scopeOrder`
-/
#guard_msgs in
example /- roomieWithoutScopeOrder -/ : App where
  Detail := ContactLandlord
  Data := Tables
  Kind := Effect
  kinds := Effect.all
  mem_kinds := Effect.mem_all
  need := Effect.need
  Eff := Call
  kind := Call.kind
  Ret := Call.Ret
  Req := Req
  request := fun _ ctx e => e.request ctx
  Covered := fun g s q => q.Covered g s
  Write := Message
  apply := Tables.insert
  denote := Call.denote
  policy := policy

end NoScopeOrder
