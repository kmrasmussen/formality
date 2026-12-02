-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Declared
public import EffectsExample.Registered
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Declared
import all EffectsExample.Registered

public section

/-! **Exposed bodies**: `catalog`, `remoteIdx`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `EffectsExample.Declared` — the registered example, declared instead

`EffectsExample.Registered` registers a counter on a remote peer beside the
mailbox and proves a safe handler invisible. Its operation holds
`remoteLive`, and so its `IO`: that program cannot leave the process.

Here the same primitive is **declared**: its pure half (`remoteWire` — a name
and codecs, no `IO`) goes in a `Catalog`, the handler is written over
`mailbox.declare catalog`, and the same theorem is obtained for it by binding
the natives (`Program.toExtend`) — with any natives, since `run_toExtend`
says the model never reads them. The program itself holds nothing but data,
which is what lets a Worker host step it (`Effects.Boundary`).
-/

namespace EffectsExample.Declared

open Effects EffectsExample.Registered

/-- **The pure half of `remote`'s registration**: what a host knows it by, and
how its operations and answers cross. -/
def remoteWire : Primitive.Wire remote where
  name := "remote-counter"
  op := Codec.bool.iso (fun b => if b then .bump else .peek) (fun | .peek => false | .bump => true)
    (fun b => by cases b <;> rfl) (fun o => by cases o <;> rfl)
  ret _ := Codec.nat

/-- The primitives a host of this example offers. -/
@[expose] def catalog : Catalog where
  entries := [⟨remote, remoteWire⟩]
  distinct := by simp

@[expose] def remoteIdx : Fin catalog.size := ⟨0, by decide⟩

/-- The mailbox, with the catalog's primitives beside it. -/
abbrev σd : Sig := SafeRoute.mailbox.declare catalog

/-- `Registered.inboxThenPeek`, declared: the same footprint, no `IO` inside. -/
def inboxThenPeek :
    Program σd [.base .list, .registered ⟨.net, .observe⟩] (List SafeRoute.Message × Nat) := do
  let m ← Program.perform (σ := σd) (.base .list)
  let n ← Program.perform (σ := σd) (.prim remoteIdx .peek)
  return (m, n)

/-- The natives a native host binds: the one registration. -/
def natives : catalog.Natives := fun | ⟨0, _⟩ => remoteLive

/-- **It is invisible**, as the registered one is: the theorem of
`EffectsExample.Registered`, for the declared program with natives bound. -/
theorem inboxThenPeek_invisible (O : Outside) {δ : Footprint (Sig.ExtKind SafeRoute.Kind)} {β : Type}
    (q : Program σ δ β) (s : (SafeRoute.model.extend O).State) (e : Unit) :
    (q.run (SafeRoute.model.extend O)
        (((Environment.none SafeRoute.model).extend O).set
          ((inboxThenPeek.toExtend natives).run (SafeRoute.model.extend O) s).2 e)).1
      = (q.run (SafeRoute.model.extend O) (((Environment.none SafeRoute.model).extend O).set s e)).1 :=
  (Program.safe_invisible_registered SafeRoute.wellClassified.toIn O inboxThenPeek_noMutate
    (inboxThenPeek.toExtend natives) q s e).1

/-- And its native form is the registered program, operation for operation. -/
theorem toExtend_eq : inboxThenPeek.toExtend natives = Registered.inboxThenPeek := (rfl)

/-! ## The by-name transport, pinned -/

/-- info: 'Effects.Catalog.transport_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Effects.Catalog.transport_get
/-- info: 'Effects.transportSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Effects.transportSpec

end EffectsExample.Declared

