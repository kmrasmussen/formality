-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Registry
public import EffectsExample.SafeRoute
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Registry
import all EffectsExample.SafeRoute

public section

/-! **Exposed bodies**: `RemoteOp.inert`, `remote`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `EffectsExample.Registered` — a host signature, extended by a registered primitive

The worked example of `Effects.Registry`. `SafeRoute`'s
mailbox is the host; a stand-in primitive — a counter on a remote peer, with
`peek` (`net-observe`) and `bump` (`net-mutate`) — is registered beside it, the
way a web framework registers outbound HTTP as an operation.

* `remote` is the `Primitive`: its obligation (an `observe` operation is
  inert) is discharged where it is defined.
* `remoteLive` is the one mint in this package (`Registration.register`),
  pinned by `#uses` in `EffectsExample.AuditorControls`.
* `inboxThenPeek_invisible`: a handler on the extended signature that reads
  the mail and peeks at the peer is invisible —
  `Program.safe_invisible_registered`, with the mailbox's own premise and
  nothing else.
* `hostSpec`: the HOST's half has teeth. A host must read a registered kind's
  class from the kind (`extendSafety`); the plausible wrong host — one that
  treats everything another package registers as an observation, "it is just
  a fetch" — fails the classification premise against an outside that counts
  the requests that may change it.
-/

namespace EffectsExample.Registered

open Effects

/-! ## The primitive -/

/-- Ask the peer for its counter, or tell it to move the counter on. -/
inductive RemoteOp where
  | peek
  | bump

/-- `peek` observes the network; `bump` may change it. -/
def RemoteOp.kind : RemoteOp → Primitive.Kind
  | .peek => ⟨.net, .observe⟩
  | .bump => ⟨.net, .mutate⟩

/-- The domain's statement of which operations ask for no change. -/
@[expose] def RemoteOp.inert : RemoteOp → Prop
  | .peek => True
  | .bump => False

/-- **The primitive.** -/
@[expose] def remote : Primitive where
  Op := RemoteOp
  Ret _ := Nat
  kind := RemoteOp.kind
  inert := RemoteOp.inert
  admissible o h := by
    cases o with
    | peek => trivial
    | bump => exact absurd rfl h
  nonempty _ := ⟨0⟩

/-- **The registration** — a stand-in interpreter that answers 0. The one
mint in this package. -/
def remoteLive : Registration remote :=
  Registration.register remote fun _ => (pure 0 : IO Nat)

/-! ## The host, extended -/

/-- The mailbox, with every registered primitive beside it. -/
abbrev σ : Sig := SafeRoute.mailbox.extend

/-- The classification: the mailbox's table, and a registered kind's own class. -/
def safety : Sig.ExtKind SafeRoute.Kind → Safety := extendSafety SafeRoute.safety

/-- A handler on a safe method: list the mail, ask the peer for its counter. -/
def inboxThenPeek : Program σ [.base .list, .registered ⟨.net, .observe⟩] (List SafeRoute.Message × Nat) := do
  let m ← Program.perform (σ := σ) (.base .list)
  let n ← Program.perform (σ := σ) (.registered remote remoteLive .peek)
  return (m, n)

/-- Its footprint mutates nothing. -/
theorem inboxThenPeek_noMutate :
    NoMutate safety [.base .list, .registered ⟨.net, .observe⟩] := by decide

/-- **It is invisible**: whatever lawful peer it talks to and whatever runs
after it, a later program computes what it would have computed had this one
never run — the mail and the peer's counter are as they were. -/
theorem inboxThenPeek_invisible (O : Outside) {δ : Footprint (Sig.ExtKind SafeRoute.Kind)} {β : Type}
    (q : Program σ δ β) (s : (SafeRoute.model.extend O).State) (e : Unit) :
    (q.run (SafeRoute.model.extend O)
        (((Environment.none SafeRoute.model).extend O).set (inboxThenPeek.run (SafeRoute.model.extend O) s).2 e)).1
      = (q.run (SafeRoute.model.extend O) (((Environment.none SafeRoute.model).extend O).set s e)).1 :=
  (Program.safe_invisible_registered SafeRoute.wellClassified.toIn O inboxThenPeek_noMutate
    inboxThenPeek q s e).1

/-! ## The host's half has teeth -/

/-- **The wrong host**: the mailbox's table, and every registered kind an
observation. -/
def fetchIsObserve : Sig.ExtKind SafeRoute.Kind → Safety
  | .base k => SafeRoute.safety k
  | .registered _ => .observe

/-- **`Formality.Spec`: a host reads a registered kind's class from the
kind.** The property is the classification premise of the extended model, for
every lawful outside. `extendSafety` satisfies it (`WellClassifiedIn.extend`);
`fetchIsObserve` does not — against the counting outside, a `bump` the host
called an observation moves the peer's counter. -/
noncomputable def hostSpec : Formality.Spec (Sig.ExtKind SafeRoute.Kind → Safety) where
  prop c := ∀ O : Outside, WellClassifiedIn (σ := σ) c (SafeRoute.model.extend O)
    (fun s => (SafeRoute.visible s.1, s.2)) ((Environment.none SafeRoute.model).extend O)
  impl := safety
  satisfies O := SafeRoute.wellClassified.toIn.extend O
  counter := fetchIsObserve
  rejects h := by
    have := congrArg Prod.snd
      ((h Outside.counting).observe (.registered remote remoteLive .bump) (⟨[], []⟩, (0 : Nat)) rfl)
    simp [SafeRoute.model, Model.extend, Outside.counting, remote, RemoteOp.inert, Environment.extend,
      Environment.none] at this

end EffectsExample.Registered
