-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Boundary
public import Effects.Slots
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Boundary
import all Effects.Slots

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `LocalOp.kind`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Local` — operations a module answers itself, beside the ones that cross

A Worker module returns its next operation to its host as bytes and is resumed
with the answer's bytes (`Effects.Step`, `Effects.Boundary`). Some operations
must not cross: the host has nothing to answer them with, because what they
read is the module's own memory — a cached read's entries (module-local operations are answered by the
isolate's own service). Such an operation is TYPED by the module (an entry list of the
app's key and value types), so it cannot be bytes, and it is answered in the
module's own `BaseIO` (an `IO.Ref`), before anything crosses.

## The signature: `σ.withLocal L`

`L : LocalSig` is a list of operations and their answer types, with no wire
and no kind; `σ.withLocal L` is `σ`'s operations (`cross`) beside `L`'s
(`here`). Its kinds are `Option σ.Kind`: `some k` for a crossing operation of
kind `k`, `none` for a local one. A local signature may live in a higher
universe than `σ` — a memory operation quantifies over the types of what it
holds (`Type 1`) — so the sum is in `Type (max u v)`, and a program over it is
`Type → Type (max u v)`. That is why `Program.interp` and a web framework's
`Host` are universe-polymorphic in the monad.

## What a program over it means

`Step.interpLocal host here` drives a step: a crossing operation by its bytes
to `host`, decoded (a fault if they do not decode), a local one by `here` —
and `interpLocal_toStep`: if the host `Serves` a handler, that is
`Program.interp` of the two handlers together. Every theorem about a program
over the sum therefore holds of what the module does, relative to the host
serving the crossing operations and `here` answering the local ones.

## What a slot holds: `Pending`, a `Type 0` erasure

A host keeps its requests in flight in a table (`Effects.Slots`) stored in an
`IO.Ref`, so in `Type 0`; a step over the sum is in `Type (max u v)`. The
table therefore holds an ERASURE of the step: `Pending α` — finished, or
waiting on a crossing operation's bytes, with what to do with the answer's
bytes: decode them, then settle every local operation up to the next crossing
one, in `BaseIO`. `Step.toPending settle` builds it by STRUCTURAL recursion
over the step (each recursive call is on the continuation's value), so there
is no `partial`, no fuel, and no local operation is ever left for a loop to
find: a `Pending` is always `done` or a crossing `ask`.

Lean's kernel refuses `BaseIO` in the recursive position (its positivity
check does not unfold the definition), and accepts it spelled out —
`Void IO.RealWorld → ST.Out IO.RealWorld _`, which is what `BaseIO` is
(`Init/System/IO.lean`, `ST`). That spelling occurs once, in `Pending.ask`.

## What is proved, and what is not

* `interpLocal_eq`, `interpLocal_of_serves`, `Program.interpLocal_toStep` —
  the drive, unconditionally and at a serving host.
* `toPending_cross`, `toPending_here`, `toPending_done` — the erasure, one
  equation per constructor (`rfl`): a crossing operation is ALWAYS asked of
  the host as its bytes (`Boundary.faithful`'s concern: no crossing operation
  is answered inside the module), a local one is settled and the rest erased.
  `toPending_fault`: an answer that does not decode is a fault, never a value.
* The table (`Stage`, `Slots.startL`, `Slots.resumeL`, `Slots.settled`):
  feeding a slot stays pure, so isolation and interleaving
  (`get_resumeL_ne`, `get_resumesL`) are `Effects.Slots`' theorems; the
  settling is a `BaseIO` action whose result is stored at ONE handle
  (`get_settled_ne`).
* NOT proved: that running `toPending`'s `BaseIO` is `interpLocal` at the
  same answers. `BaseIO` is not a monad Lean can reason about here (the
  `IO.Ref` primitives are opaque), so the link is the usual `IO.Ref`
  semantics — the same trust a native host's memory has. A host states what
  its local operations mean at a pure model of the memory (a web framework's
  `EffectCache.runWith_model`) and holds that model as a hypothesis, never as
  an axiom.
-/

namespace Effects

universe u v w

/-- **Operations a module answers itself**: no wire and no kind — they never
cross, and a footprint does not name them (the operation they serve does). -/
structure LocalSig : Type (v + 1) where
  Op : Type v
  Ret : Op → Type

namespace Sig

/-- An operation of `σ`, which crosses, or of `L`, which the module answers. -/
inductive LocalOp (σ : Sig.{u}) (L : LocalSig.{v}) : Type (max u v) where
  /-- Asked of the host, as bytes (`Sig.Wire σ`). -/
  | cross (o : σ.Op)
  /-- Answered by the module itself. -/
  | here (l : L.Op)

/-- What it returns. -/
abbrev LocalOp.Ret {σ : Sig.{u}} {L : LocalSig.{v}} : LocalOp σ L → Type
  | .cross o => σ.Ret o
  | .here l => L.Ret l

/-- Its kind: a crossing operation's, or `none` for a local one. -/
@[expose] def LocalOp.kind {σ : Sig.{u}} {L : LocalSig.{v}} : LocalOp σ L → Option σ.Kind
  | .cross o => some (σ.kind o)
  | .here _ => none

/-- **`σ` with module-local operations.** -/
abbrev withLocal (σ : Sig.{u}) (L : LocalSig.{v}) : Sig.{max u v} where
  Op := LocalOp σ L
  Ret := LocalOp.Ret
  Kind := Option σ.Kind
  kind := LocalOp.kind
  kinds := none :: σ.kinds.map some
  mem_kinds k := by
    cases k with
    | none => exact List.mem_cons_self
    | some k => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (σ.mem_kinds k))

/-- **A handler for the sum, from its halves.** -/
def LocalOp.handle {σ : Sig.{u}} {L : LocalSig.{v}} {m : Type → Type w}
    (cross : (o : σ.Op) → m (σ.Ret o)) (here : (l : L.Op) → m (L.Ret l)) :
    (o : LocalOp σ L) → m o.Ret
  | .cross o => cross o
  | .here l => here l

/-! `LocalOp.handle`'s two equations. -/

theorem LocalOp.handle_cross {σ : Sig.{u}} {L : LocalSig.{v}} {m : Type → Type w}
    (cross : (o : σ.Op) → m (σ.Ret o)) (here : (l : L.Op) → m (L.Ret l)) (o : σ.Op) :
    LocalOp.handle cross here (.cross o : LocalOp σ L) = cross o := (rfl)

theorem LocalOp.handle_here {σ : Sig.{u}} {L : LocalSig.{v}} {m : Type → Type w}
    (cross : (o : σ.Op) → m (σ.Ret o)) (here : (l : L.Op) → m (L.Ret l)) (l : L.Op) :
    LocalOp.handle cross here (.here l : LocalOp σ L) = here l := (rfl)

end Sig

/-! ## A program of `σ` inside the sum -/

namespace Program

variable {σ : Sig.{u}} {L : LocalSig.{v}} {ε : Footprint σ.Kind} {α β : Type}

/-- **A program of `σ`, as one of `σ.withLocal L`**: every operation `cross`. -/
def toCross (L : LocalSig.{v}) : Program σ ε α → Program (σ.withLocal L) (σ.withLocal L).every α
  | .done a => .done a
  | .op o _ k => .op (.cross o) ((σ.withLocal L).mem_kinds _) fun r => toCross L (k r)

/-! `toCross`'s defining equations. -/

theorem toCross_done (a : α) : (Program.done a : Program σ ε α).toCross L = .done a := (rfl)

theorem toCross_op (o : σ.Op) (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).toCross L
      = .op (.cross o) ((σ.withLocal L).mem_kinds _) fun r => (k r).toCross L := (rfl)

/-- Interpreting the carried program is interpreting the original, at the
handler's `cross` half. -/
theorem interp_toCross {m : Type → Type w} [Monad m]
    (handle : (o : (σ.withLocal L).Op) → m ((σ.withLocal L).Ret o)) (p : Program σ ε α) :
    (p.toCross L).interp handle = p.interp (fun o => handle (.cross o)) := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [toCross, interp, ih]

/-- It asks for the original's operations, each `cross`, in order. -/
theorem trace_toCross (answer : (o : (σ.withLocal L).Op) → (σ.withLocal L).Ret o)
    (p : Program σ ε α) :
    (p.toCross L).trace answer = (p.trace fun o => answer (.cross o)).map .cross := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [toCross, trace, ih, List.map_cons]

@[simp] theorem toCross_pure (a : α) : (pure a : Program σ ε α).toCross L = pure a := (rfl)

/-- **`toCross` is a monad morphism.** -/
theorem toCross_bind (p : Program σ ε α) (f : α → Program σ ε β) :
    (p >>= f).toCross L = p.toCross L >>= fun a => (f a).toCross L := by
  show (p.bind f).toCross L = (p.toCross L).bind _
  induction p with
  | done a => rfl
  | op o h k ih => simp only [Program.bind, toCross, ih]

end Program

/-! ## Driving a step of the sum -/

namespace Step

variable {σ : Sig.{u}} [Sig.Wire σ] {L : LocalSig.{v}} {α : Type}

/-- **Drive a step whose local operations the module answers**: a crossing
operation's bytes go to `host` and its reply is decoded (a fault if it does
not decode); a local operation is answered by `here`. -/
def interpLocal {m : Type → Type w} [Monad m] (host : ByteArray → m ByteArray)
    (here : (l : L.Op) → m (L.Ret l)) : Step (σ.withLocal L) α → ExceptT Fault m α
  | .done a => pure a
  | .ask (.cross o) k => do
      let r ← ExceptT.mk (answerOf o <$> host (encodeOp o))
      interpLocal host here (k r)
  | .ask (.here l) k => do
      let r ← ExceptT.lift (here l)
      interpLocal host here (k r)

/-- **Unconditionally**: the drive is `Step.interp` with the handler "send,
decode, fault" on the crossing half and `here` on the local half. -/
theorem interpLocal_eq {m : Type → Type w} [Monad m] (host : ByteArray → m ByteArray)
    (here : (l : L.Op) → m (L.Ret l)) (s : Step (σ.withLocal L) α) :
    s.interpLocal host here
      = s.interp (Sig.LocalOp.handle (fun o => ExceptT.mk (answerOf o <$> host (encodeOp o)))
          (fun l => ExceptT.lift (here l))) := by
  induction s with
  | done a => rfl
  | ask o k ih =>
    cases o with
    | cross o => simp only [interpLocal, interp, Sig.LocalOp.handle, ih]
    | here l => simp only [interpLocal, interp, Sig.LocalOp.handle, ih]

/-- **At a host that serves `handle`**, the drive is `interp` of the two
handlers together, never a fault. -/
theorem interpLocal_of_serves {m : Type → Type w} [Monad m] [LawfulMonad m]
    {host : ByteArray → m ByteArray} {handle : (o : σ.Op) → m (σ.Ret o)}
    (h : Serves host handle) (here : (l : L.Op) → m (L.Ret l)) (s : Step (σ.withLocal L) α) :
    s.interpLocal host here = ExceptT.lift (s.interp (Sig.LocalOp.handle handle here)) := by
  rw [interpLocal_eq, ← interp_lift]
  congr 1
  funext o
  cases o with
  | cross o => simp only [Sig.LocalOp.handle]; rw [h o]; rfl
  | here l => rfl

end Step

namespace Program

variable {σ : Sig.{u}} [Sig.Wire σ] {L : LocalSig.{v}} {ε : Footprint (σ.withLocal L).Kind} {α : Type}

/-- **A program of the sum, driven across a host that serves `handle` with
local operations answered by `here`, computes `Program.interp`** of the two —
so every theorem about the program holds of what the module does. -/
theorem interpLocal_toStep {m : Type → Type w} [Monad m] [LawfulMonad m]
    {host : ByteArray → m ByteArray} {handle : (o : σ.Op) → m (σ.Ret o)}
    (h : Step.Serves host handle) (here : (l : L.Op) → m (L.Ret l))
    (p : Program (σ.withLocal L) ε α) :
    p.toStep.interpLocal host here = ExceptT.lift (p.interp (Sig.LocalOp.handle handle here)) := by
  rw [Step.interpLocal_of_serves h, interp_toStep]

end Program

/-! ## The erasure a slot holds -/

/-- **A request in flight, erased to `Type 0`**: finished, or waiting on a
crossing operation's bytes (`op`) with what to do with the answer's — decode
it, settle every local operation up to the next crossing one, and yield the
next `Pending` or the fault. `feed`'s codomain is `BaseIO (Except Fault
(Pending α))`, spelled out (module docstring: the kernel's positivity check
does not unfold `BaseIO`). -/
inductive Pending (α : Type) : Type where
  | done (a : α)
  | ask (op : ByteArray)
      (feed : ByteArray → Void IO.RealWorld → ST.Out IO.RealWorld (Except Fault (Pending α)))

namespace Pending

variable {α : Type}

/-- **Resume with the host's answer bytes**: a finished request stays as it
is (the host's obligation is not to feed one). -/
def feed : Pending α → ByteArray → BaseIO (Except Fault (Pending α))
  | .done a, _ => pure (.ok (.done a))
  | .ask _ f, b => f b

/-- The bytes the host is asked for, or `none` when finished. -/
def request : Pending α → Option ByteArray
  | .done _ => none
  | .ask op _ => some op

end Pending

namespace Step

variable {σ : Sig.{u}} [Sig.Wire σ] {L : LocalSig.{v}} {α : Type}

/-- **Erase a step to what a slot holds**: settle local operations with
`settle` until the next crossing one, which becomes an `ask` of its bytes; its
answer is decoded, then the same again. Structural: every recursive call is
on `k r`. -/
def toPending (settle : (l : L.Op) → BaseIO (L.Ret l)) :
    Step (σ.withLocal L) α → BaseIO (Except Fault (Pending α))
  | .done a => pure (.ok (.done a))
  | .ask (.cross o) k => pure (.ok (.ask (encodeOp o) fun b =>
      (match answerOf o b with
        | .ok r => toPending settle (k r)
        | .error f => pure (.error f) : BaseIO (Except Fault (Pending α)))))
  | .ask (.here l) k => do
      let r ← settle l
      toPending settle (k r)

/-- A finished step is finished. -/
theorem toPending_done (settle : (l : L.Op) → BaseIO (L.Ret l)) (a : α) :
    (Step.done a : Step (σ.withLocal L) α).toPending settle = pure (.ok (.done a)) := (rfl)

/-- **A crossing operation is always asked of the host**, as its bytes — never
answered inside the module (`Boundary.faithful`'s property, for the crossing
half) — and its answer is decoded before anything else runs. -/
theorem toPending_cross (settle : (l : L.Op) → BaseIO (L.Ret l)) (o : σ.Op)
    (k : σ.Ret o → Step (σ.withLocal L) α) :
    (Step.ask (.cross o) k : Step (σ.withLocal L) α).toPending settle
      = pure (.ok (.ask (encodeOp o) fun b =>
          (match answerOf o b with
            | .ok r => (k r).toPending settle
            | .error f => pure (.error f) : BaseIO (Except Fault (Pending α))))) := by
  rw [toPending]; rfl

/-- **A local operation is settled by the module**, then the rest erased. -/
theorem toPending_here (settle : (l : L.Op) → BaseIO (L.Ret l)) (l : L.Op)
    (k : L.Ret l → Step (σ.withLocal L) α) :
    (Step.ask (.here l) k : Step (σ.withLocal L) α).toPending settle
      = (do let r ← settle l; (k r).toPending settle) := by
  rw [toPending]

/-- **An answer that does not decode is a fault**, carrying the operation's
bytes and the answer's, never a value. -/
theorem toPending_fault (settle : (l : L.Op) → BaseIO (L.Ret l)) (o : σ.Op)
    (k : σ.Ret o → Step (σ.withLocal L) α) (b : ByteArray) (hbad : (Sig.Wire.ret o).decode b = none) :
    (Pending.ask (encodeOp o) fun b =>
      (match answerOf o b with
        | .ok r => (k r).toPending settle
        | .error f => pure (.error f) : BaseIO (Except Fault (Pending α)))).feed b
      = pure (.error ⟨encodeOp o, b⟩) := by
  simp only [Pending.feed, answerOf, hbad]

end Step

/-! ## The table of a module with local operations -/

/-- **What a slot holds**: the erasure, settled (`ready`) — its next crossing
operation or its result, or the fault — or the `BaseIO` that settles it
(`settling`), which runs when the host next asks what the slot is waiting
for. Feeding a slot therefore stays a pure function of the bytes, as in
`Effects.Slots`; only the settling runs `BaseIO`. -/
inductive Stage (α : Type) : Type where
  | ready (r : Except Fault (Pending α))
  | settling (go : BaseIO (Except Fault (Pending α)))

namespace Slots

variable {α : Type}

/-- **Start a request** in a fresh slot: its erasure, to be settled. -/
def startL (t : Slots (Stage α)) (go : BaseIO (Except Fault (Pending α))) : Handle × Slots (Stage α) :=
  t.alloc (.settling go)

/-- **Start a request that is already finished** (a refusal decided before
any program runs): stored settled, so what it holds is a value a theorem can
read, not a `BaseIO` to run. -/
def startDone (t : Slots (Stage α)) (a : α) : Handle × Slots (Stage α) :=
  t.alloc (.ready (.ok (.done a)))

/-- `startDone` is an allocation of the settled, finished stage — its
equation, cited now that the body is hidden. -/
theorem startDone_eq (t : Slots (Stage α)) (a : α) :
    t.startDone a = t.alloc (.ready (.ok (.done a))) := (rfl)

/-- Feed answer bytes to a slot: a settled `ask` is fed; a faulted, finished
or still-settling one is left as it is (the host's obligation is to ask what
a slot waits for before answering it). -/
def feedStage (b : ByteArray) : Stage α → Stage α
  | .ready (.ok p) => .settling (p.feed b)
  | s => s

/-- **Resume slot `h`** with the host's answer bytes. Pure. -/
def resumeL (t : Slots (Stage α)) (h : Handle) (b : ByteArray) : Slots (Stage α) :=
  t.modify h (feedStage b)

/-- **Resuming slot `i` never affects slot `j`.** -/
theorem get_resumeL_ne (t : Slots (Stage α)) {h h' : Handle} (b : ByteArray) (hne : h' ≠ h) :
    (t.resumeL h b).get h' = t.get h' :=
  get_modify_ne t _ hne

/-- **Any interleaving of answers** leaves each slot where its own answers, in
order, leave it. -/
theorem get_resumesL (t : Slots (Stage α)) (sched : List (Handle × ByteArray)) (h : Handle) :
    (runSchedule feedStage t sched).get h
      = (t.get h).map fun s => (forHandle sched h).foldl (fun s b => feedStage b s) s :=
  get_runSchedule feedStage t sched h

/-- **Store a settled result at slot `h`**, and nowhere else. -/
def settled (t : Slots (Stage α)) (h : Handle) (r : Except Fault (Pending α)) : Slots (Stage α) :=
  t.modify h fun _ => .ready r

theorem get_settled_ne (t : Slots (Stage α)) {h h' : Handle} (r : Except Fault (Pending α))
    (hne : h' ≠ h) : (t.settled h r).get h' = t.get h' :=
  get_modify_ne t _ hne

/-- **What slot `h` is waiting for, settling it first if it must**: its local
operations run (`BaseIO`), the result is stored at `h` alone (`settled`), and
returned; `none` for a freed or never-issued handle. -/
def settle (t : Slots (Stage α)) (h : Handle) :
    BaseIO (Option (Except Fault (Pending α)) × Slots (Stage α)) :=
  match t.get h with
  | none => pure (none, t)
  | some (.ready r) => pure (some r, t)
  | some (.settling go) => do
    let r ← go
    pure (some r, t.settled h r)

end Slots

end Effects
