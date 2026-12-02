-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Registry
public import Effects.Boundary
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Registry
import all Effects.Boundary

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `get`, `Natives`, `byPosition`, `flagPrimitive`, `flagWire`, `flagCatalog`, `DeclOp.kind`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Declared` — a registered primitive's pure half, so it can cross a boundary

A primitive another package declares is an
operation: `Effects.Registration P` is `P` together with its live interpreter,
and `Sig.extend σ` adds `.registered P r o` to any signature. That operation
**holds** `r`, and `r` holds `IO` — so a program that performs it carries its
native interpreter inside it. That is what a native host wants and exactly what
a Worker module cannot have: the module has no `IO` to run, and its operations
must leave it as bytes.

This module separates the two halves, as the design called for:

* **`Primitive.Wire P`** — the pure half: the primitive's NAME on the wire and
  codecs for its operations and answers. No `IO`. Public data, like
  `Primitive` itself.
* **`Catalog`** — the primitives a host offers, each with its wire, names
  distinct (a field, discharged by `decide`). A Worker host's table of
  primitives is a catalog; the name is how its JavaScript finds the
  implementation.
* **`Sig.declare σ C`** — `σ` extended by the catalog's primitives. Its
  operations hold a catalog INDEX and the primitive's operation — data only —
  so it gets a wire (`instance : Sig.Wire (σ.declare C)`) from `σ`'s and the
  entries', and a program over it crosses the boundary like any other.
  Its kinds are `Sig.extend`'s (`Sig.ExtKind`), so a footprint means the same
  thing over both.
* **`Catalog.Natives C`** — the native half: one `Registration` per entry.
  Binding it turns a declared program into a `Sig.extend` program
  (`Program.toExtend`), which `interp_toExtend` says the existing native
  interpreter runs unchanged, and `run_toExtend` says no theorem about it
  depends on WHICH natives were bound: the model of a registered operation
  (`Model.extend`) is `Outside.answer`, never the interpreter. So
  `Program.safe_invisible_registered` holds of a declared program on either
  host.

Nothing here changes `Registration` or `Sig.extend`; a web framework's
registered-operation constructor keeps working. Whether `Sig.extend` should in
time be REPLACED by `declare` (so that a native program is also a declared one,
and there is one registration path, not two) is an open design question.
-/

namespace Effects

universe u v

/-- **The pure half of a registration**: how a primitive's operations and
answers cross a host boundary, and the name a host knows it by. -/
structure Primitive.Wire (P : Primitive) where
  /-- The name on the wire. Distinct within a catalog. -/
  name : String
  op : Codec P.Op
  ret : (o : P.Op) → Codec (P.Ret o)

/-- **A declared primitive**: a primitive and its wire. No `IO`. -/
structure Declaration where
  P : Primitive
  wire : P.Wire

/-- **The primitives a host offers**, by name, names distinct. -/
structure Catalog where
  entries : List Declaration
  distinct : (entries.map (·.wire.name)).Nodup

namespace Catalog

variable (C : Catalog)

/-- How many primitives. -/
abbrev size : Nat := C.entries.length

/-- The `i`-th. A `def`, not an `abbrev`, so that statements about `C.get i`
keep their shape under `simp`. -/
@[expose] def get (i : Fin C.size) : Declaration := C.entries.get i

/-- The index of the primitive named `n`. -/
def find? (n : String) : Option (Fin C.size) :=
  (List.finRange C.size).find? fun i => (C.get i).wire.name == n

theorem name_of_find? {n : String} {i : Fin C.size} (h : C.find? n = some i) :
    (C.get i).wire.name = n := by
  have := List.find?_some h
  simpa using this

theorem find?_name (i : Fin C.size) : C.find? (C.get i).wire.name = some i := by
  cases h : C.find? (C.get i).wire.name with
  | none =>
    have := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp at this
  | some j =>
    have hj := C.name_of_find? h
    congr 1
    have hnd := C.distinct
    have : (C.entries.map (·.wire.name))[j.val]'(by simp) = (C.entries.map (·.wire.name))[i.val]'(by simp) := by
      simpa [Catalog.get] using hj
    exact Fin.ext (hnd.eq_of_getElem_eq _ _ this)

/-- **The native half**: a live interpreter for every declared primitive. -/
@[expose] def Natives : Type := (i : Fin C.size) → Registration (C.get i).P

/-! ### Carrying an operation to the entry of its name

A host's operation that holds a `Declaration` `d` (not an index into the
host's catalog: a framework's signature is fixed, a catalog is per app) is
performed by the catalog entry NAMED like `d` — obligation 2 of the boundary,
"dispatch by the catalog name, never by position", on the Lean side too.
Lean cannot decide that two `Primitive`s are the same type, so the operation
is carried to the entry through the two WIRES: encoded by `d`'s codec,
decoded by the entry's. When the entry IS `d` the trip is the identity
(`transport_get`, `answerBack_get`); when it is another declaration that
reuses the name, the bytes either decode as that one's operation — the same
assumption a JavaScript driver dispatching by name makes, and no weaker — or
the host refuses. Never a value of the wrong type. -/

/-- `d`'s operation, as an operation of the entry named `d.wire.name`: `none`
if there is none, or if the bytes do not decode as its operation. -/
def transport (d : Declaration) (o : d.P.Op) : Option ((i : Fin C.size) × (C.get i).P.Op) :=
  match C.find? d.wire.name with
  | none => none
  | some i => ((C.get i).wire.op.decode (d.wire.op.encode o)).map (⟨i, ·⟩)

/-- The entry's answer, as `d`'s: `none` if its bytes do not decode as one. -/
def answerBack (d : Declaration) (o : d.P.Op) (i : Fin C.size) (o' : (C.get i).P.Op)
    (r : (C.get i).P.Ret o') : Option (d.P.Ret o) :=
  (d.wire.ret o).decode (((C.get i).wire.ret o').encode r)

/-- **An entry's own operation reaches that entry, unchanged** (for an
operation whose encoding fits CBOR's lengths: `Codec.Fits`). -/
theorem transport_get (i : Fin C.size) (o : (C.get i).P.Op) (h : (C.get i).wire.op.Fits o) :
    C.transport (C.get i) o = some ⟨i, o⟩ := by
  simp only [transport, C.find?_name i, Codec.decode_encode _ _ h, Option.map_some]

/-- **…and its answer comes back unchanged.** -/
theorem answerBack_get (i : Fin C.size) (o : (C.get i).P.Op) (r : (C.get i).P.Ret o)
    (h : ((C.get i).wire.ret o).Fits r) : C.answerBack (C.get i) o i o r = some r := by
  simp only [answerBack, Codec.decode_encode _ _ h]

/-- **No name, no operation**: a declaration the catalog does not name is
refused, whatever its operation. -/
theorem transport_unnamed (d : Declaration) (o : d.P.Op) (h : C.find? d.wire.name = none) :
    C.transport d o = none := by
  simp only [transport, h]

end Catalog

/-! ### The teeth: by name, never by position -/

/-- How a host carries a declared operation to one of its catalog's entries. -/
abbrev Transporter := (C : Catalog) → (d : Declaration) → d.P.Op → Option ((i : Fin C.size) × (C.get i).P.Op)

/-- **The plausible wrong host: dispatch by position** — the operation goes to
the catalog's first entry if its bytes decode there. Exactly what obligation 2
forbids ("by the catalog NAME, never by position"): two primitives whose
operations share a wire shape (both a flag, both a URL) would be confused
silently. Exposed: it is a `Spec`'s counter, and a counter's body is the
mistake being refuted — a Worker host's `declaredSpec` computes where it sends
an operation, which is why the body stays exposed. -/
@[expose] def byPosition : Transporter := fun C d o =>
  if h : 0 < C.size then ((C.get ⟨0, h⟩).wire.op.decode (d.wire.op.encode o)).map (⟨⟨0, h⟩, ·⟩)
  else none

/-- Two primitives with the same wire shape (a flag in, a number out), named
apart: what `byPosition` confuses. -/
@[expose] def flagPrimitive : Primitive where
  Op := Bool
  Ret _ := Nat
  kind _ := ⟨.net, .mutate⟩
  inert _ := False
  admissible _ h := absurd rfl h
  nonempty _ := ⟨0⟩

@[expose] def flagWire (name : String) : Primitive.Wire flagPrimitive where
  name := name
  op := Codec.bool
  ret _ := Codec.nat

/-- The catalog `[a, b]`, both flags. -/
@[expose] def flagCatalog : Catalog where
  entries := [⟨flagPrimitive, flagWire "a"⟩, ⟨flagPrimitive, flagWire "b"⟩]
  distinct := by decide

/-- **What dispatch by position does with entry `b`'s operation**: entry `b`'s
bytes decode at entry `a` (one wire shape), so it lands there. Through the
codec's round trip (`Codec.decode_encode`), not by running the CBOR codec,
whose body formality-rfc8949 does not export. -/
theorem byPosition_flagCatalog :
    byPosition flagCatalog (flagCatalog.get ⟨1, by decide⟩) true = some ⟨⟨0, by decide⟩, true⟩ := by
  have h0 : 0 < flagCatalog.size := by decide
  simp only [byPosition, h0, dite_true]
  exact congrArg (Option.map _) (Codec.decode_encode Codec.bool true (Codec.bool_total true))

/-- **`Formality.Spec`: a host carries every entry's operation to THAT entry.**
The real transport (`Catalog.transport`, by name) does, for every catalog,
entry and operation that fits (`transport_get`); the counter, dispatch by
position, sends entry `b`'s operation to entry `a`. -/
def transportSpec : Formality.Spec Transporter where
  prop T := ∀ (C : Catalog) (i : Fin C.size) (o : (C.get i).P.Op), (C.get i).wire.op.Fits o →
    T C (C.get i) o = some ⟨i, o⟩
  impl := Catalog.transport
  satisfies C i o h := C.transport_get i o h
  counter := byPosition
  rejects h := by
    have := h flagCatalog ⟨1, by decide⟩ true rfl
    rw [byPosition_flagCatalog] at this
    have hfst := congrArg (Option.map (fun x => x.1.val)) this
    exact absurd hfst (by decide)

/-! ## A native host's catalog: declared primitives with their natives bound

**Decision (2026-11-12): declare everywhere.** The design asked "one
registration path, or two?". A framework operation holds a
`Declaration` — data only — on EVERY host, and each host performs it by the
NAME in its own catalog: the Worker through its driver, the native host
through a `Bound` (below), whose natives are `Registration`s — still the one
mint where `IO` enters, pinned by `#uses`. `Sig.extend`, whose operation
HOLDS a `Registration`, is the native-only special case, kept until its last
caller moves (`interp_toExtend` keeps the two in agreement meanwhile). -/

/-- **A catalog with every entry's live interpreter**: what a native host
offers for declared operations. -/
structure Bound where
  catalog : Catalog
  natives : catalog.Natives

namespace Bound

/-- A host that offers no declared primitive. -/
def none : Bound := ⟨⟨[], List.nodup_nil⟩, fun i => i.elim0⟩

/-- Why a native host refused a declared operation: a refusal, never a value
of the wrong type. -/
inductive Refusal where
  /-- No entry of the host's catalog has the declaration's name. -/
  | unbound (name : String)
  /-- The operation's bytes do not decode as the entry's operation. -/
  | opMismatch (name : String)
  /-- The entry's answer does not decode as the declaration's answer. -/
  | answerMismatch (name : String)

def Refusal.toString : Refusal → String
  | .unbound n => s!"declared primitive {n}: this host binds no primitive of that name"
  | .opMismatch n => s!"declared primitive {n}: the operation does not decode as the bound primitive's"
  | .answerMismatch n =>
    s!"declared primitive {n}: the bound primitive's answer does not decode as the declared one's"

/-- **Perform a declared operation on the native host**: carried to the entry
of its name (`Catalog.transport`), run by that entry's registration, its
answer carried back (`Catalog.answerBack`). -/
def perform (b : Bound) (d : Declaration) (o : d.P.Op) :
    IO (Except Refusal (d.P.Ret o)) :=
  match b.catalog.transport d o with
  | Option.none =>
    pure (.error (if (b.catalog.find? d.wire.name).isSome then .opMismatch d.wire.name else .unbound d.wire.name))
  | some ⟨i, o'⟩ => do
    let r ← (b.natives i).run o'
    match b.catalog.answerBack d o i o' r with
    | some x => pure (.ok x)
    | Option.none => pure (.error (.answerMismatch d.wire.name))

end Bound

/-! ## A signature extended by a catalog -/

namespace Sig

/-- An operation of `σ`, or of a declared primitive (by catalog index). -/
inductive DeclOp (σ : Sig.{u}) (C : Catalog) : Type u where
  | base (o : σ.Op)
  | prim (i : Fin C.size) (o : (C.get i).P.Op)

/-- What a declared operation returns. -/
abbrev DeclOp.Ret {σ : Sig.{u}} {C : Catalog} : DeclOp σ C → Type
  | .base o => σ.Ret o
  | .prim i o => (C.get i).P.Ret o

/-- A declared operation's kind: `Sig.extend`'s kinds. -/
@[expose] def DeclOp.kind {σ : Sig.{u}} {C : Catalog} : DeclOp σ C → ExtKind σ.Kind
  | .base o => .base (σ.kind o)
  | .prim i o => .registered ((C.get i).P.kind o)

/-- **`σ`, extended by the primitives of `C`.** In `σ`'s universe: nothing in
an operation is a `Primitive` or a `Registration`, only an index. -/
abbrev declare (σ : Sig.{u}) (C : Catalog) : Sig.{u} where
  Op := DeclOp σ C
  Ret := DeclOp.Ret
  Kind := ExtKind σ.Kind
  kind := DeclOp.kind
  kinds := σ.extend.kinds
  mem_kinds := σ.extend.mem_kinds

end Sig

/-! ## The wire of a declared signature -/

namespace Declared

variable {σ : Sig.{u}} {C : Catalog}

/-- `[0, op]` for an operation of `σ`; `[1, name, op]` for a declared one. -/
def opEnc (cb : Codec σ.Op) : Sig.DeclOp σ C → Rfc8949.Value
  | .base o => .array [.uint 0, cb.enc o]
  | .prim i o => .array [.uint 1, Codec.string.enc (C.get i).wire.name, (C.get i).wire.op.enc o]

def opDec (cb : Codec σ.Op) : Rfc8949.Value → Option (Sig.DeclOp σ C)
  | .array [.uint t, x] => if t = 0 then (cb.dec x).map .base else none
  | .array [.uint t, n, x] =>
    if t = 1 then
      match Codec.string.dec n with
      | some name =>
        match C.find? name with
        | some i => ((C.get i).wire.op.dec x).map (.prim i)
        | none => none
      | none => none
    else none
  | _ => none

/-- The codec of a declared signature's operations. -/
def opCodec (cb : Codec σ.Op) : Codec (Sig.DeclOp σ C) where
  enc := opEnc cb
  dec := opDec cb
  nesting := max cb.nesting (Codec.maxOf C.size fun i => (C.get i).wire.op.nesting) + 1
  dec_enc o := by
    cases o with
    | base o => simp [opEnc, opDec, cb.dec_enc]
    | prim i o =>
      simp only [opEnc, opDec, ite_true, Codec.string.dec_enc, C.find?_name,
        (C.get i).wire.op.dec_enc, Option.map_some]
  enc_dec x o h := by
    match x, h with
    | .array [.uint t, y], h =>
      simp only [opDec] at h
      split at h
      · subst t
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        simp [opEnc, cb.enc_dec _ _ ha]
      · cases h
    | .array [.uint t, n, y], h =>
      simp only [opDec] at h
      split at h
      · subst t
        split at h
        · rename_i name hn
          split at h
          · rename_i i hi
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨a, ha, rfl⟩ := h
            simp only [opEnc, C.name_of_find? hi, Codec.string.enc_dec _ _ hn,
              (C.get i).wire.op.enc_dec _ _ ha]
          · cases h
        · cases h
      · cases h
  plain o := by
    cases o with
    | base o =>
      exact Codec.plain_array (by simp [cb.plain]; exact Rfc8949.toDet_value_scalar _ rfl)
    | prim i o =>
      exact Codec.plain_array (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Rfc8949.toDet_value_scalar _ rfl, Codec.string.plain _, (C.get i).wire.op.plain _⟩)
  distinct o := by
    cases o with
    | base o => exact Codec.distinct_array (by simp [cb.distinct]; rfl)
    | prim i o =>
      exact Codec.distinct_array (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rfl, Codec.string.distinct _, (C.get i).wire.op.distinct _⟩)
  nesting_le o := by
    cases o with
    | base o =>
      exact Codec.depth_array (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by rw [Rfc8949.depth_toDet_scalar rfl]; exact Nat.zero_le _,
          Nat.le_trans (cb.nesting_le _) (Nat.le_max_left _ _)⟩)
    | prim i o =>
      exact Codec.depth_array (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by rw [Rfc8949.depth_toDet_scalar rfl]; exact Nat.zero_le _, Nat.le_trans (Codec.string.nesting_le _) (Nat.zero_le _), ?_⟩
        exact Nat.le_trans ((C.get i).wire.op.nesting_le _)
          (Nat.le_trans (Codec.le_maxOf C.size (fun i => (C.get i).wire.op.nesting) i)
            (Nat.le_max_right _ _)))
  normal o := by
    cases o with
    | base o =>
      exact Effects.normBig_array_of (by simp [cb.normal]; exact Effects.normBig_scalar rfl)
    | prim i o =>
      exact Effects.normBig_array_of (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Effects.normBig_scalar rfl, Codec.string.normal _, (C.get i).wire.op.normal _⟩)

/-- **A declared signature crosses** when its base does: its operations by
`opCodec`, each answer by `σ`'s codec or the declaring entry's. -/
instance instWire [Sig.Wire σ] : Sig.Wire (σ.declare C) where
  op := opCodec (Sig.Wire.op (σ := σ))
  ret
    | .base o => Sig.Wire.ret o
    | .prim i o => (C.get i).wire.ret o

end Declared

/-! ## Binding the natives: a declared program on the native host -/

namespace Sig.DeclOp

variable {σ : Sig.{u}} {C : Catalog}

/-- The operation, with its primitive's native interpreter bound. -/
def toExt (n : C.Natives) : DeclOp σ C → ExtOp σ
  | .base o => .base o
  | .prim i o => .registered (C.get i).P (n i) o

theorem kind_toExt (n : C.Natives) (o : DeclOp σ C) : (o.toExt n).kind = o.kind := by
  cases o <;> rfl

/-- A handler for `σ.extend`, read as one for `σ.declare C` with `n` bound. -/
def lift {m : Type → Type v} (n : C.Natives) (handle : (o : σ.extend.Op) → m (σ.extend.Ret o)) :
    (o : (σ.declare C).Op) → m ((σ.declare C).Ret o)
  | .base o => handle (.base o)
  | .prim i o => handle (.registered (C.get i).P (n i) o)

end Sig.DeclOp

namespace Program

variable {σ : Sig.{u}} {C : Catalog} {ε : Footprint (Sig.ExtKind σ.Kind)} {α : Type}

/-- **A declared program on the native host**: each declared operation becomes
the registered operation of its entry, with `n`'s interpreter. The footprint is
unchanged — the kinds are the same type. -/
def toExtend (n : C.Natives) : Program (σ.declare C) ε α → Program σ.extend ε α
  | .done a => .done a
  | .op (.base o) h k => .op (.base o) h fun r => toExtend n (k r)
  | .op (.prim i o) h k => .op (.registered (C.get i).P (n i) o) h fun r => toExtend n (k r)

/-- **The native interpreter runs a declared program unchanged**: interpreting
its native form is interpreting it with the natives bound. -/
theorem interp_toExtend {m : Type → Type v} [Monad m] (n : C.Natives)
    (handle : (o : σ.extend.Op) → m (σ.extend.Ret o)) (p : Program (σ.declare C) ε α) :
    (p.toExtend n).interp handle = p.interp (Sig.DeclOp.lift n handle) := by
  induction p with
  | done a => rfl
  | op o h k ih =>
    cases o with
    | base o => simp only [toExtend, interp, Sig.DeclOp.lift, ih]
    | prim i o => simp only [toExtend, interp, Sig.DeclOp.lift, ih]

/-- **No theorem about a declared program depends on which natives are bound**:
against any model, its native form computes the same with any two. So a
property proved once — `safe_invisible_registered`, a route's behaviour —
holds on the native host whichever registration is bound, and the Worker host,
which binds none, interprets the same operations. -/
theorem run_toExtend (n n' : C.Natives) (M : Model σ) (O : Outside) (p : Program (σ.declare C) ε α)
    (s : (M.extend O).State) :
    (p.toExtend n).run (M.extend O) s = (p.toExtend n').run (M.extend O) s := by
  induction p generalizing s with
  | done a => rfl
  | op o h k ih =>
    cases o with
    | base o => simp only [toExtend, run]; exact ih _ _
    | prim i o => simp only [toExtend, run, Model.extend]; exact ih _ _

end Program

/-! ## A base program inside a declared signature

A Worker host's signature is `σ.declare C` for the app's catalog `C`, but most
of what the host itself runs — a database transaction, the clock reading —
asks only for `σ`'s operations, and its theorems are stated over `σ`
(a Worker host's `Db`: `txn_storeOps`, `txn_model`). `toDeclared` carries
such a program into the declared signature, each operation `.base`, and the
theorems below say nothing else changes: it is interpreted as the base program
is, asks for the same operations, and is a monad morphism. So a theorem about
the base program is a theorem about the carried one, without a second proof. -/

namespace Program

variable {σ : Sig.{u}} {ε : Footprint σ.Kind} {α β : Type}

/-- **A base program, as a program of `σ.declare C`**: every operation
`.base`. Every kind is permitted in the target (`Sig.every`), as a host's
program is. -/
def toDeclared (C : Catalog) : Program σ ε α → Program (σ.declare C) (σ.declare C).every α
  | .done a => .done a
  | .op o _ k => .op (.base o) ((σ.declare C).mem_kinds _) fun r => toDeclared C (k r)

/-! `toDeclared`'s defining equations. -/

theorem toDeclared_done (C : Catalog) (a : α) :
    (Program.done a : Program σ ε α).toDeclared C = .done a := (rfl)

theorem toDeclared_op (C : Catalog) (o : σ.Op) (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).toDeclared C
      = .op (.base o) ((σ.declare C).mem_kinds _) fun r => (k r).toDeclared C := (rfl)

/-- **Interpreting the carried program is interpreting the base one**, at the
handler's `.base` half. -/
theorem interp_toDeclared {m : Type → Type v} [Monad m] (C : Catalog)
    (handle : (o : (σ.declare C).Op) → m ((σ.declare C).Ret o)) (p : Program σ ε α) :
    (p.toDeclared C).interp handle = p.interp (fun o => handle (.base o)) := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [toDeclared, interp, ih]

/-- **It asks for the base program's operations**, each as `.base`, in order. -/
theorem trace_toDeclared (C : Catalog) (answer : (o : (σ.declare C).Op) → (σ.declare C).Ret o)
    (p : Program σ ε α) :
    (p.toDeclared C).trace answer = (p.trace fun o => answer (.base o)).map .base := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [toDeclared, trace, ih, List.map_cons]

@[simp] theorem toDeclared_pure (C : Catalog) (a : α) :
    (pure a : Program σ ε α).toDeclared C = pure a := (rfl)

/-- **`toDeclared` is a monad morphism.** -/
theorem toDeclared_bind (C : Catalog) (p : Program σ ε α) (f : α → Program σ ε β) :
    (p >>= f).toDeclared C = p.toDeclared C >>= fun a => (f a).toDeclared C := by
  show (p.bind f).toDeclared C = (p.toDeclared C).bind _
  induction p with
  | done a => rfl
  | op o h k ih => simp only [Program.bind, toDeclared, ih]

end Program

end Effects
