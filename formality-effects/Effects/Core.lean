-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Cap
-- `EST.bind`/`EST.pure` are unfolded by the `LawfulMonad IO` proof below; their
-- bodies are not exposed to modules. Private: visible to this file only.
import all Init.System.ST
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Cap

public section

/-!
# `Effects.Core` — the indexed monad, and the one door into it

`Eff ε α` is a computation producing an `α` that may use **at most** the
capabilities in `ε`.

## The single design decision

`Eff` is a `structure` over `IO` with a **private constructor and a private
field**. That one choice is what separates this from a naming convention:

* `Eff.mk` is not in scope outside this module, so no other file can wrap an
  arbitrary `IO` action in a capability set of its own choosing;
* `Eff.act` is not in scope outside this module, so no other file can unwrap an
  `Eff` back to `IO` and re-wrap it more permissively;
* consequently the only way a downstream file obtains an `Eff` **in term
  notation** is by using a primitive from `Effects.Prim` — each of which is
  annotated with the capability set that this package assigns it.

**Corrected 2026-10-14: "private" is narrower than the bullets above made it
sound.** `by constructor; exact (io : IO Unit)` builds an `Eff [] Unit` from any
module in safe Lean, with no axioms — the constructor tactic does not consult
`private` — and `Eff.casesOn`/`ReadHandle.casesOn` are generated public, so a
private field is readable in plain term notation. Neither needs `unsafe`.
`EffectsExample/Escape.lean` runs both; `#audit_no_forging` catches both;
the build's audit checks the module-scoped form in every package
(`formality-core/Mints.lean`). Unwrapping an `Eff` grants nothing `Eff.runIO`
does not already; forging one is the attack.

Everything the discipline guarantees follows from that funnel, and everything it
*fails* to guarantee follows from the ways the funnel can be bypassed. Both are
enumerated in the package README's "The honest wall" and demonstrated as
running code in `EffectsExample/Escape.lean`. Read that file before believing
this one.

## Why `structure` rather than `def Eff ε α := IO α`

A plain `def` is transparent: `Eff [] Unit` would be *definitionally* `IO Unit`,
so `(x : IO Unit) : Eff [] Unit := x` would typecheck by unfolding, and the
whole discipline would evaporate. `structure` with a private constructor makes
the wrapper opaque to everyone but this module. Verified — see
`Example/Negative.lean` §1, which pins the exact error.
-/

namespace Effects

/--
A computation permitted to use at most the capabilities in `ε`.

Runtime representation is exactly the underlying `IO` action (a single-field
structure is erased by the compiler), so the discipline is **zero-cost at
runtime**: `Eff` exists only during elaboration.
-/
structure Eff (ε : CapSet) (α : Type) where
  private mk ::
  /-- The underlying action. Private: unwrapping is the forging attack. -/
  private act : IO α

namespace Eff

/-! ## Monad structure

`pure` demands no capabilities, so it inhabits `Eff ε α` for **every** `ε` —
which is what makes a pure value usable in any context without a coercion.

`bind` keeps both sides at the *same* `ε`. It deliberately does NOT compute a
union: doing so would make the effect set of a `do` block an inferred, growing
expression that the user never wrote and cannot read in an error message. See
The cost, which the design accepts: you write the union in the signature and
`weaken` the parts, which is one token per call and produces signatures a human
wrote.
-/

/-- The instance's body, as a `def` that is not exposed: an instance body is
always exported in a `module`, and this one applies the private constructor,
which an exported body may not. -/
@[instance_reducible] protected def monad : Monad (Eff ε) where
  pure a := ⟨Pure.pure a⟩
  bind x f := ⟨x.act >>= fun a => (f a).act⟩

instance : Monad (Eff ε) := Eff.monad

/-- Two `Eff`s are equal exactly when their underlying actions are. This is
    `structure` eta, stated here because the field is private and so downstream
    files cannot phrase it. -/
private theorem eq_of_act {x y : Eff ε α} (h : x.act = y.act) : x = y := by
  cases x; cases y; simp_all

/--
Lean 4.33 ships **no `LawfulMonad IO` instance** — verified by grep across the
toolchain source; the only nearby instance is `LawfulMonad (EStateM ε σ)`
(`Init/Control/Lawful/Instances.lean:520`). Since `IO = EIO IO.Error =
EStateM IO.Error IO.RealWorld` *definitionally*, that instance transfers by
`inferInstanceAs`... except it does **not**: `Monad (EIO ε)` is built from
compiler-generated `instMonadEIO._aux_N` auxiliaries which are not
`instance_reducible`, so the kernel rejects the transfer and even `rfl` fails on
goals that are *visibly* `EST.bind` equalities. `#print instMonadEIO._aux_13`
shows it is literally `EST.bind`; naming the auxiliaries in `simp only` is what
makes the proof go through. Cost: an afternoon. Written down so it is paid once.

Without this instance the `LawfulMonad (Eff ε)` proof below fails with a bare
"failed to synthesize `LawfulMonad IO`", which reads like a missing import.
-/
instance : LawfulMonad IO := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_ <;> intros <;> funext s <;>
    simp only [Functor.map, Bind.bind, Pure.pure,
               instMonadEIO._aux_1, instMonadEIO._aux_5, instMonadEIO._aux_13,
               EST.bind, EST.pure, Function.comp_def]
  · cases ‹IO _› s <;> rfl
  · cases ‹IO _› s <;> rfl

/-- The underlying action of a `bind` is the `IO` bind of the parts. `rfl`,
    but naming it is what lets `simp` rewrite under the private field. -/
private theorem act_bind (x : Eff ε α) (f : α → Eff ε β) :
    (x >>= f).act = x.act >>= fun a => (f a).act := rfl

/-- The underlying action of a `pure` is `IO`'s `pure`. -/
private theorem act_pure (a : α) : (Pure.pure a : Eff ε α).act = Pure.pure a := rfl

/-- The underlying action of a `map`. `Eff`'s `Functor` comes from the `Monad`
    default (`x >>= pure ∘ f`), so this is `rfl` too. -/
private theorem act_map (f : α → β) (x : Eff ε α) :
    (f <$> x).act = x.act >>= fun a => Pure.pure (f a) := rfl

/-- `Eff` is a lawful monad. Each law reduces to the corresponding `IO` law
    under the wrapper — `Eff` adds no structure of its own to get wrong, which
    is exactly why the effect index is *free* rather than something whose
    interaction with `bind` has to be re-verified. -/
instance : LawfulMonad (Eff ε) := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  case refine_1 => intros; apply eq_of_act; rw [act_map]; simp
  case refine_2 => intros; apply eq_of_act; rw [act_bind, act_pure, pure_bind]
  case refine_3 => intros; apply eq_of_act; rw [act_bind, act_bind, bind_assoc]; rfl

/-! ## Weakening — the subtyping rule

A computation needing fewer capabilities may run wherever more are permitted.
This is the *only* way `ε` ever changes, and it can only ever grow.
-/

/--
Use an `Eff s` computation where an `Eff t` is expected, given `Subsumes s t`.

The proof argument defaults to `by decide`, which discharges it silently for
every concrete capability set — so at a call site this is just `.weaken`.
-/
def weaken {s t : CapSet} (x : Eff s α) (_h : Subsumes s t := by decide) : Eff t α :=
  ⟨x.act⟩

@[inherit_doc weaken]
scoped notation:max x "↑" => Eff.weaken x

/-! ## Escape hatch, named honestly

There is exactly one way to get an arbitrary `IO` action into `Eff` from
outside this module, and it is spelled to be greppable.
-/

/--
**Wrap an arbitrary `IO` action, asserting it needs at most `ε`.**

This is the forging primitive, exported on purpose: a real system needs to bind
new primitives (a new C FFI call, a library function this package has not
classified). Making it *impossible* would mean the package must know every
primitive in advance, which is false, and would push users to a worse workaround
(the `unsafe`/`implemented_by` route in `Example/Escape.lean`, which is
undetectable by `#print axioms`).

So it is exported, and the guarantee is stated accordingly:

> **The discipline holds for a codebase in which every `Eff` value is built from
> `Effects.Prim` or from `unsafeAssume` calls whose classification has been
> audited.**

`Effects.Audit.checkNoUnsafeAssume` mechanises "audited" — it fails the build if
any declaration in a given module namespace calls this. Use it to make the
policy `Prim`-only for handler code while leaving the hatch open in a small,
reviewed bindings module. See `Example/Handler.lean` for the pattern.
-/
def unsafeAssume (ε : CapSet) (x : IO α) : Eff ε α := ⟨x⟩

/-! ## Resource types

Lean has no linear types, so resource safety is not enforced by the type system.
The device used here is the same one `Eff` itself uses: a wrapper
whose constructor is private, so the only way to obtain one is through a
primitive that has already made the capability decision.

`ReadHandle` is the worked example. `IO.FS.Handle.mk` takes a *runtime* `Mode`,
so its capability set cannot depend on it; `Prim.openRead` fixes the mode in
Lean and hands back a `ReadHandle`, which has no write operation. The type then
carries "this handle may not be written" for the rest of its life, which is a
guarantee `IO.FS.Handle` cannot express.
-/

/--
A filesystem handle known to have been opened read-only.

Private constructor: the only way to make one in term notation is
`openRead`, which is the only place the `.read` mode is chosen. A caller
holding a `ReadHandle` therefore knows that this module offers no write
operation for it.

What that does NOT mean (corrected 2026-10-14): the private `raw` field is
reachable through `ReadHandle.casesOn`, which Lean generates public — see
`EffectsExample.Escape.writeThroughReadHandle`. What stops a write through it
is then the OS, not the type: the descriptor was opened `O_RDONLY`, and the
test suite observes the write being refused. `#audit_no_forging` flags any
such unwrapping.
-/
structure ReadHandle where
  private mk ::
  private raw : IO.FS.Handle

namespace ReadHandle

/-- Open a handle for reading only. The mode is fixed **here, in Lean**, so this
    entry is honestly `[readsFS]`.

    Lives in `Effects.Core` rather than in `Effects.Prim` for a reason worth
    noting: `ReadHandle.mk` is private to this module, so even `Effects.Prim`
    cannot construct one. Privacy is per-module, and that is a real constraint
    on how the package is laid out — a resource type and its constructors must
    share a file. Discovered by trying the other arrangement and being told no,
    which is the discipline working. -/
def openRead (p : System.FilePath) : Eff [Cap.readsFS] ReadHandle :=
  ⟨ReadHandle.mk <$> IO.FS.Handle.mk p .read⟩

/-- Read up to `n` bytes. **Short reads are legal** — `Handle.read` returns UP
    TO n bytes, so a short read is not a failure. Callers must loop, or use
    `readToEnd`. -/
def read (h : ReadHandle) (n : USize) : Eff [Cap.readsFS] ByteArray :=
  ⟨h.raw.read n⟩

/-- Read to EOF, looping over short reads. -/
def readToEnd (h : ReadHandle) : Eff [Cap.readsFS] ByteArray :=
  ⟨h.raw.readBinToEnd⟩

end ReadHandle

/-! ## Discharge — running an `Eff`

Running is where capabilities are *supplied*. The design question
("who supplies the capabilities, and what stops a caller forging one?") has
a slightly surprising answer here, and it is worth stating plainly rather than
dressing up:

**Nothing is supplied at runtime. `Eff` carries no capability values.** The
capability set is a purely static index; `run` erases it. A `Grant` token would
be *ceremony*: since `Eff.act` is private, the only way to obtain an
`Eff [.net] α` in the first place is to have used a `net` primitive, which the
static index already records. Adding a runtime token would not make forging
harder — the forging routes are `unsafeAssume` and `unsafeCast`, and neither is
stopped by a value you have to pass.

What the `Grant` *does* buy is an **auditable place** where the decision is
written down, and the ability to say `run` is only callable where a grant is in
scope. That is a code-review affordance, not a security mechanism, and it is
labelled as one.
-/

/--
A grant: evidence that some caller decided this capability set may be exercised.

Constructed only by `Grant.root` (in `main`, where there is nothing above to
restrict) or by `Grant.restrict` (which can only ever *shrink*). Its constructor
is private for the same reason `Eff`'s is.

**This is a discipline aid, not an enforcement mechanism.** See the discussion
above `Grant`.
-/
structure Grant (ε : CapSet) where
  private mk ::

/-- The root grant. Callable anywhere — so its value is documentary. Name it in
    `main` and nowhere else; `Effects.Audit.checkGrantRootUses` will tell you
    where it actually appears. -/
def Grant.root (ε : CapSet) : Grant ε := ⟨⟩

/-- Narrow a grant. Can only shrink: the proof obligation runs the *other* way
    from `weaken`, which is the point. -/
def Grant.restrict {t : CapSet} (_g : Grant t) (s : CapSet)
    (_h : Subsumes s t := by decide) : Grant s := ⟨⟩

/--
Run an effectful computation, given a grant covering its capabilities.

`Subsumes ε δ` — the computation needs `ε`, the grant permits `δ`.
-/
def run {ε δ : CapSet} (_g : Grant δ) (x : Eff ε α) (_h : Subsumes ε δ := by decide) :
    IO α := x.act

/-- Run with the root grant. The one-liner for `main` and for tests. -/
def runIO (x : Eff ε α) : IO α := x.act

/-- Weakening is the identity on the underlying action — this is the theorem
    that makes `weaken` *safe*: it can only ever change the index, never the
    behaviour. Proved by `rfl` because that is literally the definition.

    Stated through `runIO`, the action's public projection: the field `act` is
    private, and a `module` may not name a private field in an exported
    statement. -/
theorem weaken_act {s t : CapSet} (x : Eff s α) (h : Subsumes s t) :
    (x.weaken h).runIO = x.runIO := (rfl)

/--
Discharge into any monad `IO` lifts into.

**This is the web integration point, and it is the reason the base monad is
`IO` rather than `ContextAsync`.** A web framework's handlers return
`ContextAsync (Except Err Out)`, not `IO (...)`; `ContextAsync` is
`ReaderT CancellationContext Async` (`Std/Async/ContextAsync.lean:28`), and it
carries `instance : MonadLift IO ContextAsync` (line 216). So an `Eff` built
over `IO` discharges into such a handler with one `liftM`, and
`formality-effects` does **not** have to depend on `Std.Async` or on the
framework.

Verified: `EffectsExample/SiteHandler.lean` type-checks a handler of that exact
`Deps → In → ContextAsync (Except Err Out)` shape whose body is an `Eff`.

The limitation this exposes, stated plainly: an `Eff` cannot itself *await*.
A handler that needs `Async` operations in the middle (not merely at the end)
cannot express them inside `Eff` as built here — it must either finish the `Eff`
part first, or `Eff` must be generalised over a base monad. That generalisation
is a real piece of work and is item 1 of the package README's gap list.
-/
def runIn {m : Type → Type} [MonadLift IO m] (x : Eff ε α) : m α :=
  liftM x.act

end Eff

end Effects
