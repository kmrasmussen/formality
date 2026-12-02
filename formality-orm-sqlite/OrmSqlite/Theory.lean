-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmSqlite.Theory — the real decoder IS the plan-driven decoder.

The one theorem of formality-orm's `Orm.Theory` that mentions a leansqlite
`Stmt`, moved here with its statement so the core links no C. The
plan, its projections and every theorem about them stay in the core
(`Orm.ReadPlan`, `Orm.Theory`); this file ties that plan to the decoder
(`OrmSqlite.Decode.readRowFrom`) that actually runs.

Everything the core proves about `readPlan` — that it names exactly the SELECT's
columns, in order, and no others (`decoder_agreement`, `decoder_agreement_spec`)
— is a statement about the real decoder only through `readRowFrom_eq_planned`.
-/
public import OrmSqlite.Decode
public import Orm.Theory
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `OrmSqlite.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

/-- Bind congruence up to `HEq`. Needed because the two decoders' result types
are equal only propositionally (via `planColumns_readPlan`), not definitionally,
so the ordinary `congr` lemmas do not apply. -/
private theorem heq_bind_congr {a1 a2 : Type} {b1 b2 : Type}
    (m : IO a1) (m' : IO a2) (f : a1 -> IO b1) (f' : a2 -> IO b2)
    (ha : a1 = a2) (hb : b1 = b2) (hm : HEq m m')
    (hf : forall (x : a1) (y : a2), HEq x y -> HEq (f x) (f' y)) :
    HEq (m >>= f) (m' >>= f') := by
  subst ha; subst hb
  have hmm : m = m' := eq_of_heq hm
  have hff : f = f' := funext (fun x => eq_of_heq (hf x x HEq.rfl))
  rw [hmm, hff]

/--
**The real decoder IS the plan-driven decoder.**

`readRowFrom stmt i cs` and `decodeByPlan stmt (readPlan i cs)` are the same
function. This is what licenses reasoning about `readPlan` as if it were the
decoder: it is not a parallel description that could drift, it is the same
computation.

`HEq` rather than `Eq` because the result types are `IO (RowType cs)` and
`IO (RowType (planColumns (readPlan i cs)))`, equal by `planColumns_readPlan`
but not definitionally so for a variable `cs`.
-/
theorem readRowFrom_eq_planned (stmt : SQLite.Stmt) (i : Int32) (cs : List Column) :
    HEq (readRowFrom stmt i cs) (decodeByPlan stmt (readPlan i cs)) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
      match cs with
      | [] => rfl
      | c2 :: rest =>
          have hcols : planColumns (readPlan (i+1) (c2 :: rest)) = c2 :: rest :=
            planColumns_readPlan (i+1) (c2 :: rest)
          simp only [readPlan] at hcols
          have htail : RowType (List.map (fun x => x.snd) ((i+1, c2) :: readPlan (i+1+1) rest))
                     = RowType (c2 :: rest) := by
            simp only [planColumns] at hcols
            rw [hcols]
          simp only [readRowFrom, decodeByPlan, readPlan]
          refine heq_bind_congr _ _ _ _ rfl ?_ HEq.rfl ?_
          · exact congrArg (fun T => c.asType × T) htail.symm
          · intro x y hxy
            cases eq_of_heq hxy
            refine heq_bind_congr _ _ _ _ ?_ ?_ ?_ ?_
            · exact htail.symm
            · exact congrArg (fun T => c.asType × T) htail.symm
            · exact (ih (i+1))
            · intro u v huv
              revert huv u v
              simp only [planColumns]
              rw [htail]
              intro u v huv
              cases eq_of_heq huv
              rfl

end Orm
