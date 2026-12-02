-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.Row — `derive_row%`: a structure that a query row decodes into, CHECKED
against the schema.

THE PROBLEM. `RowType` produces right-nested tuples:

    SELECT id, author_id, body, created_at
      : Int64 × (Int64 × (String × Int64))

`fun (id, authorId, body, createdAt) => ...` is tolerable at four columns and
awful at seven, and — worse — `(a, b)` where `a` and `b` are both `Int64` will
happily accept them SWAPPED. The tuple has no field names, so the one class of
mistake the layer was built to prevent (two same-typed things drifting apart)
comes back in the consumer.

THE FIX, AND WHY IT IS NOT JUST A `deriving` HANDLER. The obvious alternative,
`deriving OfRow` on the structure, does not work, and the reason is
informative: a plain `deriving` handler is handed only the structure's name. It
has no way to know WHICH column list the row came from — a `Post` structure says
nothing about `posts`. So the handler would have to guess the schema, and a
guessed schema is precisely the second independent fact the whole layer exists
to eliminate.

So the schema is supplied explicitly, and checked:

    derive_row% Post from posts [id, author_id, body, created_at]

The elaborator evaluates BOTH the table value and the structure's field types at
elaboration time and requires them to agree:

  * as many fields as columns, in order (arity),
  * every named column exists in the table (reuses `findColumn`, so the error
    message is `col%`'s),
  * field `i`'s Lean type is DEFEQ to `columns[i].asType` — so a nullable column
    must land in an `Option` field, and a TEXT column in a `String`.

If the table gains, loses, renames or retypes a column, the generated
`Post.ofRow` stops compiling. That is the drift-as-compile-error property.

WHAT IT GENERATES

    def Post.rowColumns : List Orm.Column := [ ...the four literal columns... ]
    def Post.ofRow : Orm.RowType Post.rowColumns → Post
    def Post.selectAll {t} : Orm.Select posts   -- projection in field order

`ofRow`'s ARGUMENT type is `RowType` of the literal column list — not of an
opaque `s.columns` — so at a call site `Post.ofRow row` type-checks exactly when
`row` came from a SELECT projecting those columns in that order. Project a
different subset and it does not compile.
-/
public meta import Lean.Elab.Command
public meta import Orm.Table
public import Orm.Query -- shake: keep (derive_row% emits `Orm.Select`, `Orm.RowType`, `col%`; its users need them in scope)
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- This module's `Lean` imports are `meta` only, so its initializer does not
-- call `lean_initialize()`. `derive_row%` runs only at compile time. A `lake
-- shake --fix` pass added a run-time `import Lean.Exception` here once, which
-- linked libLean into every executable using the ORM. The check
-- below is the compiler's own rule, run on this module's environment
-- (formality-core/LeanFree.lean); a run-time `Lean*` import fails it here.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

open Lean Elab Command Term Meta

/-! ## Rendering a `Column` value back to syntax

The generated declarations must mention the columns LITERALLY, for the same
reducibility reason `col%` splices a literal `ColRef.mk`: a literal `Column`
lets `Column.asType` reduce during elaboration and typeclass synthesis, whereas
a stuck `findColumn` application does not. -/

/-- Syntax for a `SqlType` literal. -/
private meta def sqlTypeStx : SqlType → CoreM (TSyntax `term)
  | .int => `(Orm.SqlType.int)
  | .text => `(Orm.SqlType.text)
  | .float => `(Orm.SqlType.float)

/-- Syntax for a whole `Column` literal. -/
private meta def columnStx (c : Column) : CoreM (TSyntax `term) := do
  let ty ← sqlTypeStx c.type
  let nul ← if c.nullable then `(true) else `(false)
  let pk ← if c.primaryKey then `(true) else `(false)
  `(Orm.Column.mk $(Syntax.mkStrLit c.name) $ty $nul $pk)

/-- Syntax for a literal `List Column`. -/
private meta def columnListStx (cs : List Column) : CoreM (TSyntax `term) := do
  let items ← cs.toArray.mapM columnStx
  `([$items,*])

/-! ## Evaluating the table at elaboration time -/

open Lean Elab Term Meta in
private meta unsafe def evalTableExprRow (e : Expr) : TermElabM Orm.Table :=
  evalExpr Orm.Table (mkConst ``Orm.Table) e

open Lean Elab Term Meta in
@[implemented_by evalTableExprRow]
private meta opaque evalTableExprRow' (e : Expr) : TermElabM Orm.Table

/-! ## The schema/structure agreement check

This is the part that makes drift a compile error, so it is worth being explicit
about what "agree" means. For each position `i`:

  the structure's field `i` has Lean type `τᵢ`
  the schema's column `i` has Lean type `cᵢ.asType`

and we require `τᵢ =?= cᵢ.asType` by `isDefEq`. Using `isDefEq` rather than
syntactic equality is deliberate: `Column.asType` is a `match` on `c.nullable`,
so for a literal column it reduces to `Int64` / `Option String` / etc., and the
user's field is written as `Int64` / `Option String`. Definitional equality is
what relates them. -/

/-- Reduce an `Expr` to normal form for display. Used only to make error
messages readable. -/
private meta partial def reduceAll (e : Expr) : MetaM Expr := do
  let e ← whnf e
  match e with
  | .app f a => return .app (← reduceAll f) (← reduceAll a)
  | _ => return e

/-- The Lean type a column reads back as, as an `Expr`, built by elaborating the
literal column's `Column.asType`. -/
private meta def columnAsTypeExpr (c : Column) : TermElabM Expr := do
  let stx ← columnStx c
  let e ← elabTerm (← `(Orm.Column.asType $stx)) (some (mkSort Level.one))
  -- Fully reduce so ERROR MESSAGES read `Option String` rather than the
  -- unreduced `{ name := "display_name", ... }.asType`. `whnf` alone is not
  -- enough: it exposes the `Option` but leaves its ARGUMENT stuck, printing
  -- `Option { ... }.type.asType`. The check itself uses `isDefEq` and needs
  -- none of this; the operator reading the message does.
  reduceAll (← instantiateMVars e)

/--
`derive_row% S from tbl [c₁, c₂, ...]`

Generates `S.rowColumns`, `S.ofRow` and `S.selectAll` for structure `S`, after
checking that `S`'s fields match the named columns of `tbl` one-for-one.
-/
syntax (name := deriveRow)
  "derive_row% " ident " from " term:max " [" ident,* "]" : command

@[command_elab deriveRow]
meta def elabDeriveRow : CommandElab := fun stx => do
  match stx with
  | `(derive_row% $structId:ident from $tblStx:term [$colIds:ident,*]) => do
    let structName ← liftCoreM <| realizeGlobalConstNoOverload structId
    let env ← getEnv
    unless isStructure env structName do
      throwError "derive_row%: {structName} is not a structure"

    -- 1. Evaluate the table at elaboration time.
    let tbl ← liftTermElabM do
      let e ← elabTerm tblStx (some (mkConst ``Orm.Table))
      synthesizeSyntheticMVars
      evalTableExprRow' (← instantiateMVars e)

    -- 2. Resolve each named column against the table. Same lookup and the same
    --    error message as `col%`, so a typo reads identically wherever it is.
    let names := colIds.getElems.map (·.getId.toString)
    let mut cols : Array Column := #[]
    for n in names do
      match Orm.findColumn tbl.columns n with
      | none =>
          throwError "derive_row%: no column named {repr n} in table \
            {repr tbl.name}\navailable columns: {tbl.columns.map (·.name)}"
      | some c => cols := cols.push c

    -- 3. Check the structure's fields against those columns.
    let fieldNames := getStructureFieldsFlattened env structName
                        (includeSubobjectFields := false)
    let indVal ← liftCoreM <| getConstInfoInduct structName
    let ctorInfo ← liftCoreM <| getConstInfoCtor indVal.ctors[0]!

    if fieldNames.size != cols.size then
      throwError "derive_row%: {structName} has {fieldNames.size} field(s) but \
        the column list names {cols.size}\n\
        fields:  {fieldNames.map (·.toString)}\n\
        columns: {cols.toList.map (·.name)}"

    liftTermElabM do
      forallTelescopeReducing ctorInfo.type fun xs _ => do
        let numParams := indVal.numParams
        for i in [:fieldNames.size] do
          let fieldTy ← inferType xs[numParams + i]!
          let want ← columnAsTypeExpr cols[i]!
          unless ← isDefEq fieldTy want do
            throwError "derive_row%: field {fieldNames[i]!} of {structName} has type\n  \
              {← ppExpr fieldTy}\n\
              but column {repr cols[i]!.name} of table {repr tbl.name} reads back as\n  \
              {← ppExpr want}\n\
              (column is {repr cols[i]!.type}\
              {if cols[i]!.nullable then ", nullable" else ", NOT NULL"})"

    -- 4. Generate the declarations.
    --
    -- NAME MANGLING, a trap worth documenting. `structName` here is FULLY
    -- QUALIFIED (`Example.Feed.Post`), but `elabCommand` elaborates the
    -- generated `def` inside the CURRENT namespace and prepends it again — so a
    -- naive `mkIdent (structName ++ `ofRow)` inside `namespace Example.Feed`
    -- declares `Example.Feed.Example.Feed.Post.ofRow`. That name is
    -- unreachable from the source file, and the failure mode is confusing: the
    -- command reports success and every use site says "unknown constant".
    -- Stripping the current namespace makes the emitted identifier relative, so
    -- `elabCommand` re-qualifies it to exactly the intended name.
    let ns ← getCurrNamespace
    let relName := structName.replacePrefix ns Name.anonymous
    let mkRel (suffix : Name) : Ident := mkIdent (relName ++ suffix)
    let colsListStx ← liftCoreM <| columnListStx cols.toList
    let rowColumnsId := mkRel `rowColumns
    elabCommand (← `(command|
      @[reducible] def $rowColumnsId : List Orm.Column := $colsListStx))

    -- `ofRow` destructures the right-nested tuple `RowType rowColumns`. The
    -- pattern is built to match `RowType`'s own shape, INCLUDING its
    -- special-cased singleton (one column is a BARE value, not a 1-tuple).
    let fieldIds := fieldNames.map mkIdent
    -- Binder names must be ATOMIC: `mkIdent (`r ++ n)` produces the dotted name
    -- `r.id`, which Lean rejects as a pattern variable ("Variable name must be
    -- atomic"). Flatten to a single component instead.
    let binderIds := fieldNames.map (fun n => mkIdent (Name.mkSimple ("r_" ++ n.toString)))
    let ofRowId := mkRel `ofRow
    let structIdent := mkIdent relName
    if fieldNames.size = 0 then
      elabCommand (← `(command|
        def $ofRowId (_ : Orm.RowType $rowColumnsId) : $structIdent := {}))
    else
      -- Right-nested pattern: (a, (b, (c, d)))  — Lean's `(a, b, c, d)` sugar
      -- is exactly this, so we can emit the flat form.
      let pat : TSyntax `term ← if binderIds.size == 1 then
          `(term| $(binderIds[0]!):ident)
        else
          `(term| ($(binderIds[0]!), $(binderIds[1:].toArray),*))
      elabCommand (← `(command|
        def $ofRowId : Orm.RowType $rowColumnsId → $structIdent
          | $pat => { $[$fieldIds:ident := $binderIds]* }))

    -- `selectAll` — the SELECT that projects exactly these columns, in this
    -- order. Pairing it with `ofRow` is the point: the projection and the
    -- decoder target are generated from the SAME checked column list, so
    -- `ofRow <$> conn.select selectAll` cannot mismatch.
    let selectAllId := mkRel `selectAll
    let colRefStxs ← colIds.getElems.mapM fun cid =>
      `(term| col% $tblStx $(Syntax.mkStrLit cid.getId.toString))
    elabCommand (← `(command|
      def $selectAllId : Orm.Select $tblStx := { project := [$colRefStxs,*] }))

  | _ => throwUnsupportedSyntax

/-! ## Running a row-structure query

These are the ergonomic payoff: `conn.selectRows Post.selectAll Post.ofRow`
returns `Array Post`, with no tuple ever visible to the caller. -/

/-- Decode an array of rows through an `ofRow`-style function. -/
def mapRows {cs : List Column} {T : Type}
    (f : RowType cs → T) (rows : Array (RowType cs)) : Array T :=
  rows.map f

end Orm
