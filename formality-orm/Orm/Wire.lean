-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Statement
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: a Worker module links this module, and
-- its initializer must not call `lean_initialize()` (formality-core/LeanFree.lean).
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Orm.Wire` — a statement as plain data, and its result decoded from plain values

`Orm.Statement` is typed: its result type is computed from it, and the SQLite
binding reads a row through a leansqlite `Stmt` (`Orm.Decode.readRow`), one
typed column read at a time. A store that is NOT reached through leansqlite —
a Cloudflare Durable Object's SQLite, driven from JavaScript across the
program-as-data boundary — can be handed only
data: SQL text, parameters, and what to report back. It answers with data too:
rows of values, or a count.

This module is that data, computed from the typed statement by ONE function
each way:

* **`Statement.toWire`** — the SQL text, the parameters, and the `Shape` of
  the answer the statement needs. The text and parameters are the very
  functions the SQLite binding prepares and binds (`Select.toSql`,
  `Insert.toSqlReturning`, …; `Orm.execStatement` reads them from here), so a
  statement sent over a wire and the same statement run natively cannot carry
  different SQL.
* **`Statement.decode`** — the typed result, from an `Outcome` the store
  reported. Derived from the same column list as the native reader
  (`RowType cs`), so it cannot decode a different shape; but unlike
  `readRow` it CAN fail — a value of the wrong storage class, a row of the
  wrong length, a count where rows were due — and it says so as an
  `OrmErr`, never by inventing a value.

**The round trip is a theorem** (`decode_encodeResult`): `encodeResult`, the
encoding of a typed result as values — `paramsOfRow`, the very function an
INSERT binds a row through — is decoded back to the same result, for every
statement. So the obligation on a store is exactly "answer with the values the
row model's answer encodes to", and the decoding adds nothing to it.

## The shared dialect

`Orm.Statement` IS the dialect both stores are asked to run: SELECT, INSERT
(with `RETURNING`, with `ON CONFLICT … DO NOTHING RETURNING`), UPDATE and
DELETE, as `Orm` renders them. There is no constructor for `BEGIN`, `SAVEPOINT`,
`PRAGMA` or `ATTACH` — which a Durable Object refuses (measured in this
project's worker experiments) — so a statement outside the shared dialect
has no inhabitant: transaction control is the backend's (`Orm.Backend.begin`,
…), never SQL text a body can send. What the type does NOT carry, and the
Durable Object host therefore refuses at run time, is a value the platform
cannot represent exactly: an
`INTEGER` beyond ±(2^53 − 1), which JavaScript's numbers round silently.
A Worker's numbers are JavaScript's, and a check at the host boundary is the
only place that can see the difference.

**Floats.** A Durable Object reports a `REAL` whose value is integral (`2.0`)
as the JavaScript number `2`, indistinguishable from an `INTEGER`; SQLite's own
`sqlite3_column_double` converts an integer to a double. So a `float` column
accepts an integer value and converts it (`decodeValue`), and both stores
yield the same `Float`.
-/

namespace Orm

/-- **What a statement asks its store to report.** -/
inductive Shape where
  /-- The rows it returns (SELECT, `… RETURNING`). -/
  | rows
  /-- The number of rows it changed (`sqlite3_changes()` / `SELECT changes()`):
  UPDATE and DELETE. Not a Durable Object's `cursor.rowsWritten`, which also
  counts index writes (studies/workers-experiments §3.3). -/
  | changes
  /-- Nothing: a plain INSERT. -/
  | none
  deriving DecidableEq, Repr

/-- **A statement as data**: what a store that is not reached through
leansqlite is handed. -/
structure WireStatement where
  sql : String
  params : Array Param
  shape : Shape

/-- **What a store reported.** -/
inductive Outcome where
  | rows (rs : Array (Array Param))
  | changes (n : Nat)
  | done

namespace Statement

/-- **The statement as data** — the SQL text and parameters the SQLite binding
prepares and binds (`Orm.execStatement` reads them from here), and the answer
it needs. -/
def toWire : Statement → WireStatement
  | .select s => ⟨s.toSql, s.params, .rows⟩
  | .insert i => ⟨i.toSql, i.params, .none⟩
  | .insertReturning i r => ⟨i.toSqlReturning r, i.params, .rows⟩
  | .insertUnlessConflict i u r => ⟨i.toSqlUnlessConflict u r, i.params, .rows⟩
  | .update u => ⟨u.toSql, u.params, .changes⟩
  | .delete d => ⟨d.toSql, d.params, .changes⟩

end Statement

/-! ## Decoding values -/

/-- One non-NULL value of a given SQL type. An integer is accepted for a
`float` column (the module docstring, "Floats"); nothing else is converted. -/
def decodeValue : (t : SqlType) → Param → Except String t.asType
  | .int, .int v => .ok v
  | .text, .text s => .ok s
  | .float, .float f => .ok f
  | .float, .int i => .ok (Float.ofInt i.toInt)
  | .int, _ => .error "expected an INTEGER value"
  | .text, _ => .error "expected a TEXT value"
  | .float, _ => .error "expected a REAL value"

/-- One column's value, honouring nullability: NULL only where the column is
nullable. -/
def decodeColumn (c : Column) (p : Param) : Except String c.asType :=
  match c with
  | ⟨_, t, false, _⟩ => decodeValue t p
  | ⟨_, t, true, _⟩ =>
    match p with
    | .null => .ok none
    | p => (decodeValue t p).map some

/-- A row, from its values: exactly one value per column. -/
def decodeRow : (cs : List Column) → List Param → Except String (RowType cs)
  | [], [] => .ok ()
  | [c], [p] => decodeColumn c p
  | c :: c2 :: rest, p :: ps => do
    let v ← decodeColumn c p
    let vs ← decodeRow (c2 :: rest) ps
    pure (v, vs)
  | _, _ => .error "a row with a different number of values than the statement selects"

/-- The error a decoding failure becomes: the store answered, but not with a
value of the statement's shape. -/
def Outcome.malformed (what : String) : OrmErr :=
  .sqlite s!"the store's answer does not decode: {what}"

/-- **The typed result, from what the store reported.** -/
def Statement.decode : (s : Statement) → Outcome → Except OrmErr s.Result
  | .select s, .rows rs =>
    (rs.mapM fun r => decodeRow s.columns r.toList).mapError Outcome.malformed
  | .insert _, .done => .ok ()
  | .insertReturning _ r, .rows rs =>
    if h : rs.size = 1 then (decodeRow [r.col] rs[0].toList).mapError Outcome.malformed
    else .error (Outcome.malformed s!"INSERT … RETURNING reported {rs.size} rows, not one")
  | .insertUnlessConflict _ _ r, .rows rs =>
    if h : rs.size = 0 then .ok none
    else if h1 : rs.size = 1 then ((decodeRow [r.col] rs[0].toList).map some).mapError Outcome.malformed
    else .error (Outcome.malformed s!"INSERT … ON CONFLICT DO NOTHING RETURNING reported {rs.size} rows")
  | .update _, .changes n => .ok n
  | .delete _, .changes n => .ok n
  | _, _ => .error (Outcome.malformed "the store reported a different shape than the statement asks for")

/-! ## Encoding results, and the round trip -/

/-- **A typed result, as the values a store reports for it** — each row by
`paramsOfRow`, the function an INSERT binds a row through. -/
def Statement.encodeResult : (s : Statement) → s.Result → Outcome
  | .select s, xs => .rows (xs.map (paramsOfRow s.columns))
  | .insert _, () => .done
  | .insertReturning _ r, x => .rows #[paramsOfRow [r.col] x]
  | .insertUnlessConflict _ _ _, none => .rows #[]
  | .insertUnlessConflict _ _ r, some x => .rows #[paramsOfRow [r.col] x]
  | .update _, n => .changes n
  | .delete _, n => .changes n

theorem decodeValue_ofType (t : SqlType) (v : t.asType) : decodeValue t (Param.ofType t v) = .ok v := by
  cases t <;> rfl

theorem decodeColumn_paramOfColumn (c : Column) (v : c.asType) :
    decodeColumn c (paramsOfRow.paramOfColumn c v) = .ok v := by
  obtain ⟨n, t, nl, pk⟩ := c
  cases nl with
  | false => exact decodeValue_ofType t v
  | true =>
    cases v with
    | none => rfl
    | some x => cases t <;> rfl

theorem paramsOfRow_toList_cons2 (c c2 : Column) (rest : List Column) (v : RowType (c :: c2 :: rest)) :
    (paramsOfRow (c :: c2 :: rest) v).toList
      = paramsOfRow.paramOfColumn c v.1 :: (paramsOfRow (c2 :: rest) v.2).toList := by
  simp [paramsOfRow]

/-- **A row's values decode to the row**: `decodeRow` inverts `paramsOfRow`. -/
theorem decodeRow_paramsOfRow : (cs : List Column) → (v : RowType cs) →
    decodeRow cs (paramsOfRow cs v).toList = .ok v
  | [], () => rfl
  | [c], v => by
    show decodeColumn c (paramsOfRow.paramOfColumn c v) = .ok v
    exact decodeColumn_paramOfColumn c v
  | c :: c2 :: rest, v => by
    rw [paramsOfRow_toList_cons2]
    simp only [decodeRow, decodeColumn_paramOfColumn, decodeRow_paramsOfRow (c2 :: rest) v.2]
    rfl

/-- **The round trip**: the store's report of a result, decoded, is that
result — for every statement. So a store that reports the values of the row
model's answer (`encodeResult`) is decoded to exactly that answer, and the
decoder is not an assumption of any host. -/
theorem Statement.decode_encodeResult : (s : Statement) → (x : s.Result) →
    s.decode (s.encodeResult x) = .ok x
  | .select s, xs => by
    simp only [encodeResult, decode]
    have : (xs.map (paramsOfRow s.columns)).mapM (fun r => decodeRow s.columns r.toList)
        = (.ok xs : Except String _) := by
      rw [Array.mapM_map]
      have hf : ((fun r => decodeRow s.columns r.toList) ∘ paramsOfRow s.columns)
          = (fun r => (Except.ok r : Except String s.RowT)) :=
        funext fun r => decodeRow_paramsOfRow s.columns r
      rw [hf]
      show Array.mapM (fun r => (pure r : Except String s.RowT)) xs = pure xs
      rw [Array.mapM_pure]; simp
    rw [this]; rfl
  | .insert _, () => rfl
  | .insertReturning _ r, x => by
    simp only [encodeResult, decode, List.size_toArray, List.length_singleton, ↓reduceDIte]
    show (decodeRow [r.col] (paramsOfRow [r.col] x).toList).mapError _ = _
    rw [decodeRow_paramsOfRow]; rfl
  | .insertUnlessConflict _ _ r, none => rfl
  | .insertUnlessConflict _ _ r, some x => by
    simp only [encodeResult, decode]
    show (((decodeRow [r.col] (paramsOfRow [r.col] x).toList).map some).mapError _) = _
    rw [decodeRow_paramsOfRow]; rfl
  | .update _, n => rfl
  | .delete _, n => rfl

/-- The shape of a report. -/
def Outcome.shape : Outcome → Shape
  | .rows _ => .rows
  | .changes _ => .changes
  | .done => .none

/-- **What a statement asks for is what its result is reported as**: the
shape `toWire` hands the store is the shape of `encodeResult`'s report, for
every statement and every result. So a store that reports the row model's
answer answers in the shape it was asked for, and `decode` reads that shape.
Found by mutation (formality-orm `tool/mutations.sh` DB3): `toWire` and the
decoder were two facts nothing tied — an UPDATE that asked for rows still
satisfied `decode_encodeResult`. -/
theorem Statement.shape_encodeResult : (s : Statement) → (x : s.Result) →
    (s.encodeResult x).shape = s.toWire.shape
  | .select _, _ => rfl
  | .insert _, () => rfl
  | .insertReturning _ _, _ => rfl
  | .insertUnlessConflict _ _ _, none => rfl
  | .insertUnlessConflict _ _ _, some _ => rfl
  | .update _, _ => rfl
  | .delete _, _ => rfl

end Orm
