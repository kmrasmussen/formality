-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthzSqlite.SqlBinding
public import OrmSqlite.Run

public section
@[expose] section

/-!
# `Authz.SqlDiff` — the model and SQLite, side by side, for any binding

`txnUnder_rows` proves the database moves as the model does RELATIVE TO two
things no Lean proof can reach: that SQLite answers the snapshot's SELECTs as
the model's slice (`FaithfulAt`), and that SQLite executes a write statement as
`Orm.Rows`' reference semantics says. This module checks both, mechanically,
for ANY `SqlBinding A`: it is the differential oracle the proof leans on.

For each plan, on a real SQLite file seeded with the model store's row image:

1. **read half, before**: the snapshot SQLite answers has the same image as
   the model's slice (`FaithfulAt` at the point of use);
2. **outcome**: the transaction (`B.txnUnder`, the core both producers share)
   commits iff the model PEP (`runUnder`) does, with the same result or the
   same refusal;
3. **write half**: every table of the binding, dumped from SQLite, matches the
   image of the model's committed store — row count and every mapped column
   (columns the image does not hold, i.e. SQLite-generated ids, are ignored),
   and every table the binding does NOT map keeps its row count;
4. **read half, after**: the snapshot again equals the new model's slice.

The model state is then the committed one, so a sequence of plans checks the
refinement across transactions, which no theorem here states yet.

A check never seen failing is not a check: `runRaw` lets a caller supply its
own transaction, and the suite runs the audit-row binding (`Sql.writeAudited`)
through it and requires a divergence.
-/

namespace Authz.Sql.Diff

open Orm Effects

/-- Equal values (NULL equals NULL here: this compares stored images, not SQL
predicates). -/
def same : Param → Param → Bool
  | .null, .null => true
  | p, q => p.cmp q == some .eq

/-- Every column the expected row holds, the actual row holds with that value. -/
def rowCovers (actual expected : Row) : Bool :=
  expected.all fun (c, p) => match actual.get? c with
    | some q => same q p
    | none => false

def tableMatches (actual expected : List Row) : Bool :=
  actual.length == expected.length && (actual.zip expected).all fun (a, e) => rowCovers a e

def lookup (db : Rows) (n : String) : List Row := ((db.find? (·.1 == n)).map (·.2)).getD []

/-- Load a row image into SQLite, binding exactly the image's parameters. -/
def seed (c : Conn) (db : Rows) : IO Unit := do
  for (n, rs) in db do
    for r in rs do
      let cols := ", ".intercalate (r.map fun e => s!"\"{e.1}\"")
      let holes := ", ".intercalate ((List.range r.length).map fun i => s!"?{i + 1}")
      c.withRaw fun db => do
        let stmt ← prepareWith db s!"INSERT INTO \"{n}\" ({cols}) VALUES ({holes})" (r.map (·.2)).toArray
        stmt.exec

/-- Every column of a table. -/
def allCols (t : Table) : List (ColRef t) := t.columns.attach.map fun ⟨c, h⟩ => ⟨c, h⟩

/-- A table's rows as SQLite holds them. -/
def dump (c : Conn) (t : Table) : IO (Except OrmErr (List Row)) := do
  let s : Select t := { project := allCols t }
  match ← c.select s with
  | .error e => return .error e
  | .ok rows => return .ok (rows.toList.map fun r => (s.columns.map (·.name)).zip (paramsOfRow s.columns r).toList)

/-- Where SQLite's tables and an expected image first differ, if they do. -/
def divergence (c : Conn) (tables : List Table) (expected : Rows) : IO (Option String) := do
  for (n, _) in expected do
    unless tables.any (·.name == n) do return some s!"image holds unmapped table {n}"
  for t in tables do
    match ← dump c t with
    | .error e => return some s!"{t.name}: {repr e}"
    | .ok actual =>
      let exp := lookup expected t.name
      unless tableMatches actual exp do
        return some s!"{t.name}: SQLite holds {actual.length} rows, the model {exp.length}"
  return none

/-- Row counts of every table SQLite holds that the binding does NOT map. A
transaction must leave each unchanged: a row written outside the binding's
tables is a row the model does not hold. -/
def unmappedCounts (c : Conn) (tables : List Table) : IO (List (String × Int64)) := do
  let names ← c.withRaw fun db => do
    readAll (← prepareWith db "SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name" #[])
      [{ name := "name", type := .text }]
  let mut out := []
  for n in names.toList do
    unless tables.any (·.name == n) do
      let k ← c.withRaw fun db => do
        readAll (← prepareWith db s!"SELECT count(*) FROM \"{n}\"" #[]) [{ name := "n", type := .int }]
      out := out ++ [(n, k[0]?.getD 0)]
  return out

/-- Two images agree table by table. -/
def imagesAgree (tables : List Table) (a b : Rows) : Bool :=
  tables.all fun t => tableMatches (lookup a t.name) (lookup b t.name)

/-- One plan's verdict. -/
structure Verdict where
  ok : Bool
  detail : String

section
variable {A : App} [Repr A.Req]

def outcomeStr {α : Type} [Repr α] : Except (Refusal A.Req) α → String
  | .ok a => s!"ok {reprStr a}"
  | .error e => s!"refused {reprStr e}"

def txnStr {α : Type} [Repr α] : Except (TxnErr (Refusal A.Req)) α → String
  | .ok a => s!"ok {reprStr a}"
  | .error (.aborted e) => s!"refused {reprStr e}"
  | .error (.db e) => s!"database error {repr e}"

/-- The snapshot SQLite answers, as an image; or why it could not be read. -/
def snapshotImage (B : SqlBinding A) (c : Conn) (g : Grant A.Detail) : IO (Except String Rows) := do
  match ← c.transaction (B.snapshot g).toTxn with
  | .ok d => return .ok (B.image d)
  | .error (.aborted w) => return .error s!"snapshot did not decode: {w}"
  | .error (.db e) => return .error s!"snapshot: {repr e}"

/-- **Run one plan both ways** with the caller's transaction (`runRaw`), and
return the verdict and the model's committed tables. -/
def runRaw {ε : Footprint A.Kind} {α : Type} [Repr α] (B : SqlBinding A) (c : Conn) (g : Grant A.Detail)
    (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) (txn : Txn (Refusal A.Req) α) : IO (Verdict × A.Data) := do
  let o := runUnder g ctx d body
  let d' := A.applyAll d o.written
  let fail (why : String) : IO (Verdict × A.Data) := return (⟨false, why⟩, d')
  -- 1. the read half, before
  match ← snapshotImage B c g with
  | .error w => return ← fail w
  | .ok img =>
    unless imagesAgree B.tables img (B.image (B.slice g d)) do
      return ← fail "before: the snapshot SQLite answers is not the model's slice"
  -- 2. the outcome
  let others ← unmappedCounts c B.tables
  let r ← c.transaction txn
  let (ms, ss) := (outcomeStr (A := A) o.result, txnStr (A := A) r)
  unless ms == ss do return ← fail s!"model {ms}, SQLite {ss}"
  -- 3. the write half
  if let some why ← divergence c B.tables (B.image d') then return ← fail s!"after: {why}"
  let others' ← unmappedCounts c B.tables
  unless others == others' do
    return ← fail s!"after: a table the binding does not map changed: {others} → {others'}"
  -- 4. the read half, after
  match ← snapshotImage B c g with
  | .error w => return ← fail w
  | .ok img =>
    unless imagesAgree B.tables img (B.image (B.slice g d')) do
      return ← fail "after: the snapshot SQLite answers is not the model's new slice"
  return (⟨true, s!"{ms}; {o.written.length} write(s); tables agree"⟩, d')

/-- **Run one plan both ways** through the binding's own transaction. -/
def run {ε : Footprint A.Kind} {α : Type} [Repr α] (B : SqlBinding A) (c : Conn) (g : Grant A.Detail)
    (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) : IO (Verdict × A.Data) :=
  runRaw B c g ctx d body (B.txnUnder g ctx body)

end

end Authz.Sql.Diff
