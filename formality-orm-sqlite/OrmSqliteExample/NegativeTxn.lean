-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.NegativeTxn — an irreversible effect inside a transaction does not
compile.

The headline claim of `Orm.Txn`, asserted the way `OrmSqliteExample/Negative.lean`
asserts the column checks: `#guard_msgs` pins the EXACT compiler output, so if
any of these ever starts compiling — or fails differently — `lake build` fails
here. `#guard_msgs in` swallows the error it matched.

Positive controls at the bottom: the bodies the photos and chat features
actually need still elaborate.
-/
public import OrmExample.Txn
public import OrmSqlite.Run
-- The unique% sites below evaluate tables defined in OrmExample.Txn at elaboration time
-- (`evalExpr`), which needs their compiled code; shake sees only references.
public meta import OrmExample.Txn -- shake: keep (evalExpr of its tables)

public section
@[expose] section

namespace OrmExample.NegativeTxn

open Orm OrmExample.Txn

/-- A stand-in for the photo confirm's S3 copy: an irreversible `IO` action.
(No network here: the point is its TYPE, which is the type of the real one.) -/
def s3Copy (_src _dst : String) : IO Unit := pure ()

/-! ## 1. THE HEADLINE — an S3 copy inside the body

The photo confirm's shape, written naively: copy, then record, inside one
transaction. If the transaction rolled back, the copy would stand. It does not
compile. -/

/--
error: Type mismatch
  s3Copy "staging" key
has type
  IO Unit
but is expected to have type
  Txn RecordRefused Unit
-/
#guard_msgs in
example /- copyInsideTxn -/ (listing : Int64) (key : String) (now : Int64) :
    Txn RecordRefused Recorded := do
  s3Copy "staging" key
  recordPhotoTxn listing key now

/-! ## 2. Lifting `IO` in does not work either

There is no `MonadLift IO Txn` instance, and none can be written outside
`Orm.Txn` that would produce a `Txn` — `Txn` has no constructor taking an
action. -/

/--
error: failed to synthesize instance of type class
  MonadLiftT IO (Txn RecordRefused)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example /- liftedInsideTxn -/ : Txn RecordRefused Unit := do
  let _ ← liftM (s3Copy "a" "b")
  return ()

/-! ## 3. A body cannot wait

`IO.sleep` stands in for any suspension — an awaited HTTP call. A body that
could suspend would hold the connection's lock across it, stalling every other
request (`Orm/Txn.lean`, "why the body cannot await"). -/

/--
error: Type mismatch
  IO.sleep 100
has type
  BaseIO Unit
but is expected to have type
  Txn RecordRefused Unit
-/
#guard_msgs in
example /- sleepInsideTxn -/ : Txn RecordRefused Unit := do
  IO.sleep 100

/-! ## 4. A write that escapes the transaction

A `Conn` captured by the body: its statements would run OUTSIDE this
transaction (and, under the connection lock, deadlock). A body can only issue
statements to the transaction it is in. -/

/--
error: Type mismatch
  c.insert { target := [pListing, pKey, pCreatedAt], values := (listing, "k", 0) }
has type
  IO (Except OrmErr Unit)
but is expected to have type
  Txn RecordRefused ?m.1
-/
#guard_msgs in
example /- connInsideTxn -/ (c : Conn) (listing : Int64) : Txn RecordRefused Unit := do
  let _ ← c.insert { target := [pListing, pKey, pCreatedAt], values := (listing, "k", 0) }
  return ()

/-! ## 5. A conflict target that is not a declared UNIQUE index

SQLite refuses `ON CONFLICT (cols)` unless `cols` match a unique index
(`research/txn-probe.out` M4) — at run time. Here, at compile time. -/

/-! ## A write on a read-only connection

`Conn.openReadOnly` gives a `Conn .readOnly`, and the writing operations are
defined on `Conn` (`Conn .readWrite`) alone, so an INSERT through a read-only
connection has no well-typed call. (SQLite would also refuse it; `txnrace`
checks that half through the raw handle.) -/

/--
error: Application type mismatch: The argument
  c
has type
  Conn Conn.Mode.readOnly
but is expected to have type
  Conn
in the application
  @Conn.insert c
-/
#guard_msgs in
example /- insertOnReadOnly -/ (c : Conn .readOnly) : IO (Except OrmErr Unit) :=
  c.insert { target := [lId, lOwner], values := (1, 1) }

/-- The positive control: a read-only connection reads, by `select` and by a
read transaction. -/
example (c : Conn .readOnly) : IO (Except ReadErr Nat) :=
  c.reads do return (← Reads.rows { project := [lId], where? := none }).size

/--
error: index "listing_photos_listing" on table "listing_photos" is not UNIQUE, so it cannot be a conflict target (SQLite refuses ON CONFLICT on a non-unique index)
unique indexes: [listing_photos_object_key]
-/
#guard_msgs in
example /- plainIndexAsTarget -/ : UniqueRef photos := unique% photos "listing_photos_listing"

/--
error: no UNIQUE index named "listing_photos_objectkey" on table "listing_photos"
unique indexes: [listing_photos_object_key]
-/
#guard_msgs in
example /- typoTarget -/ : UniqueRef photos := unique% photos "listing_photos_objectkey"

/-! And building the reference by hand, around the elaborator, needs a
membership proof that is false for an undeclared index. -/

-- An `example`, as every refused definition here (2026-12-02): an elaboration
-- error leaves no constant behind. (As a `def` it needed `@[no_expose]`: in an
-- exposed body a failing `decide` also reported a spurious `(kernel)
-- declaration has metavariables`, a Lean 4.35 defect.)
/--
error: Tactic `decide` proved that the proposition
  { name := "x", columns := ["object_key"], unique := true } ∈ photos.indexes
is false
-/
#guard_msgs in
example /- forgedTarget -/ : UniqueRef photos :=
  ⟨{ name := "x", columns := ["object_key"], unique := true }, by decide, rfl⟩

/-! ## Positive controls -/

/-- The confirm, done right: the copy OUTSIDE, before; the record inside. -/
def confirm (c : Conn) (listing : Int64) (key : String) (now : Int64) :
    IO (Except (TxnErr RecordRefused) Recorded) := do
  s3Copy "staging" key
  c.transaction (recordPhotoTxn listing key now)

/-- The `RETURNING` column's type is the column's declared type. -/
example (listing : Int64) : Txn Empty Int64 :=
  Txn.insertReturning { target := [pListing, pKey, pCreatedAt], values := (listing, "k", 0) } pId

/-- `insertUnlessConflict` on the declared unique index yields `Option` of the
returned column. -/
example (listing : Int64) : Txn Empty (Option Int64) :=
  Txn.insertUnlessConflict { target := [pListing, pKey, pCreatedAt], values := (listing, "k", 0) }
    photoKeyUnique pId

end OrmExample.NegativeTxn
