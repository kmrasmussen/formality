-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.Feed — the schema a real web app would use, through this layer.

Two tables, `users` and `posts`, chosen because `posts` is exactly the case
this layer's design notes call out: four columns, so `RowType` is `Int64 × (Int64
× (String × Int64))`, and the FIRST TWO ARE BOTH `Int64`. A tuple consumer that
swaps `id` and `author_id` compiles and is wrong. That is the concrete argument
for `derive_row%`.

`users` additionally exercises a NULLABLE column (`display_name`), which is the
case where `Column.asType` produces `Option String` rather than `String` — so
the row structure must declare `Option String` or `derive_row%` rejects it.
-/
public import OrmSqlite.Async
import Orm.Row

public section
@[expose] section

namespace OrmExample.Feed

open Orm Std.Async

/-! ## The schema

Both tables are `@[reducible]` for the same reason `notes` is: `col%` and
`derive_row%` evaluate them at elaboration time, and the literal `Column`s they
splice must reduce during typeclass synthesis (a stuck `findColumn` would not
reduce, and the elaboration would fail). -/

/--
    CREATE TABLE users (
      id            INTEGER PRIMARY KEY,
      google_sub    TEXT NOT NULL,   -- the OIDC subject; the real identity key
      email         TEXT NOT NULL,
      display_name  TEXT,            -- NULLABLE: users may not have set one
      created_at    INTEGER NOT NULL -- unix seconds
    )
-/
@[reducible] def users : Table := {
  name := "users"
  columns := [
    { name := "id",           type := .int,  nullable := false, primaryKey := true },
    { name := "google_sub",   type := .text, nullable := false },
    { name := "email",        type := .text, nullable := false },
    { name := "display_name", type := .text, nullable := true },
    { name := "created_at",   type := .int,  nullable := false }
  ]
}

/--
    CREATE TABLE posts (
      id         INTEGER PRIMARY KEY,
      author_id  INTEGER NOT NULL,   -- -> users.id
      body       TEXT NOT NULL,
      created_at INTEGER NOT NULL
    )

Note what the layer does NOT model: the foreign key. `author_id` is an ordinary
INTEGER here. Expressing "this is a `users.id`" would need either a phantom type
on `SqlType.int` or a JOIN-aware `Cond`, both of which are out of
scope. The drift check does not verify foreign keys either.
-/
@[reducible] def posts : Table := {
  name := "posts"
  columns := [
    { name := "id",         type := .int,  nullable := false, primaryKey := true },
    { name := "author_id",  type := .int,  nullable := false },
    { name := "body",       type := .text, nullable := false },
    { name := "created_at", type := .int,  nullable := false }
  ]
}

/-- Every table the app declares. This ONE list is what `verifySchema` checks and
what the DDL is generated from — so adding a table here is the only step needed
to have it both created and drift-checked. -/
def schema : List Table := [users, posts]

/-! ## Checked column references -/

@[reducible] def uId : ColRef users := col% users "id"
@[reducible] def uGoogleSub : ColRef users := col% users "google_sub"
@[reducible] def uEmail : ColRef users := col% users "email"
@[reducible] def uDisplayName : ColRef users := col% users "display_name"
@[reducible] def uCreatedAt : ColRef users := col% users "created_at"

@[reducible] def pId : ColRef posts := col% posts "id"
@[reducible] def pAuthorId : ColRef posts := col% posts "author_id"
@[reducible] def pBody : ColRef posts := col% posts "body"
@[reducible] def pCreatedAt : ColRef posts := col% posts "created_at"

/-! ## Row structures

This is the `derive_row%` payoff. Without it, `Post`'s row is

    Int64 × (Int64 × (String × Int64))

and nothing stops a consumer writing `fun (authorId, id, body, t) => ...`. With
it, the query result is a `Post` with named fields, and the mapping from column
to field is checked against the schema. -/

/-- One row of `posts`. -/
structure Post where
  id : Int64
  authorId : Int64
  body : String
  createdAt : Int64
deriving Repr

-- Generates `Post.rowColumns`, `Post.ofRow` and `Post.selectAll`, after checking
-- that these four fields have exactly the Lean types these four columns read
-- back as. Rename a column, retype it, or reorder the field list, and THIS LINE
-- fails to compile.
derive_row% Post from posts [id, author_id, body, created_at]

/-- One row of `users`. `displayName` is `Option String` because the column is
nullable — declaring it `String` is a compile error, which is the point. -/
structure User where
  id : Int64
  googleSub : String
  email : String
  displayName : Option String
  createdAt : Int64
deriving Repr

derive_row% User from users [id, google_sub, email, display_name, created_at]

/-! ### Proof that the generated types are what we claim

These are `rfl`, so the kernel checks them. If `derive_row%` generated a
different column list than `posts` declares, these would fail. -/

example : RowType Post.rowColumns = (Int64 × Int64 × String × Int64) := rfl
example : RowType User.rowColumns
    = (Int64 × String × String × Option String × Int64) := rfl

/-- The generated `selectAll` projects exactly the row structure's columns, so
its row type IS the structure's row type. This `rfl` is what makes
`Post.ofRow <$> conn.select Post.selectAll` type-check. -/
example : Post.selectAll.RowT = RowType Post.rowColumns := rfl
example : User.selectAll.RowT = RowType User.rowColumns := rfl

/-! ## Queries

The four-column case, written both ways, so the ergonomic difference is
visible. -/

/-- RAW: the tuple. Compiles, reads badly, and `(id, authorId)` could be swapped
without complaint because both are `Int64`. -/
def postsByAuthorRaw (c : Conn) (authorId : Int64) :
    IO (Except OrmErr (Array (Int64 × Int64 × String × Int64))) :=
  c.select {
    project := [pId, pAuthorId, pBody, pCreatedAt]
    where? := some (.eq pAuthorId authorId)
    orderBy := [{ col := pCreatedAt, dir := .desc }]
  }

/-- STRUCTURED: the same query, decoded into `Post`. This is what a handler
should call. -/
def postsByAuthor (c : Conn) (authorId : Int64) :
    IO (Except OrmErr (Array Post)) := do
  match ← c.select { Post.selectAll with
                     where? := some (.eq pAuthorId authorId)
                     orderBy := [{ col := pCreatedAt, dir := .desc }] } with
  | .error e => return .error e
  | .ok rows => return .ok (rows.map Post.ofRow)

/-- The public timeline. -/
def timeline (c : Conn) (limit : Nat) : IO (Except OrmErr (Array Post)) := do
  match ← c.select { Post.selectAll with
                     orderBy := [{ col := pCreatedAt, dir := .desc },
                                 { col := pId, dir := .desc }]
                     limit? := some limit } with
  | .error e => return .error e
  | .ok rows => return .ok (rows.map Post.ofRow)

/-- One post by id. -/
def getPost (c : Conn) (postId : Int64) : IO (Except OrmErr Post) := do
  match ← c.selectOne { Post.selectAll with where? := some (.eq pId postId) } with
  | .error e => return .error e
  | .ok row => return .ok (Post.ofRow row)

/-- Look a user up by their Google subject — the sign-in path. Returns a `User`
with the nullable `displayName` already an `Option`. -/
def userByGoogleSub (c : Conn) (sub : String) : IO (Except OrmErr User) := do
  match ← c.selectOne { User.selectAll with
                        where? := some (.eq uGoogleSub sub) } with
  | .error e => return .error e
  | .ok row => return .ok (User.ofRow row)

/-! ## Writes

`id` is omitted from every INSERT: it is an `INTEGER PRIMARY KEY`, so SQLite
assigns it. The typed layer supports this because `Insert.target` is any subset
of the columns and the value tuple's type is computed from that subset. -/

/-- Create a user. Note the value tuple's type — `String × String × Option
String × Int64` — is derived from the four targeted columns, including the
`Option` for the nullable one. -/
def createUser (c : Conn) (googleSub email : String)
    (displayName : Option String) (createdAt : Int64) :
    IO (Except OrmErr Unit) :=
  c.insert {
    target := [uGoogleSub, uEmail, uDisplayName, uCreatedAt]
    values := (googleSub, email, displayName, createdAt)
  }

/-- Create a post. -/
def createPost (c : Conn) (authorId : Int64) (body : String) (createdAt : Int64) :
    IO (Except OrmErr Unit) :=
  c.insert {
    target := [pAuthorId, pBody, pCreatedAt]
    values := (authorId, body, createdAt)
  }

/-- Edit a post's body. -/
def editPost (c : Conn) (postId : Int64) (newBody : String) :
    IO (Except OrmErr Unit) :=
  c.update {
    set := [{ col := pBody, value := newBody }]
    where? := some (.eq pId postId)
  }

/-- Set or CLEAR a user's display name.

Exercises UPDATE on a NULLABLE column. The assignment's value type is
`Option String` — `Assign.value` is `col.col.asType`, which includes
nullability — so passing `none` renders SQL `NULL` and clears the field.

(This did not work in the first version of the layer: `Assign.value` was
`col.col.type.asType`, the bare underlying type, so a nullable column could be
SET but never CLEARED.) -/
def setDisplayName (c : Conn) (userId : Int64) (name : Option String) :
    IO (Except OrmErr Unit) :=
  c.update {
    set := [{ col := uDisplayName, value := name }]
    where? := some (.eq uId userId)
  }

/-- Delete a post. -/
def deletePost (c : Conn) (postId : Int64) : IO (Except OrmErr Unit) :=
  c.delete { where? := some (.eq pId postId) }

/-- Delete everything a user wrote — the account-deletion path. -/
def deletePostsBy (c : Conn) (authorId : Int64) : IO (Except OrmErr Unit) :=
  c.delete { where? := some (.eq pAuthorId authorId) }

/-! ## The async surface

Identical bodies, `AsyncConn` instead of `Conn`. This is what a web handler
would actually call. -/

/-- The timeline, in `ContextAsync`. -/
def timelineAsync (c : AsyncConn) (limit : Nat) :
    ContextAsync (Except OrmErr (Array Post)) := do
  match ← c.select { Post.selectAll with
                     orderBy := [{ col := pCreatedAt, dir := .desc }]
                     limit? := some limit } with
  | .error e => return .error e
  | .ok rows => return .ok (rows.map Post.ofRow)

/-- One post, in `ContextAsync`. -/
def getPostAsync (c : AsyncConn) (postId : Int64) :
    ContextAsync (Except OrmErr Post) := do
  match ← c.selectOne { Post.selectAll with where? := some (.eq pId postId) } with
  | .error e => return .error e
  | .ok row => return .ok (Post.ofRow row)

/-- Create a post, in `ContextAsync`. -/
def createPostAsync (c : AsyncConn) (authorId : Int64) (body : String)
    (createdAt : Int64) : ContextAsync (Except OrmErr Unit) :=
  c.insert { target := [pAuthorId, pBody, pCreatedAt]
             values := (authorId, body, createdAt) }

end OrmExample.Feed
