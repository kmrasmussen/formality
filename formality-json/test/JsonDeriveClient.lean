-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Deliberately `import Json` and nothing else: no `import all`. This module is
-- a CLIENT of the package, built with the package.
public import Json

/-!
# `JsonDeriveClient` — the derive handler, used from outside the package

`deriving Encode, Decode, LawfulCodec` writes its proofs INTO the deriving
module. Those proofs close "this constructor's alternative is the one found"
by `rfl`, so they need the bodies of the alternatives they name
(`Json.Alt.nullary`/`Json.Alt.fields`, `Json.Rec.AltLe.nullary`/`Json.Rec.AltLe.fields`) to be
exposed. The package's own suite (`test/JsonTest.lean`) imports every module
with `import all` and so cannot see a missing exposure; this module can, so a
hidden handler interface stops the package's own build rather than the first
downstream package that happens to derive the right shape.

Found when the package's exposure was decided: with `Json.Rec.AltLe.nullary`
hidden, every package that requires formality-json built,
because no module outside this package derives a recursive type with a
nullary constructor — the exposure was needed and nothing showed it. Each
type below is one shape the handler writes a different proof for.
-/

public section

namespace JsonDeriveClient

/-- An enum: nullary and field-carrying constructors (`Json.Alt`). -/
inductive Shape where
  | dot
  | circle (radius : Nat)
  | label (text : String) (size : Option Nat)
  deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- A structure, with an optional member. -/
structure Point where
  x : Int
  y : Int
  name : Option String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- A recursive type with a nullary constructor (`Json.Rec.AltLe`). -/
inductive Tree where
  | leaf
  | node (l r : Tree)
  deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- A recursive structure through `List` and `Option`. -/
structure Dir where
  name : String
  subdirs : List Dir
  parent : Option Dir
  deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- A structure with an omitted-default member, used from a module that imports
`Json` without `import all`: the generated term and proof name
`Json.memberOfDefault` / `Json.Agree.fieldDefault` from here, so a missing
exposure fails this module. -/
structure Config where
  name : String
  retries : Nat := 3
  deriving DecidableEq

attribute [json_omit_default] Config.retries
deriving instance Json.Encode, Json.Decode, Json.LawfulCodec for Config

/-- …and one whose omitted-default field is on the recursive path
(`Json.Rec.EncFieldBelow.omitDefault`, `Json.Rec.LawfulF.omitDefault`). -/
structure Doc where
  title : String
  version : Nat := 1
  sections : List Doc

attribute [json_omit_default] Doc.version
deriving instance Json.Encode, Json.Decode, Json.LawfulCodec for Doc

mutual
/-- A mutual pair: an expression holds statements… -/
inductive Expr where
  | lit (n : Nat)
  | block (stmts : List Stmt)
  deriving Json.Encode, Json.Decode, Json.LawfulCodec
/-- …and a statement holds expressions. -/
inductive Stmt where
  | skip
  | eval (e : Expr)
  | assign (name : String) (e : Option Expr)
  deriving Json.Encode, Json.Decode, Json.LawfulCodec
end

end JsonDeriveClient
