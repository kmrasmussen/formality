-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Json
import Spec
import Check
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Json.Error
import all Json.Codec
import all Json.Object
import all Json.Instances
import all Json.Tagged
import all Json.Recursive
import all Json.Text
import all Json.Depth

-- The suite is the slim witness: derived codecs, the parser and the printer at
-- run time, and no `Lean*` module in this module's run-time closure. Its
-- emitted C calls `lean_initialize_runtime_module()`, never
-- `lean_initialize()`.
#lean_free_at_runtime

/-!
# `lake exe jsontest` — derived codecs, compiled; the refusals; and one `Formality.Spec`

The round trips are theorems (`deriving LawfulCodec` below proves one per
type; `Json.decodeText_encodeText` lifts it to text). This suite adds what a
theorem cannot — the **compiled** code on concrete inputs, the exact refusal
and its JSON Pointer — and the `Spec` that gives `json-unique-names` its
teeth:

* `uniqueNamesSpec` — "every object a decoder accepts names each member once"
  (RFC 7493 §2.3), over decoders of a two-field `Grant`. **Counter: the
  last-wins decoder** — what `JSON.parse` does, and the plausible "be liberal"
  implementation. On `{"role":"user","user":"u","role":"admin"}` it returns
  role `"admin"`, while a first-wins reader of the same bytes sees `"user"`: the
  parser differential the strengthening exists to refuse. The derived decoder
  refuses the document.
-/

open Json Check
open Rfc8259 (JsonValue Decimal)

namespace JsonTest

/-! ## The types: every shape the handler writes -/

structure Point where
  x : Int
  y : Nat
  label : Option String
  deriving Encode, Decode, LawfulCodec

inductive Color where
  | red
  | green
  | rgb (r g b : UInt8)
  | named (name : String) (alpha : Option Nat)
  deriving Encode, Decode, LawfulCodec

structure Box (α : Type) where
  item : α
  items : List α
  deriving Encode, Decode, LawfulCodec

structure Base where
  id : UInt64
  deriving Encode, Decode, LawfulCodec

structure Account extends Base where
  owner : String
  balance : Decimal
  tags : Array String
  limits : Int8 × Int64
  deriving Encode, Decode, LawfulCodec

structure Outer where
  point : Point
  color : Color
  box : Box Color
  maybe : Option Color
  either : Nat ⊕ String
  account : Account
  deriving Encode, Decode, LawfulCodec

/-- The type of `uniqueNamesSpec`'s example: a role grant. -/
structure Grant where
  role : String
  user : String
  deriving Encode, Decode, LawfulCodec

/-- A parametric structure with a field of the parameter under `Option`: its
round trip needs `[NeverNull α]`, which `deriving LawfulCodec` adds
(`Json.Derive.lawfulBinders`; it failed to synthesize before). -/
structure Labelled (α : Type) where
  item : α
  label : Option α
  deriving Encode, Decode, LawfulCodec

/-- `@[json_snake_case]` (`Json.Attr`): the member names are the fields' in
snake_case, read by the encoder, the decoder and the proof from one function
(`Json.Derive.fieldWireName`). -/
@[json_snake_case]
structure ToolMessage where
  toolCalls : List String
  finishReason : Option String
  topP2 : Nat
  deriving Encode, Decode, LawfulCodec

/-- …and on an inductive type, its constructors' fields; the tags are the
constructors' own names. -/
@[json_snake_case]
inductive Delta where
  | stop
  | chunk (contentText : String) (indexNo : Nat)
  deriving Encode, Decode, LawfulCodec

/-- `@[json_name]` (`Json.Attr`): **one** field's member name, for a wire key
that is not a Lean identifier. Cloudflare names a deploy version's message
`workers/message`; the snake_case field beside it is renamed as usual, so the
two attributes compose and the explicit name wins over the type's renaming. -/
@[json_snake_case]
structure VersionAnnotations where
  workersMessage : Option String
  migrationTag : Option String

attribute [json_name "workers/message"] VersionAnnotations.workersMessage
deriving instance Encode, Decode, LawfulCodec for VersionAnnotations

/-- An inherited `@[json_name]`: the parent's projection carries the attribute,
and every structure that extends it writes the field under that name. -/
structure NamedParent where
  wireField : Nat

attribute [json_name "inherited"] NamedParent.wireField

structure NamedChild extends NamedParent where
  other : Nat
deriving instance Encode, Decode, LawfulCodec for NamedChild

/-! ## Recursive, nested and mutual types

Derived by well-founded recursion (`Json.Recursive`): no `partial def`, and
`deriving LawfulCodec` proves each round trip. One of every shape the handler
accepts: direct recursion, `List`/`Option`/`Array` of the type nested in one
another, a parameter, a structure, and a `mutual` block. -/

/-- Direct recursion. -/
inductive Tree where
  | leaf
  | node (l r : Tree)
  deriving Encode, Decode, LawfulCodec, BEq

/-- A rose tree: a parameter, and the type under `List`, `Option` and `Array`
of `List`. -/
inductive Rose (α : Type) where
  | node (val : α) (kids : List (Rose α)) (best : Option (Rose α)) (grid : Array (List (Rose α)))
  deriving Encode, Decode, LawfulCodec

/-- A recursive structure, with a list of optional children. -/
structure Dir where
  name : String
  subdirs : List Dir
  parent : Option Dir
  slots : List (Option Dir)
  deriving Encode, Decode, LawfulCodec

mutual
/-- An expression of a mutual pair: a block holds statements… -/
inductive Expr where
  | lit (n : Nat)
  | block (stmts : List Stmt)
  deriving Encode, Decode, LawfulCodec
/-- …and a statement holds expressions. -/
inductive Stmt where
  | eval (e : Expr)
  | assign (name : String) (e : Option Expr)
  deriving Encode, Decode, LawfulCodec
end

/-- A private recursive type: its auxiliaries are private too. -/
private inductive Forest where
  | grove (trees : Array Forest)
  deriving Encode, Decode, LawfulCodec

/-! ## The wire form, kernel-checked

The round trip cannot see the wire form — any injective encoding round-trips —
so the shapes a migration from `Lean.ToJson` relies on (the text it wrote, so a
recorded artefact reads back unchanged) are pinned here by `rfl`. -/

theorem point_wire : encode (⟨1, 2, none⟩ : Point) =
    .obj [("x", .num ⟨1, 0⟩), ("y", .num ⟨2, 0⟩)] := (rfl)

theorem color_wire_nullary : encode Color.red = .str "red" := (rfl)

theorem color_wire_fields : encode (Color.named "n" none) =
    .obj [("named", .obj [("name", .str "n")])] := (rfl)

theorem base_wire : encode (⟨7⟩ : Base) = .obj [("id", encodeIntString 7)] := (rfl)

/-- The snake_case member names, kernel-checked. -/
theorem toolMessage_wire : encode ({ toolCalls := ["f"], finishReason := some "stop", topP2 := 1 } : ToolMessage) =
    .obj [("tool_calls", .arr [.str "f"]), ("finish_reason", .str "stop"), ("top_p2", .num ⟨1, 0⟩)] := (rfl)

theorem delta_wire : encode (Delta.chunk "x" 0) =
    .obj [("chunk", .obj [("content_text", .str "x"), ("index_no", .num ⟨0, 0⟩)])] := (rfl)

/-- The per-field name and the type's snake_case, in one object: the explicit
name wins for its field, the transform applies to the others. -/
theorem versionAnnotations_wire :
    encode ({ workersMessage := some "formality-mono abc", migrationTag := some "v2" } :
      VersionAnnotations) =
    .obj [("workers/message", .str "formality-mono abc"), ("migration_tag", .str "v2")] := (rfl)

/-- An inherited field keeps the wire name its parent's projection declares;
the child's own field is written as usual. -/
theorem namedChild_wire : encode ({ toNamedParent := ⟨1⟩, other := 2 } : NamedChild) =
    .obj [("inherited", .num ⟨1, 0⟩), ("other", .num ⟨2, 0⟩)] := (rfl)

/-- A `none` labelled with an `Option α`: absent, as every `Option` member. -/
theorem labelled_wire : encode ({ item := 1, label := none } : Labelled Nat) =
    .obj [("item", .num ⟨1, 0⟩)] := (rfl)

/-! ## Omitted-default members (`@[json_omit_default]`)

A field marked on its projection is left off the wire when its value equals the
default its own `:=` declares, and absence reads back as that default
(`Json.Object`, "Omitted-default members"). The canonical form therefore omits
the member — `config_wire` is `rfl` — which is what lets a data file written
before the field existed still read (`compiled`, "an older Config"). -/

/-- Defaults on three of its four fields, each declared once: the codec and
the structure's own default argument read the same value. -/
structure Config where
  name : String
  retries : Nat := 3
  verbose : Bool := false
  tags : List String := []
  deriving Repr, DecidableEq

attribute [json_omit_default] Config.retries Config.verbose Config.tags
deriving instance Encode, Decode, LawfulCodec for Config

/-- A recursive structure with an omitted-default field whose own type is not
recursive (`weight : Nat := 0`): the default is a closed value, so the omission
travels through the bounded codec. (A *defaulted recursive* field would need
`DecidableEq` of the recursive type, which Lean cannot derive — README, "The
honest wall".) -/
structure Node where
  label : String
  weight : Nat := 0
  kids : List Node
  deriving Repr

attribute [json_omit_default] Node.weight
deriving instance Encode, Decode, LawfulCodec for Node

/-- A parameter used by an omitted-default field's type (`List α`): the codec
takes `[DecidableEq α]`, which is where the comparison with the default lives. -/
structure Tagged (α : Type) where
  value : α
  extra : List α := []
  deriving Repr

attribute [json_omit_default] Tagged.extra
deriving instance Encode, Decode, LawfulCodec for Tagged

/-- A default of `none` for an `Option` field of a parameter type: the default
term is the *value* `none`, not a reference to an auxiliary, and the
comparison needs `[DecidableEq α]` while the member codec needs `[NeverNull α]`
(the existing `Option` rule). -/
structure Opt (α : Type) where
  item : Option α := none
  deriving Repr

attribute [json_omit_default] Opt.item
deriving instance Encode, Decode, LawfulCodec for Opt

/-- The attribute on a *parent's* projection applies to a child's inherited
field: `structure Child extends Parent` has no child-side projection for `x`,
so `Parent.x` is the projection the codec reads through
(`Json.Derive.projectionOf?`). -/
structure Parent where
  x : Nat := 7
  deriving Repr, DecidableEq

attribute [json_omit_default] Parent.x

structure Child extends Parent where
  y : Nat := 0
  deriving Repr, DecidableEq

attribute [json_omit_default] Child.y
deriving instance Encode, Decode, LawfulCodec for Child

def config : Config := { name := "build", retries := 3, verbose := false, tags := [] }

def configSet : Config := { name := "build", retries := 5, verbose := true, tags := ["x"] }

/-- **The canonical form omits every defaulted member**: kernel-checked, so a
change to the derived encoder that starts writing them breaks the build. -/
theorem config_wire : encode config = .obj [("name", .str "build")] := (rfl)

/-- A defaulted member that differs is written, in field order. -/
theorem configSet_wire : encode configSet =
    .obj [("name", .str "build"), ("retries", .num ⟨5, 0⟩), ("verbose", .bool true),
      ("tags", .arr [.str "x"])] := (rfl)

/-- The same omission through the recursive encoder. -/
theorem node_wire : encode ({ label := "root", weight := 0, kids := [] } : Node) =
    .obj [("label", .str "root"), ("kids", .arr [])] := by
  simp [encode, Node.jsonEncode, Rec.EncFieldBelow.omitDefault, Rec.EncBelow.required,
    Rec.EncBelow.list, Rec.EncFieldBelow.plain, Rec.memberOfVal, encodeField]

/-- …and the parameter's `[DecidableEq]` binder: `Tagged Nat`'s encoder. -/
theorem tagged_wire : encode ({ value := 1, extra := [] } : Tagged Nat) =
    .obj [("value", .num ⟨1, 0⟩)] := (rfl)

/-- An inherited omitted default: the attribute on `Parent.x` is read for
`Child`, whose codec writes no member at all at the defaults. -/
theorem child_wire : encode (Child.mk ⟨7⟩ 0) = .obj [] := (rfl)

/-- A `none` default, in a parameter: omitted as no member (the member codec
would omit a `none` anyway, and the default rule agrees). -/
theorem opt_wire : encode ({ item := none } : Opt Nat) = .obj [] := (rfl)

/-! A recursive type's encoder is well-founded, so irreducible: its wire form
is pinned by unfolding it (`simp`), not by `rfl`. Still kernel-checked. -/

theorem tree_wire : encode (Tree.node .leaf .leaf) =
    .obj [("node", .obj [("l", .str "leaf"), ("r", .str "leaf")])] := by
  simp [encode, Tree.jsonEncode, Rec.EncBelow.required, Rec.memberOfVal, encodeTag]

/-- An absent `Option` member is absent, a `none` inside a `List` is `null`:
the flat rules, through the recursion. -/
theorem dir_wire : encode ({ name := "/", subdirs := [], parent := none, slots := [none] } : Dir) =
    .obj [("name", .str "/"), ("subdirs", .arr []), ("slots", .arr [.null])] := by
  simp [encode, Dir.jsonEncode, Rec.EncBelow.required, Rec.EncBelow.option, Rec.EncBelow.list,
    Rec.EncBelow.optionValue, Rec.EncFieldBelow.plain, Rec.memberOfVal, encodeField]

/-! ## The `Spec`: repeated names are refused, the last-wins reader is not -/

/-- A decoder of grants. -/
abbrev GrantDecoder := JsonValue → Except DecodeError Grant

/-- **The property**: whatever a decoder accepts is an object whose names are
pairwise distinct — so no RFC 8259 reader can read it differently. -/
def AcceptsOnlyUnique (dec : GrantDecoder) : Prop :=
  ∀ v g, dec v = .ok g → ∃ ms, v = .obj ms ∧ (names ms).Nodup

/-- The counter: read the last member of each name, as `JSON.parse` does. -/
def lastWins : GrantDecoder := decodeObjectWith .lastWins Grant.jsonReader

/-- `{"role":"user","user":"u","role":"admin"}`. -/
def escalation : JsonValue :=
  .obj [("role", .str "user"), ("user", .str "u"), ("role", .str "admin")]

/-- The last-wins reader reads the escalated role. Kernel-evaluated. -/
theorem lastWins_escalation : lastWins escalation = .ok ⟨"admin", "u"⟩ := (rfl)

/-- **`json-unique-names`, with teeth.** -/
def uniqueNamesSpec : Formality.Spec GrantDecoder where
  prop := AcceptsOnlyUnique
  impl := decode
  satisfies := fun _ _ h => decodeObject_ok_nodup h
  counter := lastWins
  rejects := fun h => by
    obtain ⟨ms, hv, hn⟩ := h escalation _ lastWins_escalation
    cases hv
    exact absurd hn (by decide)

/-- The derived decoder refuses the escalation document, naming the repeat.
Through `decodeObject_duplicate` and the repeat detector's equations, not by
evaluation: `Parse.firstRepeated` is formality-parse's procedure, hidden. -/
theorem decode_escalation :
    decode (α := Grant) escalation = .error (.here (.duplicate "role")) :=
  decodeObject_duplicate _ (by simp [names, Parse.firstRepeated_cons])

/-! ## What the handler refuses, pinned -/

namespace Refused

/-- The type under a container other than `List`, `Array`, `Option`. -/
inductive Paired where
  | leaf
  | node (p : Nat × Paired)

/--
error: deriving Json.Encode: field `p` of `JsonTest.Refused.Paired.node` contains a type of its own `mutual` block other than as that type (at its own parameters) under `List`, `Array` and `Option`:
  Nat × Paired
A total codec is derived only through those (formality-json's README, "The honest wall"). Write the instances by hand.
-/
#guard_msgs in
deriving instance Encode for Paired

/-- `Option` directly under `Option`, around the type itself. -/
inductive Doubled where
  | leaf
  | node (o : Option (Option Doubled))

/--
error: deriving Json.Decode: field `o` of `JsonTest.Refused.Doubled.node` has `Option` directly under `Option`, which has no lawful codec (`none` and `some none` are both `null`):
  Option (Option Doubled)
-/
#guard_msgs in
deriving instance Decode for Doubled

structure Named where
  name : String

/-- A recursive structure that extends another. -/
structure Extended extends Named where
  kids : List Extended

/--
error: deriving Json.Encode: `JsonTest.Refused.Extended` is recursive and extends another structure; a recursive structure's codec is derived from its own fields only. Write the parent's fields in it, or the instances by hand.
-/
#guard_msgs in
deriving instance Encode for Extended

/-- A recursive type with an encoder only. -/
inductive EncodeOnlyTree where
  | leaf
  | node (kids : List EncodeOnlyTree)
  deriving Encode

/--
error: deriving Json.LawfulCodec: `JsonTest.Refused.EncodeOnlyTree` has no derived Decode (`JsonTest.Refused.EncodeOnlyTree.jsonDecode`). `deriving LawfulCodec` proves the codec `deriving Encode, Decode` writes; derive those first, in the same clause or before.
-/
#guard_msgs in
deriving instance LawfulCodec for EncodeOnlyTree

inductive Unnamed where
  | c : Nat → Unnamed

/--
error: deriving Json.Encode: constructor `JsonTest.Refused.Unnamed.c` has an unnamed field (#1). Name its fields (`| c (x : …)`): a named field is a member `c: {"x": …}`.
-/
#guard_msgs in
deriving instance Encode for Unnamed

structure Dependent where
  n : Nat
  v : Fin n

/--
error: deriving Json.Decode: field `v` of `JsonTest.Refused.Dependent.mk` has a type that depends on an earlier field; a codec reads fields independently.
-/
#guard_msgs in
deriving instance Decode for Dependent

structure EncodeOnly where
  n : Nat
  deriving Encode

/--
error: deriving Json.LawfulCodec: `JsonTest.Refused.EncodeOnly` has no derived Decode (`JsonTest.Refused.EncodeOnly.jsonReader`). `deriving LawfulCodec` proves the codec `deriving Encode, Decode` writes; derive those first, in the same clause or before.
-/
#guard_msgs in
deriving instance LawfulCodec for EncodeOnly

/-- `Option (Option α)` has no lawful codec (`some none` and `none` are both
`null`), so a type with such a field cannot derive `LawfulCodec`: the law is
refused, not assumed. -/
structure Ambiguous where
  o : Option (Option Nat)
  deriving Encode, Decode

/--
error: failed to synthesize instance of type class
  LawfulField (Option (Option Nat))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
deriving instance LawfulCodec for Ambiguous

/-- Two fields that `@[json_snake_case]` maps to one member. -/
@[json_snake_case]
structure Clash where
  fooBar : Nat
  foo_bar : Nat

/--
error: deriving Json.Encode: fields `fooBar` and `foo_bar` of `JsonTest.Refused.Clash.mk` are both the member "foo_bar" on the wire (`@[json_snake_case]` or `@[json_name]` gave both that name). Rename one.
-/
#guard_msgs in
deriving instance Encode for Clash

/-! ### `@[json_omit_default]`, refused where it is applied -/

/-- A field with no default. -/
structure NoDefault where
  x : Nat

/--
has no default value
-/
#guard_msgs (substring := true) in
attribute [json_omit_default] NoDefault.x

/-- A default that depends on an earlier field: absence could not be read as
it without that field. -/
structure DependentDefault where
  n : Nat
  m : Nat := n + 1

/--
depends on another field
-/
#guard_msgs (substring := true) in
attribute [json_omit_default] DependentDefault.m

/-- The attribute on a declaration that is not a structure field's projection. -/
def notAField : Nat := 1

/--
is not a structure field's projection
-/
#guard_msgs (substring := true) in
attribute [json_omit_default] notAField

-- The attribute carries no default of its own: a payload would be a second
-- copy that could disagree with the field's `:=`.
/--
takes no argument
-/
#guard_msgs (substring := true) in
attribute [json_omit_default 3] NoDefault.x

-- A global fact cannot be scoped to one file.
/--
is global
-/
#guard_msgs (substring := true) in
attribute [local json_omit_default] DependentDefault.n

/-- A function-typed field: its default is a value of its type (so the
attribute is accepted), but no codec exists for a function type at all, so the
derivation refuses it, naming the field's type. -/
structure FnField where
  f : Nat → Nat := fun _ => 0

attribute [json_omit_default] FnField.f

/--
failed to synthesize instance of type class
  Encode (Nat → Nat)
-/
#guard_msgs (substring := true) in
deriving instance Encode for FnField

/-! ### `@[json_name]`, refused where it is applied -/

-- The attribute on a declaration that is not a structure field's projection.
/--
is not a structure field's projection
-/
#guard_msgs (substring := true) in
attribute [json_name "x"] notAField

-- A global fact cannot be scoped to one file.
/--
is global
-/
#guard_msgs (substring := true) in
attribute [local json_name "x"] NoDefault.x

/-- Two fields given one explicit member name. -/
structure NamedClash where
  a : Nat
  b : Nat

attribute [json_name "same"] NamedClash.a
attribute [json_name "same"] NamedClash.b

/--
error: deriving Json.Encode: fields `a` and `b` of `JsonTest.Refused.NamedClash.mk` are both the member "same" on the wire (`@[json_snake_case]` or `@[json_name]` gave both that name). Rename one.
-/
#guard_msgs in
deriving instance Encode for NamedClash

end Refused

/-! ## Values -/

def point : Point := ⟨-3, 4, none⟩
def account : Account :=
  { id := 18446744073709551615, owner := "ünïcödé \"q\"", balance := ⟨-12345, 2⟩,
    tags := #["a", "b"], limits := (-128, -9223372036854775808) }
def outer : Outer :=
  { point := ⟨1, 2, some "p"⟩, color := .rgb 1 2 255,
    box := ⟨.red, [.green, .named "x" (some 7), .named "y" none]⟩,
    maybe := some .green, either := .inr "s", account := account }

/-- A left spine of depth `n`: `node (node (… leaf …) leaf) leaf`. -/
def spine : Nat → Tree
  | 0 => .leaf
  | n + 1 => .node (spine n) .leaf

/-- The text of `spine n`, written out by hand (`encodeText` will not write it
beyond the parser's depth bound). -/
def spineText (n : Nat) : String :=
  String.join (List.replicate n "{\"node\":{\"l\":") ++ "\"leaf\"" ++
    String.join (List.replicate n ",\"r\":\"leaf\"}}")

def rose : Rose Nat :=
  .node 1 [.node 2 [] none #[], .node 3 [] (some (.node 4 [] none #[])) #[]] none
    #[[], [.node 5 [] none #[]]]
def dir : Dir :=
  { name := "/", subdirs := [{ name := "etc", subdirs := [], parent := none, slots := [] }],
    parent := none, slots := [none, some { name := "tmp", subdirs := [], parent := none, slots := [] }] }
def program : Expr := .block [.eval (.lit 1), .assign "x" (some (.block [.assign "y" none]))]

/-- Encode, print, parse, decode, encode, print: the compiled path end to end,
compared by text (the printer is injective on values: `JsonValue.parse_print`). -/
def roundTrips {α : Type} [Encode α] [Decode α] (name : String) (a : α) : CheckM Unit := do
  match encodeText a with
  | none => failWith name "did not print"
  | some s =>
    check s!"{name}: decodeText (encodeText a) re-encodes to the same text"
      ((decodeText s : Except ReadError α).toOption.bind encodeText == some s)

/-- The refusal `decodeText s` gives at type `α`, rendered. -/
def refusal (α : Type) [Decode α] (s : String) : String :=
  match (decodeText s : Except ReadError α) with
  | .ok _ => "accepted"
  | .error e => toString e

def compiled : CheckM Unit := do
  roundTrips "Point, label absent" point
  roundTrips "Point, label present" ({ point with label := some "x" } : Point)
  checkEq "Point prints in field order, an absent Option left out" (encodeText point)
    (some "{\"x\":-3,\"y\":4}")
  checkEq "Outer prints as Lean's ToJson would (tagged constructors, UInt64 as a string)"
    (encodeText outer)
    (some ("{\"point\":{\"x\":1,\"y\":2,\"label\":\"p\"},\"color\":{\"rgb\":{\"r\":1,\"g\":2,\"b\":255}}," ++
      "\"box\":{\"item\":\"red\",\"items\":[\"green\",{\"named\":{\"name\":\"x\",\"alpha\":7}}," ++
      "{\"named\":{\"name\":\"y\"}}]},\"maybe\":\"green\",\"either\":{\"inr\":\"s\"}," ++
      "\"account\":{\"id\":\"18446744073709551615\",\"owner\":\"ünïcödé \\\"q\\\"\"," ++
      "\"balance\":-123.45,\"tags\":[\"a\",\"b\"],\"limits\":[-128,\"-9223372036854775808\"]}}"))
  roundTrips "Outer" outer
  roundTrips "Account (UInt64 max, Int64 min, a negative Decimal, escapes)" account
  checkEq "an Option member reads none from null as from absence"
    (refusal Point "{\"x\":1,\"y\":2,\"label\":null}") "accepted"
  checkEq "1.0 is an integer" (refusal Point "{\"x\":1.0,\"y\":2E+0}") "accepted"
  checkEq "members in any order" (refusal Point "{\"y\":2,\"x\":1}") "accepted"
  checkEq "unknown members are ignored (closed-world is the schema's job)"
    (refusal Point "{\"x\":1,\"y\":2,\"z\":[]}") "accepted"
  check "the explicit wire name is the member the decoder reads"
    (match (decodeText "{\"workers/message\":\"m\"}" : Except ReadError VersionAnnotations) with
      | .ok a => a.workersMessage == some "m" && a.migrationTag == none
      | .error _ => false)
  check "the field's Lean name is not the wire name (an unknown member, ignored)"
    (match (decodeText "{\"workersMessage\":\"m\"}" : Except ReadError VersionAnnotations) with
      | .ok a => a.workersMessage == none
      | .error _ => false)
  roundTrips "VersionAnnotations (a per-field wire name)"
    ({ workersMessage := some "formality-mono abc", migrationTag := none } : VersionAnnotations)
  roundTrips "NamedChild (an inherited per-field wire name)"
    ({ toNamedParent := ⟨1⟩, other := 2 } : NamedChild)
  roundTrips "Tree" (Tree.node .leaf (.node .leaf .leaf))
  roundTrips "Rose Nat (List, Option, Array of List, nested)" rose
  roundTrips "Dir (a recursive structure, List (Option Dir))" dir
  roundTrips "Expr (a mutual block)" program
  roundTrips "Forest (private, through Array)" (Forest.grove #[.grove #[], .grove #[.grove #[]]])
  checkEq "Tree prints as a flat tagged type would" (encodeText (Tree.node .leaf (.node .leaf .leaf)))
    (some "{\"node\":{\"l\":\"leaf\",\"r\":{\"node\":{\"l\":\"leaf\",\"r\":\"leaf\"}}}}")
  checkEq "Rose prints its List, Option (absent when none) and Array of List as a flat type would"
    (encodeText rose)
    (some ("{\"node\":{\"val\":1,\"kids\":[{\"node\":{\"val\":2,\"kids\":[],\"grid\":[]}}," ++
      "{\"node\":{\"val\":3,\"kids\":[],\"best\":{\"node\":{\"val\":4,\"kids\":[],\"grid\":[]}}," ++
      "\"grid\":[]}}],\"grid\":[[],[{\"node\":{\"val\":5,\"kids\":[],\"grid\":[]}}]]}}"))
  checkEq "Dir prints a None in a list as null, an absent Option member not at all"
    (encodeText dir)
    (some ("{\"name\":\"/\",\"subdirs\":[{\"name\":\"etc\",\"subdirs\":[],\"slots\":[]}]," ++
      "\"slots\":[null,{\"name\":\"tmp\",\"subdirs\":[],\"slots\":[]}]}"))
  checkEq "Expr prints across the mutual block" (encodeText program)
    (some ("{\"block\":{\"stmts\":[{\"eval\":{\"e\":{\"lit\":{\"n\":1}}}}," ++
      "{\"assign\":{\"name\":\"x\",\"e\":{\"block\":{\"stmts\":[{\"assign\":{\"name\":\"y\"}}]}}}}]}}"))
  checkEq "a recursive Option member reads none from null" (refusal Dir "{\"name\":\"a\",\"subdirs\":[],\"parent\":null,\"slots\":[]}") "accepted"
  -- Deep: through text up to the parser's nesting bound (a spine of 255 is 511
  -- JSON levels; the parser's bound is `defaultMaxDepth` = 512), and beyond it
  -- through values, where no parser bounds the depth.
  roundTrips "a spine of depth 255, through text" (spine 255)
  check "a spine of depth 256 does not print (beyond the parser's depth bound, so it would not read back)"
    (encodeText (spine 256)).isNone
  check "a spine of depth 100000 round-trips as a value (no depth limit in the decoder)"
    (match (decode (encode (spine 100000)) : Except DecodeError Tree) with
      | .ok t => t == spine 100000
      | .error _ => false)
  check "Raw keeps a repeated name"
    ((decodeText "{\"a\":1,\"a\":2}" : Except ReadError Raw).toOption.map (·.value) ==
      some (.obj [("a", .num ⟨1, 0⟩), ("a", .num ⟨2, 0⟩)]))
  -- `@[json_omit_default]`: the member is absent at its default, the canonical
  -- text omits it, and a text written before the field existed still reads.
  roundTrips "Config (defaulted members at their defaults)" config
  roundTrips "Config (defaulted members differing)" configSet
  checkEq "Config writes only the fields that differ from their defaults"
    (encodeText config) (some "{\"name\":\"build\"}")
  check "the pre-default text of a Config reads, every default filled"
    (match (decodeText "{\"name\":\"build\"}" : Except ReadError Config) with
      | .ok c => c.name == "build" && c.retries == 3 && c.verbose == false && c.tags == []
      | .error _ => false)
  check "the canonical reader accepts the pre-default text"
    (match (readCanonical "{\"name\":\"build\"}" : Except CanonicalError Config) with
      | .ok c => c.name == "build" && c.retries == 3 && c.verbose == false && c.tags == []
      | .error _ => false)
  checkEq "…and refuses the same value spelt with a default member"
    (match (readCanonical "{\"name\":\"build\",\"retries\":3}" : Except CanonicalError Config) with
      | .error .notCanonical => "notCanonical"
      | .error (.read _) => "read error"
      | .ok _ => "accepted")
    "notCanonical"
  check "the plain decoder reads a default member written out (tolerant, not canonical)"
    (match (decodeText "{\"name\":\"build\",\"retries\":3}" : Except ReadError Config) with
      | .ok c => c.retries == 3
      | .error _ => false)
  checkEq "a non-default value keeps its member, in field order"
    (encodeText configSet) (some "{\"name\":\"build\",\"retries\":5,\"verbose\":true,\"tags\":[\"x\"]}")
  roundTrips "Node (a recursive type, a plain field omitted at its default)"
    ({ label := "a", weight := 0, kids := [{ label := "b", weight := 7, kids := [] }] } : Node)
  roundTrips "Tagged Nat (a parameter under an omitted default)" ({ value := 1, extra := [] } : Tagged Nat)
  roundTrips "Child (an inherited omitted default)" (Child.mk ⟨7⟩ 0)
  checkEq "an inherited omitted default is omitted, and the object is empty"
    (encodeText (Child.mk ⟨7⟩ 0)) (some "{}")
  roundTrips "Opt Nat (a none default on a parameter)" ({ item := none } : Opt Nat)
  check "a non-default Option value is written, and the default is absent"
    (encodeText ({ item := some 4 } : Opt Nat) == some "{\"item\":4}" &&
      encodeText ({ item := none } : Opt Nat) == some "{}")

def refusals : CheckM Unit := do
  checkEq "a repeated name at the root"
    (refusal Point "{\"x\":1,\"y\":2,\"x\":3}") "at the root: the member name \"x\" appears more than once"
  checkEq "a repeated name in a nested object, located"
    (refusal Outer ("{\"point\":{\"x\":1,\"y\":2,\"y\":3}}"))
    "at /point: the member name \"y\" appears more than once"
  checkEq "a repeated name in a constructor's payload"
    (refusal Color "{\"rgb\":{\"r\":1,\"g\":2,\"b\":3,\"r\":4}}")
    "at /rgb: the member name \"r\" appears more than once"
  checkEq "a JsonValue with a repeat anywhere"
    (refusal JsonValue "[0,{\"k\":[{\"a\":1,\"a\":1}]}]")
    "at /1/k/0: the member name \"a\" appears more than once"
  checkEq "the escalation document, as text"
    (refusal Grant "{\"role\":\"user\",\"user\":\"u\",\"role\":\"admin\"}")
    "at the root: the member name \"role\" appears more than once"
  checkEq "a missing member" (refusal Point "{\"x\":1}") "at /y: required member is missing"
  checkEq "a fraction for an integer" (refusal Point "{\"x\":1.5,\"y\":2}") "at /x: expected an integer"
  checkEq "a negative Nat" (refusal Point "{\"x\":1,\"y\":-2}") "at /y: out of range (expected 0 ≤ n)"
  checkEq "UInt8 out of range, deep"
    (refusal Color "{\"rgb\":{\"r\":1,\"g\":256,\"b\":3}}") "at /rgb/g: out of range (expected 0 ≤ n ≤ 255)"
  checkEq "a wrong kind" (refusal Point "{\"x\":\"1\",\"y\":2}") "at /x: expected a number, found a string"
  checkEq "not an object" (refusal Point "[1,2]") "at the root: expected an object, found an array"
  checkEq "an unknown constructor" (refusal Color "\"blue\"") "at the root: unknown constructor tag \"blue\""
  checkEq "a tagged object with two members"
    (refusal Color "{\"red\":{},\"green\":{}}")
    "at the root: expected a constructor tag: a string, or an object with exactly one member"
  checkEq "a constructor with fields, written as a bare tag"
    (refusal Color "\"rgb\"")
    "at the root: expected a constructor tag: a string, or an object with exactly one member"
  checkEq "a pair of the wrong length" (refusal (Nat × Nat) "[1,2,3]")
    "at the root: expected an array of 2 elements, found 3"
  checkEq "UInt64 as a number (it must be a string)" (refusal Base "{\"id\":1}")
    "at /id: expected a string, found a number"
  checkEq "UInt64 beyond its range" (refusal Base "{\"id\":\"18446744073709551616\"}")
    "at /id: out of range (expected 0 ≤ n ≤ 18446744073709551615)"
  checkEq "a list element, located" (refusal (List Nat) "[1,2,-3]") "at /2: out of range (expected 0 ≤ n)"
  checkEq "a member name with / and ~ in the pointer"
    (refusal (Box Nat) "{\"item\":1,\"items\":[1,\"x\"]}") "at /items/1: expected a number, found a string"
  -- Recursive types: the same refusals, located through the recursion.
  checkEq "a recursive type: a wrong kind deep inside, located"
    (refusal (Rose Nat) ("{\"node\":{\"val\":1,\"kids\":[{\"node\":{\"val\":2,\"kids\":[],\"grid\":[]}}," ++
      "{\"node\":{\"val\":3,\"kids\":[],\"grid\":[[{\"node\":{\"val\":\"4\",\"kids\":[],\"grid\":[]}}]]}}],\"grid\":[]}}"))
    "at /node/kids/1/node/grid/0/0/node/val: expected a number, found a string"
  checkEq "a recursive type: a missing member under an Option"
    (refusal Dir "{\"name\":\"/\",\"subdirs\":[],\"slots\":[],\"parent\":{\"name\":\"p\",\"slots\":[]}}")
    "at /parent/subdirs: required member is missing"
  checkEq "a recursive type: a repeated name deep inside"
    (refusal Dir "{\"name\":\"/\",\"subdirs\":[{\"name\":\"a\",\"subdirs\":[],\"slots\":[],\"name\":\"b\"}],\"slots\":[]}")
    "at /subdirs/0: the member name \"name\" appears more than once"
  checkEq "a mutual block: an unknown tag in the other type"
    (refusal Expr "{\"block\":{\"stmts\":[{\"eval\":{\"e\":{\"lit\":{\"n\":1}}}},\"halt\"]}}")
    "at /block/stmts/1: unknown constructor tag \"halt\""
  checkEq "a recursive type: a bare tag for a constructor with fields, deep"
    (refusal Tree "{\"node\":{\"l\":\"leaf\",\"r\":\"node\"}}")
    "at /node/r: expected a constructor tag: a string, or an object with exactly one member"
  check "a spine of depth 256 as text is refused by the parser (513 levels), before any decoding"
    ((decodeText (spineText 256) : Except ReadError Tree) matches .error (.parse _))
  check "…and the same text at depth 255 reads"
    ((decodeText (spineText 255) : Except ReadError Tree) matches .ok _)
  -- The two counts, reconciled: a spine of tree depth `n` is a JSON text of
  -- depth `2·n + 1` in formality-rfc8259's convention (`JsonValue.depth`, a
  -- scalar is 1), so 255 is 511 ≤ `defaultMaxDepth` and 256 is 513 > it. The
  -- exact boundary (512, even) is pinned in formality-rfc8259's own suite.
  checkEq "a spine of tree depth 255 is JSON depth 511 (formality-rfc8259's count)"
    ((Rfc8259.JsonValue.parse (spineText 255)).toOption.map Rfc8259.JsonValue.depth)
    (some 511)
  check "not a JSON text" ((decodeText "{\"x\":1,}" : Except ReadError Point) matches .error (.parse _))
  check "a second document is refused" ((decodeText "{} {}" : Except ReadError Raw) matches .error (.parse _))
  checkEq "the Spec's counter reads the escalated role"
    ((lastWins escalation).toOption.map (·.role)) (some "admin")

def pointerEscaping : CheckM Unit := do
  checkEq "RFC 6901 escaping: ~ as ~0, / as ~1"
    (DecodeError.pointer { path := [.member "a/b", .member "m~n", .index 3], reason := .missing })
    "/a~1b/m~0n/3"

/-! ## Depth bounds in the type

`deriving Json.EncodeDepth` computes each type's nesting bound; the examples
pin the bound **tight** (a looser one would still be a true `EncodeDepth`, so
only these catch a handler that over-counts — mutation D1), and
`encodeTextTotal` writes without an `Option`. -/

namespace Depth

open Rfc8259 (JsonValue defaultMaxDepth)
open Rfc8259.JsonValue (Bounded)

structure Pt where
  x : Int
  label : Option String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.EncodeDepth

inductive Shape where
  | dot
  | poly (pts : List Pt) (name : String)
  deriving Json.Encode, Json.EncodeDepth

structure Wrap (α : Type) where
  item : α
  more : Array α
  deriving Json.Encode, Json.EncodeDepth

/-- A field whose depth no type knows, carried with its bound. -/
structure Echo where
  args : Bounded 100
  deriving Json.Encode, Json.EncodeDepth

/-- `{"x":1,"label":"a"}`: two levels. -/
example : Json.depthOf Pt = 2 := by decide
/-- `{"poly":{"pts":[{…}],"name":…}}`: the members' bound (`[Pt]`, 3) plus the tag and the payload object. -/
example : Json.depthOf Shape = 5 := by decide
/-- A parameter's bound flows through: `{"item":Pt,"more":[Pt]}`. -/
example : Json.depthOf (Wrap Pt) = 4 := by decide
example : Json.depthOf Echo = 101 := by decide
/-- The base table. -/
example : Json.depthOf (List (Option (Nat × String))) = 3 := by decide

/-- **Total writing**: no `Option`; the obligation `depthOf Shape ≤ 512` was
discharged by `decide` at this call. -/
def shapeText : String := Json.encodeTextTotal (Shape.poly [⟨1, some "a\nb"⟩] "p")


/-- The envelope pattern MCP uses: a typed result `k` levels down, its bound
`d + k` checked against the parser's at the call. -/
def envelope {α : Type} [Json.Encode α] {d : Nat} [Json.EncodeDepth α d] (a : α)
    (h : d + 2 ≤ defaultMaxDepth := by decide) : Bounded defaultMaxDepth :=
  (Bounded.obj [("result", Bounded.obj [("v", Json.encodeBounded a)])]).weaken (by omega)


/-- A recursive type has no bound, and the handler says so. -/
inductive Tree where
  | leaf
  | node (kids : List Tree)
  deriving Json.Encode

/--
error: deriving Json.EncodeDepth: `JsonTest.Depth.Tree` is recursive, so its JSON nests as deep as the value does and no type-level bound exists. Hold the encoded value as `Rfc8259.JsonValue.Bounded d` from `Bounded.check? d (Json.encode v)` — the one run-time check, whose refusal the caller answers — or bound the recursion in the type.
-/
#guard_msgs in
deriving instance Json.EncodeDepth for Tree

/-- A `JsonValue` field has no bound: no instance, so no derived one — the
refusal names the field's type. Hold a `Bounded k` instead (`Echo`). -/
structure Loose where
  v : JsonValue
  deriving Json.Encode

/--
error: failed to synthesize instance of type class
  EncodeFieldDepth JsonValue ?m.9

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
deriving instance Json.EncodeDepth for Loose

def bounded : CheckM Unit := do
  checkEq "a derived inductive, written total" shapeText
    "{\"poly\":{\"pts\":[{\"x\":1,\"label\":\"a\\nb\"}],\"name\":\"p\"}}"
  checkEq "a typed result two levels down an envelope" (envelope (⟨1, none⟩ : Pt)).print
    "{\"result\":{\"v\":{\"x\":1}}}"
  check "encodeTextTotal is encodeText's text" (some (Json.encodeTextTotal (⟨-3, none⟩ : Pt))
    == Json.encodeText (⟨-3, none⟩ : Pt))
  check "Bounded.parse reads within its budget" ((Bounded.parse "[[1]]" 3).toOption.map (·.val)
    == some (.arr [.arr [.num ⟨1, 0⟩]]))
  check "Bounded.parse refuses one level past its budget" ((Bounded.parse "[[1]]" 2).toOption.isNone)
  check "Bounded.check? refuses a value past its bound" ((Bounded.check? 2 (.arr [.arr [.null]])).isNone)
  check "Decode (Bounded d) refuses a value past d, typed"
    ((Json.decode (.arr [.arr [.null]]) : Except DecodeError (Bounded 2)) matches
      .error { reason := .tooDeep 2, .. })
  check "…and reads one within it"
    ((Json.decode (.arr [.null]) : Except DecodeError (Bounded 2)).toOption.map (·.val) == some (.arr [.null]))
  check "Decode (Bounded d) refuses a repeated name, as Decode JsonValue does (Json.bounded_decode_ok)"
    ((Json.decode (.obj [("a", .null), ("a", .null)]) : Except DecodeError (Bounded 3)) matches
      .error { reason := .duplicate "a", .. })

end Depth

end JsonTest

open JsonTest in
public def main : IO UInt32 :=
  Check.main "jsontest"
    [("compiled round trips and acceptances", compiled),
     ("refusals, located", refusals),
     ("JSON Pointer", pointerEscaping),
     ("depth bounds", Depth.bounded)]
