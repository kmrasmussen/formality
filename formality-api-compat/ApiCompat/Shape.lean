-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Instances

public section
@[expose] section

/-
  ApiCompat.Shape — the wire shape of a route's input or output, and what it
  means for a JSON value to be ACCEPTED as one.

  This is the model the compatibility relation (`ApiCompat.Compatible`) is proved
  against. It is deliberately not `Json.Schema`:

  * `Json.Schema` is a record of eleven optional fields, most combinations of
    which `deriving ApiType` never emits (`prefixItems` beside `properties`, a
    `oneOf` with a `type`, ...). A model in which those combinations cannot be
    written is one whose theorems are about what the framework emits, not about
    what upstream's record can hold.
  * `Json.Schema` cannot say the one thing the compatibility question turns on:
    **who refuses an unknown key.** That is not a property of the schema at
    all, it is a property of the READER — the server's validator refuses it, a
    derived decoder ignores it, a constructor-tag decoder refuses it. `Extra`
    carries it, and `Reader` picks the side.

  `Shape.ofSchema` translates the fragment `deriving ApiType` emits and REFUSES
  the rest (recursive `$ref`s, tuples, bounded floats), so a schema outside the
  model is reported as unmodelled rather than approximated.

  ## What was measured, and is modelled here (2026-10-14, Lean 4.33)

  Measured by evaluating the real decoders — a differential suite over them,
  which re-checks every line below on every run:

  | input | reader | result |
  |---|---|---|
  | structure, extra key | derived `FromJson` (both derivers) | **ignored** |
  | structure, `Option` field absent / `null` | derived `FromJson` | `none` / `none` |
  | structure, extra key | server (`validateJson`, closed schema) | **refused** ("Unknown property") |
  | constructor tag object `{"circle": …, "x": 1}` | derived `FromJson` | **refused** ("no inductive tag found") |
  | named-argument payload `{"circle": {"r": 2, "x": 1}}` | derived `FromJson` | extra key **ignored** |
  | `1.0` as `Nat` | `FromJson Nat` | refused (mantissa 10, exponent 1) |
  | `-1` as `Nat` | `FromJson Nat` | refused — but upstream's `Nat` schema said `integer` with no bound |
  | `1.5` against `integer` | upstream `validateJson` | **accepted** (it checks only range) |
  | `"blue"` as an enum without that case | derived `FromJson` | refused |
  | tuple `[1, "a", 3]` as `Nat × String` | `FromJson` | refused (exact arity), while `validateJson` allows extra items |

  The `Nat` row was a schema that claimed more than the decoder accepted, so a
  compatibility check over schemas could not see `Int → Nat` narrowing at all.
  It is closed in formality-json-schema (`Nat` publishes `minimum: 0`,
  `Json.Schema.nat_minimum`; until 2026-11-12 the framework published it).

  ## Since 2026-11-12: the stack's JSON

  The readers are formality-json's decoders and formality-json-schema's
  validator, over `Rfc8259.JsonValue`. Three rows above changed, each
  re-measured by the same differential suite:

  | input | reader | result now |
  |---|---|---|
  | `1.0` as `Nat` | `Decode Nat` | **accepted** — an integer *value* (JSON Schema's `integer`) |
  | `1.5` against `integer` | `validate` | **refused** — "Not an integer" |
  | an object naming a member twice | every reader | **refused** (`json-unique-names`; `Lean.Json` collapsed it last-wins) |

  So `.int` accepts an integer value in any spelling (`Json.integral?`), and an
  object is accepted only with distinct names — what both readers do.
-/

open Rfc8259 (JsonValue)

namespace ApiCompat

/-! ## Readers -/

/-- Who is reading a value. The compatibility question is never "do these two
schemas agree" — it is "does THIS reader accept what THAT writer may send", and
the two readers in an HTTP exchange disagree about unknown keys. -/
inductive Reader where
  /-- The server: `validateJson` against the route's schema, then the derived
  decoder. What a request must get past. -/
  | server
  /-- A client: the derived decoder alone. What a response must get past.
  Nothing on a client validates a response against a schema. -/
  | client
  deriving DecidableEq, Repr, Inhabited

/-- **Which way a value travels**: in a request (what the server READS — a
request body, an MCP tool's arguments) or a response (what it WRITES — a
response body, an MCP tool's `structuredContent`). The two have opposite
publication rules (`Direction.published`). -/
inductive Direction where
  | request
  | response
  deriving DecidableEq, Repr, Inhabited

/-- Who refuses a key an object does not declare. -/
inductive Extra where
  /-- A constructor-tag object (`{"circle": {...}}`): the validator refuses an
  extra key AND so does the derived decoder ("no inductive tag found"). -/
  | tagged
  /-- A structure: the server's closed-world schema refuses an extra key; a
  derived decoder ignores it. -/
  | closed
  /-- `@[open_world]`: both admit it. -/
  | «open»
  deriving DecidableEq, Repr, Inhabited

/-- Does this reader refuse a key the object does not declare? -/
def Extra.refuses : Reader → Extra → Bool
  | _, .tagged => true
  | .server, .closed => true
  | .client, .closed => false
  | _, .open => false

/-! ## Shapes -/

mutual
/-- The wire shape of a JSON value, over exactly the fragment `deriving ApiType`
emits. A mutual block with explicit list types (rather than `List Shape`) so
that every function and proof below is plain structural recursion. -/
inductive Shape where
  /-- Any JSON at all (a `JsonValue` or `Json.Raw` field). -/
  | any
  | null
  | bool
  /-- Any JSON number (`Decimal`). -/
  | num
  /-- A string; `some cases` restricts it to an enumeration. -/
  | str (enum : Option (List String))
  /-- An integer — a number whose VALUE is an integer (`1`, `1.0`, `1E+03`:
`Json.integral?`), which is what every decoder and the validator require —
  within inclusive bounds. The bounds ARE the integer
  format: `Nat` is `[0, ∞)`, `Int` unbounded, `Int64` `[-2^63, 2^63-1]`. -/
  | int (lo hi : Option Int)
  | arr (item : Shape)
  | obj (fields : Fields) (extra : Extra)
  /-- Any one of these (upstream's `oneOf`, which validates as `anyOf`). -/
  | oneOf (alts : Alts)
  deriving Inhabited

/-- An object's declared fields: wire name, whether it is required, its shape. -/
inductive Fields where
  | nil
  | cons (name : String) (required : Bool) (shape : Shape) (rest : Fields)

/-- The alternatives of a `oneOf`, in order. -/
inductive Alts where
  | nil
  | cons (shape : Shape) (rest : Alts)
end

/-- The first declaration of a field, if any. -/
def Fields.find? : Fields → String → Option (Bool × Shape)
  | .nil, _ => none
  | .cons n r s rest, k => if n = k then some (r, s) else rest.find? k

def Fields.declares (fs : Fields) (k : String) : Bool := (fs.find? k).isSome

def Fields.toList : Fields → List (String × Bool × Shape)
  | .nil => []
  | .cons n r s rest => (n, r, s) :: rest.toList

def Fields.ofList : List (String × Bool × Shape) → Fields
  | [] => .nil
  | (n, r, s) :: rest => .cons n r s (ofList rest)

def Alts.toList : Alts → List Shape
  | .nil => []
  | .cons s rest => s :: rest.toList

def Alts.ofList : List Shape → Alts
  | [] => .nil
  | s :: rest => .cons s (ofList rest)

mutual
/-- Number of nodes. The compatibility checker's fuel is the sum of two sizes,
which bounds its recursion depth. -/
def Shape.size : Shape → Nat
  | .arr i => i.size + 1
  | .obj fs _ => fs.size + 1
  | .oneOf as => as.size + 1
  | _ => 1
def Fields.size : Fields → Nat
  | .nil => 0
  | .cons _ _ s rest => s.size + rest.size
def Alts.size : Alts → Nat
  | .nil => 0
  | .cons s rest => s.size + rest.size
end

/-- The shape's outermost constructor, for a human. -/
def Shape.head : Shape → String
  | .any => "any"
  | .null => "null"
  | .bool => "boolean"
  | .num => "number"
  | .str none => "string"
  | .str (some _) => "enum"
  | .int .. => "integer"
  | .arr _ => "array"
  | .obj .. => "object"
  | .oneOf _ => "oneOf"

/-! ## Acceptance -/

/-- The value of key `k`, if `v` is an object that has one. -/
def field? (v : JsonValue) (k : String) : Option JsonValue := v.lookup k

mutual
/-- **Reader `r` accepts `v` as shape `s`.** The relation every compatibility
theorem is stated against.

`Accept .server s` doubles as what a CONFORMING WRITER emits: an encoder whose
output the server would admit. That is the claim the differential suite checks
(`toJson x` of every generated value is accepted), not something proved here —
see `test/ApiCompatTest.lean`.

Defined over the stack's own `JsonValue`, so the theorems quantify over the
values the framework actually handles rather than over a model of them. Objects
are read only through `field?`, and accepted only with distinct names (both
readers refuse a repeat), so the first-wins `field?` is every reader's reading. -/
def Accept (r : Reader) : Shape → JsonValue → Prop
  | .any, _ => True
  | .null, v => v = .null
  | .bool, v => ∃ b, v = .bool b
  | .num, v => ∃ n, v = .num n
  | .str e, v => ∃ s, v = .str s ∧ ∀ l, e = some l → s ∈ l
  | .int lo hi, v => ∃ (d : Rfc8259.Decimal) (m : Int), v = .num d ∧ Json.integral? d = some m ∧
      (∀ l, lo = some l → l ≤ m) ∧ (∀ h, hi = some h → m ≤ h)
  | .arr item, v => ∃ xs : List JsonValue, v = .arr xs ∧ ∀ x ∈ xs, Accept r item x
  | .obj fs ex, v => (∃ kvs, v = .obj kvs ∧ (kvs.map (·.1)).Nodup) ∧ FieldsAccept r fs v ∧
      (ex.refuses r = true → ∀ k x, field? v k = some x → fs.declares k = true)
  | .oneOf as, v => AltsAccept r as v

/-- Every declared field: present if required, and accepted if present. -/
def FieldsAccept (r : Reader) : Fields → JsonValue → Prop
  | .nil, _ => True
  | .cons n req s rest, v =>
      (req = true → (field? v n).isSome = true) ∧
      (∀ x, field? v n = some x → Accept r s x) ∧
      FieldsAccept r rest v

/-- Some alternative accepts it. -/
def AltsAccept (r : Reader) : Alts → JsonValue → Prop
  | .nil, _ => False
  | .cons s rest, v => Accept r s v ∨ AltsAccept r rest v
end

/-- What a conforming writer of shape `s` may send. -/
abbrev Emits (s : Shape) (v : JsonValue) : Prop := Accept .server s v

/-- The declaration `find?` returns is one `FieldsAccept` covered. -/
theorem FieldsAccept.of_find {r : Reader} {v : JsonValue} :
    ∀ {fs : Fields} {k : String} {req : Bool} {s : Shape},
      FieldsAccept r fs v → fs.find? k = some (req, s) →
      (req = true → (field? v k).isSome = true) ∧ (∀ x, field? v k = some x → Accept r s x)
  | .nil, _, _, _, _, h => by simp [Fields.find?] at h
  | .cons n rq sh rest, k, req, s, hf, h => by
    simp only [FieldsAccept] at hf
    simp only [Fields.find?] at h
    split at h
    · cases h; subst_vars; exact ⟨hf.1, hf.2.1⟩
    · exact FieldsAccept.of_find hf.2.2 h

/-! ## Opening: what a client of an OUTBOUND schema is told to accept

`Direction.publish`: a schema of what the server WRITES is
published with every object open. `opened` is that publication in the model —
every object `.open`, at every depth, constructor tags included (the published
document carries no tag marker, so a validator of it admits an extra key
beside a tag too; no Lean encoder emits one). The server still emits the
closed shape; a client checks what it receives against the opened one. -/

mutual
/-- Every object of the shape open, at every depth. -/
def Shape.opened : Shape → Shape
  | .arr i => .arr i.opened
  | .obj fs _ => .obj fs.opened .open
  | .oneOf as => .oneOf as.opened
  | .any => .any
  | .null => .null
  | .bool => .bool
  | .num => .num
  | .str e => .str e
  | .int lo hi => .int lo hi
def Fields.opened : Fields → Fields
  | .nil => .nil
  | .cons n r s rest => .cons n r s.opened rest.opened
def Alts.opened : Alts → Alts
  | .nil => .nil
  | .cons s rest => .cons s.opened rest.opened
end

mutual
/-- Does some object of the shape refuse an undeclared key for SOME reader
(`.closed` or `.tagged`)? -/
def Shape.closedSomewhere : Shape → Bool
  | .arr i => i.closedSomewhere
  | .obj fs ex => ex != .open || fs.closedSomewhere
  | .oneOf as => as.closedSomewhere
  | _ => false
def Fields.closedSomewhere : Fields → Bool
  | .nil => false
  | .cons _ _ s rest => s.closedSomewhere || rest.closedSomewhere
def Alts.closedSomewhere : Alts → Bool
  | .nil => false
  | .cons s rest => s.closedSomewhere || rest.closedSomewhere
end

mutual
/-- **An opened shape refuses no undeclared key, anywhere** — for any reader. -/
theorem Shape.opened_open : ∀ s : Shape, s.opened.closedSomewhere = false
  | .arr i => by simp only [Shape.opened, Shape.closedSomewhere]; exact Shape.opened_open i
  | .obj fs _ => by
    simp only [Shape.opened, Shape.closedSomewhere, bne_self_eq_false, Bool.false_or]
    exact Fields.opened_open fs
  | .oneOf as => by simp only [Shape.opened, Shape.closedSomewhere]; exact Alts.opened_open as
  | .any | .null | .bool | .num | .str _ | .int _ _ => rfl
theorem Fields.opened_open : ∀ fs : Fields, fs.opened.closedSomewhere = false
  | .nil => rfl
  | .cons _ _ s rest => by
    simp only [Fields.opened, Fields.closedSomewhere, Shape.opened_open s, Fields.opened_open rest,
      Bool.or_false]
theorem Alts.opened_open : ∀ as : Alts, as.opened.closedSomewhere = false
  | .nil => rfl
  | .cons s rest => by
    simp only [Alts.opened, Alts.closedSomewhere, Shape.opened_open s, Alts.opened_open rest,
      Bool.or_false]
end

mutual
/-- **Opening only admits more**: whatever a reader accepts as `s` it accepts
as `s.opened`. So a client that cached a closed schema and now caches the
opened one refuses nothing it accepted before, and a server's output that
fitted the closed schema fits the opened one. -/
theorem Shape.accept_opened {r : Reader} : ∀ (s : Shape) (v : JsonValue), Accept r s v → Accept r s.opened v
  | .arr i, v, h => by
    simp only [Shape.opened, Accept] at h ⊢
    obtain ⟨xs, hv, hall⟩ := h
    exact ⟨xs, hv, fun x hx => Shape.accept_opened i x (hall x hx)⟩
  | .obj fs _, v, h => by
    simp only [Shape.opened, Accept] at h ⊢
    obtain ⟨hobj, hf, _⟩ := h
    exact ⟨hobj, Fields.accept_opened fs v hf, fun hr => by cases r <;> simp [Extra.refuses] at hr⟩
  | .oneOf as, v, h => by
    simp only [Shape.opened, Accept] at h ⊢
    exact Alts.accept_opened as v h
  | .any, _, h | .null, _, h | .bool, _, h | .num, _, h | .str _, _, h | .int _ _, _, h => by
    simpa only [Shape.opened] using h
theorem Fields.accept_opened {r : Reader} : ∀ (fs : Fields) (v : JsonValue),
    FieldsAccept r fs v → FieldsAccept r fs.opened v
  | .nil, _, h => h
  | .cons _ _ s rest, v, h => by
    simp only [Fields.opened, FieldsAccept] at h ⊢
    obtain ⟨hreq, hs, hrest⟩ := h
    exact ⟨hreq, fun x hx => Shape.accept_opened s x (hs x hx), Fields.accept_opened rest v hrest⟩
theorem Alts.accept_opened {r : Reader} : ∀ (as : Alts) (v : JsonValue),
    AltsAccept r as v → AltsAccept r as.opened v
  | .nil, _, h => h
  | .cons s rest, v, h => by
    simp only [Alts.opened, AltsAccept] at h ⊢
    exact h.imp (Shape.accept_opened s v) (Alts.accept_opened rest v)
end

/-- **How a direction publishes a shape, in the model**: a request's as the
server validates it, a response's opened (the reasons are at
`Direction.publish`). `ApiCompat.Theory.publicationSpec` is its
specification. -/
def Direction.published : Direction → Shape → Shape
  | .request, s => s
  | .response, s => s.opened

end ApiCompat
