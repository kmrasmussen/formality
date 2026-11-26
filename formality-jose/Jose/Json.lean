-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
-- The `@[csimp]` that makes `Rfc8259.JsonValue.parse` run the fast
-- parser (`JsonValue.Fast.parse`, proved equal, error included) must be in
-- scope where `Json.parse` is compiled — here.
import Rfc8259.ValueFastEq
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
/-!
# `Jose.Json` — the JSON value JOSE reads is the stack's one JSON value

## One value (since 2026-11-11)

`Jose.JsonValue` **is** `Rfc8259.JsonValue` — an `abbrev`, not a copy.
Until 2026-11-11 this package had a JSON value of its own, constructor for
constructor the same except that a number held its *spelling* (`num (literal
: String)`), and every emitter in the tree rendered it to `Lean.Json`
(`Jose.Emit`'s `toLean`) for the wire. Two values meant two printers, a
conversion between them (`ofListJson`), and `Lean.Json` — libLean — in the
run-time closure of every service that mints or checks a token. Now there is
one: the reader returns formality-rfc8259's value, the emitters build it, and
formality-rfc8259's printer writes it (`Rfc8259.JsonValue.print`, proved
to read back: `JsonValue.parse_print`).

Why an `abbrev` and not a rename at every use: the readers below
(`lookup`, `asAudience?`, …) are JOSE's reading rules and live in JOSE's
namespace, and generalized field notation on a value typed `Jose.JsonValue`
finds them first, then falls through to formality-parse's own (`names`,
`duplicateName?`, `print`). A value typed `Rfc8259.JsonValue` is the
same value; name the function (`JsonValue.asString? v`) where the elaborator
cannot see the `Jose` name.

## What a number is now

Settled: a number is its exact value, a `Decimal`
(`mantissa`, `exponent` — the digits after the point), with no `Float` and
**no spelling**; the spelling lives only in `ListJson`. Two readers here
depended on the spelling, and neither does now:

* `asNumericDate?` (`Jose.Rfc.Rfc7519`) re-parsed the spelling to get the
  `Decimal`; it now reads the `Decimal`. Same value for every input — it was
  already the exact value (`1E3` read as 1000, `1300819380.5` exactly).
* `asNat?` refused any spelling that was not all digits. It now refuses any
  value whose `exponent` is not `0` — every fraction, and `1.0` (`⟨10, 1⟩`:
  the scale is kept). The one change: `1E3` and `-0`, whose values are the
  integers 1000 and 0, are read as those integers rather than refused.
  That is not a loosening of anything a JOSE reader is required or advised to
  refuse: RFC 8259 §6 makes `1E3` and `1000` one number, every conforming peer
  reads them alike (so no parser differential opens), and no JOSE text asks a
  reader to refuse an exponent form. The security-relevant refusals — fractions,
  negatives, strings, huge values — are unchanged.

## Duplicate names

Unchanged, and still JOSE's: the parser keeps every member, in document
order (formality-parse `duplicates_kept`, `order_kept`), and `Jose.parseJwt`
/ `Jose.parseJwks` refuse an object whose names repeat
(`Rfc8259.JsonValue.duplicateName?`) — RFC 7515 §4, RFC 7517 §4 / §5,
RFC 7519 §4. Whether a generic *decoder* refuses repeats is
open, and nothing here takes it.

## The parser

`Json.parse` is `Rfc8259.JsonValue.parse` at the default nesting limit
(512) — the proved RFC 8259 parser (`JsonValue.parse_ok_iff`, the language
exactly), whose compiled code is the fast parser it is proved equal to. Until
2026-11-11 it was the member-list view (`ListJson.parse`) renamed
constructor for constructor; the two are one parser with spellings
forgotten (`JsonValue.parse_eq_listJson`), so every grammar theorem of
`Jose/All.lean` holds as it was.
-/

namespace Jose

/-- **The JSON value JOSE reads and writes**: formality-rfc8259's
`Rfc8259.JsonValue` (RFC 8259 §3) — objects as member lists in document
order with repeats kept, numbers as exact decimals, no `Lean*` dependency. -/
abbrev JsonValue := Rfc8259.JsonValue

namespace Json

/--
Parse a complete JSON document (RFC 8259 §2) at the default nesting limit.
Trailing content after the value is an ERROR, not ignored:
`{"aud":"good"}{"aud":"evil"}` does not parse as the first object
(`Jose.Json.parse_ok_iff`).
-/
def parse (s : String) : Option JsonValue :=
  (Rfc8259.JsonValue.parse s).toOption

/-- **`Json.parse` is formality-rfc8259's parser**, nothing more. -/
theorem parse_eq (s : String) : parse s = (Rfc8259.JsonValue.parse s).toOption := by
  unfold parse; rfl

/-! ### Equality of two values is decided — by the value, not by a second function

`Jose.JsonValue` has a `DecidableEq`: formality-rfc8259's `JsonValue.decEq`,
the one instance over the one value type, `@[expose]`d there so its body is
interface. **This package writes no equality of its own.** Until 2026-11-23
the OAuth protocol layer's census root carried its own `jeq`/`jeqs`/`jeqm`
with `jeq_sound` — for exactly this job, because the instance was missing and
`deriving DecidableEq` refuses a nested inductive; its `unescapeFirstSpec` now
`kernel_decide`s the same fact through this one.

The kernel-redone decisions a client relies on — two texts differing only in a
JSON string escape spell one value, so an equality decision on the parses is
`true`; two texts spelling different values make it `false` — are pinned in
**`Jose.PureAll`**, where `#print axioms` shows the standard three and not the
compiler's own axiom (the kernel's verdict, not the compiler's). They are there
and not here because this file is a `module`: `Json.parse`'s body is hidden to
module importers by design (a parser is cited through its laws, not its code),
and so is `Decimal`'s `DecidableEq` behind it, while a *plain* importer sees
every body. The census root is the one plain file of this package — the
arrangement `Oauth.All` uses for the same reason. -/

end Json

namespace JsonValue

/-! ### The constructors, under the `Jose` name

formality-parse's constructors, as `@[match_pattern]` abbreviations whose
type is `Jose.JsonValue`. Not a second value: each unfolds (reducibly) to
formality-parse's constructor, `rfl`. They exist for one reason, found while
making this change: generalized field notation is resolved by the *syntactic*
head of a term's type, so with the bare constructor `(JsonValue.obj f).lookup
k` would have type `Rfc8259.JsonValue` and silently resolve to
formality-parse's `lookup` — equal (`lookup_eq_parse`), but not the function
every proof about it unfolds. Typed `Jose.JsonValue`, every term built or
matched here keeps JOSE's readers in reach, and a pattern's variables keep the
`Jose` type too. -/

@[match_pattern] abbrev null : JsonValue := Rfc8259.JsonValue.null
@[match_pattern] abbrev bool (b : Bool) : JsonValue := Rfc8259.JsonValue.bool b
@[match_pattern] abbrev num (n : Rfc8259.Decimal) : JsonValue := Rfc8259.JsonValue.num n
@[match_pattern] abbrev str (s : String) : JsonValue := Rfc8259.JsonValue.str s
@[match_pattern] abbrev arr (items : List JsonValue) : JsonValue := Rfc8259.JsonValue.arr items
@[match_pattern] abbrev obj (fields : List (String × JsonValue)) : JsonValue :=
  Rfc8259.JsonValue.obj fields

/--
Look a field up in an object. **The FIRST occurrence wins**, and that choice is
deliberate rather than incidental.

RFC 8259 leaves duplicate names undefined, which makes them a parser-differential
weapon: if this validator checks the first `aud` while some other component
reads the last, a token can be crafted that both accept for different reasons.
First-wins is stated here, proved in `Jose/Theory.lean`
(`lookup_first_wins`) — and since 2026-11-10 it decides nothing on a JOSE
object: `Jose.parseJwt` and `Jose.parseJwks` refuse a header, claims set, JWK
or JWK Set whose names repeat (`duplicateName?`), and on distinct names
first-wins and last-wins agree (`Jose.Theory.lookup_eq_lookupLast`). A reader
of some other document through this type (RFC 8414 metadata) still gets
first-wins and must decide for itself.

It is formality-parse's `lookup` (`lookup_eq_parse`), written with an explicit
walk because the proofs downstream reason member by member (`lookup.go`).
-/
@[expose] def lookup (v : JsonValue) (key : String) : Option JsonValue :=
  match v with
  | .obj fields => go fields
  | _ => none
where
  go : List (String × JsonValue) → Option JsonValue
  | [] => none
  | (k, val) :: rest => if k == key then some val else go rest

/-! ### What is exposed here, and why

`lookup`, `lookupLast`, `countKey`, `asString?`, `asNat?`, `asAudience?` and
`asStringArray?` are **exposed**: they are not parsers — the text was parsed
by `Json.parse` (hidden) — but selectors over a value already read, each one
pattern match per constructor, and the stack's Specs decide them on literal
claims sets (an RFC 9449 proof checker's Specs run on a literal JSON
object in the kernel). The url finding of Wave 2a, for a
predicate other packages evaluate, applied to a selector. A proof should
still go through the equations below rather than the bodies: they are the
statement, and they do not realize equation lemmas of the bodies.

### `lookup`'s laws -/

@[simp] theorem lookup_obj_nil (key : String) : (obj []).lookup key = none := (rfl)

@[simp] theorem lookup_obj_cons (k : String) (v : JsonValue) (rest : List (String × JsonValue))
    (key : String) :
    (obj ((k, v) :: rest)).lookup key = if k == key then some v else (obj rest).lookup key := (rfl)

@[simp] theorem lookup_null (key : String) : null.lookup key = none := (rfl)
@[simp] theorem lookup_bool (b : Bool) (key : String) : (bool b).lookup key = none := (rfl)
@[simp] theorem lookup_num (n : Rfc8259.Decimal) (key : String) : (num n).lookup key = none := (rfl)
@[simp] theorem lookup_str (t : String) (key : String) : (str t).lookup key = none := (rfl)
@[simp] theorem lookup_arr (xs : List JsonValue) (key : String) : (arr xs).lookup key = none := (rfl)

/-- `lookup` on an object is `List.find?` on the member names. -/
theorem lookup_obj (fs : List (String × JsonValue)) (key : String) :
    (obj fs).lookup key = (fs.find? (·.1 == key)).map (·.2) := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rw [lookup_obj_cons, ih]
    by_cases h : k = key
    · subst h; simp
    · have hb : (k == key) = false := by simpa using h
      simp [hb]

/-- **JOSE's `lookup` is formality-parse's** — one first-wins reading of a
member, not two. -/
theorem lookup_eq_parse (v : JsonValue) (key : String) :
    lookup v key = Rfc8259.JsonValue.lookup v key := by
  cases v with
  | obj fs => rw [lookup_obj, Rfc8259.JsonValue.lookup_obj]
  | null => exact (lookup_null key).trans (Rfc8259.JsonValue.lookup_null key).symm
  | bool b => exact (lookup_bool b key).trans (Rfc8259.JsonValue.lookup_bool b key).symm
  | num n => exact (lookup_num n key).trans (Rfc8259.JsonValue.lookup_num n key).symm
  | str t => exact (lookup_str t key).trans (Rfc8259.JsonValue.lookup_str t key).symm
  | arr xs => exact (lookup_arr xs key).trans (Rfc8259.JsonValue.lookup_arr xs key).symm

/-! ### Duplicate member names: the JOSE rule (RFC 7515 §4, RFC 7517 §4/§5, RFC 7519 §4)

RFC 8259 §4 says only that an object's names "SHOULD be unique". The three
JOSE RFCs make it a MUST for the objects they define — a JOSE Header, a JWK, a
JWK Set, a JWT Claims Set — and give a parser exactly two choices: "either
reject … with duplicate … names or use a JSON parser that returns only the
lexically last duplicate member name" (ECMAScript 5.1 §15.12). First-wins,
which `lookup` is, is neither.

The JOSE readers take the first branch: they refuse an object whose `names`
repeat (`duplicateName?`, formality-parse's detector). `lookupLast` is the
second branch, written down so that the theorem saying the two agree
(`Jose.Theory.lookup_eq_lookupLast`) has something to be about: on an object
with distinct names, the value `lookup` returns **is** the one an
ECMAScript-semantics peer reads, so no parser differential remains.

### Every depth, since 2026-11-19 (a declared strengthening)

A token's *header* and *claims set* are refused when **any** object inside
them, at any depth, names a member twice (`DeepDistinct`, below): a claims set
such as `{"cnf":{"jkt":"a","jkt":"b"}}` is refused, not only one that repeats
a top-level claim.

The RFCs require that only of an object's own members (RFC 7515 §4, RFC 7519
§4); RFC 8259 §4 says names "SHOULD be unique"; **I-JSON (RFC 7493 §2.3)
makes it a MUST** — "Objects in I-JSON messages MUST NOT have members with
duplicate names" — at every level. The attack the top-level rule closes is
open one level down: a nested object with a repeated name is read first-wins
here and last-wins by an ECMAScript peer, so two components of one stack can
see different values for the same claim — and the claims that live at depth
(`cnf`/`jkt` for DPoP, `address`, `distributed_claim`) are the ones that
decide something. Declared as a **Formality strengthening** (depth ≥ 1; the
top level is the RFC's own MUST), accepted by Kasper 2026-11-19.

The rule is about the token, not about the JWK Set: a JWK is the publisher's
document, read by its operator, and both this stack and any peer read a key's
members at the key's own level (RFC 7517 §4's MUST, refused per key) — a
nested duplicate inside a JWK's extension member is read by nobody, so there
is no differential to close and refusing the whole set for it would refuse a
conforming publisher's document. A key inside a *header* (`jwk`, for DPoP) is
covered: it is inside the header, and the header is `DeepDistinct`.

**This is the stack's `json-unique-names` strengthening**, declared by
formality-json on 2026-11-12 (accepted by Kasper) with the same attack and the same I-JSON citation, and
implemented there as `Json.repeatIn` over this very value type. The rule is
the same; the *shape* is not: `repeatIn` answers a Bool-shaped witness (with
the path to the repeating object) for a decoder, while `DeepDistinct` is a
`Prop` with a `Decidable`, so the readers here can branch on the proposition
itself. Two shapes of one rule is a duplication, and the fix, when someone
can take the dependency, is one definition with two views.

TheoDD-comment-required: regression theorem added — `readClaims_ok`,
`readHeader_ok`, `parseJwt_claims_deep_distinct`,
`parseJwt_header_deep_distinct` and `deepDistinctSpec`; J53 (the top-level
check alone) stops the build at `readClaims_ok` (checked 2026-11-19). -/

/-- **The lexically last occurrence** — ECMAScript 5.1 §15.12.2's reading of a
repeated name, the second branch RFC 7515 §4 allows. Not used by any reader in
this package: it is the specification `lookup` is proved to agree with on
every object a JOSE reader accepts. -/
@[expose] def lookupLast (v : JsonValue) (key : String) : Option JsonValue :=
  match v with
  | .obj fields => go fields
  | _ => none
where
  go : List (String × JsonValue) → Option JsonValue
  | [] => none
  | (k, val) :: rest =>
    match go rest with
    | some later => some later
    | none => if k == key then some val else none

/-- How many times `key` appears as a field name. Used to reject duplicates. -/
@[expose] def countKey (v : JsonValue) (key : String) : Nat :=
  match v with
  | .obj fields => fields.foldl (fun n (k, _) => if k == key then n + 1 else n) 0
  | _ => 0

/-! ### At every depth: `DeepDistinct` (I-JSON, RFC 7493 §2.3)

The rule the readers of a *token* apply since 2026-11-19 (the passage above is
the why). It is written as a `Prop` — the rule itself — and the readers branch
on it as a `Decidable` proposition, so "what a reader accepts is `DeepDistinct`"
is not a theorem about a second implementation that could drift: the reader's
decision **is** the proposition. `decDeepDistinct` (hidden) is the decision
procedure; `DeepDistinct.names_nodup` and `deepDistinctMembers_iff` are the
readable consequences proofs cite. -/

mutual
/-- **Every object in a value, at any depth, names each member once**
(RFC 8259 §4's SHOULD; RFC 7493 §2.3's MUST for I-JSON — a declared
strengthening of RFC 7515 §4 / RFC 7519 §4, which require it of the token's
own members only; see the section above). -/
@[expose] def DeepDistinct : JsonValue → Prop
  | .obj fields => (fields.map (·.1)).Nodup ∧ deepDistinctMembers fields
  | .arr items => deepDistinctItems items
  | _ => True

/-- Every member value of an object is `DeepDistinct` (the object's own names
are checked beside this, by `DeepDistinct`). -/
@[expose] def deepDistinctMembers : List (String × JsonValue) → Prop
  | [] => True
  | p :: rest => p.2.DeepDistinct ∧ deepDistinctMembers rest

/-- Every item of an array is `DeepDistinct`. -/
@[expose] def deepDistinctItems : List JsonValue → Prop
  | [] => True
  | v :: rest => v.DeepDistinct ∧ deepDistinctItems rest
end

@[simp] theorem deepDistinct_obj (fields : List (String × JsonValue)) :
    (obj fields).DeepDistinct = ((fields.map (·.1)).Nodup ∧ deepDistinctMembers fields) := (rfl)

@[simp] theorem deepDistinct_arr (items : List JsonValue) :
    (arr items).DeepDistinct = deepDistinctItems items := (rfl)

/-- A scalar holds no member, so it is `DeepDistinct` — the base case of every
walk. -/
@[simp] theorem deepDistinct_null : (null : JsonValue).DeepDistinct := trivial
@[simp] theorem deepDistinct_bool (b : Bool) : (bool b).DeepDistinct := trivial
@[simp] theorem deepDistinct_num (n : Rfc8259.Decimal) : (num n).DeepDistinct := trivial
@[simp] theorem deepDistinct_str (s : String) : (str s).DeepDistinct := trivial

@[simp] theorem deepDistinctMembers_nil : deepDistinctMembers [] := trivial

@[simp] theorem deepDistinctMembers_cons (p : String × JsonValue) (rest : List (String × JsonValue)) :
    (deepDistinctMembers (p :: rest)) = (p.2.DeepDistinct ∧ deepDistinctMembers rest) := (rfl)

@[simp] theorem deepDistinctItems_nil : deepDistinctItems [] := trivial

@[simp] theorem deepDistinctItems_cons (v : JsonValue) (rest : List JsonValue) :
    (deepDistinctItems (v :: rest)) = (v.DeepDistinct ∧ deepDistinctItems rest) := (rfl)

/-- The member walk, member by member: what proofs about a value inside an
object need. -/
theorem deepDistinctMembers_iff (fields : List (String × JsonValue)) :
    deepDistinctMembers fields ↔ ∀ p ∈ fields, p.2.DeepDistinct := by
  induction fields with
  | nil => simp [deepDistinctMembers]
  | cons p rest ih =>
    rw [deepDistinctMembers_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact h2 q hq
    · intro h
      exact ⟨h p (List.mem_cons_self ..), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- The item walk, item by item. -/
theorem deepDistinctItems_iff (items : List JsonValue) :
    deepDistinctItems items ↔ ∀ v ∈ items, v.DeepDistinct := by
  induction items with
  | nil => simp [deepDistinctItems]
  | cons v rest ih =>
    rw [deepDistinctItems_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact h2 q hq
    · intro h
      exact ⟨h v (List.mem_cons_self ..), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- **A `DeepDistinct` object's names do not repeat** — the RFC's own rule, at
the level `duplicateName?` decides. -/
theorem DeepDistinct.names_nodup {v : JsonValue} (h : v.DeepDistinct) : v.names.Nodup := by
  cases v with
  | obj fields => simpa using h.1
  | null => simp
  | bool b => simp
  | num n => simp
  | str s => simp
  | arr items => simp

/-- **A `DeepDistinct` object's members are `DeepDistinct` values** — the
induction a reader of a nested claim needs (`cnf`, `address`, …). -/
theorem DeepDistinct.member {fields : List (String × JsonValue)} {p : String × JsonValue}
    (h : (obj fields).DeepDistinct) (hp : p ∈ fields) : p.2.DeepDistinct :=
  (deepDistinctMembers_iff fields).mp h.2 p hp

/-! The decision procedure for the rule, written out like formality-rfc8259's
`decEq` (a nested inductive's `Decidable` is not derived). Hidden: readers
branch on the proposition, and no client needs the procedure. -/

mutual
def decDeepDistinct : (v : JsonValue) → Decidable v.DeepDistinct
  | .obj fields =>
    letI : Decidable ((fields.map (·.1)).Nodup) := List.nodupDecidable _
    letI : Decidable (deepDistinctMembers fields) := decDeepDistinctMembers fields
    inferInstanceAs (Decidable ((fields.map (·.1)).Nodup ∧ deepDistinctMembers fields))
  | .arr items => decDeepDistinctItems items
  | .null => isTrue trivial
  | .bool _ => isTrue trivial
  | .num _ => isTrue trivial
  | .str _ => isTrue trivial

def decDeepDistinctMembers : (fields : List (String × JsonValue)) → Decidable (deepDistinctMembers fields)
  | [] => isTrue trivial
  | p :: rest =>
    letI : Decidable p.2.DeepDistinct := decDeepDistinct p.2
    letI : Decidable (deepDistinctMembers rest) := decDeepDistinctMembers rest
    inferInstanceAs (Decidable (p.2.DeepDistinct ∧ deepDistinctMembers rest))

def decDeepDistinctItems : (items : List JsonValue) → Decidable (deepDistinctItems items)
  | [] => isTrue trivial
  | v :: rest =>
    letI : Decidable v.DeepDistinct := decDeepDistinct v
    letI : Decidable (deepDistinctItems rest) := decDeepDistinctItems rest
    inferInstanceAs (Decidable (v.DeepDistinct ∧ deepDistinctItems rest))
end

/-- **`DeepDistinct` is decidable**, by the walk above. -/
instance (v : JsonValue) : Decidable v.DeepDistinct := decDeepDistinct v

/-- A string claim, or `none` if absent or not a string. Note a *number* named
    `aud` is not silently stringified — type confusion between `"123"` and `123`
    is exactly how audience checks get bypassed. -/
@[expose] def asString? (v : JsonValue) : Option String :=
  match v with | .str s => some s | _ => none

/-- A non-negative integer member, read from the exact value: a number whose
`exponent` is `0` (no digit after the point — `1.0` is `⟨10, 1⟩` and is
refused), whose mantissa is not negative and below `10 ^ 20` (the bound the
spelling reader had: at most twenty digits). Every fraction is malformed, not
rounded: a member whose value is `1.5` is not `1`. -/
@[expose] def asNat? (v : JsonValue) : Option Nat :=
  match v with
  | .num ⟨.ofNat m, 0⟩ => if m < 10 ^ 20 then some m else none
  | _ => none

/-- A non-negative integer member read **by value**: a number whose exact value
is a natural number below `10 ^ 20`, however it is spelt — `3600`, `3600.0`
and `3.6E3` are one number to RFC 8259 §6, and all read as `3600`. A fraction
(`1.5`), a negative, a string and a value at or above the bound are refused;
nothing is rounded.

`asNat?` reads the one value an emitter writes for a `Nat` (exponent `0`),
which is what a claim our own issuer pins should be. This reads the value the
number denotes, for a field whose type is a count rather than a spelling — a
lifetime in seconds (RFC 6749 §5.1) — where `3600.0` is the same expiry as
`3600`, so refusing it would refuse a conforming peer. The two disagree only
on spellings: every integer `asNat?` reads, this reads too
(`asIntegralNat?_of_asNat?`). -/
@[expose] def asIntegralNat? (v : JsonValue) : Option Nat :=
  match v with
  | .num ⟨m, e⟩ =>
    if m % (10 : Int) ^ e == 0 then
      let k := m / (10 : Int) ^ e
      if 0 ≤ k ∧ k < (10 : Int) ^ 20 then some k.toNat else none
    else none
  | _ => none

/-- The `aud` claim, normalised. OIDC §3.1.3.7 allows `aud` to be a single
    string OR an array of strings, so both spellings must be handled; anything
    else (a number, an object, an array containing a non-string) yields `none`,
    which callers treat as "no valid audience" and therefore reject. -/
@[expose] def asAudience? (v : JsonValue) : Option (List String) :=
  match v with
  | .str s => some [s]
  | .arr items =>
    items.foldr (fun it acc => do
      let rest ← acc
      let s ← asString? it
      pure (s :: rest)) (some [])
  | _ => none

/-- A JSON array of strings, strictly: a single string is NOT accepted as a
one-element list (unlike `aud`, where OIDC permits both spellings).

Moved down from `Oauth.Rfc8414` on 2026-10-15: it extends a type that lives
here, and a downstream package defining `Jose.JsonValue.*` would put a
declaration in a namespace it does not own. -/
@[expose] def asStringArray? : JsonValue → Option (List String)
  | .arr items => items.mapM asString?
  | _ => none

/-! ### The selectors' laws

One equation per constructor, each `(rfl)`. (`asNat?`'s and
`asIntegralNat?`'s exact characterizations are `asNat?_eq_some_iff` and
`asIntegralNat?_eq_some_iff`, in `Jose.Emit`.) -/

@[simp] theorem asString?_str (t : String) : (str t).asString? = some t := (rfl)
@[simp] theorem asString?_null : null.asString? = none := (rfl)
@[simp] theorem asString?_bool (b : Bool) : (bool b).asString? = none := (rfl)
@[simp] theorem asString?_num (n : Rfc8259.Decimal) : (num n).asString? = none := (rfl)
@[simp] theorem asString?_arr (xs : List JsonValue) : (arr xs).asString? = none := (rfl)
@[simp] theorem asString?_obj (fs : List (String × JsonValue)) : (obj fs).asString? = none := (rfl)

@[simp] theorem asIntegralNat?_str (t : String) : (str t).asIntegralNat? = none := (rfl)
@[simp] theorem asIntegralNat?_null : null.asIntegralNat? = none := (rfl)
@[simp] theorem asIntegralNat?_bool (b : Bool) : (bool b).asIntegralNat? = none := (rfl)
@[simp] theorem asIntegralNat?_arr (xs : List JsonValue) : (arr xs).asIntegralNat? = none := (rfl)
@[simp] theorem asIntegralNat?_obj (fs : List (String × JsonValue)) :
    (obj fs).asIntegralNat? = none := (rfl)

/-- What `asString?` accepts, exactly: a string. -/
theorem asString?_eq_some_iff {v : JsonValue} {t : String} : v.asString? = some t ↔ v = str t := by
  cases v <;> simp

@[simp] theorem asStringArray?_arr (xs : List JsonValue) :
    (arr xs).asStringArray? = xs.mapM asString? := (rfl)
@[simp] theorem asStringArray?_null : null.asStringArray? = none := (rfl)
@[simp] theorem asStringArray?_bool (b : Bool) : (bool b).asStringArray? = none := (rfl)
@[simp] theorem asStringArray?_num (n : Rfc8259.Decimal) : (num n).asStringArray? = none := (rfl)
@[simp] theorem asStringArray?_str (t : String) : (str t).asStringArray? = none := (rfl)
@[simp] theorem asStringArray?_obj (fs : List (String × JsonValue)) :
    (obj fs).asStringArray? = none := (rfl)

/-- A list of values that all read as strings is the strings' array: the
inverse of `asStringArray?`'s `arr` equation. -/
private theorem mapM_asString?_eq_str {xs : List JsonValue} {l : List String}
    (h : xs.mapM asString? = some l) : xs = l.map str := by
  induction xs generalizing l with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    cases hx : x.asString? with
    | none => simp [hx] at h
    | some s =>
      simp only [hx] at h
      cases hxs : xs.mapM asString? with
      | none => simp [hxs] at h
      | some ls =>
        simp only [hxs] at h
        cases h
        have hx' := asString?_eq_some_iff.mp hx
        subst hx'
        rw [ih hxs]
        rfl

/-- What `asStringArray?` accepts, exactly: an array of the strings, in order.
The multi-valued counterpart of `asString?_eq_some_iff`. -/
theorem asStringArray?_eq_some_iff {v : JsonValue} {l : List String} :
    v.asStringArray? = some l ↔ v = arr (l.map str) := by
  constructor
  · intro h
    cases v with
    | arr xs => rw [asStringArray?_arr] at h; rw [mapM_asString?_eq_str h]
    | null => simp at h
    | bool _ => simp at h
    | num _ => simp at h
    | str _ => simp at h
    | obj _ => simp at h
  · intro h; subst h
    simp only [asStringArray?_arr]
    rw [List.mapM_map]
    have hf : (asString? ∘ str) = (fun s => some s) := by funext s; rfl
    rw [hf]
    induction l with
    | nil => rfl
    | cons s rest ih => simp [ih]

@[simp] theorem asAudience?_str (t : String) : (str t).asAudience? = some [t] := (rfl)
@[simp] theorem asAudience?_arr (xs : List JsonValue) :
    (arr xs).asAudience? = xs.foldr (fun it acc => do
      let rest ← acc
      let s ← asString? it
      pure (s :: rest)) (some []) := (rfl)
@[simp] theorem asAudience?_null : null.asAudience? = none := (rfl)
@[simp] theorem asAudience?_bool (b : Bool) : (bool b).asAudience? = none := (rfl)
@[simp] theorem asAudience?_num (n : Rfc8259.Decimal) : (num n).asAudience? = none := (rfl)
@[simp] theorem asAudience?_obj (fs : List (String × JsonValue)) : (obj fs).asAudience? = none := (rfl)

theorem countKey_obj (fs : List (String × JsonValue)) (key : String) :
    (obj fs).countKey key = fs.foldl (fun n (k, _) => if k == key then n + 1 else n) 0 := (rfl)

end JsonValue

end Jose
