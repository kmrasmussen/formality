-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Api.Gate
public import ApiCompat.Oracle
public import Ndugueo.Deriving -- shake: keep (`deriving ApiType` runs its handler; `[open_world]`, `[json_snake_case]` are its attributes)
public import Ndugueo.Api.Gate.Run

public section
@[expose] section

/-
# `apitest` — the API-compatibility model against the real readers

`ApiCompat.problems_sound` (formality-api-compat) is a theorem about a MODEL:
`Accept`, a relation between shapes and JSON values. Whether the model
describes what Ndugueo's server and a derived client actually accept is not a
theorem — it is a fact about formality-json-schema's validator and
formality-json's derived decoders (snake_case included), and it is checked
here, on every gate run:

1. **Measured behaviour.** The table in the header of formality-api-compat's
   `ApiCompat/Shape.lean`, re-measured: if a decoder changes, this fails
   before the model silently stops describing it.
2. **The model never accepts what a real reader refuses.** For real derived
   types, every encoded sample and many mutations of it (an extra key, a
   dropped key, `null`, `-1`, `1.5`, `1.0`, an unknown enum case, a wrong
   type, one level deep): where `accepts` (the executable `Accept`) says yes,
   the real server (`AnyRoute.decodeValidated`) and the real client
   (`Json.decode`) must say yes too. Where the model is stricter than reality it
   is counted, not failed — strictness is the safe direction.
3. **Every encoded sample is accepted by the model as the server would** —
   the "a conforming writer emits `Emits s`" premise.
4. **The checker against real evolutions.** Pairs of real Lean types, old and
   new: where `compatible` says yes, every sample of the writer's type is
   decoded by the real reader of the other; where it says no, a sample
   exhibits the real failure — so the refusal is not a false alarm either.
5. **The canonical form reads back** byte for byte, for every real schema and
   for generated shapes.
6. **The surface**: route order does not change it, a shadowed route is not in
   it, and the report names the path of a break.
7. **Adapters **: every certified adapter's rewrite of a real writer's
   samples is accepted by the real reader; a refused one is refused for the
   right reason (a checker refusal comes with a sample the real reader
   refuses; a silent-loss refusal with samples it ACCEPTS — acceptance cannot
   see a defaulted field); and the gate, `update` included, through adapters.
8. **Query input **: a bodyless route's `In` is decoded from the query
   (never the body), a repeated declared parameter is refused, the document
   lists `In` as `in: query` parameters, and the surface reads the query with
   the decoder alone — each verdict checked against the real decoder.
9. **Publication**: for real derived schemas, a request's
   published schema is the schema's document unchanged, and a response's
   refuses an undeclared key nowhere and differs from it ONLY in
   `additionalProperties` — on the emitted documents, beside the theorem
   (`Json.Schema.opened_open`) about the schema value.

Since the readers are formality-json's and formality-json-schema's,
over `JsonValue`; the mutations add a repeated member name, which every reader
refuses (`json-unique-names`) and the model does too.
-/

open Ndugueo Ndugueo.Api ApiCompat Check
open Rfc8259 (JsonValue Decimal)

open Rfc8259 (jsonText)

namespace ApiCompatTest

/-- The permit `decodeInput` needs for a route that is not a `.form` route:
vacuous, because the format is not `.form`. (A local copy of
`Ndugueo.formTyped_of_ne`: this suite imports `Ndugueo.Api.Gate`, through which
that module's theorem is not re-exported.) -/
theorem noForm {In : Type} [ApiType In] {fmt : BodyFormat} (h : fmt ≠ .form) :
    fmt = .form → (ApiType.fromForm? (α := In)).isSome = true :=
  fun e => (h e).elim

/-! ## Real types -/

structure V1 where
  id : Nat
  name : String
  tags : List String
  note : Option String
deriving ApiType, Repr

@[json_snake_case]
structure V2 where
  userId : Int
  score : Decimal
  flag : Bool
  maybeCount : Option Nat
deriving ApiType, Repr

inductive Color where | red | green | blue
deriving ApiType, Repr

inductive Sh where
  | circle (r : Nat)
  | square (side : Nat) (label : String)
  | dot
deriving ApiType, Repr

structure Holder where
  color : Color
  shape : Sh
  maybe : Option Color
  nums : Array Int
  inner : V1
deriving ApiType, Repr

@[open_world]
structure Loose where
  model : String
  n : Option Nat
deriving ApiType, Repr

/-- A tuple, which the model refuses to translate. (A structure holding a pair:
formality-json refuses a constructor with unnamed fields, which is how this was
written over Lean's `ToJson`.) -/
structure Tup where
  pair : Nat × String
deriving ApiType, Repr

/-! ## Readers -/

def shapeOf (α : Type) [ApiType α] : Except String Shape :=
  ApiCompat.ofSchema false (Json.Schema.schemaOf α)

def realClient (α : Type) [ApiType α] (j : JsonValue) : Bool := (Json.decode (α := α) j).isOk
def realServer (α : Type) [ApiType α] (j : JsonValue) : Bool := (AnyRoute.decodeValidated α j).isOk

/-! ## Mutations -/

def mutantValues : List JsonValue :=
  [ .null, .bool true, .num ⟨-1, 0⟩, .num ⟨15, 1⟩, .num ⟨10, 1⟩, .num ⟨7, 0⟩
  , .str "zzz-unknown", .str "red", .arr [], .obj [] ]

/-- `kvs` with member `k` set to `v`: replaced in place, or appended. -/
def setMember (kvs : List (String × JsonValue)) (k : String) (v : JsonValue) :
    List (String × JsonValue) :=
  if kvs.any (·.1 == k) then kvs.map fun (k', w) => if k' == k then (k', v) else (k', w)
  else kvs ++ [(k, v)]

/-- One-step mutations of a value, recursing `depth` levels into objects and
the first element of arrays. Since also a member named twice
(`json-unique-names`), which the member list can hold and every reader refuses. -/
partial def mutations (depth : Nat) (j : JsonValue) : List JsonValue :=
  let here := mutantValues
  match j with
  | .obj kvs =>
      let keys := kvs.map (·.1)
      here ++
      [.obj (setMember kvs "zzzExtra" (.num ⟨1, 0⟩))] ++
      keys.flatMap (fun k =>
        [.obj (kvs.filter (·.1 != k))] ++
        [.obj (kvs ++ ((kvs.lookup k).toList.map (k, ·)))] ++
        mutantValues.map (fun v => .obj (setMember kvs k v)) ++
        (if depth == 0 then [] else
          match kvs.lookup k with
          | some inner => (mutations (depth - 1) inner).map (fun v => .obj (setMember kvs k v))
          | none => []))
  | .arr xs =>
      here ++ [.arr []] ++
      (match xs with
       | x :: rest => if depth == 0 then [] else
           (mutations (depth - 1) x).map (fun v => .arr (v :: rest))
       | [] => [])
  | _ => here

/-! ## 1. Measured behaviour -/

def pj (s : String) : JsonValue := match JsonValue.parse s with
  | .ok j => j
  | .error _ => .str "<<unparseable test input>>"

def measured : CheckM Unit := do
  check "structure: extra key ignored by the derived decoder"
    (realClient V1 (pj "{\"id\":1,\"name\":\"a\",\"tags\":[],\"zzz\":3}"))
  check "structure: extra key refused by the server"
    (!realServer V1 (pj "{\"id\":1,\"name\":\"a\",\"tags\":[],\"zzz\":3}"))
  check "structure: Option field absent decodes"
    (realClient V1 (pj "{\"id\":1,\"name\":\"a\",\"tags\":[]}"))
  check "structure: Option field null decodes"
    (realClient V1 (pj "{\"id\":1,\"name\":\"a\",\"tags\":[],\"note\":null}"))
  check "snake_case structure: extra key ignored"
    (realClient V2 (pj "{\"user_id\":1,\"score\":1.5,\"flag\":true,\"zzz\":0}"))
  check "a member named twice: refused by the derived decoder (json-unique-names)"
    (!realClient V1 (pj "{\"id\":1,\"name\":\"a\",\"tags\":[],\"name\":\"b\"}"))
  check "a member named twice: refused by the server's validator"
    (!realServer V1 (pj "{\"id\":1,\"name\":\"a\",\"tags\":[],\"name\":\"b\"}"))
  check "tag object with an extra key: refused by the derived decoder"
    (!realClient Sh (pj "{\"circle\":{\"r\":2},\"x\":1}"))
  check "named-argument payload: extra key ignored"
    (realClient Sh (pj "{\"circle\":{\"r\":2,\"x\":1}}"))
  check "Nat accepts 1.0, an integer value (formality-json; Lean's FromJson refused it)"
    (realClient Nat (.num ⟨10, 1⟩))
  check "Nat refuses 1.5" (!realClient Nat (.num ⟨15, 1⟩))
  check "Nat refuses -1" (!realClient Nat (.num ⟨-1, 0⟩))
  check "the validator refuses 1.5 as an integer (the fork accepted it)"
    (!(Json.Schema.validate (Json.Schema.integer) (.num ⟨15, 1⟩)).isOk)
  check "...and accepts 1.0"
    ((Json.Schema.validate (Json.Schema.integer) (.num ⟨10, 1⟩)).isOk)
  check "Nat's schema refuses -1 (minimum: 0)"
    (!(Json.Schema.validate (Json.Schema.schemaOf Nat) (.num ⟨-1, 0⟩)).isOk)
  check "enum: an unknown case is refused" (!realClient Color (.str "purple"))
  check "tuple: the decoder demands exact arity" (!realClient Tup (pj "{\"pair\":[1,\"a\",3]}"))
  -- Was "the validator allows more items" until 2026-11-16: a tuple published
  -- `prefixItems` alone, which constrains no length (JSON Schema 2020-12
  -- §10.3.1.1). It now publishes its arity (`minItems`/`maxItems`, `items: false`),
  -- so the validator and the decoder agree.
  check "tuple: the validator demands exact arity too (its schema publishes it)"
    (!(Json.Schema.validate (Json.Schema.schemaOf Tup) (pj "{\"pair\":[1,\"a\",3]}")).isOk)
  check "...and refuses one item short"
    (!(Json.Schema.validate (Json.Schema.schemaOf Tup) (pj "{\"pair\":[1]}")).isOk)

/-! ## 2–3. The model against the real readers -/

structure Tally where
  stricter : Nat := 0
  refusedByBoth : Nat := 0

def modelAgainstReal (label : String) (α : Type) [ApiType α] (samples : List α) :
    StateT Tally CheckM Unit := do
  match shapeOf α with
  | .error e => liftM (failWith s!"{label}: translates" e)
  | .ok sh =>
  liftM (pass s!"{label}: translates")
  for x in samples do
    let j := Json.encode x
    liftM (check s!"{label}: an encoded sample is accepted by the model as the server would ({jsonText j})"
      (accepts .server sh j))
    liftM (check s!"{label}: an encoded sample is accepted by the real server" (realServer α j))
    for m in mutations 2 j do
      for r in [Reader.server, Reader.client] do
        let model := accepts r sh m
        let real := match r with | .server => realServer α m | .client => realClient α m
        if model && !real then
          liftM (failWith s!"{label}: model accepts what the real {repr r} refuses" (jsonText m))
        else if !model && real then
          modify fun t => { t with stricter := t.stricter + 1 }
        else if !model && !real then
          modify fun t => { t with refusedByBoth := t.refusedByBoth + 1 }

def v1s : List V1 := [⟨0, "", [], none⟩, ⟨7, "a", ["x", "y"], some "n"⟩]
def v2s : List V2 := [⟨-3, ⟨15, 1⟩, true, none⟩, ⟨4, ⟨0, 0⟩, false, some 2⟩]
def holders : List Holder :=
  [⟨.red, .dot, none, #[], ⟨0, "", [], none⟩⟩, ⟨.blue, .square 2 "s", some .green, #[-1, 5], ⟨1, "b", ["t"], none⟩⟩,
   ⟨.green, .circle 3, none, #[0], ⟨2, "", [], some ""⟩⟩]
def looses : List Loose := [⟨"m", none⟩, ⟨"m", some 3⟩]

def modelSuite : CheckM Unit := do
  let ((), t) ← (do
    modelAgainstReal "V1" V1 v1s
    modelAgainstReal "V2 (snake_case)" V2 v2s
    modelAgainstReal "Holder (enum, tagged union, nested)" Holder holders
    modelAgainstReal "Loose (open world)" Loose looses
    modelAgainstReal "Color" Color [.red, .green, .blue]
    modelAgainstReal "Sh" Sh [.dot, .circle 1, .square 2 "q"]
    modelAgainstReal "Nat" Nat [0, 5]
    modelAgainstReal "Int" Int [-5, 0, 5]).run {}
  IO.println s!"  model stricter than a real reader on {t.stricter} mutated values (safe direction); \
both refused {t.refusedByBoth}"
  -- Non-vacuity: the mutations must actually exercise refusals.
  check "mutations exercise refusals (non-vacuous)" (t.refusedByBoth > 50)
  check "a tuple is refused by the translation, not approximated"
    (match shapeOf Tup with | .error _ => true | .ok _ => false)

/-! ## 4. The checker against real evolutions -/

namespace Evo
structure A where
  a : Nat
deriving ApiType
structure AOptB where
  a : Nat
  b : Option String
deriving ApiType
structure AReqB where
  a : Nat
  b : String
deriving ApiType
structure AOptN where
  a : Nat
  b : Option Nat
deriving ApiType
structure AReqN where
  a : Nat
  b : Nat
deriving ApiType
structure TermS where
  term : String
deriving ApiType
structure Word where
  word : String
deriving ApiType
structure INat where
  n : Nat
deriving ApiType
structure IInt where
  n : Int
deriving ApiType
inductive C2 where | red | green deriving ApiType
inductive C3 where | red | green | blue deriving ApiType
structure WC2 where
  c : C2
deriving ApiType
structure WC3 where
  c : C3
deriving ApiType
inductive S2 where | circle (r : Nat) | dot deriving ApiType
inductive S3 where | circle (r : Nat) | dot | square (side : Nat) deriving ApiType
end Evo

open Evo in
/-- `compatible` against the real reader, on samples of the WRITER's type. -/
def evolution (label : String) (dir : Direction) (Old New : Type) [ApiType Old] [ApiType New]
    (expectCompatible : Bool) (oldSamples : List Old) (newSamples : List New) : CheckM Unit := do
  match shapeOf Old, shapeOf New with
  | .ok o, .ok n =>
    let ok := (shapeBreaks dir o n).isEmpty
    check s!"{label}: checker says {if expectCompatible then "compatible" else "breaking"}"
      (ok == expectCompatible)
    -- The real reader on the real writer's output.
    let realOk : List Bool := match dir with
      | .request => oldSamples.map fun x => realServer New (Json.encode x)
      | .response => newSamples.map fun x => realClient Old (Json.encode x)
    if ok then
      check s!"{label}: compatible, and every sample is accepted by the real reader" (realOk.all id)
    else
      check s!"{label}: breaking, and a sample really is refused (not a false alarm)" (realOk.any (!·))
  | _, _ => failWith s!"{label}: translates" ""

open Evo in
def evolutionSuite : CheckM Unit := do
  evolution "response: add an optional field" .response A AOptB true [] [⟨1, none⟩, ⟨2, some "x"⟩]
  evolution "response: add a required field" .response A AReqB true [] [⟨1, "x"⟩]
  evolution "response: remove a required field" .response AReqB A false [] [⟨1⟩]
  evolution "response: remove an optional field" .response AOptB A true [] [⟨1⟩]
  evolution "response: optional → required" .response AOptN AReqN true [] [⟨1, 2⟩]
  evolution "response: required → optional" .response AReqN AOptN false [] [⟨1, none⟩]
  evolution "response: rename a field" .response TermS Word false [] [⟨"w"⟩]
  evolution "response: Int → Nat" .response IInt INat true [] [⟨0⟩, ⟨3⟩]
  evolution "response: Nat → Int" .response INat IInt false [] [⟨-1⟩]
  evolution "response: an enum case added" .response WC2 WC3 false [] [⟨.blue⟩]
  evolution "response: an enum case removed" .response WC3 WC2 true [] [⟨.red⟩, ⟨.green⟩]
  evolution "response: a constructor added" .response S2 S3 false [] [.square 1]
  evolution "request: add an optional field" .request A AOptB true [⟨1⟩] []
  evolution "request: add a required field" .request A AReqB false [⟨1⟩] []
  evolution "request: remove an optional field (closed world)" .request AOptN A false [⟨1, some 2⟩] []
  evolution "request: required → optional" .request AReqN AOptN true [⟨1, 2⟩] []
  evolution "request: optional → required" .request AOptN AReqN false [⟨1, none⟩] []
  evolution "request: Nat → Int" .request INat IInt true [⟨3⟩] []
  evolution "request: Int → Nat" .request IInt INat false [⟨-1⟩] []
  evolution "request: an enum case added" .request WC2 WC3 true [⟨.red⟩] []
  evolution "request: an enum case removed" .request WC3 WC2 false [⟨.blue⟩] []
  evolution "request: rename a field" .request TermS Word false [⟨"t"⟩] []

/-! ## 5. The canonical form reads back -/

def roundTrip (s : Shape) : Bool :=
  match Shape.ofJsonFuel 1000 s.toJson with
  | .ok s' => jsonText s'.toJson == jsonText s.toJson
  | .error _ => false

/-- A deterministic generator: a linear congruential stream. -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

partial def genShape (seed depth : Nat) : Shape × Nat :=
  let s := lcg seed
  let pick := s % (if depth == 0 then 6 else 9)
  match pick with
  | 0 => (.any, s) | 1 => (.null, s) | 2 => (.bool, s) | 3 => (.num, s)
  | 4 => (.str (if s % 2 == 0 then none else some (normEnum (["b", "a", "c"].take (s % 3 + 1)))), s)
  | 5 => (.int (if s % 3 == 0 then some (-(s % 7 : Nat)) else none) (if s % 5 == 0 then some 9 else none), s)
  | 6 => let (i, s) := genShape s (depth - 1); (.arr i, s)
  | 7 =>
      let (a, s) := genShape s (depth - 1)
      let (b, s) := genShape s (depth - 1)
      let ex := match s % 3 with | 0 => Extra.closed | 1 => .open | _ => .tagged
      (.obj (Fields.ofList [("alpha", s % 2 == 0, a), ("beta", true, b)]) ex, s)
  | _ =>
      let (a, s) := genShape s (depth - 1)
      let (b, s) := genShape s (depth - 1)
      (.oneOf (Alts.ofList [a, b, .null]), s)

def canonicalSuite : CheckM Unit := do
  for (label, sh) in [("V1", shapeOf V1), ("V2", shapeOf V2), ("Holder", shapeOf Holder),
                      ("Loose", shapeOf Loose), ("Sh", shapeOf Sh)] do
    match sh with
    | .ok s => check s!"canonical round trip: {label}" (roundTrip s)
    | .error e => failWith s!"canonical round trip: {label}" e
  let mut seed := 42
  let mut ok := 0
  for _ in [0:300] do
    let (s, seed') := genShape seed 4
    seed := seed'
    if roundTrip s then ok := ok + 1
    else failWith "canonical round trip: generated shape" (jsonText s.toJson)
  check s!"canonical round trip: {ok} generated shapes" (ok == 300)
  check "a tagged object classified as tagged"
    (match shapeOf Sh with
     | .ok (.oneOf (.cons _ (.cons (.obj _ .tagged) _))) => true
     | _ => false)
  check "an Option's object stays closed (a null alternative is not a tagged union)"
    (match shapeOf (Option V1) with
     | .ok (.oneOf (.cons (.obj _ .closed) _)) => true
     | _ => false)

/-! ## 6. The surface -/

def routeA : Route Unit V1 V1 Empty :=
  { method := .post, path := "/a", handler := fun _ i => pure (.ok i) }
def routeA' : Route Unit Evo.A Evo.A Empty :=
  { method := .post, path := "/a", handler := fun _ i => pure (.ok i) }
def routeB : Route Unit Evo.A Evo.TermS Empty :=
  { method := .get, path := "/b", handler := fun _ _ => pure (.ok ⟨"t"⟩) }
def routeBRenamed : Route Unit Evo.A Evo.Word Empty :=
  { method := .get, path := "/b", handler := fun _ _ => pure (.ok ⟨"t"⟩) }
def routeC : Route Unit Evo.A Evo.A Empty :=
  { method := .get, path := "/c", handler := fun _ i => pure (.ok i) }
def routeCMore : Route Unit Evo.A Evo.AOptB Empty :=
  { method := .get, path := "/c", handler := fun _ i => pure (.ok ⟨i.a, none⟩) }

inductive CX where | x deriving ApiType
inductive CXY where | x | y deriving ApiType
structure V1R where
  s : Option CX
deriving ApiType
structure V3R where
  s : CXY
deriving ApiType
def rv1 : Route Unit NoBody V1R Empty :=
  { method := .get, path := "/r", handler := fun _ _ => pure (.ok ⟨none⟩) }
def rv2 : Route Unit NoBody NoBody Empty :=
  { method := .get, path := "/r", handler := fun _ _ => pure (.ok {}) }
def rv3 : Route Unit NoBody V3R Empty :=
  { method := .get, path := "/r", handler := fun _ _ => pure (.ok ⟨.x⟩) }

def ra := anyRoute (Env := Unit) id routeA
def ra' := anyRoute (Env := Unit) id routeA'
def rb := anyRoute (Env := Unit) id routeB
def rc := anyRoute (Env := Unit) id routeC

def bytes (rs : List (AnyRoute Unit)) : String := jsonText (Surface.ofRoutes rs).canonical

def fakeDigest (b : ByteArray) : String := s!"{b.size}-{hash (String.fromUTF8! b)}"

def surfaceSuite : CheckM Unit := do
  check "route order does not change the surface" (bytes [ra, rb, rc] == bytes [rc, ra, rb])
  check "a shadowed duplicate is not in the surface (first wins, as findRoute)"
    (bytes [ra, ra', rb] == bytes [ra, rb])
  check "...and swapping the duplicates changes it, because dispatch changed"
    (bytes [ra', ra, rb] != bytes [ra, ra', rb])
  check "the gate names a dead (shadowed) route" (Gate.duplicateKeys [ra, ra', rb] == ["POST /a"])
  check "...and only a dead one" (Gate.duplicateKeys [ra, rb, rc]).isEmpty
  check "the surface has one endpoint per (method, path)" ((Surface.ofRoutes [ra, ra', rb, rc]).endpoints.length == 3)
  -- The report
  let old := Surface.ofRoutes [ra, rb, rc]
  let renamed := Surface.ofRoutes [ra, anyRoute (Env := Unit) id routeBRenamed, rc]
  let fs := old.compare renamed
  let rendered := fs.filter (·.isBreaking) |>.map Finding.render
  check s!"renaming a response field is breaking, at its path ({rendered})"
    (rendered.contains "GET /b → response.term: removed or made optional (old clients require it; breaks old clients)")
  let added := Surface.ofRoutes [ra, rb, anyRoute (Env := Unit) id routeCMore]
  let fs2 := old.compare added
  check "adding a response field is not breaking" (fs2.all (!·.isBreaking))
  check s!"...and is noted at its path ({fs2.map Finding.render})"
    ((fs2.map Finding.render).contains "GET /c → response.b: added field (old clients ignore it)")
  let removed := Surface.ofRoutes [ra, rb]
  check "removing an endpoint is breaking"
    ((old.compare removed).any fun f => f.isBreaking && f.endpoint == "GET /c")
  -- The snapshot record
  let releaseOf (x : Surface) : Gate.Release := { identity := x.identity fakeDigest, surface := x }
  let snap : Gate.Snapshot :=
    { released := [releaseOf old],
      lineage := [{ src := none, dst := old.identity fakeDigest, kind := .initial }] }
  match Gate.Snapshot.ofJson (pj (jsonPretty snap.toJson)) with
  | .error e => failWith "snapshot reads back" e
  | .ok s =>
    check "snapshot reads back with integrity" (Gate.integrity fakeDigest s).isEmpty
    check "a hand-edited identity is caught"
      !(Gate.integrity fakeDigest { s with released := [{ releaseOf old with identity := "0000" }] }).isEmpty
    check "a hand-edited surface is caught"
      !(Gate.integrity fakeDigest { s with released := [{ releaseOf old with surface := added }] }).isEmpty
    check "a lineage that does not end at the latest release is caught"
      !(Gate.integrity fakeDigest { s with released := [releaseOf old, releaseOf added] }).isEmpty
  match Gate.Edge.ofJson (pj "{\"from\":\"a\",\"to\":\"b\",\"edge\":\"breaking\"}") with
  | .ok _ => failWith "a breaking edge without a reason is refused" ""
  | .error _ => pass "a breaking edge without a reason is refused"
  -- Every unretired release is protected, because response compatibility does
  -- not compose (`Teeth.response_not_compose`), here on real types: v1 has an
  -- optional `s : X`, v2 dropped it, v3 makes it a required `X | Y`.
  let s1 := Surface.ofRoutes [anyRoute (Env := Unit) id rv1]
  let s2 := Surface.ofRoutes [anyRoute (Env := Unit) id rv2]
  let s3 := Surface.ofRoutes [anyRoute (Env := Unit) id rv3]
  check "v2 is compatible with v1's clients" ((s1.compare s2).all (!·.isBreaking))
  check "v3 is compatible with v2's clients" ((s2.compare s3).all (!·.isBreaking))
  check "v3 breaks v1's clients" ((s1.compare s3).any (·.isBreaking))
  let e1 : Gate.Edge := { src := none, dst := s1.identity fakeDigest, kind := .initial }
  let e2 : Gate.Edge :=
    { src := some (s1.identity fakeDigest), dst := s2.identity fakeDigest, kind := .compatible }
  let both : Gate.Snapshot := ⟨[releaseOf s1, releaseOf s2], [e1, e2]⟩
  check "the two-release snapshot has integrity" (Gate.integrity fakeDigest both).isEmpty
  check "the gate, holding v1 and v2, refuses v3 for v1's clients — the last release alone would pass it"
    ((Gate.breaksAgainst both s3).map (·.1.identity) == [s1.identity fakeDigest])
  -- And a real reader agrees: v1's decoder refuses what v3 sends.
  check "v1's real decoder refuses v3's {\"s\": \"y\"}" (!realClient V1R (Json.encode (V3R.mk .y)))

/-! ## 7. Adapters against the real readers

`Ndugueo.Api.adapted_sound` is a theorem about the model. Here every certified
adapter is run on encoded samples of the WRITER's real type and the result
handed to the REAL reader — `AnyRoute.decodeValidated` for a request, derived
`Json.decode` for a response. A refused adapter is shown refused for the right
reason: a checker refusal comes with a sample the real reader really refuses;
a SILENT-loss refusal comes with a sample the real reader ACCEPTS — which is
the point: acceptance cannot see a defaulted field. -/

namespace Adp
structure TicketV1 where
  listing : String
deriving ApiType
structure TicketV2 where
  listingId : String
deriving ApiType
structure PriceV1 where
  amount : Nat
deriving ApiType
structure PriceV2 where
  amount : Nat
  currency : String
deriving ApiType
inductive StateV1 where | active | paused deriving ApiType
inductive StateV2 where | active | paused | archived deriving ApiType
structure ListingV1 where
  id : Nat
  state : StateV1
deriving ApiType
structure ListingV2 where
  id : Nat
  state : StateV2
deriving ApiType
structure PageV1 where
  items : List ListingV1
deriving ApiType
structure PageV2 where
  items : List ListingV2
deriving ApiType
end Adp

/-- How an adapter case is expected to come out. -/
inductive Expect where
  | certified
  /-- refused by the checker, and a sample really is refused by the real reader -/
  | refusedByReader
  /-- refused as a silent loss, while the real reader ACCEPTS every sample -/
  | refusedAsSilent

def adapterCase (label : String) (dir : Direction) (Old New : Type) [ApiType Old] [ApiType New]
    (a : Adapt) (expect : Expect) (oldSamples : List Old) (newSamples : List New) : CheckM Unit := do
  match shapeOf Old, shapeOf New with
  | .ok o, .ok n =>
    let (reader, src, tgt) := match dir with
      | .request => (Reader.server, o, n)
      | .response => (Reader.client, n, o)
    let verdict := Certified.check reader src tgt a
    let realOk : List Bool := match dir with
      | .request => oldSamples.map fun x => realServer New (a.apply (Json.encode x))
      | .response => newSamples.map fun x => realClient Old (a.apply (Json.encode x))
    -- The model's premise, on the rewritten values: `Emits (a.shapeOf src)`.
    let modelOk : List Bool := match dir with
      | .request => oldSamples.map fun x => accepts .server (a.shapeOf src) (a.apply (Json.encode x))
      | .response => newSamples.map fun x => accepts .server (a.shapeOf src) (a.apply (Json.encode x))
    check s!"{label}: every rewritten sample has the adapted shape (shapeOf_emits, executed)" (modelOk.all id)
    match expect, verdict with
    | .certified, .ok _ =>
      check s!"{label}: certified, and the real reader accepts every rewritten sample" (realOk.all id)
    | .refusedByReader, .error (.refused (_ :: _) _) =>
      check s!"{label}: refused by the checker, and a rewritten sample really is refused" (realOk.any (!·))
    | .refusedAsSilent, .error (.refused [] (_ :: _)) =>
      check s!"{label}: refused as a silent loss, though the real reader accepts every sample" (realOk.all id)
    | _, .ok _ => failWith s!"{label}: expected a refusal, got a certificate" ""
    | _, .error r => failWith s!"{label}: unexpected verdict" (reprStr r)
  | _, _ => failWith s!"{label}: translates" ""

open Adp in
def adapterSuite : CheckM Unit := do
  let carry (n k : String) (rest : Targets) (a : Adapt := .keep) : Targets := .cons n (.field k a) rest
  -- A renamed required request field.
  let renamed : Adapt := .obj (carry "listingId" "listing" .nil) []
  let defaulting : Adapt := .obj (.cons "listingId" (.invent (.str "") "old clients send no id") .nil) []
  let dropping : Adapt := .obj .nil [("listing", "not needed")]
  let tickets : List TicketV1 := [⟨"l-1"⟩, ⟨""⟩, ⟨"ü"⟩]
  adapterCase "request: rename, carried" .request TicketV1 TicketV2 renamed .certified tickets []
  adapterCase "request: rename, defaulted (the Spec's counter)" .request TicketV1 TicketV2 defaulting
    .refusedAsSilent tickets []
  adapterCase "request: rename, dropped" .request TicketV1 TicketV2 dropping .refusedByReader tickets []
  check "the defaulting adapter's rewrite really is accepted by the real server — acceptance is blind to it"
    (tickets.all fun t => realServer TicketV2 (defaulting.apply (Json.encode t)))
  -- A new required request field, invented with a reason.
  let currency : Adapt :=
    .obj (carry "amount" "amount" (.cons "currency" (.invent (.str "EUR") "every price before v2 was in euros") .nil)) []
  adapterCase "request: a new required field, invented" .request PriceV1 PriceV2 currency .certified
    [⟨0⟩, ⟨1999⟩] []
  -- A new response enum case, two levels down, mapped for old clients.
  let page (_m : Option String) (stateAdapt : Adapt) : Adapt :=
    .obj (carry "items" "items" .nil (.arr (.obj (carry "id" "id" (carry "state" "state" .nil stateAdapt)) []))) []
  let archivedAsPaused := Adapt.enum [("archived", "paused")]
  let pages : List PageV2 := [⟨[]⟩, ⟨[⟨1, .active⟩, ⟨2, .archived⟩, ⟨3, .paused⟩]⟩]
  adapterCase "response: a new enum case, merged with a reason" .response PageV1 PageV2
    (page none (archivedAsPaused (some "old clients show an archived listing as paused"))) .certified [] pages
  adapterCase "response: a new enum case, merged silently" .response PageV1 PageV2
    (page none (archivedAsPaused none)) .refusedAsSilent [] pages
  adapterCase "response: a new enum case, not mapped" .response PageV1 PageV2
    (page none .keep) .refusedByReader [] pages
  -- The losses are what the lineage will say.
  match shapeOf PageV2 with
  | .ok n =>
    let ls := (page none (archivedAsPaused (some "shown as paused"))).losses n
    check s!"the merge is a declared loss at its path ({reprStr ls})"
      (ls == [⟨[.field "items", .item, .field "state"],
               .merged [["archived", "paused"]] "shown as paused"⟩])
  | .error e => failWith "PageV2 translates" e
  -- A dangling name in an adapter is a refusal, not a field that is never there.
  match shapeOf TicketV1, shapeOf TicketV2 with
  | .ok o, .ok n =>
    let typo : Adapt := .obj (carry "listingId" "lsiting" .nil) [("listing", "x")]
    check "an adapter reading a field the old shape does not have is refused"
      (match Certified.check .server o n typo with
       | .error (.refused _ ls) => ls.any (·.kind == .dangling "lsiting")
       | _ => false)
    let twice : Adapt := .obj (carry "listingId" "listing" (carry "listingId" "listing" .nil)) []
    check "an adapter naming a target twice is refused"
      (match Certified.check .server o n twice with | .error .malformed => true | _ => false)
  | _, _ => failWith "tickets translate" ""

/-! ### The gate, through adapters -/

def ticketRoute1 : Route Unit Adp.TicketV1 NoBody Empty :=
  { method := .post, path := "/ticket", handler := fun _ _ => pure (.ok {}) }
def ticketRoute2 : Route Unit Adp.TicketV2 NoBody Empty :=
  { method := .post, path := "/ticket", handler := fun _ _ => pure (.ok {}) }

def adaptedGateSuite : CheckM Unit := do
  let s1 := Surface.ofRoutes [anyRoute (Env := Unit) id ticketRoute1]
  let s2 := Surface.ofRoutes [anyRoute (Env := Unit) id ticketRoute2]
  let releaseOf (x : Surface) : Gate.Release := { identity := x.identity fakeDigest, surface := x }
  let r1 := releaseOf s1
  let snap : Gate.Snapshot := ⟨[r1], [{ src := none, dst := r1.identity, kind := .initial }]⟩
  let up : Adapt := .obj (.cons "listingId" (.field "listing" .keep) .nil) []
  let decl : Gate.AdapterDecl := { release := r1.identity, method := .post, path := "/ticket", up }
  check "without an adapter, the rename breaks v1's clients" ((Gate.breaksAgainst snap s2).length == 1)
  check "with it, nothing breaks" (Gate.breaksAgainst snap s2 [decl]).isEmpty
  check s!"...and the adapter is reported ({Gate.adaptedLines snap s2 [decl]})"
    ((Gate.adaptedLines snap s2 [decl]).length == 1)
  check "a well-placed adapter has no problems" (Gate.adapterProblems snap [decl]).isEmpty
  check "an adapter for a release that is not held is refused (dead code)"
    !(Gate.adapterProblems snap [{ decl with release := "ffffffffffff" }]).isEmpty
  check "an adapter for an endpoint the release lacks is refused"
    !(Gate.adapterProblems snap [{ decl with path := "/nope" }]).isEmpty
  check "a prefix too short to name a release is refused"
    !(Gate.adapterProblems snap [{ decl with release := "" }]).isEmpty
  check "two adapters for one endpoint are refused" !(Gate.adapterProblems snap [decl, decl]).isEmpty
  let silent : Gate.AdapterDecl :=
    { decl with up := .obj (.cons "listingId" (.invent (.str "") "no id") .nil) [] }
  let silentBreaks := (Gate.breaksAgainst snap s2 [silent]).flatMap (·.2) |>.map Finding.render
  check s!"a silently lossy adapter is a breaking finding naming the field ({silentBreaks})"
    (silentBreaks.any fun f => (f.splitOn "request.listing: neither carried").length > 1)
  -- The lineage records an adapted edge, and reads it back.
  let e : Gate.Edge := { src := some "a", dst := "b", kind := .adapted ["clients of a: POST /ticket"] }
  match Gate.Edge.ofJson (pj (jsonText e.toJson)) with
  | .ok { kind := .adapted ["clients of a: POST /ticket"], .. } => pass "an adapted edge reads back"
  | _ => failWith "an adapted edge reads back" (jsonText e.toJson)
  match Gate.Edge.ofJson (pj "{\"from\":\"a\",\"to\":\"b\",\"edge\":\"adapted\",\"adapters\":[]}") with
  | .ok _ => failWith "an adapted edge listing no adapter is refused" ""
  | .error _ => pass "an adapted edge listing no adapter is refused"
  -- `update` end to end, on a scratch snapshot.
  let dir ← IO.FS.createTempDir
  let path := dir / "api-surface.json"
  Gate.writeSnapshot path snap
  let refused ← Gate.update "t" s2 fakeDigest path none
  check "`update` without the adapter refuses the rename" (refused == 1)
  let code ← Gate.update "t" s2 fakeDigest path none [decl]
  check "`update` with the adapter records it" (code == 0)
  match ← Gate.readSnapshot path with
  | .ok s =>
    check "both releases stay protected" (s.released.length == 2)
    check "the last edge is `adapted`"
      (match s.lineage.getLast? with | some { kind := .adapted (_ :: _), .. } => true | _ => false)
    check "the snapshot keeps its integrity" (Gate.integrity fakeDigest s).isEmpty
  | .error e => failWith "the updated snapshot reads back" e
  IO.FS.removeDirAll dir

/-! ## 8. Query input: a bodyless route's `In` is its query

The dispatcher decodes a GET's typed input from the query string
(`AnyRoute.decodeInput`), the document lists it as `in: query` parameters, and
the API surface reads it with the decoder alone (`Endpoint.requestReader`).
Checked here on the real decoders. -/

namespace Qry
inductive SortKey where | newest | oldest deriving ApiType
structure Search where
  q : String
  page : Option String
  sort : Option SortKey
deriving ApiType
structure SearchNoPage where
  q : String
  sort : Option SortKey
deriving ApiType
structure SearchMore where
  q : String
  page : Option String
  sort : Option SortKey
  lang : String
deriving ApiType
structure BadQuery where
  n : Nat
deriving ApiType
end Qry

def searchGet : Route Unit Qry.Search NoBody Empty :=
  { method := .get, path := "/search", handler := fun _ _ => pure (.ok {}) }
def searchGetNoPage : Route Unit Qry.SearchNoPage NoBody Empty :=
  { method := .get, path := "/search", handler := fun _ _ => pure (.ok {}) }
def searchGetMore : Route Unit Qry.SearchMore NoBody Empty :=
  { method := .get, path := "/search", handler := fun _ _ => pure (.ok {}) }
def searchPost : Route Unit Qry.Search NoBody Empty :=
  { method := .post, path := "/search", handler := fun _ _ => pure (.ok {}) }
def searchPostNoPage : Route Unit Qry.SearchNoPage NoBody Empty :=
  { method := .post, path := "/search", handler := fun _ _ => pure (.ok {}) }
def badGet : Route Unit Qry.BadQuery NoBody Empty :=
  { method := .get, path := "/bad", handler := fun _ _ => pure (.ok {}) }

def decodeGet (q : Array (String × String)) (body : String := "") : Except FrameworkError Qry.Search :=
  AnyRoute.decodeInput Qry.Search .get .json (noForm (In := Qry.Search) (by decide)) { query := q, body }

open Qry in
def querySuite : CheckM Unit := do
  check "a GET's input is decoded from the query"
    (match decodeGet #[("q", "lean"), ("page", "2")] with
     | .ok s => s.q == "lean" && s.page == some "2" | _ => false)
  check "...and never from the body, whatever it holds"
    (match decodeGet #[("q", "lean")] "{\"q\": \"from-the-body\"}" with
     | .ok s => s.q == "lean" | _ => false)
  check "a missing required parameter is refused by the framework"
    !(decodeGet #[("page", "2")]).isOk
  check "a declared parameter given twice is refused, never resolved"
    (match decodeGet #[("q", "good"), ("q", "evil")] with | .error (.badQuery _) => true | _ => false)
  check "an undeclared parameter may repeat (nothing reads it)"
    (decodeGet #[("q", "a"), ("utm_source", "x"), ("utm_source", "y")]).isOk
  check "an unknown parameter is ignored (RFC 6749 §3.1: unrecognised parameters are ignored)"
    (decodeGet #[("q", "a"), ("iss", "https://op.example")]).isOk
  check "an enumeration parameter decodes its case"
    (match decodeGet #[("q", "a"), ("sort", "oldest")] with
     | .ok { sort := some .oldest, .. } => true | _ => false)
  check "...and refuses an undeclared one"
    !(decodeGet #[("q", "a"), ("sort", "random")]).isOk
  check "a POST's input is still its body"
    (match AnyRoute.decodeInput Search .post .json (noForm (In := Search) (by decide)) { query := #[("q", "query")], body := "{\"q\": \"body\"}" } with
     | .ok s => s.q == "body" | _ => false)
  -- The document: the same `In`.
  let op := (anyRoute (Env := Unit) id searchGet).toOperation
  let ps := op.parameters
  check s!"the document lists the GET's input as query parameters ({ps.map (·.name)})"
    (ps.map (·.name) == ["q", "page", "sort"] && ps.all (·.location == .query))
  check "...required exactly as the type requires"
    (ps.map (·.required) == [true, false, false])
  check "...with the enumeration's cases"
    ((ps.find? (·.name == "sort")).bind (·.enum) == some ["newest", "oldest"])
  check "...rendered as an OpenAPI string enum"
    ((ps.find? (·.name == "sort")).map (fun p => jsonText p.toJson) ==
      some "{\"name\":\"sort\",\"in\":\"query\",\"required\":false,\"schema\":{\"type\":\"string\",\"enum\":[\"newest\",\"oldest\"]}}")
  check "...and no request body" op.requestBody.isNone
  check "a POST route lists no query parameters"
    ((anyRoute (Env := Unit) id searchPost).toOperation.parameters.isEmpty)
  -- The surface: a query is read by the decoder alone.
  let sGet := Surface.ofRoutes [anyRoute (Env := Unit) id searchGet]
  let sGetNoPage := Surface.ofRoutes [anyRoute (Env := Unit) id searchGetNoPage]
  let sGetMore := Surface.ofRoutes [anyRoute (Env := Unit) id searchGetMore]
  let sPost := Surface.ofRoutes [anyRoute (Env := Unit) id searchPost]
  let sPostNoPage := Surface.ofRoutes [anyRoute (Env := Unit) id searchPostNoPage]
  check "removing an optional QUERY parameter is compatible (the decoder ignores what old clients still send)"
    ((sGet.compare sGetNoPage).all (!·.isBreaking))
  check "...and the real decoder agrees"
    (AnyRoute.decodeInput SearchNoPage .get .json (noForm (In := SearchNoPage) (by decide)) { query := #[("q", "a"), ("page", "2")] }).isOk
  check "removing an optional BODY field is still breaking (the closed-world server refuses it)"
    ((sPost.compare sPostNoPage).any (·.isBreaking))
  check "adding a required query parameter is breaking"
    ((sGet.compare sGetMore).any (·.isBreaking))
  check "...and the real decoder agrees"
    !(AnyRoute.decodeInput SearchMore .get .json (noForm (In := SearchMore) (by decide)) { query := #[("q", "a")] }).isOk
  -- A query field that can never decode is a gate failure.
  let bad := (Surface.ofRoutes [anyRoute (Env := Unit) id badGet]).endpoints.flatMap Endpoint.queryProblems
  check s!"a non-string query parameter is named by the gate ({bad})" (bad.length == 1)
  check "...and the real decoder indeed refuses every value"
    !(AnyRoute.decodeInput BadQuery .get .json (noForm (In := BadQuery) (by decide)) { query := #[("n", "5")] }).isOk
  check "a string-typed query input has no problems" (sGet.endpoints.flatMap Endpoint.queryProblems).isEmpty

/-! ## 9. Publication: requests closed, responses open -/

/-- A structure with a field NAMED like the keyword. -/
structure KeywordField where
  additionalProperties : Bool
  inner : V1
deriving ApiType, Repr

/-- Every `additionalProperties` key removed, at every depth. -/
partial def stripAdditional : JsonValue → JsonValue
  | .obj kvs => .obj (kvs.filterMap fun (k, v) =>
      if k == "additionalProperties" then none else some (k, stripAdditional v))
  | .arr xs => .arr (xs.map stripAdditional)
  | j => j

/-- Is any `additionalProperties` key `false`, at any depth? -/
partial def anyClosed : JsonValue → Bool
  | .obj kvs => kvs.any fun (k, v) => (k == "additionalProperties" && v == .bool false) || anyClosed v
  | .arr xs => xs.any anyClosed
  | _ => false

def publicationCase (label : String) (s : Json.Schema) : CheckM Unit := do
  let req := Direction.request.publish s
  let resp := Direction.response.publish s
  check s!"publish {label}: a request's schema is the schema's document, unchanged"
    (req == Json.Schema.toValue s)
  check s!"publish {label}: a response's schema refuses an undeclared key nowhere" (!anyClosed resp)
    (jsonText resp)
  check s!"publish {label}: …and differs from the request's only in additionalProperties"
    (stripAdditional resp == stripAdditional req)

def publicationSuite : CheckM Unit := do
  publicationCase "V1" (Json.Schema.schemaOf V1)
  publicationCase "V2 (snake_case)" (Json.Schema.schemaOf V2)
  publicationCase "Holder (nested, tagged union, Option, array)" (Json.Schema.schemaOf Holder)
  publicationCase "Loose (open_world)" (Json.Schema.schemaOf Loose)
  publicationCase "Tup (prefixItems)" (Json.Schema.schemaOf Tup)
  publicationCase "List (Option V1)" (Json.Schema.schemaOf (List (Option V1)))
  publicationCase "KeywordField" (Json.Schema.schemaOf KeywordField)
  check "a request's closed schema is closed (the guardrail stays)"
    (anyClosed (Direction.request.publish (Json.Schema.schemaOf Holder)))
  -- a property NAMED additionalProperties is a name, not the keyword: its schema is untouched
  let kw := Direction.response.publish (Json.Schema.schemaOf KeywordField)
  check "a property named `additionalProperties` keeps its own schema"
    (((kw.lookup "properties").bind (·.lookup "additionalProperties")) == some (.obj [("type", .str "boolean")]))
    (jsonText kw)
  -- the model of the same choice: a response's shape opened, a request's as validated, and a real
  -- response accepted by its opened shape (`accept_opened`, on real data).
  let holder : Holder := { color := .red, shape := .square 2 "x", maybe := none, nums := #[1, -2]
                           inner := { id := 1, name := "n", tags := ["t"], note := some "o" } }
  match shapeOf Holder with
  | .error e => failWith "the model: Holder translates" e
  | .ok sh =>
    check "the model: a response's published shape refuses no undeclared key"
      (!(Direction.published .response sh).closedSomewhere)
    check "the model: a request's published shape is the validated one"
      (jsonText (Direction.published .request sh).toJson == jsonText sh.toJson)
    check "a real response is accepted by its opened shape"
      (accepts .server (Direction.published .response sh) (Json.encode holder))
    -- and the published (opened) DOCUMENT admits it, through the real validator
    check "a real response validates against its opened schema"
      ((Json.Schema.validate ((Json.Schema.schemaOf Holder).opened) (Json.encode holder)).isOk)

/-! ## 10. Events then the answer: the event type is in the surface

A route may stream events before it answers (`EventsThen Ev A`, registered with
`anyEventsRoute`). Until 2026-11-22 the surface recorded only its ANSWER, so
changing what a route streams changed nothing a client could be warned about.
`Endpoint.events` is `Ev`'s shape now (`ofRoute_eventsThen`), and the gate
judges a change to it in the response direction (`compareEvents`). Checked
here on real types and the real decoder: the surface differs, the identity
differs, the finding names `response.events`, and an old client's decoder
really refuses the widened event. -/

namespace Evt

inductive PhaseV1 where | start | stop
deriving ApiType, Repr

inductive PhaseV2 where | start | stop | progress
deriving ApiType, Repr

structure TickV1 where
  phase : PhaseV1
deriving ApiType, Repr

structure TickV2 where
  phase : PhaseV2
deriving ApiType, Repr

structure TickV1More where
  phase : PhaseV1
  label : Option String
deriving ApiType, Repr

structure AnswerFull where
  ok : Bool
  extra : Bool
deriving ApiType, Repr

structure AnswerSlim where
  ok : Bool
deriving ApiType, Repr

end Evt

open Evt in
def evRoute (Ev A : Type) [ApiType Ev] [ApiType A] (a : A) :
    Route Unit NoBody (Ndugueo.EventsThen Ev A) Empty :=
  { method := .post, path := "/ev", handler := fun _ _ => pure (.ok (.now a)) }

open Evt in
def plainEvRoute : Route Unit NoBody AnswerFull Empty :=
  { method := .post, path := "/ev", handler := fun _ _ => pure (.ok ⟨true, true⟩) }

open Evt in
def evSurface (Ev A : Type) [ApiType Ev] [ApiType A] (a : A) : Ndugueo.Api.Surface :=
  Ndugueo.Api.Surface.ofRoutes
    [anyEventsRoute (Env := Unit) (fun (_ : Unit) => ()) (fun (_ : A) => Envelope.plain) (evRoute Ev A a)]

/-- A record written before the `events` member: the member removed from
every endpoint (what every surface in the tree looked like until
). -/
def withoutEvents (j : JsonValue) : JsonValue :=
  let stripEndpoint (e : JsonValue) : JsonValue :=
    match e with
    | .obj kvs => .obj (kvs.filter (·.1 != "events"))
    | e => e
  match j with
  | .obj kvs => .obj (kvs.map fun (k, v) =>
      if k == "endpoints" then
        (k, match v with | .arr es => .arr (es.map stripEndpoint) | v => v)
      else (k, v))
  | j => j

def eventsSuite : CheckM Unit := do
  let s1 := evSurface Evt.TickV1 Evt.AnswerFull ⟨true, true⟩
  let s2 := evSurface Evt.TickV2 Evt.AnswerSlim ⟨true⟩
  let sMore := evSurface Evt.TickV1More Evt.AnswerFull ⟨true, true⟩
  let sPlain := Ndugueo.Api.Surface.ofRoutes
    [anyRoute (Env := Unit) (fun (_ : Unit) => ()) plainEvRoute]
  check s!"changing the event type changes the surface ({jsonText s1.canonical})"
    (jsonText s1.canonical != jsonText s2.canonical)
  check "...and the identity a client embeds"
    (s1.identity fakeDigest != s2.identity fakeDigest)
  -- One endpoint each, as `Endpoint.ofRoute` presents it (and `ofRoute_eventsThen` says).
  match s1.endpoints, sPlain.endpoints with
  | [e1], [ep] =>
    check "an events route's endpoint records the event type's shape"
      (match e1.events with
       | .some w => jsonText w.toJson == jsonText (Wire.ofSchema (Json.Schema.schemaOf Evt.TickV1)).toJson
       | _ => false)
    check "...and its answer beside it"
      (e1.response.map (fun w => jsonText w.toJson) ==
        some (jsonText (Wire.ofSchema (Json.Schema.schemaOf Evt.AnswerFull)).toJson))
    check "a route without events records NONE (not merely absent)"
      (match ep.events with | .none => true | _ => false)
  | _, _ => failWith "one endpoint in each surface" ""
  check "...and its canonical JSON says so for every endpoint (`\"events\": null`)"
    (((jsonText sPlain.canonical).splitOn "\"events\":null").length == 2)
  check "an events endpoint's canonical form reads back" (s1.roundTrips && sPlain.roundTrips)
  -- The verdict: the response direction, at response.events, and not the answer's path.
  let breaking := (s1.compare s2).filter (·.isBreaking) |>.map Finding.render
  check s!"a widened event enum is breaking at `response.events.phase` ({breaking})"
    (breaking.contains
      "POST /ev → response.events.phase: new enum case(s) [progress] (old clients refuse them; breaks old clients)")
  check "...and the answer's own removal is a separate finding at `response.extra`"
    (breaking.contains "POST /ev → response.extra: removed or made optional (old clients require it; breaks old clients)")
  check "...and the old client's real decoder refuses the widened event"
    (!realClient Evt.TickV1 (Json.encode (Evt.TickV2.mk .progress)))
  -- An additive event change is compatible, and noted where it happened.
  let compat := s1.compare sMore
  check "adding an optional event field is not breaking" (compat.all (!·.isBreaking))
  check s!"...and is noted at `response.events.label` ({compat.map Finding.render})"
    ((compat.map Finding.render).contains
      "POST /ev → response.events.label: added field (old clients ignore it)")
  -- An endpoint that gains the capability, and one that loses it.
  check "an endpoint that may now stream first is breaking"
    ((sPlain.compare s1).any fun f => f.isBreaking && f.path == "response.events")
  check "...and one that stops streaming is only a note"
    ((s1.compare sPlain).all fun f => !f.isBreaking)
  check s!"...the note says so ({(s1.compare sPlain).map Finding.render})"
    (((s1.compare sPlain).map Finding.render).contains
      "POST /ev → response.events: no longer preceded by events (an old client reads the plain answer as before)")
  -- The gate holds a release and refuses the change, as it does for any break.
  let rel : Gate.Release := { identity := s1.identity fakeDigest, surface := s1 }
  let snap : Gate.Snapshot := ⟨[rel], [{ src := none, dst := rel.identity, kind := .initial }]⟩
  check "the gate holding a released events surface refuses a changed event type"
    ((Gate.breaksAgainst snap s2).map (·.1.identity) == [s1.identity fakeDigest])
  -- A RECORD from before the member: every endpoint unrecorded, re-rendered
  -- byte for byte (the released identities stand), and a change to its events
  -- is NOT judged — a note, never a break (the false alarm that would leave
  -- `update --break` — retiring the release — as the only way through).
  match Ndugueo.Api.Surface.ofJson (withoutEvents s1.canonical) with
  | .ok old =>
    check "a surface with no `events` member reads as UNRECORDED, not as none"
      (old.endpoints.all fun e => match e.events with | .unrecorded => true | _ => false)
    check "...and re-renders byte for byte (the released identity stands)"
      (jsonText old.canonical == jsonText (withoutEvents s1.canonical))
    check s!"...and a change to its events is a note, not a break ({(old.compare s1).map Finding.render})"
      ((old.compare s1).all fun f => !f.isBreaking &&
        f.path == "response.events" &&
        (f.message.splitOn "re-record the release").length > 1)
  | .error e => failWith "a surface with no `events` member reads back" e

end ApiCompatTest

open ApiCompatTest in
def main : IO UInt32 :=
  Check.main "apitest"
    [ ("measured decoder behaviour", measured)
    , ("the model never accepts what a real reader refuses", modelSuite)
    , ("the checker against real evolutions", evolutionSuite)
    , ("the canonical form reads back", canonicalSuite)
    , ("the surface", surfaceSuite)
    , ("adapters against the real readers", adapterSuite)
    , ("the gate, through adapters", adaptedGateSuite)
    , ("query input", querySuite)
    , ("publication: requests closed, responses open", publicationSuite)
    , ("events: the event type is in the surface", eventsSuite) ]
