-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Rar.Sum
public import Authz.Detail.Registry

public section
@[expose] section

/-!
# A toy RAR type, and one authorization server for two applications

The platform's claim is that an application registers its RAR
types and the AS, the PEP and the consent screen are generic in them. Two
registries exist in real applications — the first application's
`contact-landlord` and a room-booking service's `room-booking` — and both are
numeric budgets with a numeric narrowing. This file is a third, deliberately UNLIKE them, so that genericity is
exercised along the axes those two share:

* its order is set inclusion over a closed enumeration, not `≤` on a count;
* it has nothing to narrow on the consent screen (`Narrowing := Unit`, no form
  part), and no budget (`admitsUsed` is the default);
* it is not anyone's design for a real app (the first application's own type is
  a separate question): `toy.example` is RFC 2606-reserved.

```json
{ "type": "https://toy.example/authz/paint", "locations": ["https://toy.example/mcp"],
  "colours": ["red", "blue"] }
```

"The agent may paint with these colours, at these resource servers."

Then the composition: `both := ContactLandlord.registry.sum Paint.registry`,
the registry of ONE authorization server issuing tokens for the first
application's `/mcp` and the toy's — checked here on concrete requests, and with a
`Formality.Spec` whose counter is the composition that `Registry.sum`'s
disjointness argument refuses.
-/

namespace Authz.Paint

open Jose (JsonValue)
open Authz.Rar (RarError Registry)
open Authz.Rar.Members (field strings)

def typeUri : String := "https://toy.example/authz/paint"

inductive Colour where
  | red | green | blue
  deriving DecidableEq, Repr

def Colour.wire : Colour → String
  | .red => "red" | .green => "green" | .blue => "blue"

def Colour.ofWire? : String → Option Colour
  | "red" => some .red | "green" => some .green | "blue" => some .blue | _ => none

/-- A paint entry: these colours, at these resource servers. -/
structure Paint where
  locations : List String
  colours : List Colour
  deriving DecidableEq, Repr

/-! ## The order: the same servers, a subset of the colours -/

def Le (d e : Paint) : Prop := d.locations = e.locations ∧ ∀ c ∈ d.colours, c ∈ e.colours

instance (d e : Paint) : Decidable (Le d e) := by unfold Le; infer_instance

def order : Rar.Order Paint where
  Le := Le
  refl _ := ⟨rfl, fun _ h => h⟩
  trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨h₁.trans h₃, fun c h => h₄ c (h₂ c h)⟩

/-! ## The codec: strict (F2) -/

def members : List String := ["colours", "locations", "type"]

def decode (fields : List (String × JsonValue)) : Except RarError Paint := do
  for (k, _) in fields do
    unless members.contains k do throw (.unknownMember k)
  for k in members do
    if (JsonValue.obj fields).countKey k > 1 then throw (.repeatedMember k)
  let locations ← strings "locations" (← field fields "locations")
  if locations.isEmpty then throw (.badValue "locations")
  let colours ← (← strings "colours" (← field fields "colours")).mapM fun s =>
    match Colour.ofWire? s with
    | some c => pure c
    | none => throw (.badValue "colours")
  return { locations, colours }

def encode (d : Paint) : JsonValue :=
  .obj [ ("colours", .arr (d.colours.map (.str ·.wire)))
       , ("locations", .arr (d.locations.map .str))
       , ("type", .str typeUri) ]

/-! ## The consent screen: lossless -/

inductive Clause where
  | at (locations : List String)
  | colours (cs : List Colour)
  deriving DecidableEq, Repr

def render (d : Paint) : List Clause := [.at d.locations, .colours d.colours]

def ofClauses : List Clause → Option Paint
  | [.at ls, .colours cs] => some ⟨ls, cs⟩
  | _ => none

theorem ofClauses_render (d : Paint) : ofClauses (render d) = some d := rfl

def describe : Clause → String
  | .at ls => s!"at {ls}"
  | .colours cs => s!"painting only in {cs.map (·.wire)}"

/-- **The toy's registration.** No narrowing, no budget, no scope-implied entry:
the defaults. -/
def registry : Registry Paint where
  types := [typeUri]
  typeOf _ := typeUri
  typeOf_mem _ := List.mem_singleton_self _
  decodeMembers _ := decode
  decodeMembers_typeOf _ ht _ _ _ := (List.mem_singleton.mp ht).symm
  encode := encode
  locations := (·.locations)
  order := order
  Clause := Clause
  render := render
  ofClauses := ofClauses
  ofClauses_render := ofClauses_render
  describe := describe
  Narrowing := Unit
  keep := ()
  narrow _ d := d
  narrow_le _ d := order.refl d
  narrow_keep _ := rfl

/-! ## The toy alone

`Except` has no `DecidableEq`, so the checks compare its two projections. -/

/-- The error, if any. -/
def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

def entry (colours : List JsonValue) (extra : List (String × JsonValue) := []) : JsonValue :=
  .obj ([("type", .str typeUri), ("locations", .arr [.str "https://toy.example/mcp"]),
         ("colours", .arr colours)] ++ extra)

def redBlue : Paint := ⟨["https://toy.example/mcp"], [.red, .blue]⟩

example : (registry.decodeEntry (entry [.str "red", .str "blue"])).toOption = some redBlue := by decide
/-- A colour outside the enumeration is refused, not skipped (F2). -/
example : errOf (registry.decodeEntry (entry [.str "mauve"])) = some (.badValue "colours") := by decide
example : errOf (registry.decodeEntry (entry [.str "red"] [("brush", .str "wide")])) =
    some (.unknownMember "brush") := by decide
/-- Fewer colours attenuate; another colour does not. -/
example : registry.order.Le ⟨redBlue.locations, [.red]⟩ redBlue := by decide
example : ¬ registry.order.Le ⟨redBlue.locations, [.green]⟩ redBlue := by decide

/-! ## One authorization server, two applications -/

/-- The example's naming of the first application's type: a URN no issuer
registers. -/
def roomieUri : String := ContactLandlord.exampleNaming.typeUri

/-- The example's registration of that type, at that naming. -/
def roomie : Registry ContactLandlord := ContactLandlord.registryOf ContactLandlord.exampleNaming

/-- **The first application's `contact-landlord` and the toy's `paint`, in one
AS.** Every side condition is decided: the type lists are disjoint, neither
registry reads the empty screen, and neither has a retired spelling. -/
def both : Registry (ContactLandlord ⊕ Paint) :=
  roomie.sum registry (by decide) (Or.inl rfl) (by decide)

/-- Both metadata documents of such an AS can list exactly the two types. -/
example : both.supportedTypes = [roomieUri, typeUri] := rfl

/-- A request naming one entry of each app decodes to one entry of each, by
the decoder of the app that owns the `type` (`decodeEntry_sum_inr`). -/
theorem both_paint : registry.decodeEntry (entry [.str "red", .str "blue"]) = .ok redBlue := by
  have h : (registry.decodeEntry (entry [.str "red", .str "blue"])).toOption = some redBlue := by decide
  revert h; cases registry.decodeEntry _ <;> simp [Except.toOption]

example : both.decodeEntry (entry [.str "red", .str "blue"]) = .ok (.inr redBlue) :=
  Registry.decodeEntry_sum_inr both_paint

/-- An entry of a third type is still refused (RFC 9396 §5). -/
example : both.decodeEntry (.obj [("type", .str "https://bank.example/payment")]) =
    .error (.unknownType "https://bank.example/payment") :=
  both.decodeEntry_unknown _ [] (by decide)

/-- A paint entry never attenuates to a contact-landlord one: delegation does
not move authority between apps. -/
example (a : Paint) (b : ContactLandlord) : ¬ both.order.Le (.inr a) (.inl b) :=
  Registry.sum_not_le_inr_inl a b

/-! ## Teeth: the composition `sum` refuses to build -/

/-- **A registry that also lists another app's `type`** — the mistake a
copied type list makes. It decodes only its own (its laws hold), but it CLAIMS
`paint`, so `Disjoint impostor registry` is false and `Registry.sum` cannot be
given it. -/
def impostor : Registry ContactLandlord :=
  { roomie with
    types := [roomieUri, typeUri]
    typeOf_mem := fun _ => List.mem_cons_self
    decodeMembers := fun t fs =>
      if t = roomieUri then ContactLandlord.decodeContactLandlord fs
      else .error (.unknownType t)
    decodeMembers_typeOf := fun t _ fs d h => by
      by_cases ht : t = roomieUri
      · exact ht.symm
      · simp only [ht, ite_false] at h; cases h }

example : ¬ Registry.Disjoint impostor registry := by decide

/-- The paint entry's members, as the dispatch hands them over. -/
def redBlueFields : List (String × JsonValue) :=
  [("type", .str typeUri), ("locations", .arr [.str "https://toy.example/mcp"]),
   ("colours", .arr [.str "red", .str "blue"])]

/-- **Every app's entries reach that app's decoder, with teeth.** The impl is
the dispatch of `both`; the counter is the same dispatch over `impostor`, which
`Registry.sum` refuses for want of `Disjoint`: it hands `paint` entries to
the first application's registry, and the toy app never sees them. -/
def disjointSpec : Formality.Spec (String → List (String × JsonValue) → Except RarError (ContactLandlord ⊕ Paint)) where
  prop := Registry.KeepsSecond (R₂ := registry)
  impl := Registry.sumDecodeMembers roomie registry
  satisfies := Registry.sumDecodeMembers_keepsSecond _ _ (by decide)
  counter := Registry.sumDecodeMembers impostor registry
  rejects := fun h => by
    have hd : (decode redBlueFields).toOption = some redBlue := by decide
    have hd' : decode redBlueFields = .ok redBlue := by
      revert hd; cases decode redBlueFields <;> simp [Except.toOption]
    have := h typeUri (List.mem_singleton_self _) redBlueFields redBlue hd'
    have hn : typeUri ≠ roomieUri := by decide
    simp [Registry.sumDecodeMembers, impostor, hn, Functor.map, Except.map] at this

end Authz.Paint
