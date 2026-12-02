-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Rar
public import Authz.Consent

public section
@[expose] section

/-!
# `Authz.Detail.Registry` — the first application's `contact-landlord` type, registered

**One instance of `Authz.Rar.Registry`** (2026-10-20). Until then
this module WAS the registry — a closed inductive `DetailType` with one
constructor, its decoder, and the metadata list — and the AS, the RS and the
consent screen were written against it. Now the registry is a parameter of the
platform, and this module is what the first application registers for its one type:

| field | here |
|---|---|
| `types`, `typeOf` | `[n.typeUri]` — the deployment's URI (`Rar.Naming`) |
| `decodeMembers`, `encode` | `decodeContactLandlord`, `encodeEntry` — strict (fork F2): exactly `contactLandlordMembers`, each once; closed enumerations |
| `renames` | `n.renames`: the spellings the deployment wrote before, read from STORED grants only (`Rar.Naming.legacy`) |
| `locations` | the entry's `locations` |
| `order` | `Authz.Le` (`Authz.Detail`): fieldwise, sound for `Allows` (`allows_mono`) |
| `Clause`, `render`, `describe` | `Authz.Consent` |
| `Narrowing` | an optional message cap: `min`, so it only lowers `maxMessages` |

`registryOf` is the registration as a FUNCTION of what a deployment supplies —
the RFC 9396 §2 `type` URI, and the spellings it retired — because neither is
the library's to choose (a released default would name an application's
domain). The package's own example is `exampleRegistry`, at a URN no issuer
registers.

What used to be proved here for this one type — unknown types are refused,
with the liberal decoder as the counter — is proved in `Authz.Rar` for every
registry; `unknownTypeSpec` below is that `Spec` at this registry.

Wire spellings are given once each and round-trip (`districtOfWire_wire`, …).
`encode` and `decodeMembers` agree on every entry: `registryOf_lawful` (the
stored decoder reads back every encoded entry). That became a theorem when the
type stopped admitting the entries the codec refuses — an empty `locations`
(`ContactLandlord.locations_ne`) and an empty window (`Window.ordered`); until
then it was `exists_rejected_entry`, a stated gap, deleted when it stopped
elaborating.
-/

namespace Authz.ContactLandlord

open Jose (JsonValue)
open Authz.Rar (RarError)

/-! ## Wire spellings of the enumerations, each once -/

def districtWire : District → String
  | .norrebro => "norrebro" | .vesterbro => "vesterbro" | .osterbro => "osterbro"
  | .frederiksberg => "frederiksberg" | .amager => "amager" | .valby => "valby"

def allDistricts : List District := [.norrebro, .vesterbro, .osterbro, .frederiksberg, .amager, .valby]

def districtOfWire? (s : String) : Option District := allDistricts.find? (districtWire · = s)

def actionWire : Action → String
  | .sendMessage => "send_message"

def actionOfWire? (s : String) : Option Action := [Action.sendMessage].find? (actionWire · = s)

def withheldWire : Withheld → String
  | .phone => "phone" | .email => "email"

def withheldOfWire? (s : String) : Option Withheld :=
  [Withheld.phone, .email].find? (withheldWire · = s)

theorem districtOfWire_wire (d : District) : districtOfWire? (districtWire d) = some d := by
  cases d <;> decide
theorem actionOfWire_wire (a : Action) : actionOfWire? (actionWire a) = some a := by
  cases a; decide
theorem withheldOfWire_wire (w : Withheld) : withheldOfWire? (withheldWire w) = some w := by
  cases w <;> decide

/-- The members a `contact-landlord` entry has — all REQUIRED. -/
def contactLandlordMembers : List String :=
  ["type", "locations", "actions", "districts", "max_rent_dkk", "max_messages", "window", "withhold"]

open Authz.Rar.Members (field strings nat)

def enumList {α : Type} (name : String) (of : String → Option α) (v : JsonValue) :
    Except RarError (List α) := do
  let ss ← strings name v
  match ss.mapM of with
  | some l => pure l
  | none => throw (.badValue name)

/-- A non-empty list, or `badValue name`: the refusal that makes the empty
`locations` of an entry unrepresentable after decoding. -/
def nonEmpty {α : Type} (name : String) (l : List α) : Except RarError { l : List α // l ≠ [] } :=
  if h : l = [] then .error (.badValue name) else .ok ⟨l, h⟩

/-- What `asNat?` reads is below its bound. -/
theorem asNat?_lt {v : JsonValue} {n : Nat} (h : v.asNat? = some n) : n < wireNatBound := by
  unfold Jose.JsonValue.asNat? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- A whole number below `wireNatBound`, or `badValue name` — `Rar.Members.nat`
with the bound its reader already enforces, carried. -/
def natBelow (name : String) (v : JsonValue) : Except RarError { n : Nat // n < wireNatBound } :=
  match h : v.asNat? with
  | some n => .ok ⟨n, asNat?_lt h⟩
  | none => .error (.badValue name)

/-- **A window from its bounds**, or `badValue "window"` when it would be
empty (`notAfter ≤ notBefore`): an empty window is a refusal, never a value. -/
def windowOf (nb : Nat) (na : { n : Nat // n < wireNatBound }) : Except RarError Authz.Window :=
  if h : na.val ≤ nb then .error (.badValue "window")
  else .ok { notBefore := nb, notAfter := na.val, ordered := by omega, notAfter_lt := na.property }

/-- The strictness checks: every member is one of `contactLandlordMembers`, and
none is given twice. -/
def checkMembers (fields : List (String × JsonValue)) : Except RarError Unit := do
  for (k, _) in fields do
    unless contactLandlordMembers.contains k do throw (.unknownMember k)
  for k in contactLandlordMembers do
    if (JsonValue.obj fields).countKey k > 1 then throw (.repeatedMember k)

/-- The `window` member: an object of exactly `not_before` and `not_after`,
each once, not empty (`windowOf`). -/
def decodeWindow : JsonValue → Except RarError Authz.Window
  | .obj w => do
    for (k, _) in w do
      unless k = "not_before" ∨ k = "not_after" do throw (.unknownMember s!"window.{k}")
    let nb ← nat "window.not_before" (← (field w "not_before").mapError fun _ => .missingMember "window.not_before")
    let na ← natBelow "window.not_after" (← (field w "not_after").mapError fun _ => .missingMember "window.not_after")
    if (JsonValue.obj w).countKey "not_before" > 1 ∨ (JsonValue.obj w).countKey "not_after" > 1 then
      throw (.repeatedMember "window")
    windowOf nb na
  | _ => throw (.badValue "window")

/-- Decode the members of a `contact-landlord` entry. Strict: exactly the
members of `contactLandlordMembers`, each once. -/
def decodeContactLandlord (fields : List (String × JsonValue)) : Except RarError ContactLandlord := do
  checkMembers fields
  let ⟨locations, hl⟩ ← nonEmpty "locations" (← strings "locations" (← field fields "locations"))
  let actions ← enumList "actions" actionOfWire? (← field fields "actions")
  let districts ← enumList "districts" districtOfWire? (← field fields "districts")
  let ⟨maxRentDkk, hr⟩ ← natBelow "max_rent_dkk" (← field fields "max_rent_dkk")
  let ⟨maxMessages, hm⟩ ← natBelow "max_messages" (← field fields "max_messages")
  let window ← decodeWindow (← field fields "window")
  let withhold ← enumList "withhold" withheldOfWire? (← field fields "withhold")
  return { locations, actions, districts, maxRentDkk, maxMessages, window, withhold, locations_ne := hl,
           maxRentDkk_lt := hr, maxMessages_lt := hm }

/-- A list of strings as a JSON array. -/
def strs (l : List String) : JsonValue := .arr (l.map Rfc8259.JsonValue.str)

/-- The window as JSON: members sorted by name. -/
def windowJson (w : Authz.Window) : JsonValue :=
  .obj [("not_after", .num (.ofNat w.notAfter)), ("not_before", .num (.ofNat w.notBefore))]

/-- An entry's members, with the deployment's `type` URI, sorted by name. -/
def encodeFields (typeUri : String) (d : Authz.ContactLandlord) : List (String × JsonValue) :=
  [ ("actions", strs (d.actions.map actionWire))
  , ("districts", strs (d.districts.map districtWire))
  , ("locations", strs d.locations)
  , ("max_messages", .num (.ofNat d.maxMessages))
  , ("max_rent_dkk", .num (.ofNat d.maxRentDkk))
  , ("type", .str typeUri)
  , ("window", windowJson d.window)
  , ("withhold", strs (d.withhold.map withheldWire)) ]

/-- One entry as JSON, with the deployment's `type` URI. Members sorted by name
(the window's too) — the order `Lean.Json.mkObj` wrote them in until
2026-11-11, so the `details` column's bytes did not change. -/
def encodeEntry (typeUri : String) (d : Authz.ContactLandlord) : JsonValue :=
  .obj (encodeFields typeUri d)

/-! ## The round trip: what is written reads back -/

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem mapM_of_wire {α β : Type} (of : β → Option α) (wire : α → β)
    (h : ∀ a, of (wire a) = some a) : ∀ l : List α, (l.map wire).mapM of = some l
  | [] => rfl
  | a :: l => by
    (simp only [List.map_cons, List.mapM_cons, h a, mapM_of_wire of wire h l]) <;> rfl

theorem mapM_asString (l : List String) :
    (l.map Rfc8259.JsonValue.str).mapM Jose.JsonValue.asString? = some l :=
  mapM_of_wire Jose.JsonValue.asString? Rfc8259.JsonValue.str (fun _ => rfl) l

theorem strings_strs (name : String) (l : List String) : strings name (strs l) = .ok l := by
  simp only [strs, Authz.Rar.Members.strings, mapM_asString]

theorem enumList_strs {α : Type} (name : String) (of : String → Option α) (wire : α → String)
    (h : ∀ a, of (wire a) = some a) (l : List α) : enumList name of (strs (l.map wire)) = .ok l := by
  unfold enumList
  rw [strings_strs, except_ok_bind]
  (simp only [mapM_of_wire of wire h l]) <;> rfl

theorem nonEmpty_ok {α : Type} (name : String) {l : List α} (h : l ≠ []) :
    nonEmpty name l = .ok ⟨l, h⟩ := by
  unfold nonEmpty
  rw [dite_eq_right h]

theorem asNat?_ofNat {n : Nat} (h : n < wireNatBound) :
    Jose.JsonValue.asNat? (.num (.ofNat n)) = some n := by
  show (if n < 10 ^ 20 then some n else none) = some n
  exact ite_eq_left h

theorem natBelow_ofNat (name : String) {n : Nat} (h : n < wireNatBound) :
    natBelow name (.num (.ofNat n)) = .ok ⟨n, h⟩ := by
  unfold natBelow
  split
  · rename_i m hm
    rw [asNat?_ofNat h] at hm
    cases hm
    rfl
  · rename_i hm
    rw [asNat?_ofNat h] at hm
    cases hm

theorem nat_ofNat (name : String) {n : Nat} (h : n < wireNatBound) :
    nat name (.num (.ofNat n)) = .ok n := by
  simp only [Authz.Rar.Members.nat, asNat?_ofNat h]

theorem windowOf_window (w : Authz.Window) : windowOf w.notBefore ⟨w.notAfter, w.notAfter_lt⟩ = .ok w := by
  unfold windowOf
  have := w.ordered
  split
  · rename_i h
    exact absurd h (by show ¬ (w.notAfter ≤ w.notBefore); omega)
  · rfl

theorem checkMembers_encode (t : String) (d : Authz.ContactLandlord) :
    checkMembers (encodeFields t d) = .ok () := by
  (simp [checkMembers, encodeFields, contactLandlordMembers, Jose.JsonValue.countKey]) <;> rfl

theorem decodeWindow_window (w : Authz.Window) : decodeWindow (windowJson w) = .ok w := by
  have hb : w.notBefore < wireNatBound := Nat.lt_trans w.ordered w.notAfter_lt
  simp [decodeWindow, windowJson, Authz.Rar.Members.field, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go,
    Except.mapError, except_ok_bind, nat_ofNat _ hb, natBelow_ofNat _ w.notAfter_lt, Jose.JsonValue.countKey,
    windowOf_window]

theorem field_locations (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "locations" = .ok (strs d.locations) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem field_actions (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "actions" = .ok (strs (d.actions.map actionWire)) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem field_districts (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "districts" = .ok (strs (d.districts.map districtWire)) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem field_max_rent_dkk (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "max_rent_dkk" = .ok (.num (.ofNat d.maxRentDkk)) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem field_max_messages (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "max_messages" = .ok (.num (.ofNat d.maxMessages)) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem field_window (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "window" = .ok (windowJson d.window) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem field_withhold (t : String) (d : Authz.ContactLandlord) :
    field (encodeFields t d) "withhold" = .ok (strs (d.withhold.map withheldWire)) := by
  simp [Authz.Rar.Members.field, encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

/-- **Every entry decodes back from its encoding** — the codec's round trip,
true of every entry since the type admits only the ones the decoder accepts. -/
theorem decodeContactLandlord_encode (t : String) (d : Authz.ContactLandlord) :
    decodeContactLandlord (encodeFields t d) = .ok d := by
  have hmr := natBelow_ofNat "max_rent_dkk" d.maxRentDkk_lt
  have hmm := natBelow_ofNat "max_messages" d.maxMessages_lt
  (simp only [decodeContactLandlord, checkMembers_encode, field_locations t d, field_actions t d, field_districts t d, field_max_rent_dkk t d, field_max_messages t d, field_window t d, field_withhold t d,
    except_ok_bind, strings_strs, nonEmpty_ok _ d.locations_ne,
    enumList_strs _ _ _ actionOfWire_wire, enumList_strs _ _ _ districtOfWire_wire,
    enumList_strs _ _ _ withheldOfWire_wire, hmr, hmm, decodeWindow_window]) <;> rfl

/-! ## The registration -/

/-- **The cap a resource owner may set on the consent screen**: at most this
many messages per entry, or no cap. -/
abbrev Cap := Option Nat

/-- Apply a cap to one entry. `min`, so a cap can only lower. -/
def narrowCap (cap : Cap) (d : ContactLandlord) : ContactLandlord :=
  match cap with
  | none => d
  | some c =>
    { d with maxMessages := min c d.maxMessages, maxMessages_lt := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) d.maxMessages_lt }

theorem narrowCap_le (cap : Cap) (d : ContactLandlord) : narrowCap cap d ⊑ d := by
  cases cap with
  | none => exact Le.refl d
  | some c =>
    exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, Nat.le_refl _,
      Nat.min_le_right _ _, ⟨Nat.le_refl _, Nat.le_refl _⟩, List.Subset.refl _⟩

/-- `⊑`, as the registry's attenuation order. -/
def order : Rar.Order ContactLandlord where
  Le := Le
  refl := Le.refl
  trans := Le.trans

/-- **A deployment's registration of `contact-landlord`**, from the naming it
supplies. Its `type` URI is its own (RFC 9396 §2: a URI the issuer controls);
its retired spellings are read from stored grants and access tokens, and every
entry it decodes is of a type it writes
(`Rar.Registry.decodeStoredEntry_typeOf`). -/
def registryOf (n : Rar.Naming) : Rar.Registry ContactLandlord where
  types := [n.typeUri]
  typeOf _ := n.typeUri
  typeOf_mem _ := List.mem_singleton_self _
  renames := n.renames
  decodeMembers _ fields := decodeContactLandlord fields
  decodeMembers_typeOf _ ht _ _ _ := (List.mem_singleton.mp ht).symm
  encode := encodeEntry n.typeUri
  locations := (·.locations)
  order := order
  Clause := Clause
  render := render
  ofClauses := ofClauses
  ofClauses_render := ofClauses_render
  describe := describe
  Narrowing := Cap
  keep := none
  narrow := narrowCap
  narrow_le := narrowCap_le
  narrow_keep _ := rfl
  admitsUsed d u := decide (u ≤ d.maxMessages)

theorem type_encode (t : String) (d : Authz.ContactLandlord) :
    (JsonValue.obj (encodeFields t d)).lookup "type" = some (.str t) := by
  simp [encodeFields, Jose.JsonValue.lookup, Jose.JsonValue.lookup.go]

theorem countType_encode (t : String) (d : Authz.ContactLandlord) :
    (JsonValue.obj (encodeFields t d)).countKey "type" = 1 := by
  simp [encodeFields, Jose.JsonValue.countKey]

theorem depth_strs (l : List String) : (strs l).depth ≤ 2 := by
  have h : ∀ l : List String, Rfc8259.JsonValue.depthItems (l.map Rfc8259.JsonValue.str) ≤ 1 := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons s l ih =>
      show max 1 (Rfc8259.JsonValue.depthItems (l.map Rfc8259.JsonValue.str)) ≤ 1
      exact Nat.max_le.mpr ⟨Nat.le_refl _, ih⟩
  show Rfc8259.JsonValue.depthItems (l.map Rfc8259.JsonValue.str) + 1 ≤ 2
  have := h l
  omega

theorem depth_encode (t : String) (d : Authz.ContactLandlord) :
    (Rfc8259.JsonValue.obj (encodeFields t d)).depth ≤ 3 := by
  have h1 := depth_strs (d.actions.map actionWire)
  have h2 := depth_strs (d.districts.map districtWire)
  have h3 := depth_strs d.locations
  have h4 := depth_strs (d.withhold.map withheldWire)
  simp only [encodeFields, windowJson, Rfc8259.JsonValue.depth, Rfc8259.JsonValue.depthMembers]
  omega

/-- **The registration's codec is lawful**: the stored decoder reads back every
entry it encodes, within the printer's depth. A theorem since the type admits
only the entries the decoder accepts (`Window.ordered`, `Window.notAfter_lt`,
`ContactLandlord.locations_ne`, `maxRentDkk_lt`, `maxMessages_lt`).
TheoDD-comment-required: made unrepresentable — those invariants; this is the
round trip `exists_rejected_entry` used to refute. -/
theorem registryOf_lawful (n : Rar.Naming) : (registryOf n).Lawful where
  decode_encode d := by
    have hren : (registryOf n).renameTo? n.typeUri = none :=
      (registryOf n).renameTo?_none_of_mem (List.mem_singleton_self _)
    have htypes : (registryOf n).types = [n.typeUri] := rfl
    have hdm : ∀ t fs, (registryOf n).decodeMembers t fs = decodeContactLandlord fs := fun _ _ => rfl
    have henc : (registryOf n).encode d = .obj (encodeFields n.typeUri d) := rfl
    rw [henc]
    simp [Rar.Registry.decodeStoredEntry, Rar.Registry.decodeEntry, type_encode, countType_encode, hren,
      htypes, hdm, decodeContactLandlord_encode, Jose.JsonValue.asString?]
  encode_depth d := by
    show (Rfc8259.JsonValue.obj (encodeFields n.typeUri d)).depth < Rfc8259.defaultMaxDepth
    have := depth_encode n.typeUri d
    have h512 : Rfc8259.defaultMaxDepth = 512 := rfl
    omega

/-- **This package's own example naming**: a URN in the `formality` namespace,
which no issuer registers, so an example cannot collide with a deployment's
`type` (RFC 9396 §2). A deployment supplies its own (`Rar.Naming`). -/
def exampleNaming : Rar.Naming := { typeUri := "urn:formality:authz:contact-landlord" }

/-- The example registration the package's tests and examples use. -/
def exampleRegistry : Rar.Registry ContactLandlord := registryOf exampleNaming

/-- An entry admits what does not exceed its `maxMessages` (D3). -/
@[simp] theorem registryOf_admitsUsed (n : Rar.Naming) (d : ContactLandlord) (u : Nat) :
    (registryOf n).admitsUsed d u = true ↔ u ≤ d.maxMessages := by
  simp [registryOf]

/-- The registration's order is `⊑`. -/
@[simp] theorem registryOf_le (n : Rar.Naming) (d e : ContactLandlord) :
    (registryOf n).order.Le d e ↔ d ⊑ e := Iff.rfl

/-- **Unknown types are refused, with teeth**, at this registry: the liberal
decoder accepts `[{"type":"https://bank.example/payment"}]` as a request for
nothing. -/
def unknownTypeSpec (n : Rar.Naming) (t : String) (ht : t ∉ (registryOf n).types) :
    Formality.Spec (Rar.Registry.Decoder ContactLandlord) :=
  (registryOf n).unknownTypeSpec t ht

end Authz.ContactLandlord
