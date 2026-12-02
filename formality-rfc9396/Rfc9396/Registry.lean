-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9396.Envelope

public section
@[expose] section

/-!
# `Rfc9396.Registry` — the `authorization_details` types a party registers

RFC 9396 leaves the *algebra* of an authorization details type to each type:
"there is no standardized mechanism to compare two arbitrary authorization
detail requests" (§6.1). A party that is generic in the application therefore
takes, from each application, exactly what the RFC leaves open — and nothing
else must know it. `Registry D` is that value.

| field | the question it answers | the RFC |
|---|---|---|
| `types`, `typeOf`, `typeOf_mem` | the `type` URIs that are the app's; which one an entry is | §2, §2.1 |
| `decodeMembers`, `decodeMembers_typeOf` | the STRICT codec of one entry | §5 |
| `encode` | the entry as JSON, `type` included | §7, §9.2 |
| `locations` | RAR's common `locations` | §2.2 |
| `order` | attenuation: is `d` at most `e` | §6.1 |

The laws are FIELDS: a registry whose decoder disagrees with its `typeOf`, or
whose order is not a preorder, does not elaborate.

What every registry gets from this module, proved once:

* `decodeRequestJson` — the `authorization_details` parameter: non-empty, every
  entry of a registered type, one bad entry refuses all
  (`decodeRequestJson_refuses_unknown`, `unknownTypeSpec`);
* `decodeStoredJson` — a grant's entries as stored or as an introspection
  answer carries them: the same entry decoder, where `[]` is a grant with no
  entries (`decodeStoredJson_nil`, `storedSpec`);
* `supportedTypes` and `decodeEntry_registered` / `decodeEntry_unknown`: a type
  is advertised exactly when the decoder dispatches it;
* `Order.AllLe` (pointwise, same length): the attenuation the ledger uses.

`Rfc9396.none : Registry Empty` is the registry of an application with no RAR
types: it advertises nothing and refuses every entry.

Copied from `Authz.Rar`; the consent screen, narrowing,
`admitsUsed` and `implied` are the platform's and stayed there. -/

namespace Rfc9396

open Jose (JsonValue)

/-! ## The attenuation order -/

/-- **An app's attenuation order**: `Le d e` — entry `d` grants at most what
`e` grants. A preorder, decidable (the AS and the exchange endpoint decide it).
Soundness against the app's denotation is the app's theorem: the framework
only needs the order. -/
structure Order (D : Type) where
  Le : D → D → Prop
  [dec : ∀ d e, Decidable (Le d e)]
  refl : ∀ d, Le d d
  trans : ∀ {a b c : D}, Le a b → Le b c → Le a c

attribute [instance] Order.dec

namespace Order
variable {D : Type} (o : Order D)

/-- **Pointwise `Le`, same length.** Entry `i` of the narrower list is charged
against entry `i` of the wider one (an application may key a ledger by
`(grant, index)`), so dropping an entry is narrowing it, never removing it. -/
def AllLe : List D → List D → Prop
  | [], [] => True
  | d :: ds, e :: es => o.Le d e ∧ AllLe ds es
  | _, _ => False

instance allLeDec : (ds es : List D) → Decidable (o.AllLe ds es)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | d :: ds, e :: es =>
    have := allLeDec ds es
    if h : o.Le d e then
      if h' : o.AllLe ds es then isTrue ⟨h, h'⟩ else isFalse (fun ⟨_, x⟩ => h' x)
    else isFalse (fun ⟨x, _⟩ => h x)

theorem AllLe.refl : ∀ (ds : List D), o.AllLe ds ds
  | [] => trivial
  | d :: ds => ⟨o.refl d, AllLe.refl ds⟩

theorem AllLe.trans : ∀ {as bs cs : List D}, o.AllLe as bs → o.AllLe bs cs → o.AllLe as cs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, hs⟩, ⟨h', hs'⟩ => ⟨o.trans h h', AllLe.trans hs hs'⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem AllLe.length : ∀ {ds es : List D}, o.AllLe ds es → ds.length = es.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [AllLe.length h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Entry `i` of the narrower list is below entry `i` of the wider one. -/
theorem AllLe.get? : ∀ {ds es : List D} {i : Nat} {d : D},
    o.AllLe ds es → ds[i]? = some d → ∃ e, es[i]? = some e ∧ o.Le d e
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, e' :: _, 0, _, ⟨hle, _⟩, h => by
    simp at h; subst h; exact ⟨e', rfl, hle⟩
  | _ :: _, _ :: _, _ + 1, _, ⟨_, hrest⟩, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact AllLe.get? hrest h

/-- Mapping a narrowing over a list stays pointwise below it. -/
theorem AllLe.map {f : D → D} (hf : ∀ d, o.Le (f d) d) : ∀ (ds : List D), o.AllLe (ds.map f) ds
  | [] => trivial
  | d :: ds => ⟨hf d, AllLe.map hf ds⟩

end Order

/-! ## The registry -/

/-- **What a party registers for its `authorization_details` types.**
See the module docstring for each field. -/
structure Registry (D : Type) where
  /-- The registered RFC 9396 §2 `type` values. Closed: the AS refuses every
  other (§5). -/
  types : List String
  /-- The type of a decoded entry. -/
  typeOf : D → String
  typeOf_mem : ∀ d, typeOf d ∈ types
  /-- Decode an entry's members, given its (registered) `type`. STRICT: an
  unknown member, a repeated member, an unknown enumeration value or a
  wrongly-typed value is refused. The members include `type`. -/
  decodeMembers : String → List (String × JsonValue) → Except RarError D
  /-- An entry decoded as type `t` is of type `t`. -/
  decodeMembers_typeOf : ∀ t ∈ types, ∀ fs d, decodeMembers t fs = .ok d → typeOf d = t
  /-- One entry as JSON, with its `type`. Members listed sorted by name: the
  order `Lean.Json.mkObj` wrote them in until 2026-11-11, so a stored row's
  bytes are what they were. -/
  encode : D → JsonValue
  /-- RAR `locations` (§2.2): the resource servers the entry is for. -/
  locations : D → List String
  /-- The attenuation order. -/
  order : Order D

namespace Registry
variable {D : Type} (R : Registry D)

/-- `authorization_details_types_supported` (RFC 9396 §10). -/
def supportedTypes : List String := R.types

/-- **Decode one entry**: an object whose `type` is registered, decoded by
that type's decoder. A registered `type` given twice is refused here, for
every registry — which one would decide the dispatch is not the type
decoder's to settle. -/
def decodeEntry : JsonValue → Except RarError D
  | .obj fields =>
    match (JsonValue.obj fields).lookup "type" >>= JsonValue.asString? with
    | none => .error .missingType
    | some t =>
      if t ∉ R.types then .error (.unknownType t)
      else if (JsonValue.obj fields).countKey "type" > 1 then .error (.repeatedMember "type")
      else R.decodeMembers t fields
  | _ => .error .notObject

/-- **The `authorization_details` PARAMETER** (RFC 9396 §2): a non-empty JSON
array, every entry of a registered type. One bad entry refuses the request. -/
def decodeRequestJson (v : JsonValue) : Except RarError (List D) :=
  match v with
  | .arr items => if items.isEmpty then .error .empty else items.mapM R.decodeEntry
  | _ => .error .notArray

/-- **A grant's entries, as stored or as an introspection answer carries
them**: the same entry decoder; `[]` is a grant with none (a scope-only grant),
not a refusal. -/
def decodeStoredJson (v : JsonValue) : Except RarError (List D) :=
  match v with
  | .arr items => items.mapM R.decodeEntry
  | _ => .error .notArray

/-- The entries as a JSON array (RFC 9396 §7: the token response). -/
def encodeList (ds : List D) : JsonValue := .arr (ds.map R.encode)

/-! ### Advertised exactly when dispatched -/

/-- An entry whose `type` is not registered is refused as `unknownType`. -/
theorem decodeEntry_unknown (t : String) (rest : List (String × JsonValue)) (h : t ∉ R.types) :
    R.decodeEntry (.obj (("type", .str t) :: rest)) = .error (.unknownType t) := by
  simp [decodeEntry, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?, h]

/-- An entry whose `type` is registered (given once) reaches that type's
decoder. With `decodeEntry_unknown`: `supportedTypes` is exactly the set of
types the decoder dispatches, so a metadata document generated from it cannot
advertise a type the AS refuses or omit one it accepts. -/
theorem decodeEntry_registered (t : String) (fields : List (String × JsonValue))
    (ht : (JsonValue.obj fields).lookup "type" >>= JsonValue.asString? = some t) (hm : t ∈ R.types)
    (h1 : (JsonValue.obj fields).countKey "type" ≤ 1) :
    R.decodeEntry (.obj fields) = R.decodeMembers t fields := by
  simp only [decodeEntry, ht]
  rw [ite_eq_right (by simpa using hm), ite_eq_right (by omega)]

/-- A decoded entry is of a registered type, and of the type it named. -/
theorem decodeEntry_typeOf {v : JsonValue} {d : D} (h : R.decodeEntry v = .ok d) :
    ∃ fields, v = .obj fields ∧
      (JsonValue.obj fields).lookup "type" >>= JsonValue.asString? = some (R.typeOf d) := by
  unfold decodeEntry at h
  split at h
  · rename_i fields
    split at h
    · cases h
    · rename_i t ht
      split at h; · cases h
      rename_i hm
      split at h; · cases h
      have := R.decodeMembers_typeOf t (by simpa using hm) fields d h
      exact ⟨fields, rfl, by rw [ht, this]⟩
  · cases h

/-! ### Unknown types are refused, and the liberal decoder is the counter -/

/-- A decoder of the parameter, as an implementation. -/
abbrev Decoder (D : Type) := JsonValue → Except RarError (List D)

/-- **The property (RFC 9396 §5).** A request containing an entry of an
unregistered type is refused, whatever else it contains. -/
def RefusesUnknownTypes (dec : Decoder D) : Prop :=
  ∀ items (t : String) (rest : List (String × JsonValue)),
    t ∉ R.types →
    JsonValue.obj (("type", .str t) :: rest) ∈ items →
    ∀ ds, dec (.arr items) ≠ .ok ds

/-- `mapM` in `Except` fails if any element's image fails. -/
theorem mapM_error_of_mem {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (x : α) (e : ε), x ∈ xs → f x = .error e → ∀ ys, xs.mapM f ≠ .ok ys
  | [], _, _, hx, _, _ => by simp at hx
  | y :: ys, x, e, hx, hf, zs => by
    intro hm
    simp only [List.mapM_cons, bind, Except.bind] at hm
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hf] at hm; cases hm
    · split at hm
      · cases hm
      · rename_i b _
        split at hm
        · cases hm
        · rename_i bs hbs
          exact mapM_error_of_mem f ys x e hx' hf bs hbs

theorem decodeRequestJson_refuses_unknown : R.RefusesUnknownTypes R.decodeRequestJson := by
  intro items t rest ht hmem ds
  simp only [decodeRequestJson]
  split
  · simp
  · exact mapM_error_of_mem R.decodeEntry items _ _ hmem (R.decodeEntry_unknown t rest ht) ds

/-- The stored decoder refuses unknown types too: a grant row or an answer
naming a type this app does not know is a storage/protocol error, never
skipped. -/
theorem decodeStoredJson_refuses_unknown : R.RefusesUnknownTypes R.decodeStoredJson := by
  intro items t rest ht hmem ds
  exact mapM_error_of_mem R.decodeEntry items _ _ hmem (R.decodeEntry_unknown t rest ht) ds

/-- **The liberal decoder**: skips entries it does not understand and decodes
the rest. "Be liberal in what you accept" applied to authorization: a client
that asked for `[known, payments]` is granted `[known]` and told nothing. -/
def liberalDecoder : Decoder D
  | .arr items => .ok (items.filterMap fun i => (R.decodeEntry i).toOption)
  | _ => .error .notArray

/-! ### A grant with no entries is a grant -/

/-- **`[]` decodes to no entries** in the stored decoder — the grant column of
a scope-only grant, and the `authorization_details` member of an introspection
answer for one. (The bug this pins: a resource server that decoded
introspection answers with the REQUEST decoder refused `[]`, while the AS
answers `[]` for a scope-only grant.) -/
theorem decodeStoredJson_nil : R.decodeStoredJson (.arr []) = .ok [] := rfl

end Registry

/-! ## The empty registry -/

/-- **A party with no RAR types** (a scope-only application). It advertises
nothing, refuses every entry as an unknown type, and has no order to apply. -/
def none : Registry Empty where
  types := []
  typeOf := Empty.elim
  typeOf_mem d := d.elim
  decodeMembers t _ := .error (.unknownType t)
  decodeMembers_typeOf _ h := by simp at h
  encode := Empty.elim
  locations := Empty.elim
  order := { Le := fun _ _ => True, refl := fun _ => trivial, trans := fun _ _ => trivial }

theorem none_supportedTypes : none.supportedTypes = [] := rfl

/-- The empty registry refuses every typed entry. -/
theorem none_refuses (t : String) (rest : List (String × JsonValue)) :
    none.decodeEntry (.obj (("type", .str t) :: rest)) = .error (.unknownType t) :=
  none.decodeEntry_unknown t rest (by simp [none])

end Rfc9396
