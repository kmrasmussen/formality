-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc7662.Core

public section
@[expose] section

/-!
# `Authz.Rar` — what an application registers for its `authorization_details` types

RFC 9396 fixes the *envelope* of Rich Authorization Requests — an array of
objects, each with a REQUIRED `type` (§2) that "determines the allowable
contents of the object", the common fields of §2.2, and "the AS MUST refuse
to process any unknown authorization details type" (§5) — and deliberately
leaves the *algebra* to each type: "there is no standardized mechanism to
compare two arbitrary authorization detail requests" (§6.1).

So a platform that is generic in the application must take, from each
application, exactly what the RFC leaves open — and nothing else must know it.
`Registry D` is that value (2026-10-20).
An application declares it once, next to its `App` (whose `Detail` is `D`):

| field | the question it answers | who asks |
|---|---|---|
| `types`, `typeOf`, `typeOf_mem` | the `type` URIs that are the app's; which one an entry is | both metadata documents; the AS's per-resource check |
| `decodeMembers`, `decodeMembers_typeOf` | the STRICT codec of one entry (fork F2) | request parameter, grant column, introspection |
| `encode` | the entry as JSON, `type` included | token response (§7), grant column, introspection |
| `locations` | RAR's common `locations` (§2.2) | the AS binds every entry to the requested resource |
| `order` | attenuation: is `d` at most `e` | consent narrowing (F7), token exchange, refresh |
| `Clause`, `render`, `ofClauses`, `ofClauses_render` | the consent screen of an entry, LOSSLESS | the AS's consent view |
| `describe` | one clause in the user's language | the consent page (not a theorem) |
| `Narrowing`, `keep`, `narrow`, `narrow_le`, `narrow_keep` | what the user may narrow on the consent screen, and that it only narrows (how a page OFFERS it is the consent layer's `Consent.Offer`) | the AS's consent form and `approve` |
| `admitsUsed` | whether an entry admits what its continued grant already used (D3) | the AS's consent decision |
| `implied` | the entry (ceiling) a scope-only request for a scope implies — an extension | the AS's `authorize` |

The laws are FIELDS: a registry whose order is not a preorder, whose screen
loses a field, or whose narrowing can widen, does not elaborate.

What every registry gets from this module, proved once:

* `decodeRequest` — the `authorization_details` parameter: non-empty, every
  entry of a registered type, one bad entry refuses all
  (`decodeRequestJson_refuses_unknown`, `unknownTypeSpec`);
* `decodeStored` — a grant's entries as stored or as an introspection answer
  carries them: the entry decoder, where `[]` is a grant with no entries
  (`decodeStoredJson_nil`, `storedSpec`) and where a `type` the deployment
  RETIRED is read as the one that replaced it (`Naming.legacy`,
  `decodeStoredEntry_renamed`) — the migration path for rows and unexpired
  tokens written before a rename;
* `supportedTypes` and `decodeEntry_registered` / `decodeEntry_unknown`: a type
  is advertised exactly when the decoder dispatches it;
* `Order.AllLe` (pointwise, same length) and `render_injective`.

The `type` URIs themselves are the DEPLOYMENT's (`Naming`): RFC 9396 §2 makes
the value identify a schema, so an issuer that mints a string it does not
control — or that a released library hardcodes — can collide with whoever
registers that name.

`Rar.none : Registry Empty` is the registry of an application with no RAR
types (a scope-only deployment): it advertises nothing and refuses every entry.

`Registry.sum` (`Authz.Rar.Sum`) is the registry of an authorization server
hosting two applications' types: disjoint by an argument, each app's decoding,
bytes, order, screen and narrowing kept.
-/

namespace Authz.Rar

open Jose (JsonValue)

/-! ## Why `authorization_details` were refused -/

/-- Why `authorization_details` were refused. Every case is RFC 9396 §5's
`invalid_authorization_details`; the case says which rule. -/
inductive RarError where
  | notJson
  | notArray
  /-- An empty array: a request for nothing is not a RAR request. -/
  | empty
  | notObject
  | missingType
  | unknownType (t : String)
  | unknownMember (name : String)
  | repeatedMember (name : String)
  | missingMember (name : String)
  | badValue (name : String)
  deriving DecidableEq, Repr

def RarError.describe : RarError → String
  | .notJson => "authorization_details is not JSON"
  | .notArray => "authorization_details is not a JSON array"
  | .empty => "authorization_details is empty"
  | .notObject => "an authorization_details entry is not an object"
  | .missingType => "an authorization_details entry has no type"
  | .unknownType t => s!"unknown authorization_details type {t}"
  | .unknownMember n => s!"unknown member {n}"
  | .repeatedMember n => s!"member {n} appears more than once"
  | .missingMember n => s!"missing member {n}"
  | .badValue n => s!"member {n} has an invalid value"

/-! ## What a deployment supplies for its type identifiers

RFC 9396 §2: the `type` value "determines the allowable contents of the
object", so it identifies a SCHEMA, and two issuers minting the same string for
different schemas have collided. §2's answer is a URI the issuer controls —
which makes the value the DEPLOYMENT's, not the library's. A released library
that hardcodes one names an application's domain (and, unless that domain is
the project's, a name someone else may own or register).

`legacy` is the migration path for STORED grants. A grant's `details` column
(and an introspection answer about it, and an access token minted before a
rename until it expires) records the `type` it was consented under; a rename
does not rewrite rows, so the old spelling stays in the table for as long as
the grant exists. `Registry.renames` is how those are read: `decodeStored`
accepts them and decodes the entry as its PRESENT type, so what is re-encoded
(the token response, the introspection answer, the next row written) is
canonical. A *request* naming a retired spelling is still refused
(`decodeEntry_unknown`, `decodeRequestJson_refuses_renamed`): the metadata
documents advertise `types` and nothing else. -/

/-- **What a deployment supplies for one `type` of its application.** -/
structure Naming where
  /-- The RFC 9396 §2 `type` written today, and advertised: a URI the issuer
  controls (a released default would collide with whichever issuer registers
  it). -/
  typeUri : String
  /-- Spellings this deployment wrote before, which its stored grants (and the
  access tokens minted under them) still carry. Read only by the STORED
  decoder; never advertised, never accepted in a request. -/
  legacy : List String := []

/-- The rename table `Registry.renames` wants: each retired spelling maps to
the one type it is today. -/
def Naming.renames (n : Naming) : List (String × String) :=
  n.legacy.map fun old => (old, n.typeUri)

/-! ## Decoding an entry's members — shared by every registry

A registry's `decodeMembers` reads named members of one JSON object; these
are the three readers every registry needs, each refusing as RFC 9396 §5
says (`missingMember`, `badValue`). They were `private` to the first
application's registry until a second application needed them too. -/

namespace Members

/-- The member `name`, or `missingMember`. -/
def field (fields : List (String × JsonValue)) (name : String) : Except RarError JsonValue :=
  match (JsonValue.obj fields).lookup name with
  | some v => .ok v
  | none => .error (.missingMember name)

/-- A JSON array of strings, or `badValue name`. -/
def strings (name : String) : JsonValue → Except RarError (List String)
  | .arr items => match items.mapM JsonValue.asString? with
    | some l => .ok l
    | none => .error (.badValue name)
  | _ => .error (.badValue name)

/-- A non-negative integer, or `badValue name`. -/
def nat (name : String) (v : JsonValue) : Except RarError Nat :=
  match v.asNat? with
  | some n => .ok n
  | none => .error (.badValue name)

end Members

/-! ## The attenuation order -/

/-- **An app's attenuation order**: `Le d e` — entry `d` grants at most what
`e` grants. A preorder, decidable (the AS and the exchange endpoint decide it).
Soundness against the app's denotation (the first application's `allows_mono`) is the
app's theorem: the framework only needs the order. -/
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

/-- **What an application registers for its `authorization_details` types.**
See the module docstring for each field. -/
structure Registry (D : Type) where
  /-- The registered RFC 9396 §2 `type` values. Closed: the AS refuses every
  other (§5). -/
  types : List String
  /-- The type of a decoded entry. -/
  typeOf : D → String
  typeOf_mem : ∀ d, typeOf d ∈ types
  /-- **Spellings this deployment retired, and the registered type each is
  today** (`Naming.legacy`) — the migration path for stored bytes. Read ONLY by
  the stored decoder (`decodeStoredEntry`), never by `decodeEntry`: a request
  naming a retired spelling is refused, because the metadata documents advertise
  `types` alone. `renameTo?` is the one reader, and it refuses to rewrite a
  CURRENT type, so an entry of this release is never mistaken for a retired
  one. -/
  renames : List (String × String) := []
  /-- Decode an entry's members, given its (registered) `type`. STRICT
  (fork F2): an unknown member, a repeated member, an unknown enumeration
  value or a wrongly-typed value is refused. The members include `type`. -/
  decodeMembers : String → List (String × JsonValue) → Except RarError D
  /-- An entry decoded as type `t` is of type `t`. -/
  decodeMembers_typeOf : ∀ t ∈ types, ∀ fs d, decodeMembers t fs = .ok d → typeOf d = t
  /-- One entry as JSON, with its `type`. Members listed sorted by name: the
  order `Lean.Json.mkObj` wrote them in until 2026-11-11, so a stored row's
  bytes (`Authz.Rar.Registry.grantCodec`) are what they were. -/
  encode : D → JsonValue
  /-- RAR `locations` (§2.2): the resource servers the entry is for. -/
  locations : D → List String
  /-- The attenuation order. -/
  order : Order D
  /-- One line of the consent screen. -/
  Clause : Type
  [clauseEq : DecidableEq Clause]
  [clauseRepr : Repr Clause]
  /-- **The consent screen of an entry.** -/
  render : D → List Clause
  /-- Read a screen back. -/
  ofClauses : List Clause → Option D
  /-- **The screen carries the whole entry** — what the user saw is what is
  granted (`render_injective`). -/
  ofClauses_render : ∀ d, ofClauses (render d) = some d
  /-- One clause in the user's language. Natural language: not a theorem. -/
  describe : Clause → String
  /-- **What the user may narrow on the consent screen.** -/
  Narrowing : Type
  /-- Narrow nothing. -/
  keep : Narrowing
  narrow : Narrowing → D → D
  /-- **A narrowing only narrows** (fork F7: no enrichment). -/
  narrow_le : ∀ n d, order.Le (narrow n d) d
  narrow_keep : ∀ d, narrow keep d = d
  /-- **What an entry's budget admits**: may entry `d` be
  approved when `u` uses are already charged to the grant it continues, at
  its position? A re-consent continues its grant's ledger, so an approval
  must not record a budget that ledger already exceeds
  (the authorization server's `decideConsent_fits`). The default — every count admitted — is
  right for a type with no counted budget. -/
  admitsUsed : D → Nat → Bool := fun _ _ => true
  /-- **The entry a scope-only request for scope `s` at resource `r` implies**
  (an EXTENSION, not RFC 9396). MCP clients send
  scopes and never `authorization_details`, so a budget an app enforces as a
  RAR entry would be unreachable for them. An app may declare that asking for
  scope `s` IS asking for this entry — its CEILING, which the resource owner
  narrows on the consent screen like any requested entry. The authorization
  endpoint adds it to a request that names `s` and no entry of its type
  (`authorize_implied`), so the screen shows it and the grant records
  it; nothing the screen did not show is granted. The default — no scope
  implies anything — is every app's behaviour before this field existed. -/
  implied : Oauth.ScopeToken → String → Option D := fun _ _ => Option.none

attribute [instance] Registry.clauseEq Registry.clauseRepr

namespace Registry
variable {D : Type} (R : Registry D)

/-- `authorization_details_types_supported` (RFC 9396 §10). -/
def supportedTypes : List String := R.types

/-- **Every spelling the STORED decoder reads**: the registered types and the
retired ones they replaced. What a row (or an unexpired token) may name; a
request may name only `supportedTypes`. -/
def storedTypes : List String := R.types ++ R.renames.map (·.1)

theorem types_subset_storedTypes : R.types ⊆ R.storedTypes :=
  fun _ h => List.mem_append_left _ h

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

/-- From the parameter's string value. -/
def decodeRequest (s : String) : Except RarError (List D) :=
  match Jose.Json.parse s with
  | some v => R.decodeRequestJson v
  | none => .error .notJson

/-! ### The migration path for stored bytes: retired spellings of a type -/

/-- **The registered spelling that replaced `t`, if this deployment recorded
one.** `none` when `t` is a CURRENT type — so a name this release writes is
never rewritten, and an entry can never be moved from its own app to a retired
one — or when the recorded target is not itself registered (a rename into
nowhere is not followed). -/
def renameTo? (t : String) : Option String :=
  if t ∈ R.types then none
  else
    match R.renames.find? (·.1 == t) with
    | some p => if p.2 ∈ R.types then some p.2 else none
    | none => none

/-- A current type is never rewritten. -/
theorem renameTo?_none_of_mem {t : String} (h : t ∈ R.types) : R.renameTo? t = none := by
  simp [renameTo?, h]

/-- A followed rename lands on a registered type. -/
theorem renameTo?_mem_types {t c : String} (h : R.renameTo? t = some c) : c ∈ R.types := by
  unfold renameTo? at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hi
        rwa [← Option.some.inj h]
      · cases h
    · cases h

/-- A retired spelling is not a current type. -/
theorem renameTo?_not_mem {t c : String} (h : R.renameTo? t = some c) : t ∉ R.types := by
  unfold renameTo? at h
  split at h
  · cases h
  · assumption

/-- **`renameTo?` from its three facts**: `t` is not a current type, the table's
first match for it is `(t, c)`, and `c` is registered. The form a composed
registry's proof uses, so it never has to unfold the sum's `if`. -/
theorem renameTo?_eq_some_of {t c : String} (ht : t ∉ R.types) (hc : c ∈ R.types)
    (hf : R.renames.find? (fun p => p.1 == t) = some (t, c)) : R.renameTo? t = some c := by
  unfold renameTo?
  rw [ite_eq_right (by simpa using ht), hf]
  simp [hc]

/-- A followed rename is one the deployment recorded. -/
theorem renameTo?_recorded {t c : String} (h : R.renameTo? t = some c) :
    ∃ p ∈ R.renames, p.1 = t ∧ p.2 = c := by
  unfold renameTo? at h
  split at h
  · cases h
  · split at h
    · rename_i p _
      split at h
      · rename_i hp _
        exact ⟨p, List.mem_of_find?_eq_some hp,
          by simpa [beq_iff_eq] using List.find?_some hp, Option.some.inj h⟩
      · cases h
    · cases h

/-- **No rename is left for a spelling the stored surface does not list**: a
name outside `storedTypes` is one `renameTo?` refuses to rewrite (it is not
recorded), so the stored decoder refuses it as unknown. -/
theorem renameTo?_none_of_not_mem_stored {t : String} (h : t ∉ R.storedTypes) :
    R.renameTo? t = none := by
  cases hrn : R.renameTo? t with
  | none => rfl
  | some c =>
    obtain ⟨p, hmem, hold, _⟩ := R.renameTo?_recorded hrn
    exact absurd (hold ▸ List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hmem)) h

/-- **The `find?` a followed rename comes from**, in the table's shape: this is
what a composed registry's `find?` must agree with. -/
theorem renameTo?_find {t c : String} (h : R.renameTo? t = some c) :
    R.renames.find? (·.1 == t) = some (t, c) := by
  unfold renameTo? at h
  split at h
  · cases h
  · split at h
    · rename_i p _
      split at h
      · rename_i hp _
        obtain ⟨a, b⟩ := p
        have h1 : a = t := by simpa [beq_iff_eq] using List.find?_some hp
        have h2 : b = c := Option.some.inj h
        simpa [h1, h2] using hp
      · cases h
    · cases h

/-- **One STORED entry**: the entry decoder (`decodeEntry`), except that a `type`
this deployment retired is read as the type that replaced it. A grant's column,
an introspection answer and an access token's `authorization_details` come
through here; the request parameter does not. -/
def decodeStoredEntry (v : JsonValue) : Except RarError D :=
  match v with
  | .obj fields =>
    match (JsonValue.obj fields).lookup "type" >>= JsonValue.asString? with
    | none => .error .missingType
    | some t =>
      match R.renameTo? t with
      | none => R.decodeEntry v
      | some c =>
        if (JsonValue.obj fields).countKey "type" > 1 then .error (.repeatedMember "type")
        else R.decodeMembers c fields
  | _ => .error .notObject

/-- **A grant's entries, as stored or as an introspection answer carries
them**: the stored entry decoder; `[]` is a grant with none (a scope-only
grant), not a refusal. -/
def decodeStoredJson (v : JsonValue) : Except RarError (List D) :=
  match v with
  | .arr items => items.mapM R.decodeStoredEntry
  | _ => .error .notArray

def decodeStored (s : String) : Except RarError (List D) :=
  match Jose.Json.parse s with
  | some v => R.decodeStoredJson v
  | none => .error .notJson

/-- The entries as a JSON array (RFC 9396 §7: the token response). -/
def encodeList (ds : List D) : JsonValue := .arr (ds.map R.encode)

/-- **The resource server's decoder of an introspection answer's
`authorization_details`** (`Oauth.Introspection.DetailsDecoder`): the STORED
decoder — an answer for a scope-only grant carries `[]`. -/
def introspectionDecoder : Oauth.Introspection.DetailsDecoder (List D) :=
  fun v => (R.decodeStoredJson v).mapError (·.describe)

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

/-- **The property (RFC 9396 §5, strengthened by F2).** A request containing
an entry of an unregistered type is refused, whatever else it contains. -/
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

/-- **A request naming a retired spelling is refused**: the migration path is the
STORED decoder's only. The metadata documents advertise `supportedTypes = types`
and nothing else (`decodeEntry_unknown`), so a request decoder that accepted a
retired spelling would accept a type the AS does not publish — the opposite of
"advertised exactly when dispatched". -/
theorem decodeRequestJson_refuses_renamed {t c : String} (h : R.renameTo? t = some c)
    (rest : List (String × JsonValue)) :
    ∀ ds, R.decodeRequestJson (.arr [JsonValue.obj (("type", .str t) :: rest)]) ≠ .ok ds := by
  intro ds
  exact R.decodeRequestJson_refuses_unknown [JsonValue.obj (("type", .str t) :: rest)] t rest
    (R.renameTo?_not_mem h) (List.mem_singleton.mpr rfl) ds

/-- **`mapM`'s members come from the list**: an element of the result has an
element of the input whose image is it. -/
theorem mapM_ok_mem {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by
    intro y hy
    rw [← Except.ok.inj h] at hy
    simp at hy
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        have hyseq : ys = b :: bs := (Except.ok.inj h).symm
        intro y hy
        rw [hyseq] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨x, List.mem_cons_self, hb⟩
        · obtain ⟨x', hx', hf⟩ := mapM_ok_mem f xs bs hbs y hy'
          exact ⟨x', List.mem_cons_of_mem _ hx', hf⟩

/-! ### The stored decoder: retired spellings read, everything else refused -/

/-- **The stored decoder refuses a type that is neither registered nor
retired**: a grant row or an answer naming a type this app never knew is a
storage/protocol error, never skipped. -/
theorem decodeStoredEntry_unknown (t : String) (rest : List (String × JsonValue))
    (ht : t ∉ R.types) (hren : R.renameTo? t = none) :
    R.decodeStoredEntry (.obj (("type", .str t) :: rest)) = .error (.unknownType t) := by
  have hd := R.decodeEntry_unknown t rest ht
  simp [decodeStoredEntry, hren, hd, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?]

/-- The same, over the array a column and an introspection answer hold. -/
theorem decodeStoredJson_refuses_unknown (t : String) (rest : List (String × JsonValue))
    (ht : t ∉ R.types) (hren : R.renameTo? t = none) :
    ∀ items, JsonValue.obj (("type", .str t) :: rest) ∈ items →
      ∀ ds, R.decodeStoredJson (.arr items) ≠ .ok ds := by
  intro items hmem ds
  exact mapM_error_of_mem R.decodeStoredEntry items _ _ hmem
    (R.decodeStoredEntry_unknown t rest ht hren) ds

/-- **A stored entry under a retired spelling is decoded by the type that
replaced it**, on the very fields the row holds: the row's `type` member picks
the decoder, and no member's VALUE is read by the decoder it picks. -/
theorem decodeStoredEntry_renamed {t c : String} (rest : List (String × JsonValue))
    (h : R.renameTo? t = some c)
    (h1 : (JsonValue.obj (("type", .str t) :: rest)).countKey "type" ≤ 1) :
    R.decodeStoredEntry (.obj (("type", .str t) :: rest)) =
      R.decodeMembers c (("type", .str t) :: rest) := by
  have hcount : ¬ (JsonValue.obj (("type", .str t) :: rest)).countKey "type" > 1 := by omega
  simp [decodeStoredEntry, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?, h, hcount]

/-- **Every entry the stored decoder accepts is of a type this release
WRITES.** A retired spelling is read as the type that replaced it, so a grant
row (or an unexpired token) written before a rename decodes to an entry whose
`encode` names the present type: re-saving it migrates the row, and the row
surface (`detailsType`) reads the retired spelling while this release writes
only `types`. -/
theorem decodeStoredEntry_typeOf {v : JsonValue} {d : D} (h : R.decodeStoredEntry v = .ok d) :
    R.typeOf d ∈ R.types := by
  cases v with
  | obj fields =>
    simp only [decodeStoredEntry] at h
    cases hlk : (JsonValue.obj fields).lookup "type" >>= JsonValue.asString? with
    | none => simp [hlk] at h
    | some t =>
      simp only [hlk] at h
      cases hrn : R.renameTo? t with
      | none => simp only [hrn] at h; exact R.typeOf_mem d
      | some c =>
        simp only [hrn] at h
        split at h
        · cases h
        · have hc := R.renameTo?_mem_types hrn
          rw [R.decodeMembers_typeOf c hc fields d h]
          exact hc
  | _ => simp [decodeStoredEntry] at h

/-- **Every entry of a stored grant is of a type this release writes** — the
list form of `decodeStoredEntry_typeOf`. -/
theorem decodeStoredJson_typeOf {v : JsonValue} {ds : List D}
    (h : R.decodeStoredJson v = .ok ds) : ∀ d ∈ ds, R.typeOf d ∈ R.types := by
  cases v with
  | arr items =>
    simp only [decodeStoredJson] at h
    intro d hd
    obtain ⟨e, _, he⟩ := mapM_ok_mem R.decodeStoredEntry items ds h d hd
    exact R.decodeStoredEntry_typeOf he
  | _ => simp [decodeStoredJson] at h

/-- **The rename table is the deployment's, with teeth.** The property: a
CURRENT type is never rewritten (so an entry of this release is never decoded
as a retired one), and every rewrite is a recorded pair whose target this
registry registers. -/
def RenamesRecorded (f : String → Option String) : Prop :=
  (∀ t ∈ R.types, f t = none) ∧
    (∀ t c, f t = some c → c ∈ R.types ∧ ∃ p ∈ R.renames, p.1 = t ∧ p.2 = c)

/-- The plausible wrong rename table: every spelling becomes the app's FIRST
type, so a stored row another issuer minted is read as this app's entry (and
authorized as it) — the shortcut a single-type deployment invites. -/
def soleTypeRename (_ : String) : Option String := R.types.head?

/-- **`renameTo?` is a recorded rename, and keeps the current types, with
teeth.** The counter is `soleTypeRename`; it fails the first clause on this
release's own rows and the second on every name nobody recorded. -/
def renameSpec (hnil : R.types ≠ []) : Formality.Spec (String → Option String) where
  prop := R.RenamesRecorded
  impl := R.renameTo?
  satisfies := ⟨fun _ h => R.renameTo?_none_of_mem h,
    fun _ _ h => ⟨R.renameTo?_mem_types h, R.renameTo?_recorded h⟩⟩
  counter := R.soleTypeRename
  rejects := by
    intro h
    obtain ⟨c, cs, he⟩ := List.exists_cons_of_ne_nil hnil
    simp only [RenamesRecorded, he] at h
    have hc := h.1 c (List.mem_cons_self (a := c))
    simp [soleTypeRename] at hc
    exact hnil hc

/-- **The liberal decoder**: skips entries it does not understand and decodes
the rest. "Be liberal in what you accept" applied to authorization: a client
that asked for `[known, payments]` is granted `[known]` and told nothing. -/
def liberalDecoder : Decoder D
  | .arr items => .ok (items.filterMap fun i => (R.decodeEntry i).toOption)
  | _ => .error .notArray

/-- **Unknown types are refused, with teeth** — for every registry and every
type `t` it does not register: the liberal decoder accepts
`[{"type": t}]` as a request for nothing. -/
def unknownTypeSpec (t : String) (ht : t ∉ R.types) : Formality.Spec (Decoder D) where
  prop := R.RefusesUnknownTypes
  impl := R.decodeRequestJson
  satisfies := R.decodeRequestJson_refuses_unknown
  counter := R.liberalDecoder
  rejects := by
    intro h
    exact h [JsonValue.obj [("type", .str t)]] t [] ht (List.mem_singleton.mpr rfl) [] (by
      simp [liberalDecoder, R.decodeEntry_unknown t [] ht, Except.toOption])

/-! ### A grant with no entries is a grant -/

/-- **`[]` decodes to no entries** in the stored decoder — the grant column of
a scope-only grant, and the `authorization_details` member of an introspection
answer for one.

TheoDD-comment-required: regression theorem added — `decodeStoredJson_nil`
(and `storedSpec`, whose counter is the old decoder). The bug: the first
application's RS decoded introspection answers with the REQUEST decoder
(`Authz.detailsDecoder := Registry.decodeDetailsJson`), which refuses `[]`
(`RarError.empty`), while the AS answers `"authorization_details": []` for a
scope-only grant (`listings:read`) — so in introspection mode such a token was
refused as `badDetails`. Found while making the registry generic. -/
theorem decodeStoredJson_nil : R.decodeStoredJson (.arr []) = .ok [] := rfl

theorem introspectionDecoder_nil : R.introspectionDecoder (.arr []) = .ok [] := rfl

/-- **A grant with no entries survives the wire, with teeth.** The counter is
the decoder that resource server used: the request decoder, which refuses `[]`. -/
def storedSpec : Formality.Spec (Oauth.Introspection.DetailsDecoder (List D)) where
  prop dec := dec (.arr []) = .ok []
  impl := R.introspectionDecoder
  satisfies := R.introspectionDecoder_nil
  counter v := (R.decodeRequestJson v).mapError (·.describe)
  rejects := by simp [decodeRequestJson, Except.mapError]

/-! ### The consent screen is lossless -/

/-- **What you saw is what you granted**: two different entries never render
to the same screen — for every registry, because `ofClauses_render` is a
field. -/
theorem render_injective : Function.Injective R.render := by
  intro d₁ d₂ h
  have := congrArg R.ofClauses h
  rw [R.ofClauses_render, R.ofClauses_render] at this
  exact Option.some.inj this

/-- Narrowing every entry by one narrowing stays pointwise below the request. -/
theorem narrow_allLe (n : R.Narrowing) (ds : List D) : R.order.AllLe (ds.map (R.narrow n)) ds :=
  Order.AllLe.map R.order (R.narrow_le n) ds

/-! ### A lawful codec: what is written reads back -/

/-- **A registry whose codec round-trips**: the STORED decoder reads back every
entry `encode` writes, and every encoding is shallow enough for the printer
(`Rfc8259.defaultMaxDepth`, with room for the array a grant's column wraps
it in). The law a grant's `details` column needs for its rows to decode to
themselves (formality-authz-sqlite's `Registry.grantCodec_lawful`). Not a
field: a registry is data an application writes, and this is a theorem it
proves of that data (the first application's: `ContactLandlord.registryOf_lawful`). -/
structure Lawful : Prop where
  decode_encode : ∀ d, R.decodeStoredEntry (R.encode d) = .ok d
  encode_depth : ∀ d, (R.encode d).depth < Rfc8259.defaultMaxDepth

/-- The entries a grant's column holds decode back as a list. -/
theorem Lawful.decodeStoredJson_encodeList {R : Registry D} (h : R.Lawful) (ds : List D) :
    R.decodeStoredJson (R.encodeList ds) = .ok ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [decodeStoredJson, encodeList, List.map_cons, List.mapM_cons, h.decode_encode d] at ih ⊢
    simp only [ih]
    rfl

/-- …and the list's encoding is within the printer's depth. -/
theorem Lawful.encodeList_depth {R : Registry D} (h : R.Lawful) (ds : List D) :
    (R.encodeList ds).depth ≤ Rfc8259.defaultMaxDepth := by
  have : ∀ l : List D, Rfc8259.JsonValue.depthItems (l.map R.encode) < Rfc8259.defaultMaxDepth := by
    intro l
    induction l with
    | nil => show 0 < Rfc8259.defaultMaxDepth; decide
    | cons d l ih =>
      show max (R.encode d).depth (Rfc8259.JsonValue.depthItems (l.map R.encode)) < _
      exact Nat.max_lt.mpr ⟨h.encode_depth d, ih⟩
  show Rfc8259.JsonValue.depthItems (ds.map R.encode) + 1 ≤ _
  exact this ds

end Registry

/-! ## The empty registry -/

/-- **An application with no RAR types** (scope-only grants). It
advertises nothing, refuses every entry as an unknown type, has nothing to
show on a consent screen and nothing to narrow. -/
def none : Registry Empty where
  types := []
  typeOf := Empty.elim
  typeOf_mem d := d.elim
  decodeMembers t _ := .error (.unknownType t)
  decodeMembers_typeOf _ h := by simp at h
  encode := Empty.elim
  locations := Empty.elim
  order := { Le := fun _ _ => True, refl := fun _ => trivial, trans := fun _ _ => trivial }
  Clause := Empty
  render := Empty.elim
  ofClauses _ := Option.none
  ofClauses_render d := d.elim
  describe := Empty.elim
  Narrowing := Unit
  keep := ()
  narrow _ d := d
  narrow_le _ _ := trivial
  narrow_keep _ := rfl

theorem none_supportedTypes : none.supportedTypes = [] := rfl

/-- The empty registry refuses every typed entry. -/
theorem none_refuses (t : String) (rest : List (String × JsonValue)) :
    none.decodeEntry (.obj (("type", .str t) :: rest)) = .error (.unknownType t) :=
  none.decodeEntry_unknown t rest (by simp [none])

end Authz.Rar
