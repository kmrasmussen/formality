-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
@[expose] section
/-!
# `Authz.Detail` — one RFC 9396 `authorization_details` type, and its order

## What RFC 9396 fixes and what it leaves to us

RAR fixes the *envelope*: an `authorization_details` array of objects, each with
a REQUIRED `type` (§2) whose value "determines the allowable contents of the
object", optional common fields `locations`, `actions`, `datatypes`,
`identifier`, `privileges` (§2.2), and the rule that an AS "MUST refuse to
process any unknown authorization details type" (§5).

It deliberately leaves the *algebra* to each type. §6.1: "there is no
standardized mechanism to compare two arbitrary authorization detail requests"
and an AS "should not rely on simple object comparison". So "is this token
narrower than that one", "does this detail permit that action" — the two
questions every theorem below needs — are ours to define, per type. This file
defines them for ONE type, and says so: these are Formality policy, not
transcriptions of the RFC.

## The type: contacting landlords on the first application

The motivating grant (the package's original design scenario): *an AI assistant may message
landlords of listings under 8000 DKK in Nørrebro, at most 5 messages, this
week, and must never share my phone number.*

Note what is NOT a RAR `locations` value: "Nørrebro". RFC 9396 §2.2 defines
`locations` as "an array of strings representing the location of the resource
or RS" — URIs of resource servers, an audience. Geography is a TYPE-SPECIFIC
field (`districts`). Conflating the two is the first mistake this design
refuses, and the field names keep them apart.

## The order is sound, not complete

`d ⊑ e` (`Le`) is fieldwise: fewer servers, fewer actions, fewer districts, a
lower rent cap, a smaller budget, a narrower window, MORE withheld data.
`allows_mono` says it is **sound** for the stateless denotation: whatever `d`
allows, `e` allows. It is not complete — a detail with an empty window allows
nothing, so it is semantically below every detail while not being `⊑` most of
them. Completeness is not needed by any theorem here (attenuation only needs
soundness) and is recorded rather than pretended.
-/

namespace Authz

/-! ## The `type` URI is the deployment's, not the library's

RFC 9396 §2 makes the `type` value "determine the allowable contents of the
object", so it names a SCHEMA and has to be collision-resistant: a URI the
issuer controls. It is a WIRE identifier too — grants already stored name this
string — so it is the DEPLOYMENT's, and a rename carries a migration path for
those rows (`Authz.Rar.Naming.legacy`). This package therefore has no default:
`Authz.ContactLandlord.registryOf` takes the deployment's `Authz.Rar.Naming`,
and the package's own example is a URN no issuer registers
(`ContactLandlord.exampleNaming`). A released library that hardcoded one would
name an application's domain — a name that is either somebody else's or
nobody's yet. -/

/-- Copenhagen districts the application lists in. A closed type: a district
string the AS has never heard of is refused at decode time
(`invalid_authorization_details`), never silently compared as a string. -/
inductive District where
  | norrebro | vesterbro | osterbro | frederiksberg | amager | valby
  deriving DecidableEq, Repr

/-- RAR `actions` for this type. One action today; a closed type so that an
unknown action string is a decode refusal, not a silent mismatch. -/
inductive Action where
  | sendMessage
  deriving DecidableEq, Repr

/-- Personal data the tenant can forbid the agent to disclose. -/
inductive Withheld where
  | phone | email
  deriving DecidableEq, Repr

/-- **The largest whole number an entry's JSON carries, exclusive**: `10^20`,
the bound of the reader every numeric member goes through
(`Jose.JsonValue.asNat?`: at most twenty digits). A field at or above it would
be written and then refused on read, so it is bounded by type where it is
declared (`Window.notAfter_lt`, `ContactLandlord.maxRentDkk_lt`,
`ContactLandlord.maxMessages_lt`). -/
abbrev wireNatBound : Nat := 10 ^ 20

/-- A half-open interval of Unix seconds, `[notBefore, notAfter)` — **never
empty** (`ordered`). An empty window grants nothing and is refused where one
would arise (the decoder: `window` with `not_after ≤ not_before`); it has no
inhabitant, so an entry its own codec would refuse cannot be built.
TheoDD-comment-required: made unrepresentable — `ordered`, so the codec's
round trip (`Rar.Registry.Lawful`) holds for every entry. -/
structure Window where
  notBefore : Nat
  notAfter : Nat
  /-- The window holds at least one second. Literals discharge it by `decide`. -/
  ordered : notBefore < notAfter := by decide
  /-- Within what the wire carries (`wireNatBound`); with `ordered`, so is
  `notBefore`. -/
  notAfter_lt : notAfter < wireNatBound := by decide
  deriving DecidableEq, Repr

/-- `t` is inside the window. -/
def Window.contains (w : Window) (t : Nat) : Prop := w.notBefore ≤ t ∧ t < w.notAfter

instance (w : Window) (t : Nat) : Decidable (w.contains t) := by
  unfold Window.contains; infer_instance

/-- `inner` lies within `outer`. -/
def Window.within (inner outer : Window) : Prop :=
  outer.notBefore ≤ inner.notBefore ∧ inner.notAfter ≤ outer.notAfter

instance (a b : Window) : Decidable (a.within b) := by
  unfold Window.within; infer_instance

/-- **One `authorization_details` entry of this type**, at the `type` URI the
deployment supplies (`Authz.Rar.Naming`).

`locations` and `actions` are RAR's common fields (§2.2), typed. The rest are
this type's own fields, which RAR permits ("An API MAY define its own
extensions"). -/
structure ContactLandlord where
  /-- RAR `locations`: the resource servers (MCP servers) this applies at. -/
  locations : List String
  /-- RAR `actions`. -/
  actions : List Action
  /-- Only listings in these districts. -/
  districts : List District
  /-- Only listings at or under this monthly rent. -/
  maxRentDkk : Nat
  /-- At most this many messages, in total, under this entry. -/
  maxMessages : Nat
  /-- Only inside this window. -/
  window : Window
  /-- Data the agent must never disclose in a message. -/
  withhold : List Withheld
  /-- **At least one resource server** (RAR `locations`, §2.2): an entry that
  applies nowhere is refused by the decoder, so it has no inhabitant.
  TheoDD-comment-required: made unrepresentable, with `Window.ordered`. -/
  locations_ne : locations ≠ [] := by decide
  /-- Within what the wire carries (`wireNatBound`). -/
  maxRentDkk_lt : maxRentDkk < wireNatBound := by decide
  /-- Within what the wire carries (`wireNatBound`). -/
  maxMessages_lt : maxMessages < wireNatBound := by decide
  deriving DecidableEq, Repr

/-! ## Disclosure — a syntactic check, and the wall it stops at -/

/-- The tenant's personal data, as the PEP knows it. `phone` is stored
normalised to its national significant digits (DK: 8 digits), because the
check below compares digit sequences — "+45 12 34 56 78" and "12345678" must
be the same secret. -/
structure Secrets where
  phone : String
  email : String
  deriving DecidableEq, Repr

/-- `needle` occurs contiguously in `hay`. -/
def isInfix [BEq α] (needle : List α) : List α → Bool
  | [] => needle.isEmpty
  | h :: t => needle.isPrefixOf (h :: t) || isInfix needle t

/-- The digits of a string, in order — so "12 34-56.78" contains "12345678". -/
def digitsOf (s : String) : List Char := s.toList.filter Char.isDigit

/-- Does `body` disclose the datum `w`? A secret that is empty (no phone on
file) cannot be disclosed.

**This is the honest wall of "never share my phone number"**, and it is
stated here rather than buried: the check is SYNTACTIC. It catches the digit
sequence, however punctuated. It does not catch "one two three four…", a
phone number split across two messages four digits at a time, or an encoding
the model invents. Those are semantic disclosure, and no decidable predicate
on one message rules them out. What the theorems below guarantee is that
every stored message passes THIS predicate — no more. -/
def discloses (w : Withheld) (sec : Secrets) (body : String) : Bool :=
  match w with
  | .phone =>
      let n := digitsOf sec.phone
      !n.isEmpty && isInfix n (digitsOf body)
  | .email =>
      let n := sec.email.toList.map Char.toLower
      !n.isEmpty && isInfix n (body.toList.map Char.toLower)

/-! ## The denotation: what one detail allows -/

/-- One attempted action, fully resolved: every field is a FACT the PEP read
(the listing's district and rent from the database, the time from the clock,
the secrets from the account), never a claim from the agent. -/
structure Act where
  /-- The resource server the action happens at (its canonical URI). -/
  location : String
  action : Action
  district : District
  rentDkk : Nat
  time : Nat
  body : String
  secrets : Secrets

/-- **What a detail allows, statelessly.** The budget (`maxMessages`) is not
here: it is a fact about the database, not about one action, and lives in
`Authz.Pdp.Covered`. -/
def Allows (d : ContactLandlord) (a : Act) : Prop :=
  a.location ∈ d.locations ∧ a.action ∈ d.actions ∧ a.district ∈ d.districts ∧
  a.rentDkk ≤ d.maxRentDkk ∧ d.window.contains a.time ∧
  ∀ w ∈ d.withhold, discloses w a.secrets a.body = false

instance (d : ContactLandlord) (a : Act) : Decidable (Allows d a) := by
  unfold Allows; infer_instance

/-! ## The order: attenuation -/

/-- **`d ⊑ e`: `d` is at most `e`.** Fieldwise. Withholding is reversed: a
narrower detail withholds MORE. -/
def Le (d e : ContactLandlord) : Prop :=
  d.locations ⊆ e.locations ∧ d.actions ⊆ e.actions ∧ d.districts ⊆ e.districts ∧
  d.maxRentDkk ≤ e.maxRentDkk ∧ d.maxMessages ≤ e.maxMessages ∧
  d.window.within e.window ∧ e.withhold ⊆ d.withhold

@[inherit_doc] infix:50 " ⊑ " => Le

instance (d e : ContactLandlord) : Decidable (d ⊑ e) := by
  unfold Le; infer_instance

theorem Le.refl (d : ContactLandlord) : d ⊑ d :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, Nat.le_refl _, Nat.le_refl _,
    ⟨Nat.le_refl _, Nat.le_refl _⟩, List.Subset.refl _⟩

theorem Le.trans {a b c : ContactLandlord} (h₁ : a ⊑ b) (h₂ : b ⊑ c) : a ⊑ c := by
  obtain ⟨l₁, a₁, d₁, r₁, m₁, ⟨w₁, w₁'⟩, h₁⟩ := h₁
  obtain ⟨l₂, a₂, d₂, r₂, m₂, ⟨w₂, w₂'⟩, h₂⟩ := h₂
  exact ⟨List.Subset.trans l₁ l₂, List.Subset.trans a₁ a₂, List.Subset.trans d₁ d₂,
    Nat.le_trans r₁ r₂, Nat.le_trans m₁ m₂, ⟨Nat.le_trans w₂ w₁, Nat.le_trans w₁' w₂'⟩,
    List.Subset.trans h₂ h₁⟩

/-- **Attenuation is sound**: whatever a narrower detail allows, the wider one
allows. This is the stateless half of "a delegated token can only do what its
parent could"; the budget half is `Authz.Exchange`. -/
theorem allows_mono {d e : ContactLandlord} {a : Act} (h : d ⊑ e) (ha : Allows d a) :
    Allows e a := by
  obtain ⟨hl, hac, hd, hr, _, ⟨hw₁, hw₂⟩, hwh⟩ := h
  obtain ⟨al, aac, ad, ar, ⟨at₁, at₂⟩, awh⟩ := ha
  exact ⟨hl al, hac aac, hd ad, Nat.le_trans ar hr, ⟨Nat.le_trans hw₁ at₁, Nat.lt_of_lt_of_le at₂ hw₂⟩,
    fun w hw => awh w (hwh hw)⟩

end Authz
