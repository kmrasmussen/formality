-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json

public section
@[expose] section

/-!
# Metadata readers — "not understood MUST be ignored", once

RFC 9728 §3.2: "Additional metadata parameters MAY be defined and used; any
metadata parameters that are not understood MUST be ignored." RFC 8414 §2 and
§3.2 say the same of an authorization server's document ("Additional
authorization server metadata parameters MAY also be used", "Other claims MAY
also be returned"), and both RFCs let a consumer that does not support
`signed_metadata` ignore it (RFC 8414 §2.1, RFC 9728 §2.2).

A reader in this tree does not see the document's object. It sees a `Lookup`
— a member by name — and `ReadsOnly names read` states that what it returns
depends on the members named in `names` and on nothing else: two objects that
agree on those members are read alike. `ReadsOnly.ignores` turns that into the
RFC's sentence, over the parsed object: a member whose name is not in `names`,
inserted anywhere, changes nothing — whatever its value, and however many
there are (`ReadsOnly.ignoresAll`).

So "ignored" is a statement about the reader, not a property of its code
that one checks by reading: each reader states its `names` and proves
`ReadsOnly` of itself (`Oauth.ResourceMetadata.ofLookup_readsOnly`,
`Oauth.AsMetadata.ofLookup_readsOnly`), and `signed_metadata ∉ names` is then
the theorem that it is ignored.

## The wrong version it rules out

`IgnoresUnknown` is the same rule over the object's member list, where a
reader *could* enumerate the members. The plausible wrong reader is the
strict one — "deny unknown fields", a serde switch away, and the reflex of a
project that refuses what it does not understand. For a metadata document it
is the wrong reflex: it refuses a conforming server the day that server adds
a member a later RFC defines. `refusesUnknown` is that reader; each module's
`…ToleranceSpec` rejects it.

## Duplicate member names are refused

`Jose.JsonValue.lookup` is first-wins, and `Lookup` — a member by name — cannot
see a repeat at all: by the time a reader holds one, the second occurrence is
gone. So the rule is applied where the member list is still in hand,
`repeatedMember?` / `distinctMembers` below, and it is formality-parse's one
detector (`Rfc8259.JsonValue.duplicateName?`, `Parse.firstRepeated`) — the one
`Jose.parseJwt` and `Jose.parseJwks` refuse a JOSE object with. There is no
second detector in this package.

Why it is a rule: RFC 8259 §4 says an object's names "SHOULD be unique", so a
document that repeats `issuer` (or `token_endpoint`) is read first-wins here
and last-wins by an ECMAScript peer — two components of one stack disagreeing
about which server a document names. The decision is to refuse, exactly as JOSE does. It is a declared
**strengthening** of RFC 8414 / RFC 9728 — which say nothing about repeated
names; `AsMetadata.parseObject_iff`
is the refinement: the rule can only *refuse* documents, never change what an
accepted one reads.

**Top-level only**, as `Jose.parseJwks` checks a JWK Set's own names and not
the objects inside it: the document's members are what two readers of it can
disagree about, and a nested object is either a member this reader does not
read (and must ignore) or the value of a typed member — every member §2 gives
an object is a string, an array of strings or a boolean.

## What this does not cover

* **What a string member means.** RFC 8414 §4 / RFC 9728 §6's "remove any
  JSON-applied escaping" is the JSON parser's (`Jose.Json.parse`, which is
  formality-parse's `ListJson.parse`). Stated since 2026-11-11 in `Oauth.All`
  (`Oauth.parseAsMetadata_issuer_denotes`, `unescapeFirstSpec`): it rests on
  formality-parse's denotation theorem, a plain file no module can import.
-/

namespace Oauth.Metadata

open Jose (JsonValue)

/-- A reader's view of a metadata object: its member by name, if any. -/
abbrev Lookup := String → Option JsonValue

/-- The view of a parsed object: `Jose.JsonValue.lookup` (first occurrence). -/
def Lookup.ofFields (fs : List (String × JsonValue)) : Lookup := (JsonValue.obj fs).lookup

/-! ## The duplicate rule: one detector, one gate

A metadata document's members, refused when two of them share a name
(module docstring, "Duplicate member names are refused"). `repeatedMember?` is
formality-parse's detector and nothing else — the function `Jose.parseJwt` and
`Jose.parseJwks` refuse a JOSE object with — and `distinctMembers` is the one
place both metadata readers apply it (`Oauth.AsMetadata.parseObject`,
`Oauth.ResourceMetadata.parseObject`), so the two cannot apply different
rules. -/

/-- **The member name a metadata document repeats**, if any — its own names,
through formality-parse's one detector (`Rfc8259.JsonValue.duplicateName?`,
whose specification is `Parse.firstRepeated`'s). -/
def repeatedMember? (fs : List (String × JsonValue)) : Option String :=
  (JsonValue.obj fs).duplicateName?

/-- `repeatedMember?` **is** the JOSE detector on the document's names — an
alias, not a second implementation. -/
theorem repeatedMember?_eq (fs : List (String × JsonValue)) :
    repeatedMember? fs = (JsonValue.obj fs).duplicateName? := (rfl)

/-- **`none` exactly when the members name each member once** — the theorem
that turns "the gate passed" into `List.Nodup`. -/
theorem repeatedMember?_none_iff (fs : List (String × JsonValue)) :
    repeatedMember? fs = none ↔ (fs.map (·.1)).Nodup := by
  rw [repeatedMember?_eq, Rfc8259.JsonValue.duplicateName?_eq, Rfc8259.JsonValue.names_obj]
  exact Parse.firstRepeated_eq_none_iff _

/-- What `repeatedMember?` names **really is repeated**: the document carries
that member at least twice, so the refusal is about the document and not about
the detector's spelling. -/
theorem repeatedMember?_some {fs : List (String × JsonValue)} {n : String}
    (h : repeatedMember? fs = some n) : 2 ≤ (fs.map (·.1)).count n := by
  rw [repeatedMember?_eq, Rfc8259.JsonValue.duplicateName?_eq, Rfc8259.JsonValue.names_obj] at h
  exact Parse.firstRepeated_some h

/-- **The detector's decision on a document whose first two members share a
name**, by its equations rather than by evaluating it: a witness a `Spec` can
name without asking the kernel to run the detector over a literal. -/
theorem repeatedMember?_cons_cons {n : String} {v w : JsonValue} {rest : List (String × JsonValue)} :
    repeatedMember? ((n, v) :: (n, w) :: rest) = some n := by
  rw [repeatedMember?_eq, Rfc8259.JsonValue.duplicateName?_eq, Rfc8259.JsonValue.names_obj]
  simp only [List.map_cons]
  rw [Parse.firstRepeated_cons]
  simp

/-- **The rule over a document's members**: them, if they name each member
once; otherwise the name they repeat — the refusal's payload. One gate, both
readers. -/
def distinctMembers (fs : List (String × JsonValue)) :
    Except String (List (String × JsonValue)) :=
  match repeatedMember? fs with
  | some n => .error n
  | none => .ok fs

/-- A gate that refused names a repeated member. -/
theorem distinctMembers_error {fs : List (String × JsonValue)} {n : String}
    (h : distinctMembers fs = .error n) : repeatedMember? fs = some n := by
  unfold distinctMembers at h
  split at h
  · rename_i hn; cases h; exact hn
  · cases h

/-- A gate that passed leaves the members as they were, unrepeated. -/
theorem distinctMembers_ok {fs gs : List (String × JsonValue)} (h : distinctMembers fs = .ok gs) :
    gs = fs ∧ repeatedMember? fs = none := by
  unfold distinctMembers at h
  split at h
  · cases h
  · rename_i hn; cases h; exact ⟨rfl, hn⟩

/-- **`read` depends on the members in `names` and on nothing else.** -/
def ReadsOnly {β : Type} (names : List String) (read : Lookup → β) : Prop :=
  ∀ get get' : Lookup, (∀ n ∈ names, get n = get' n) → read get = read get'

/-- **The rule, over the member list**: a member whose name is not in `names`,
inserted anywhere, does not change what is read. -/
def IgnoresUnknown {β : Type} (names : List String) (read : List (String × JsonValue) → β) : Prop :=
  ∀ f₁ k x f₂, k ∉ names → read (f₁ ++ (k, x) :: f₂) = read (f₁ ++ f₂)

private theorem go_insert (f₁ f₂ : List (String × JsonValue)) {k n : String} (x : JsonValue)
    (hk : k ≠ n) :
    (JsonValue.obj (f₁ ++ (k, x) :: f₂)).lookup n = (JsonValue.obj (f₁ ++ f₂)).lookup n := by
  induction f₁ with
  | nil =>
    have : (k == n) = false := by simpa using hk
    simp [JsonValue.lookup_obj_cons, this]
  | cons kv f₁ ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.cons_append, JsonValue.lookup_obj_cons]
    split <;> simp_all

/-- A member named `k` changes no lookup of another name. -/
theorem Lookup.ofFields_insert (f₁ f₂ : List (String × JsonValue)) {k n : String} (x : JsonValue)
    (hk : k ≠ n) : Lookup.ofFields (f₁ ++ (k, x) :: f₂) n = Lookup.ofFields (f₁ ++ f₂) n :=
  go_insert f₁ f₂ x hk

/-- **RFC 8414 §3.2 / RFC 9728 §3.2, for any reader that reads only `names`.** -/
theorem ReadsOnly.ignores {β : Type} {names : List String} {read : Lookup → β}
    (h : ReadsOnly names read) : IgnoresUnknown names (fun f => read (Lookup.ofFields f)) := by
  intro f₁ k x f₂ hk
  apply h
  intro n hn
  exact Lookup.ofFields_insert f₁ f₂ x (fun e => hk (e ▸ hn))

/-- …and any number of them: a document is read as its members in `names`
(`List.filter`), whatever else it carries. -/
theorem ReadsOnly.ignoresAll {β : Type} {names : List String} {read : Lookup → β}
    (h : ReadsOnly names read) (f : List (String × JsonValue)) :
    read (Lookup.ofFields f) = read (Lookup.ofFields (f.filter (fun kv => decide (kv.1 ∈ names)))) := by
  apply h
  intro n hn
  show (JsonValue.obj f).lookup n = (JsonValue.obj _).lookup n
  induction f with
  | nil => rfl
  | cons kv f ih =>
    obtain ⟨k, v⟩ := kv
    by_cases hk : k ∈ names
    · simp only [List.filter_cons, hk, decide_true, ite_true, JsonValue.lookup_obj_cons]
      split <;> simp_all
    · have hne : (k == n) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hk (e ▸ hn)
      simp only [List.filter_cons, hk, decide_false, Bool.false_eq_true, ite_false,
        JsonValue.lookup_obj_cons, hne]
      exact ih

/-- **The strict reader, the counter**: refuse a document carrying any member
outside `names`, else read it as `read` does. `refused` is the error it gives. -/
def refusesUnknown {β ε : Type} (names : List String) (refused : ε)
    (read : List (String × JsonValue) → Except ε β) : List (String × JsonValue) → Except ε β :=
  fun f => if f.all (fun kv => decide (kv.1 ∈ names)) then read f else .error refused

/-! ## An OPTIONAL member has three readings, not two

A member a specification makes OPTIONAL can be absent, present with a value
of the kind the specification names, or present with something else.
`Option` has room for two of those, and a reader that returns `Option`
decides — silently — which of the two the third becomes. A reader that
made it absence would read `"expires_in":"3600"` read as
"the server stated no lifetime", `"scope":1` as "the scope requested"
(found by a differential comparison against authlib). The malformation
would be dropped and the caller would act on what was left.

`OptionalMember` is the three readings, and `OptionalMember.read` is the one
reader: `absent` exactly when the member is not there (`read_absent_iff`),
`malformed` exactly when it is there and the decoder refuses it
(`read_malformed_iff`), carrying what was there. A caller cannot mistake one
for the other, and has to say what it does with each. What it does with
`malformed` is the caller's policy — a reader does not know whether a
lifetime it cannot read should count as "unknown" or as "expired" — but the
policy is now written where the decision is made, not implied by a type. -/

/-- **An OPTIONAL member, as read**: not there; there, but not what the
specification says it is (with what was there); or a value. -/
inductive OptionalMember (α : Type) where
  | absent
  | malformed (raw : JsonValue)
  | value (a : α)
  deriving Repr, DecidableEq

namespace OptionalMember

/-- **The reader**: member `name` through `get`, decoded by `decode`. -/
def read {α : Type} (get : Lookup) (name : String) (decode : JsonValue → Option α) : OptionalMember α :=
  match get name with
  | none => .absent
  | some x => match decode x with
    | some a => .value a
    | none => .malformed x

/-- The value, if there was one; `none` for both other readings. A caller
that uses it has decided that a malformed member counts as an absent one —
the choice this type exists to make visible, so use it only where that is
the stated policy. -/
def value? {α : Type} : OptionalMember α → Option α
  | .value a => some a
  | _ => none

/-- **`absent` means the member is not there** — and nothing else. -/
theorem read_absent_iff {α : Type} {get : Lookup} {name : String} {decode : JsonValue → Option α} :
    read get name decode = .absent ↔ get name = none := by
  unfold read
  split
  · simp_all
  · split <;> simp_all

/-- **`malformed` means the member is there and the decoder refused it**, and
carries what was there. -/
theorem read_malformed_iff {α : Type} {get : Lookup} {name : String} {decode : JsonValue → Option α}
    {x : JsonValue} : read get name decode = .malformed x ↔ get name = some x ∧ decode x = none := by
  unfold read
  split
  · simp_all
  · rename_i y hy
    split
    · rename_i a ha
      simp only [reduceCtorEq, false_iff, not_and, hy, Option.some.injEq]
      intro e; subst e; simp [ha]
    · rename_i ha
      simp only [malformed.injEq, hy, Option.some.injEq]
      constructor
      · intro e; subst e; exact ⟨rfl, ha⟩
      · intro h; exact h.1

/-- **`value a` means the member is there and decodes to `a`.** -/
theorem read_value_iff {α : Type} {get : Lookup} {name : String} {decode : JsonValue → Option α} {a : α} :
    read get name decode = .value a ↔ ∃ x, get name = some x ∧ decode x = some a := by
  unfold read
  split
  · simp_all
  · rename_i y hy
    split <;> simp_all [eq_comm]

/-- `read` consults the member `name` and nothing else. -/
theorem read_readsOnly {α : Type} (name : String) (decode : JsonValue → Option α) :
    ReadsOnly [name] (fun get => read get name decode) := by
  intro get get' h
  simp [read, h name (by simp)]

/-- **The two-way reading this replaced**: `Option`'s `none` — absent and
malformed alike — read as `absent`. Kept as the counter of the token
response's `Spec` (`Oauth.TokenResponse.absentSpec`). -/
def collapsing {α : Type} (get : Lookup) (name : String) (decode : JsonValue → Option α) : OptionalMember α :=
  match get name >>= decode with
  | some a => .value a
  | none => .absent

end OptionalMember

end Oauth.Metadata
