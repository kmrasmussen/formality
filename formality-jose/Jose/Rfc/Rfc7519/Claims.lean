-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
-- `print_isSome_of_depth_le` and `parse_print`: a value within the parser's
-- budget prints, and its text reads back as it.
public import Rfc8259.ValueRoundTrip
-- `String.fromUTF8? s.toUTF8 = some s`: the payload is the text's own bytes.
public import Parse.Bytes.Utf8
-- `toUTF8_of_fromUTF8?` unfolds `String.fromUTF8`, a Lean core body: visible
-- to this file only.
import all Init.Data.String.Defs
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# The JWT Claims Set as a value (RFC 7519 §4) — `JwtClaims`

RFC 7519 §4: "The JWT Claims Set represents a JSON object whose members are
the claims conveyed by the JWT." This module is that object **as a value**:
`JwtClaims` is the claims set and the text the relying party's reader read it
from, carrying the proofs that it *is* one — one JSON object, no member named
twice at any depth (`JsonValue.DeepDistinct`, the stack's `json-unique-names`
strengthening).

## The defect it removes

Until 2026-11-23 a producer handed `Jose.signCompact` **bytes**, and the
builder decided at run time whether they were a claims set (`ClaimsSet`): it
ran the relying party's UTF-8 and JSON readers on the caller's bytes and
refused unless they gave an object with distinct names. The refusal was in
the right place — nothing unsigned left — but it made the payload's half of
RFC 7519 §7.1 a *run-time* obligation: every producer, on every run, decided
a fact about its own output that its own construction already knew, and the
failure surfaced as an `Except` branch in the issuer's control flow (an
authorization server answers `server_error` for a claims set its own encoder
cannot produce).

## The design: the read-back is the precondition

A `JwtClaims` is constructed **from** the read-back: `ofString?` parses the
text with the relying party's own parser and keeps the value; `ofPayload?` is
the same step over payload bytes. So a `JwtClaims` whose text is not a claims
set has no inhabitant — the read-back is decided **once, where the bytes
enter**, not in every builder.

What a builder then holds is the typed value:

* `Jose.signClaimsBy` takes a `JwtClaims` and signs `c.toPayload`; its
  refusal type `ClaimsSignError` has **no "not a claims set" constructor** —
  the defect has no inhabitant — where `Jose.signCompactBy` (bytes) keeps
  `SignError.notClaimsSet` and answers it by reading the bytes into a
  `JwtClaims` (`ofPayload?`) and signing that;
* `Jws` holds a `JwtClaims`, not bytes beside a predicate about them, so the
  payload a relying party reads back is the value the signer held
  (`Jws.readsBackClaims`: `jwt.payloadJson = j.claims.val`).

## What is proved here

* `JwtClaims.claimsSet` — the payload a claims value writes is a claims set,
  so the typed builder owes no check.
* `JwtClaims.ofPayload?_isSome_iff` — the typed reader accepts **exactly**
  the bytes `ClaimsSet` admits: neither stricter nor looser, so "a payload
  may be signed" has one meaning at both entry points. This is the statement
  with teeth: it quantifies over every byte string, so a reader that is
  laxer (the top-level rule of RFC 7519 §4 without I-JSON's depth, mutation
  J61) or stricter is refuted by a witness. A `Formality.Spec` would need one
  such witness to be *decided by the kernel*; the parse of a literal is not
  reducible there (the same obstacle `Jose.Rfc.Rfc7519` records for its
  read-back `Spec`), so the teeth are the mutation's.
* `JwtClaims.toPayload_reads` — the text a claims value holds reads back as
  its value (formality-rfc8259's printer, `parse_print`).

## The text is carried, not re-printed, and that is deliberate

`JwtClaims.text` is the text the claims set was **read from** and
`toPayload` is its UTF-8. Holding only the value and printing it in the
builder would change a caller's bytes whenever the caller's spelling is not
the printer's (`{ "a" : 1 , "b" : 2 }` parses to the same claim and prints
canonically), so a token's payload would no longer be the bytes its producer
composed — enough to break, for instance, the byte identity of every RS256
access token minted before 2026-11-11 (a suite checks it). A verifier never
compares payload bytes, but "the payload we signed is the payload we held" is
worth keeping as a fact, and it is what makes `ofPayload?_toPayload` true.

## What is exposed here, and why

* **Spelling** — `JwtClaims.val`, `JwtClaims.toPayload`, and the bytes-spec
  `ClaimsSet` (with its decision through `claimsSet?_iff`): the two
  directions a client writes a theorem in.
* **Laws** — the readers' (`ofPayload?_isSome_iff`, `ofString?_isSome_iff`,
  `ofValue?_isSome_iff`), the writers' (`claimsSet`, `toPayload_reads`,
  `ofMembers`'s `val`/`text_parses`), and the round trips that tie them
  (`ofPayload?_toPayload`).
* **Hidden** — the constructors' bodies (`ofString?`, `ofPayload?`,
  `ofValue?`): a claims set is built through them and known through their
  laws.
-/

namespace Jose

/-! ## The claims set as bytes: the boundary a producer crosses

Moved here from `Jose.Rfc.Rfc7515.Sign` on 2026-11-23: the
predicate is about the *payload*, not about a signer, so the relying party's
half owns it — `Jose.Pure` imports this module, and `Jose.Rfc.Rfc7515.Sign`
(where the signer is) uses it. -/

/-- **A JWT Claims Set, as bytes** — what `parseJwt` requires of a payload
(RFC 7519 §7.2 steps 9–10 and §4): UTF-8, one JSON object, no claim named
twice — at any depth (`JsonValue.DeepDistinct`, the relying party's rule
since 2026-11-19). A precondition on a caller's bytes, not a fact about our
code: bytes that are not a claims set are refused by every relying party of
this stack. `JwtClaims.ofPayload?` decides exactly this
(`ofPayload?_isSome_iff`). -/
@[expose] def ClaimsSet (payload : ByteArray) : Prop :=
  ∃ str f, String.fromUTF8? payload = some str ∧ Json.parse str = some (.obj f) ∧
    (JsonValue.obj f).DeepDistinct

/-- `ClaimsSet`, as the relying party's own UTF-8 and JSON readers compute it. -/
def claimsSet? (payload : ByteArray) : Bool :=
  match String.fromUTF8? payload with
  | none => false
  | some str =>
    match Json.parse str with
    | some (.obj f) => decide (JsonValue.obj f).DeepDistinct
    | _ => false

theorem claimsSet?_iff (payload : ByteArray) : claimsSet? payload = true ↔ ClaimsSet payload := by
  unfold claimsSet? ClaimsSet
  match hu : String.fromUTF8? payload with
  | none => simp
  | some str =>
    match hj : Json.parse str with
    | none => simp [hj]
    | some v =>
      cases v <;> simp [hj, decide_eq_true_eq]

/-- Decided by running the relying party's own UTF-8 and JSON readers. -/
instance (payload : ByteArray) : Decidable (ClaimsSet payload) :=
  decidable_of_iff _ (claimsSet?_iff payload)

/-- What `String.fromUTF8?` decodes encodes back to the bytes it came from. -/
theorem toUTF8_of_fromUTF8? {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    s.toUTF8 = b := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

/-! ## The claims set as a value -/

/-- **A JWT Claims Set** (RFC 7519 §4): the claims, as the JSON object the
relying party's reader read them as, and the text it read.

The two value fields are the payload **as it is sent** (`text`, whose UTF-8
is the JWS Payload) and **as it is read** (`members`); `parses` is the
reader's step between them, and `deepDistinct` the rule §4 and I-JSON add to
"a JSON object". So the type is exactly "a payload every reader of this stack
reads as a claims set", and no constructor could hold anything else
(`ofPayload?_isSome_iff`). -/
structure JwtClaims where
  /-- The claims set's text, as the relying party reads it (RFC 8259 §2). -/
  text : String
  /-- The members the text parses as, in document order (RFC 8259 §4). -/
  members : List (String × JsonValue)
  /-- **The read-back**: `text` parses as the object `members` names. -/
  parses : Json.parse text = some (.obj members)
  /-- **No object in it names a member twice, at any depth** (RFC 7519 §4;
  I-JSON's rule, RFC 7493 §2.3, for the nested objects — the stack's
  declared strengthening since 2026-11-19, `Jose.Json`). -/
  deepDistinct : (JsonValue.obj members).DeepDistinct

namespace JwtClaims

/-- The claims set as the stack's JSON value: the member list as an object. -/
@[expose] def val (c : JwtClaims) : JsonValue := .obj c.members

/-- **The JWS Payload** (RFC 7515 §5.1 step 3) of a claims set: the UTF-8 of
the text it was read from. Not a re-print: see the module note. -/
@[expose] def toPayload (c : JwtClaims) : ByteArray := c.text.toUTF8

/-! ### What holds of every claims value -/

theorem val_eq (c : JwtClaims) : c.val = .obj c.members := rfl

/-- The payload is the text's own bytes: the reader's UTF-8 step, inverted. -/
theorem toPayload_reads (c : JwtClaims) : String.fromUTF8? c.toPayload = some c.text :=
  Parse.fromUTF8?_toUTF8 c.text

/-- The text reads back as the value the claims set holds (the field). -/
theorem text_parses (c : JwtClaims) : Json.parse c.text = some c.val := by
  rw [val_eq]; exact c.parses

/-- **The payload a claims value writes is a claims set** — the typed
builder's precondition, as a theorem instead of a run-time check. -/
theorem claimsSet (c : JwtClaims) : ClaimsSet c.toPayload :=
  ⟨c.text, c.members, toPayload_reads c, c.parses, c.deepDistinct⟩

/-- The claims value's member names are distinct (the RFC 7519 §4 level). -/
theorem names_nodup (c : JwtClaims) : c.val.names.Nodup :=
  JsonValue.DeepDistinct.names_nodup c.deepDistinct

/-- **Every claim of a claims value is itself a claims value** — the
induction a reader of a nested claim (`cnf`, `address`) needs. -/
theorem member_deepDistinct (c : JwtClaims) {p : String × JsonValue}
    (hp : p ∈ c.members) : p.2.DeepDistinct :=
  JsonValue.DeepDistinct.member c.deepDistinct hp

/-- **Two claims values with the same text are the same value**: the reader
is a function, so the members and both proofs are determined by the text. -/
@[ext] theorem ext {a b : JwtClaims} (h : a.text = b.text) : a = b := by
  obtain ⟨sa, ma, pa, da⟩ := a
  obtain ⟨sb, mb, pb, db⟩ := b
  simp only at h
  subst h
  have hm : ma = mb := by
    have h2 : JsonValue.obj ma = JsonValue.obj mb := Option.some.inj (pa.symm.trans pb)
    exact Rfc8259.JsonValue.obj.inj h2
  subst hm
  rfl

/-! ### Building one: the read-back, once

`ofString?` is the one decision: the text must be one JSON object whose
members are distinct at every depth. Everything else builds on it, so
"a payload may be signed" has exactly one meaning. -/

/-- **A claims set from its text**: `s` parses as one JSON object whose
members are distinct at every depth. This is the read-back the builder used
to repeat at run time, decided where the text arrives. -/
def ofString? (s : String) : Option JwtClaims :=
  match h : Json.parse s with
  | some (.obj f) => if hd : (JsonValue.obj f).DeepDistinct then some ⟨s, f, h, hd⟩ else none
  | _ => none

/-- What `ofString?` accepted: the text is the text, the members are what it
parses as, and the rule holds. -/
theorem ofString?_eq_some {s : String} {c : JwtClaims} (h : ofString? s = some c) :
    c.text = s ∧ Json.parse s = some (.obj c.members) ∧ (JsonValue.obj c.members).DeepDistinct := by
  unfold ofString? at h
  split at h
  · split at h
    · cases h
      simp_all
    · cases h
  all_goals cases h

/-- **What `ofString?` accepts, exactly**: one JSON object whose members are
distinct at every depth, and nothing else — no scalar, no array, no repeated
name (at any depth), no text that is not JSON. -/
theorem ofString?_isSome_iff (s : String) :
    (ofString? s).isSome ↔ ∃ f, Json.parse s = some (.obj f) ∧ (JsonValue.obj f).DeepDistinct := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨-, hp, hd⟩ := ofString?_eq_some hc
    exact ⟨c.members, hp, hd⟩
  · rintro ⟨f, hp, hd⟩
    unfold ofString?
    split <;> simp_all [Rfc8259.JsonValue.obj.injEq]

/-- **A claims set from payload bytes** — the relying party's UTF-8 step,
then `ofString?`. -/
def ofPayload? (b : ByteArray) : Option JwtClaims :=
  match String.fromUTF8? b with
  | some s => ofString? s
  | none => none

/-- What `ofPayload?` accepted: the bytes are UTF-8 for the claims set's text,
and the payload it writes is exactly those bytes — so a producer's bytes are
signed as they are, never re-printed. No fresh check: the type is the fact. -/
theorem ofPayload?_eq_some {b : ByteArray} {c : JwtClaims} (h : ofPayload? b = some c) :
    String.fromUTF8? b = some c.text ∧ c.toPayload = b := by
  unfold ofPayload? at h
  match hu : String.fromUTF8? b with
  | none => simp [hu] at h
  | some s =>
    simp only [hu] at h
    obtain ⟨ht, -, -⟩ := ofString?_eq_some h
    refine ⟨?_, ?_⟩
    · simp [ht]
    · rw [toPayload, ht]; exact toUTF8_of_fromUTF8? hu

/-- **The payload bytes `ofPayload?` accepted are the payload it writes**. -/
theorem ofPayload?_toPayload {b : ByteArray} {c : JwtClaims} (h : ofPayload? b = some c) :
    c.toPayload = b :=
  (ofPayload?_eq_some h).2

/-- **The typed reader accepts exactly the bytes the byte-spec admits** —
neither stricter nor looser: `ClaimsSet` and `JwtClaims` are two presentations
of one set, so the two entry points to the builder cannot disagree about what
may be signed. Each direction is one line of the other presentation's fields:
`JwtClaims.parses`/`deepDistinct` give `ClaimsSet`, and `ClaimsSet`'s witness
is what `ofString?` accepts. -/
theorem ofPayload?_isSome_iff (b : ByteArray) : (ofPayload? b).isSome ↔ ClaimsSet b := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hu, -⟩ := ofPayload?_eq_some hc
    exact ⟨c.text, c.members, hu, c.parses, c.deepDistinct⟩
  · rintro ⟨str, f, hu, hp, hd⟩
    have hb : ofPayload? b = ofString? str := by unfold ofPayload?; rw [hu]
    rw [hb]
    exact (ofString?_isSome_iff str).mpr ⟨f, hp, hd⟩

/-- **A claims set from its members, with their proofs**: the value is one
JSON object, distinct at every depth, and within the printer's budget. Its
text is the canonical print of those members, so a relying party reads back
exactly the value the producer built. This is the constructor for a producer
whose claims a proof already knows are a claims set — no `Option`, no
run-time decision. -/
@[expose] def ofMembers (ms : List (String × JsonValue))
    (hdeep : (JsonValue.obj ms).DeepDistinct)
    (hdepth : (JsonValue.obj ms).depth ≤ Rfc8259.defaultMaxDepth) : JwtClaims where
  text := Option.get (Rfc8259.JsonValue.print (.obj ms))
    (Rfc8259.JsonValue.print_isSome_of_depth_le hdepth)
  members := ms
  parses := by
    have hp : Rfc8259.JsonValue.print (.obj ms) = some (Option.get
        (Rfc8259.JsonValue.print (.obj ms))
        (Rfc8259.JsonValue.print_isSome_of_depth_le hdepth)) := (Option.some_get _).symm
    rw [Json.parse_eq, Rfc8259.JsonValue.parse_print hp]
    rfl
  deepDistinct := hdeep

/-- `ofMembers` holds the object its members are. -/
theorem ofMembers_val (ms : List (String × JsonValue))
    (hdeep : (JsonValue.obj ms).DeepDistinct)
    (hdepth : (JsonValue.obj ms).depth ≤ Rfc8259.defaultMaxDepth) :
    (ofMembers ms hdeep hdepth).val = .obj ms := rfl

/-- **The text `ofMembers` writes reads back as the value it was built from**:
the printer's round trip, so a relying party reads exactly the claims the
producer built. -/
theorem ofMembers_text_parses (ms : List (String × JsonValue))
    (hdeep : (JsonValue.obj ms).DeepDistinct)
    (hdepth : (JsonValue.obj ms).depth ≤ Rfc8259.defaultMaxDepth) :
    Json.parse (ofMembers ms hdeep hdepth).text = some (.obj ms) := by
  rw [text_parses, ofMembers_val]

/-- **A claims set from a value, decided**: one JSON object, distinct members
at every depth, and one the printer can write. The `none` cases are the
caller's to answer, once, at construction — never in the builder. -/
def ofValue? (v : JsonValue) : Option JwtClaims :=
  match v with
  | .obj f =>
    if hd : (JsonValue.obj f).DeepDistinct then
      match hp : Rfc8259.JsonValue.print (.obj f) with
      | some s =>
        some { text := s
               members := f
               parses := by rw [Json.parse_eq, Rfc8259.JsonValue.parse_print hp]; rfl
               deepDistinct := hd }
      | none => none
    else none
  | _ => none

/-- What `ofValue?` accepted holds the value it was given, and prints it. -/
theorem ofValue?_eq_some {v : JsonValue} {c : JwtClaims} (h : ofValue? v = some c) :
    c.val = v ∧ Rfc8259.JsonValue.print v = some c.text := by
  unfold ofValue? at h
  split at h
  · split at h
    · split at h
      · cases h
        simp_all [val_eq]
      · cases h
    · cases h
  all_goals cases h

/-- **What `ofValue?` accepts, exactly** — the refinement `ofValue?` decides:
object-ness, the deep rule, and printability. -/
theorem ofValue?_isSome_iff (v : JsonValue) :
    (ofValue? v).isSome ↔
      ∃ ms, v = .obj ms ∧ v.DeepDistinct ∧ (Rfc8259.JsonValue.print v).isSome := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hv, hp⟩ := ofValue?_eq_some hc
    refine ⟨c.members, ?_, ?_, ?_⟩
    · rw [← hv]; rfl
    · rw [← hv]; exact c.deepDistinct
    · rw [hp]; rfl
  · rintro ⟨ms, rfl, hd, hp⟩
    unfold ofValue?
    split
    · split
      · split <;> simp_all
      · simp_all
    · simp_all

end JwtClaims

end Jose
