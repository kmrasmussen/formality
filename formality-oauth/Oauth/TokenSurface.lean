-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
public import Oauth.TypHeader
public import Spec
-- The files are formality-json codecs over formality-rfc8259's value, laid out
-- by formality-rfc8259's pretty printer.
public import Json
public import Rfc8259.Pretty
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time. Free here: `Json` holds `Lean`
-- at the `meta` phase already (its deriving handler).
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.TokenSurface` — a token format, as a surface two releases share

The `tokens` channel of a deploy permit: the token formats two releases
share.

## Why a token format is a channel between releases

A token is minted by one binary and read by another, later. An access token
the running authorization server minted at 12:00 is presented at 12:30, after
a deploy, to the NEW release's verifier; after a rollback, the token the new
release minted is presented to the OLD verifier. Nothing in the HTTP surface
(the HTTP API) or the MCP tool surface sees it: the token is an opaque
string in a header there. So the format is a message channel between releases,
both ways:

| direction | minted by | read by | the question |
|---|---|---|---|
| forward | the RUNNING release | the NEW verifier | do tokens issued before the switch keep working? |
| rollback | the NEW release | the RUNNING verifier, after a rollback | do tokens issued since the switch keep working? |

**Both are one relation, `Reads writer reader stale`**, with the releases in
different seats (`rollback_is_forward_swapped`).

## What a format records, and from where

* **The writer's half** — every claim the issuer may write: its name, the
  JSON kind of its value (`Kind`), and whether it is always written. In this
  package it is not written by hand: `Oauth.TokenFormats` runs the real
  writers (`AccessClaims.toJson`, `Introspection.Response.toJson`,
  `Introspection.jwtClaims`) on one sample per branch, puts each through the
  wire (`JsonValue.printD`, then the verifier's own parser `Jose.Json.parse`) and
  reads the kinds off what comes out (`writesOf`).
* **The reader's half** — every claim the verifier declares (its name list is
  the reader's own, `claimNames`/`memberNames`/`envelopeNames`, and
  `claimsOfJson_congr` proves the reader looks at nothing else): the kinds it
  accepts, whether it is required, and what it compares the value with
  (`Binding`). Declared next to the reader, and **checked against it** by the
  gate (`Oauth.TokenFormats.selfChecks`: every writer branch read back by the
  real reader; every required claim's removal refused; every unaccepted kind
  refused). A declaration that drifts from its reader fails the gate.
* **The header** — `typ` as written and the rule it is read by (exact
  strings, or RFC 7515 §4.1.9's media type), `alg` as written and the set read,
  and `kid`.

## What `Reads` says

For every format the writer mints there is a format of that id the reader
reads, and every token the writer may emit (`Emits`) the reader admits
(`Admits`): the `typ` passes its rule, the `alg` is one it reads, every
required claim is always written, every written kind of a declared claim is
one it accepts — and **no claim the reader compares with stored state carries
a value copied from state the deploy may have rewritten** (`stale`).

That last clause is the point of `Binding.stored`, and it is not about
formats at all. An access token in this stack is a reference to a grant
(`Oauth.Rfc9068`): it carries `grant_id`, and copies of the grant
row's client, tenant and scopes, and the resource server's PEP refuses it
unless the copies equal the row (an authorization layer's grant loader, on a `mismatch`). A migration
that rewrites the row — one that strips `offline_access`
from every grant's `scopes`, say — leaves every token minted before it carrying a
copy the row no longer equals. **No format changed**, so a check of claim
names, or of names and kinds, says compatible; the tokens are refused anyway,
until they expire. `stale` is the list of stored facts the deploy may have
rewritten (computed by the permit from the db channel's new steps); a stored
claim the writer writes, whose fact is stale, is a break (`Break.stale`).

`compatibleSpec`'s counter is exactly the names-only check, and
`offline_access_names_compatible` / `offline_access_not_read` state #62 as a
theorem: the same format on both sides, `scope` bound to `grant.scopes`, the
fact stale — `sameNames` passes, `Reads` fails.

## What is proved, and what is checked

* **`breaksFormat_sound`, `breaks_sound`**: no break → `Reads`, over every
  token the model admits. The list IS the checker.
* **Sound, not complete.** `stale` is conservative: a step that MAY rewrite a
  fact (raw SQL the permit cannot see into) is treated as rewriting it, and a
  row whose value did not change is still called stale. Conservative is the
  direction a permit wants.
* **The model is a token's shape**: claim names, kinds, presence, the header.
  A value's domain within its kind (a scope string's syntax, a number's
  range, the scope-only resource server's empty `authorization_details`) is
  not recorded; within one release the gate's self-checks read every writer
  branch with the real reader, across releases a narrowed domain at an
  unchanged kind is invisible here. Named in the honest wall.

## The honest wall

* **That the recorded halves are true of the code** is the gate: the writer's
  half is computed from the writer (over one sample per branch — that the
  samples cover every branch is reviewed, not proved), the reader's half is
  declared and checked against the reader by `selfChecks`. Neither is a
  theorem over every token.
* **Keys are not a format.** `kid` names a key in the issuer's published set;
  a rotation that removes the key a live token names refuses it
  (`Jose.JwtError.unknownKeyId`). That is the JWKS channel (configuration),
  not recorded here.
* **Lifetimes are the issuer's.** How long a token minted on one side can be
  presented on the other is the issuer's configuration (the AS's
  `tokenLifetime : Lifetime 3600`); the permit carries it beside the finding.
* **A recorded surface is true of the code that recorded it** (the gate's
  freshness check at that commit). A ledger entry recorded after the fact is
  a claim, and its ledger entry says how it was established.
-/

namespace Oauth.TokenSurface

open Rfc8259 (JsonValue)

/-! ## The model -/

/-- **A JSON value's kind**, as a token reader tells values apart. `natural`
is a number written with digits only (what `JsonValue.asNat?` reads);
`number` any other number (a NumericDate may be fractional); `strings` an
array of strings (an `aud`, possibly empty). -/
inductive Kind where
  | string | natural | number | boolean | null | strings | array | object
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

def Kind.name : Kind → String
  | .string => "string" | .natural => "natural" | .number => "number" | .boolean => "boolean"
  | .null => "null" | .strings => "strings" | .array => "array" | .object => "object"

def Kind.all : List Kind := [.string, .natural, .number, .boolean, .null, .strings, .array, .object]

def Kind.ofName? (s : String) : Option Kind := Kind.all.find? (·.name == s)

/-- The kind of a value as it travels. -/
def kindOf : Jose.JsonValue → Kind
  | .null => .null
  | .bool _ => .boolean
  | .num n => if n.exponent == 0 && 0 ≤ n.mantissa then .natural else .number
  | .str _ => .string
  | .arr xs => if xs.all (fun | .str _ => true | _ => false) then .strings else .array
  | .obj _ => .object

/-- **A reader accepting kind `r` reads a value written as kind `w`**: the same
kind, a natural where any number is read, an array of strings where any
array is read. -/
def Kind.admits (r w : Kind) : Bool :=
  r == w || (r == .number && w == .natural) || (r == .array && w == .strings)

/-- Whether the writer always writes a claim. -/
inductive Presence where
  | always | sometimes
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- Whether the reader requires a claim. -/
inductive Need where
  | required | optional
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- The names, for messages: the constructors' own, as the files write them. -/
def Presence.name : Presence → String | .always => "always" | .sometimes => "sometimes"
def Need.name : Need → String | .required => "required" | .optional => "optional"

/-- **What the reader compares a claim's value with.** -/
inductive Binding where
  /-- Read and handed on; no decision is taken on it. -/
  | carried
  /-- Decided against the reader's own configuration or clock (`iss`, `aud`,
  `exp`): the same value is decided the same way whenever it is read. -/
  | decided
  /-- **Compared exactly with stored state the reader looks up at
  verification** (`fact` names it: `grant.scopes`). The token carries a COPY;
  a rewrite of the state after minting makes the copy stale. -/
  | stored (fact : String)
  deriving DecidableEq, Repr, Inhabited

/-! A `Binding` on the wire, as the files have always written it: the two
constructors without a fact as strings, and `{"stored": fact}` with the fact
bare — where a derived codec would write `{"stored": {"fact": …}}`. Hand-written,
with its law. -/

instance : Json.Encode Binding where
  encode
    | .carried => .str "carried"
    | .decided => .str "decided"
    | .stored f => .obj [("stored", .str f)]

instance : Json.Decode Binding where
  decode
    | .str "carried" => .ok .carried
    | .str "decided" => .ok .decided
    | .str t => .error (.here (.unknownTag t))
    | .obj [("stored", v)] =>
      match Json.decode (α := String) v with
      | .ok f => .ok (.stored f)
      | .error e => .error (e.within (.member "stored"))
    | .obj [(t, _)] => .error (.here (.unknownTag t))
    | .obj _ => .error (.here .badTag)
    | v => Json.mismatch .string v

instance : Json.LawfulCodec Binding where
  decode_encode
    | .carried => rfl
    | .decided => rfl
    | .stored f => by simp only [Json.Decode.decode, Json.Encode.encode]

/-- A claim the issuer may write. -/
structure Written where
  name : String
  kind : Kind
  presence : Presence
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- A claim the verifier declares. -/
structure Read where
  name : String
  /-- The kinds it accepts. -/
  kinds : List Kind
  need : Need
  binding : Binding
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- **One JSON object of a token**: the claims set (`claims`), or an object
nested in it (`claims.token_introspection`). -/
structure Part where
  name : String
  writes : List Written
  reads : List Read
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- How a verifier reads `typ`. -/
inductive TypRule where
  /-- Exactly one of these strings (the pre-2026-11-10 resource server). -/
  | exact (accepted : List String)
  /-- The media type RFC 7515 §4.1.9 names (`Oauth.TypHeader.is`). -/
  | mediaType (m : String)
  deriving DecidableEq, Repr, Inhabited

/-! A `TypRule` on the wire: `{"exact": [...]}` or `{"media_type": m}`, the
payload bare and the tag snake_case, as the files have always written it. -/

instance : Json.Encode TypRule where
  encode
    | .exact as => .obj [("exact", Json.encode as)]
    | .mediaType m => .obj [("media_type", .str m)]

instance : Json.Decode TypRule where
  decode
    | .obj [("exact", v)] =>
      match Json.decode (α := List String) v with
      | .ok as => .ok (.exact as)
      | .error e => .error (e.within (.member "exact"))
    | .obj [("media_type", v)] =>
      match Json.decode (α := String) v with
      | .ok m => .ok (.mediaType m)
      | .error e => .error (e.within (.member "media_type"))
    | .obj [(t, _)] => .error (.here (.unknownTag t))
    | .obj _ => .error (.here .badTag)
    | v => Json.mismatch .object v

instance : Json.LawfulCodec TypRule where
  decode_encode
    | .exact as => by
      show (match Json.decode (α := List String) (Json.encode as) with
        | .ok as => Except.ok (TypRule.exact as)
        | .error e => .error (e.within (.member "exact"))) = _
      rw [Json.LawfulCodec.decode_encode]
    | .mediaType m => by simp only [Json.Decode.decode, Json.Encode.encode]

def TypRule.ok : TypRule → String → Bool
  | .exact as, t => as.contains t
  | .mediaType m, t => TypHeader.is m (some t)

/-- The JOSE header, both halves. On the wire its members are snake_case
(`typ_rule`, `kid_written`, `kid_need`). -/
@[json_snake_case]
structure Header where
  /-- `typ` as written. -/
  typ : String
  /-- How the verifier reads it. -/
  typRule : TypRule
  /-- `alg` as written. -/
  alg : String
  /-- The `alg` values the verifier reads. -/
  algs : List String
  /-- Whether the issuer writes `kid`. -/
  kidWritten : Bool
  /-- Whether the verifier requires one (it selects the key; absent, every key
  of the set is tried — `Jose.verifyCompact`). -/
  kidNeed : Need
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- **A token format**: an id two releases agree on (`rfc9068-access-token`),
the header, and its parts. -/
structure Format where
  id : String
  header : Header
  parts : List Part
  deriving DecidableEq, Repr, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-- **A release's token surface**: the formats its code mints and reads. -/
structure Surface where
  formats : List Format
  deriving DecidableEq, Repr, Inhabited

def Surface.ids (s : Surface) : List String := s.formats.map (·.id)

/-- A token, as the model sees it: its header and, per part, the claims
present with the kinds of their values. -/
structure Token where
  typ : String
  alg : String
  kid : Bool
  parts : List (String × List (String × Kind))

def Token.part (t : Token) (p : String) : Option (List (String × Kind)) :=
  (t.parts.find? (·.1 == p)).map (·.2)

/-- **The writer of `f` may emit `t`.** -/
def Emits (f : Format) (t : Token) : Prop :=
  t.typ = f.header.typ ∧ t.alg = f.header.alg ∧ t.kid = f.header.kidWritten ∧
  ∀ p ∈ f.parts, ∃ cs, t.part p.name = some cs ∧ (cs.map (·.1)).Nodup ∧
    (∀ c ∈ cs, ∃ w ∈ p.writes, w.name = c.1 ∧ w.kind = c.2) ∧
    (∀ w ∈ p.writes, w.presence = .always → w.name ∈ cs.map (·.1))

/-- **The reader of `f` admits `t`**, the stored facts in `stale` having
possibly been rewritten since `t` was minted. -/
def Admits (f : Format) (stale : List String) (t : Token) : Prop :=
  f.header.typRule.ok t.typ = true ∧ t.alg ∈ f.header.algs ∧
  (f.header.kidNeed = .required → t.kid = true) ∧
  ∀ p ∈ f.parts, ∃ cs, t.part p.name = some cs ∧
    ∀ rd ∈ p.reads,
      (rd.need = .required → rd.name ∈ cs.map (·.1)) ∧
      ∀ k, (rd.name, k) ∈ cs → rd.kinds.any (·.admits k) = true ∧
        ∀ fact, rd.binding = .stored fact → fact ∉ stale

/-- **Every token `writer` mints, `reader` reads** — format by format, by id. -/
def Reads (writer reader : Surface) (stale : List String) : Prop :=
  ∀ w ∈ writer.formats, ∃ r ∈ reader.formats, r.id = w.id ∧ ∀ t, Emits w t → Admits r stale t

/-- **Forward**: the new verifier on the tokens the running release minted,
with the facts the deploy may rewrite stale. -/
def Forward (running new : Surface) (stale : List String) : Prop := Reads running new stale

/-- **Rollback**: the running verifier on what the new release minted. A
rollback rewrites no stored state (the running binary applies no step), so
nothing is stale. -/
def Rollback (running new : Surface) : Prop := Reads new running []

theorem rollback_is_forward_swapped (running new : Surface) :
    Rollback running new = Forward new running [] := rfl

/-! ## The checker -/

/-- One way a token minted by the writer is refused by the reader. -/
inductive Break where
  /-- The reader reads no format of this id: every such token is refused. -/
  | format (id : String)
  | typ (id written : String)
  | alg (id written : String)
  | kid (id : String)
  /-- The reader reads a part the writer does not write. -/
  | part (id part : String)
  /-- A required claim the writer does not always write. -/
  | missing (id part claim : String)
  /-- A kind the writer may write that the reader does not accept. -/
  | kind (id part claim : String) (written : Kind) (accepted : List Kind)
  /-- A claim the reader compares with stored state the deploy may have
  rewritten: tokens minted before carry a stale copy. -/
  | stale (id part claim fact : String)
  deriving DecidableEq, Repr, Inhabited

/-- Every break of one claim the reader declares. `ws` are the writer's
entries of that name. -/
def readBreaks (id part : String) (stale : List String) (ws : List Written) (rd : Read) : List Break :=
  (if rd.need = .required && !(ws.any (·.presence == .always)) then [.missing id part rd.name] else []) ++
  ws.filterMap (fun w => if rd.kinds.any (·.admits w.kind) then none
    else some (.kind id part rd.name w.kind rd.kinds)) ++
  (match rd.binding with
   | .stored fact => if !ws.isEmpty && stale.contains fact then [.stale id part rd.name fact] else []
   | _ => [])

/-- Every break of one part the reader reads. -/
def partBreaks (id : String) (stale : List String) (w : Format) (p : Part) : List Break :=
  match w.parts.find? (·.name == p.name) with
  | none => [.part id p.name]
  | some wp => p.reads.flatMap fun rd => readBreaks id p.name stale (wp.writes.filter (·.name == rd.name)) rd

/-- **Every way a token of `w` is refused by `r`**, with `stale` rewritten. -/
def breaksFormat (w r : Format) (stale : List String) : List Break :=
  (if r.header.typRule.ok w.header.typ then [] else [.typ w.id w.header.typ]) ++
  (if r.header.algs.contains w.header.alg then [] else [.alg w.id w.header.alg]) ++
  (if r.header.kidNeed = .required && !w.header.kidWritten then [.kid w.id] else []) ++
  r.parts.flatMap (partBreaks w.id stale w)

/-- **Every way a token `writer` mints is refused by `reader`.** -/
def breaks (writer reader : Surface) (stale : List String) : List Break :=
  writer.formats.flatMap fun w =>
    match reader.formats.find? (·.id == w.id) with
    | none => [.format w.id]
    | some r => breaksFormat w r stale

def forwardBreaks (running new : Surface) (stale : List String) : List Break := breaks running new stale
def rollbackBreaks (running new : Surface) : List Break := breaks new running []

/-! ## Soundness -/

theorem Token.part_eq {t : Token} {p : String} {cs : List (String × Kind)}
    (h : t.part p = some cs) : t.part p = some cs := h

theorem readBreaks_nil {id part : String} {stale : List String} {ws : List Written} {rd : Read}
    (h : readBreaks id part stale ws rd = []) :
    (rd.need = .required → ∃ w ∈ ws, w.presence = .always) ∧
    (∀ w ∈ ws, rd.kinds.any (·.admits w.kind) = true) ∧
    (∀ fact, rd.binding = .stored fact → ws ≠ [] → fact ∉ stale) := by
  unfold readBreaks at h
  rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    by_cases ha : ws.any (·.presence == .always) = true
    · obtain ⟨w, hw, hp⟩ := List.any_eq_true.mp ha
      exact ⟨w, hw, by simpa using hp⟩
    · simp [hr, ha] at h1
  · intro w hw
    by_cases hk : rd.kinds.any (·.admits w.kind) = true
    · exact hk
    · have : (Break.kind id part rd.name w.kind rd.kinds) ∈
          ws.filterMap (fun w => if rd.kinds.any (·.admits w.kind) then none
            else some (Break.kind id part rd.name w.kind rd.kinds)) :=
        List.mem_filterMap.mpr ⟨w, hw, by simp [hk]⟩
      rw [h2] at this; cases this
  · intro fact hb hne hs
    rw [hb] at h3
    simp only at h3
    have : (!ws.isEmpty && stale.contains fact) = true := by
      simp [hne, hs]
    rw [this] at h3
    cases h3

theorem partBreaks_nil {id : String} {stale : List String} {w : Format} {p : Part}
    (h : partBreaks id stale w p = []) :
    ∃ wp ∈ w.parts, wp.name = p.name ∧ ∀ rd ∈ p.reads,
      readBreaks id p.name stale (wp.writes.filter (·.name == rd.name)) rd = [] := by
  unfold partBreaks at h
  split at h
  · cases h
  · rename_i wp hf
    refine ⟨wp, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    intro rd hrd
    exact List.flatMap_eq_nil_iff.mp h rd hrd

/-- **Soundness, one format.** No break → every token the writer may emit,
the reader admits, with `stale` rewritten. -/
theorem breaksFormat_sound {w r : Format} {stale : List String} (h : breaksFormat w r stale = [])
    {t : Token} (ht : Emits w t) : Admits r stale t := by
  unfold breaksFormat at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨hty, hal⟩, hki⟩, hps⟩ := h
  obtain ⟨htyp, halg, hkid, hparts⟩ := ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htyp]; by_cases hc : r.header.typRule.ok w.header.typ = true
    · exact hc
    · simp [hc] at hty
  · rw [halg]; by_cases hc : w.header.alg ∈ r.header.algs
    · exact hc
    · simp [hc] at hal
  · intro hreq
    rw [hkid]
    by_cases hc : w.header.kidWritten = true
    · exact hc
    · simp [hreq, hc] at hki
  · intro p hp
    obtain ⟨wp, hwp, hname, hrds⟩ := partBreaks_nil (List.flatMap_eq_nil_iff.mp hps p hp)
    obtain ⟨cs, hcs, _hnd, hall, halways⟩ := hparts wp hwp
    refine ⟨cs, hname ▸ hcs, ?_⟩
    intro rd hrd
    obtain ⟨hreq, hkinds, hstale⟩ := readBreaks_nil (hrds rd hrd)
    refine ⟨?_, ?_⟩
    · intro hr
      obtain ⟨w', hw', hal'⟩ := hreq hr
      have hm := List.mem_filter.mp hw'
      have := halways w' hm.1 hal'
      simpa [beq_iff_eq.mp hm.2] using this
    · intro k hk
      obtain ⟨w', hw', hn, hkd⟩ := hall _ hk
      have hmem : w' ∈ wp.writes.filter (·.name == rd.name) := List.mem_filter.mpr ⟨hw', by simp [hn]⟩
      refine ⟨by simpa [hkd] using hkinds w' hmem, ?_⟩
      intro fact hb
      exact hstale fact hb (List.ne_nil_of_mem hmem)

/-- **Soundness.** No break → every token the writer's release mints is
admitted by the reader's release. -/
theorem breaks_sound {writer reader : Surface} {stale : List String}
    (h : breaks writer reader stale = []) : Reads writer reader stale := by
  intro w hw
  have hw' := List.flatMap_eq_nil_iff.mp h w hw
  revert hw'
  cases hf : reader.formats.find? (·.id == w.id) with
  | none => simp
  | some r =>
    intro he
    exact ⟨r, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf,
      fun _ ht => breaksFormat_sound he ht⟩

theorem forward_sound {running new : Surface} {stale : List String}
    (h : forwardBreaks running new stale = []) : Forward running new stale := breaks_sound h

theorem rollback_sound {running new : Surface} (h : rollbackBreaks running new = []) :
    Rollback running new := breaks_sound h

/-! ## Teeth: names are not compatibility

The plausible wrong checker is the one written first: **every claim the
reader requires is one the writer writes, by name**. It is refuted twice:
on a retyped claim, and on a scope-stripping migration, where nothing about
the format changed at all. -/

abbrev Checker := Format → Format → List String → Bool

/-- A `true` verdict means every token of the writer is admitted. -/
def Sound (chk : Checker) : Prop :=
  ∀ w r stale, chk w r stale = true → ∀ t, Emits w t → Admits r stale t

/-- The checker: no break. -/
def compatible : Checker := fun w r stale => (breaksFormat w r stale).isEmpty

theorem compatible_sound : Sound compatible := fun _ _ _ h _ ht =>
  breaksFormat_sound (List.isEmpty_iff.mp h) ht

/-- **The counter: claim names only.** Every part the reader reads is
written, and every claim it requires has a namesake the writer writes. -/
def sameNames : Checker := fun w r _ =>
  r.parts.all fun p => match w.parts.find? (·.name == p.name) with
    | none => false
    | some wp => p.reads.all fun rd => rd.need == .optional || wp.writes.any (·.name == rd.name)

/-- A one-claim access-token-like format: `at+jwt`, RS256, and the claim
`scope` written sometimes, read optionally, compared with `grant.scopes`. -/
def scopeFormat : Format where
  id := "t"
  header := { typ := "at+jwt", typRule := .mediaType "at+jwt", alg := "RS256", algs := ["RS256"],
              kidWritten := true, kidNeed := .optional }
  parts := [{ name := "claims"
              writes := [{ name := "scope", kind := .string, presence := .sometimes }]
              reads := [{ name := "scope", kinds := [.string], need := .optional, binding := .stored "grant.scopes" }] }]

/-- A token carrying `scope` — e.g. `"mcp offline_access"`, minted before #62. -/
def scopeToken : Token :=
  { typ := "at+jwt", alg := "RS256", kid := true, parts := [("claims", [("scope", .string)])] }

theorem scopeToken_emitted : Emits scopeFormat scopeToken := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro p hp
  simp only [scopeFormat, List.mem_singleton] at hp
  subst hp
  refine ⟨[("scope", .string)], rfl, by simp, ?_, ?_⟩
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  · intro w hw; simp only [List.mem_singleton] at hw; subst hw; simp

/-- **The scope-stripping migration, by names: compatible.** The same format on both sides. -/
theorem offline_access_names_compatible : sameNames scopeFormat scopeFormat ["grant.scopes"] = true := by
  decide

/-- **The scope-stripping migration, as it is: refused.** It rewrote `grant.scopes`, so a
token minted before it carries a copy the row no longer equals. -/
theorem offline_access_not_read : ¬ Admits scopeFormat ["grant.scopes"] scopeToken := by
  intro ⟨_, _, _, hp⟩
  obtain ⟨cs, hcs, hrd⟩ := hp _ (List.mem_singleton_self _)
  simp only [Token.part, scopeToken] at hcs
  have hcs' : cs = [("scope", .string)] := by
    simp at hcs; exact hcs.symm
  subst hcs'
  have := (hrd _ (List.mem_singleton_self _)).2 .string (List.mem_singleton_self _)
  exact this.2 "grant.scopes" rfl (List.mem_singleton_self _)

theorem sameNames_unsound : ¬ Sound sameNames := fun h =>
  offline_access_not_read (h _ _ _ offline_access_names_compatible _ scopeToken_emitted)

/-- **The spec**: soundness against the model, refuting "same claim names". -/
def compatibleSpec : Formality.Spec Checker where
  prop := Sound
  impl := compatible
  satisfies := compatible_sound
  counter := sameNames
  rejects := sameNames_unsound

/-- And the real checker names it. -/
theorem compatible_names_stale :
    breaksFormat scopeFormat scopeFormat ["grant.scopes"] = [.stale "t" "claims" "scope" "grant.scopes"] := by
  decide

/-- With nothing rewritten the same format reads its own tokens. -/
theorem scopeFormat_self : breaksFormat scopeFormat scopeFormat [] = [] := by decide

/-- The second refutation, the ordinary one: a claim kept its name and
changed its kind (`grant_id` written as a string, read as a natural). -/
def grantIdAs (k : Kind) : Format where
  id := "t"
  header := scopeFormat.header
  parts := [{ name := "claims"
              writes := [{ name := "grant_id", kind := k, presence := .always }]
              reads := [{ name := "grant_id", kinds := [.natural], need := .required, binding := .stored "grant.row" }] }]

theorem retyped_names_compatible : sameNames (grantIdAs .string) (grantIdAs .natural) [] = true := by decide

theorem retyped_breaks :
    breaksFormat (grantIdAs .string) (grantIdAs .natural) [] =
      [.kind "t" "claims" "grant_id" .string [.natural]] := by decide

/-! ## Words -/

def TypRule.describe : TypRule → String
  | .exact as => s!"exactly one of {as}"
  | .mediaType m => s!"the media type {m} (RFC 7515 §4.1.9)"

def Break.describe : Break → String
  | .format id => s!"{id}: the reader reads no such format; every such token is refused"
  | .typ id t => s!"{id}: typ `{t}` is refused by the reader"
  | .alg id a => s!"{id}: alg `{a}` is not one the reader verifies"
  | .kid id => s!"{id}: the reader requires a kid the writer does not write"
  | .part id p => s!"{id}: the reader reads `{p}`, which the writer does not write"
  | .missing id p c => s!"{id} {p}.{c}: required by the reader, not always written"
  | .kind id p c w ks => s!"{id} {p}.{c}: written as {w.name}, read as {ks.map Kind.name}"
  | .stale id p c f => s!"{id} {p}.{c}: the reader compares it with {f}, which this deploy may rewrite — \
      a token minted before carries a stale copy"

/-- Compatible changes worth a reviewer's eye (unverified): formats added,
and formats whose recorded halves changed. -/
def notes (before after : Surface) : List String :=
  (after.formats.filter (fun f => !before.ids.contains f.id)).map (s!"`{·.id}` added") ++
  before.formats.filterMap fun f =>
    match after.formats.find? (·.id == f.id) with
    | none => some s!"`{f.id}` removed"
    | some g => if f == g then none else some s!"`{f.id}` changed compatibly"

/-! ## The files

* **`token-surface.json`** — today's surface, GENERATED (`Gate.write`), a build
  output judged by its declaration's freshness test. What the deploy permit reads at a commit.
* **`token-surface.released.json`** — the ledger: released surfaces named by
  the deployed commit. Not generated.

## The ledger's rule — the forward half, at merge time

**Today's verifier reads every unretired release's tokens** (`problems`,
`problems_nil_reads`). A release leaves the protected set only by `retire`,
with the reason — for tokens, typically "every token it minted has expired".
The rollback half is judged at the deploy (`Dev.Permit`). -/

def formatTag : String := "formality-oauth-token-surface/1"

/-! ### On the wire

Each file is a derived formality-json codec over a wire structure, the model's
own types (`Format`, `Header`, `Part`, `Read`, `Written`, `Kind`, …) deriving
theirs, so **reading a file back is a theorem** (`Surface.ofJson_toJson`,
`Ledger.ofJson_toJson`) where it was a check the gate ran on today's surface
(`Surface.roundTrips`, deleted). The text is formality-rfc8259's pretty printer
(`JsonValue.pretty`, with its read-back law `parse_pretty`).

Were the files `Lean.Json` values, every executable that read or wrote one
would link libLean through this module.

**The files' layout.** The member NAMES and the format tag are stable
(`Binding` and `TypRule` keep their bare payloads and `media_type` by
hand-written codecs; `Header` is `@[json_snake_case]`), so a file any earlier
release recorded still reads — the deploy permit reads them at old commits.
Members are in declaration order (`Lean.Json` sorted them), in
formality-rfc8259's pretty layout. The generated files are regenerated by
their own executables; the ledgers are rewritten by the next `release` or
`retire`, and are never compared byte for byte. Two reader differences from
`Lean.Json`'s, both narrowing: a member named twice is refused (formality-json's
`json-unique-names`, where `Lean.Json` kept the last), and a `Binding`'s
`stored` or a `TypRule` must be a one-member object (`Lean.Json`'s reader took
the first matching key of any object). A release that is not retired has no
`retired` member, where `Lean.Json` wrote `null`; absence and `null` read
alike. -/

/-- `token-surface.json`, member for member. -/
structure SurfaceFile where
  format : String
  formats : List Format
deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- One release in the ledger. -/
structure ReleaseEntry where
  name : String
  formats : List Format
  retired : Option String := none
  how : Option String := none
deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- `token-surface.released.json`. -/
structure LedgerFile where
  format : String
  releases : List ReleaseEntry
deriving Json.Encode, Json.Decode, Json.LawfulCodec

/-- Any file's `format` alone: read when a file does not decode, so a file of
another format is named as one rather than reported by its first missing
member. -/
structure FormatOnly where
  format : String
deriving Json.Decode

def formatError (found : String) : String :=
  s!"unknown format `{found}` (this build reads `{formatTag}`)"

/-- Decode a file whose `format` member is `formatOf`; refuse any other format. -/
def decodeFile {T : Type} [Json.Decode T] (formatOf : T → String) (j : JsonValue) :
    Except String T :=
  match Json.decode (α := T) j with
  | .ok t => if formatOf t = formatTag then .ok t else .error (formatError (formatOf t))
  | .error e =>
    match Json.decode (α := FormatOnly) j with
    | .ok f => if f.format = formatTag then .error (toString e) else .error (formatError f.format)
    | .error _ => .error (toString e)

def Surface.toJson (s : Surface) : JsonValue :=
  Json.encode ({ format := formatTag, formats := s.formats } : SurfaceFile)

def Surface.ofJson (j : JsonValue) : Except String Surface := do
  let f ← decodeFile SurfaceFile.format j
  return ⟨f.formats⟩

/-- **A surface reads back as itself** — the derived codec's law. -/
theorem Surface.ofJson_toJson (s : Surface) : Surface.ofJson s.toJson = .ok s := by
  simp [Surface.ofJson, Surface.toJson, decodeFile, Json.LawfulCodec.decode_encode]
  rfl

structure Release where
  /-- The deployed commit. -/
  name : String
  surface : Surface
  retired : Option String := none
  /-- For an entry recorded after the fact (a release that predates the
  files): how its surface was established. `none`: recorded at the release. -/
  how : Option String := none
  deriving Inhabited

structure Ledger where
  releases : List Release
  deriving Inhabited

def Release.entry (r : Release) : ReleaseEntry :=
  { name := r.name, formats := r.surface.formats, retired := r.retired, how := r.how }

/-- A decoded entry, checked: a retirement names its reason, and a backfill
says how it was established. -/
def Release.ofEntry (e : ReleaseEntry) : Except String Release := do
  if let some w := e.retired then
    if w.trimAscii.isEmpty then throw s!"release `{e.name}` retired without a reason"
  if let some w := e.how then
    if w.trimAscii.isEmpty then throw s!"release `{e.name}`: an empty `how`"
  return { name := e.name, surface := ⟨e.formats⟩, retired := e.retired, how := e.how }

def Ledger.toJson (l : Ledger) : JsonValue :=
  Json.encode ({ format := formatTag, releases := l.releases.map Release.entry } : LedgerFile)

def Ledger.ofJson (j : JsonValue) : Except String Ledger := do
  let f ← decodeFile LedgerFile.format j
  return ⟨← f.releases.mapM Release.ofEntry⟩

/-- What `Ledger.ofJson` adds to the codec: every retirement names a reason,
and every backfill says how. -/
def Ledger.Valid (l : Ledger) : Prop :=
  ∀ r ∈ l.releases, (∀ w, r.retired = some w → w.trimAscii.isEmpty = false) ∧
    (∀ w, r.how = some w → w.trimAscii.isEmpty = false)

theorem Release.ofEntry_entry (r : Release)
    (hr : ∀ w, r.retired = some w → w.trimAscii.isEmpty = false)
    (hh : ∀ w, r.how = some w → w.trimAscii.isEmpty = false) :
    Release.ofEntry r.entry = .ok r := by
  obtain ⟨name, ⟨formats⟩, retired, how⟩ := r
  cases retired with
  | none =>
    cases how with
    | none => rfl
    | some w => simp [Release.ofEntry, Release.entry, hh w rfl]; rfl
  | some v =>
    cases how with
    | none => simp [Release.ofEntry, Release.entry, hr v rfl]; rfl
    | some w => simp [Release.ofEntry, Release.entry, hr v rfl, hh w rfl]; rfl

/-- **A valid ledger reads back as itself.** `release`, `retire` and
`backfill` read the ledger, then write it: what they write is what the next
reader — the gate, or the deploy permit at a later commit — gets. -/
theorem Ledger.ofJson_toJson (l : Ledger) (h : l.Valid) : Ledger.ofJson l.toJson = .ok l := by
  have hm : (l.releases.map Release.entry).mapM Release.ofEntry = .ok l.releases := by
    obtain ⟨releases⟩ := l
    simp only [Ledger.Valid] at h
    induction releases with
    | nil => rfl
    | cons r rs ih =>
      have h1 := Release.ofEntry_entry r (h r List.mem_cons_self).1 (h r List.mem_cons_self).2
      simp only [List.map_cons, List.mapM_cons, h1]
      rw [ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
      rfl
  simp only [Ledger.ofJson, Ledger.toJson, decodeFile, Json.LawfulCodec.decode_encode, ite_true,
    bind, Except.bind, hm]
  rfl

def ledgerPath (path : String) : String :=
  if path.endsWith ".json" then (path.dropEnd 5).toString ++ ".released.json" else path ++ ".released"

def Ledger.find? (l : Ledger) (commit : String) : Option Release := l.releases.find? (·.name == commit)

def Ledger.unretired (l : Ledger) : List Release := l.releases.filter (·.retired.isNone)

/-- Every unretired release whose tokens today's verifier refuses, with how. -/
def problems (l : Ledger) (now : Surface) : List (String × Break) :=
  l.unretired.flatMap fun r => (breaks r.surface now []).map (r.name, ·)

theorem problems_nil_reads {l : Ledger} {now : Surface} (h : problems l now = []) :
    ∀ r ∈ l.unretired, Reads r.surface now [] := by
  intro r hr
  exact breaks_sound (List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h r hr))

def describeProblem : String × Break → String
  | (rel, b) => s!"tokens of release {rel}: {b.describe}"

/-- A file's text: formality-rfc8259's pretty layout and a final newline. -/
def render (j : JsonValue) : String := j.pretty ++ "\n"

/-! ## The gate executable

In `Oauth.TokenSurface.Gate`: it reports through the suite harness, which only suites import. -/

end Oauth.TokenSurface
