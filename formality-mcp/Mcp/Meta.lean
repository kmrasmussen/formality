-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Derive -- shake: keep (`deriving Json.Encode, …` runs its handlers)
public import Mcp.JsonRpc
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- MCP's JSON is the stack's: formality-rfc8259's `JsonValue`, formality-json's
-- codecs. No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Meta` — `_meta`, capabilities, and the per-request protocol fields

2026-07-28 removed the `initialize` handshake. What used to be negotiated once
per connection now travels **on every request**, in `params._meta`:

| key | required |
|---|---|
| `io.modelcontextprotocol/protocolVersion` | yes |
| `io.modelcontextprotocol/clientCapabilities` | yes |
| `io.modelcontextprotocol/clientInfo` | no (SHOULD) |
| `io.modelcontextprotocol/logLevel` | no (deprecated) |

"A request missing any required field is malformed; the server MUST reject it
with JSON-RPC error code `-32602`." That rule is enforced in exactly one place,
`RequestMeta.decode`, and its consequence for the dispatcher is a theorem in
`Mcp.Theory`.

## Where the key strings live

These keys are spec-defined strings, and a string literal used as a lookup key
is a defect this project refuses. The compromise is the next best:
**one named definition per key**, in `MetaKey` below, and no other
occurrence anywhere in the package. A typo is then a typo in one place, visible
in review, rather than a silent `none` at one of N call sites.
-/

open Rfc8259 (JsonValue)
open Rfc8259.JsonValue (Bounded)

namespace Mcp

/-! ## The `_meta` key grammar (basic/index §`_meta`) -/

namespace MetaKey

/-- A prefix label: starts with a letter, ends with a letter or digit, interior
letters, digits or hyphens. -/
def labelOk (l : List Char) : Bool :=
  match l with
  | [] => false
  | c :: _ =>
    c.isAlpha && (l.getLast?.map Char.isAlphanum).getD false
      && l.all (fun c => c.isAlphanum || c == '-')

/-- The name segment: empty, or alphanumeric at both ends with `-`, `_`, `.`
and alphanumerics between. -/
def nameOk (n : List Char) : Bool :=
  match n with
  | [] => true
  | c :: _ =>
    c.isAlphanum && (n.getLast?.map Char.isAlphanum).getD false
      && n.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

/-- Split a key into `(prefix labels, name)`. A key with more than one `/` has
no valid reading and yields `none`. -/
def split (k : List Char) : Option (Option (List (List Char)) × List Char) :=
  match k.splitOn '/' with
  | [name] => some (none, name)
  | [pre, name] => some (some (pre.splitOn '.'), name)
  | _ => none

/-- Is `k` a well-formed `_meta` key? Over `List Char` so concrete keys can be
checked by `decide` (`String`'s own operations do not reduce in the kernel). -/
def validChars (k : List Char) : Bool :=
  match split k with
  | none => false
  | some (none, name) => nameOk name
  | some (some labels, name) => labels.all labelOk && nameOk name

def valid (k : String) : Bool := validChars k.toList

/-- "Any prefix where the second label is `modelcontextprotocol` or `mcp` is
reserved for MCP use." -/
def reservedChars (k : List Char) : Bool :=
  match split k with
  | some (some (_ :: second :: _), _) =>
      second == "modelcontextprotocol".toList || second == "mcp".toList
  | _ => false

def reserved (k : String) : Bool := reservedChars k.toList

/-! ### The grammar, as the specification states it

MCP 2026-07-28, basic/index §"General fields" › `_meta` › "Key name format":

> valid `_meta` key names have two segments: an optional **prefix**, and a
> **name**.
> **Prefix:** If specified, MUST be a series of labels separated by dots
> (`.`), followed by a slash (`/`). Labels MUST start with a letter and end
> with a letter or digit; interior characters can be letters, digits, or
> hyphens (`-`). …
> **Name:** Unless empty, MUST begin and end with an alphanumeric character
> (`[a-z0-9A-Z]`). MAY contain hyphens (`-`), underscores (`_`), dots (`.`),
> and alphanumerics in between.

`IsLabel`, `IsName` and `IsKey` transcribe those sentences clause by clause,
with no splitting or `Bool` in them; `validChars_iff` says the checker above
decides exactly that language (the protocol review's `ovw/meta-keys` row
listed this as its residue). `Char.isAlpha` and
`Char.isAlphanum` are ASCII-only in Lean core, which is the spec's
`[a-z0-9A-Z]`.

Two readings the text forces, both kept rather than tightened: the empty key
`""` is valid (no prefix, and the name may be empty), and so is
`com.example/` (a prefix with an empty name). -/

/-- `l` begins with a character satisfying `p`. -/
def StartsWith (p : Char → Bool) (l : List Char) : Prop := ∃ c t, l = c :: t ∧ p c = true

/-- `l` ends with a character satisfying `p`. -/
def EndsWith (p : Char → Bool) (l : List Char) : Prop := ∃ i c, l = i ++ [c] ∧ p c = true

/-- "Labels MUST start with a letter and end with a letter or digit; interior
characters can be letters, digits, or hyphens." -/
def IsLabel (l : List Char) : Prop :=
  StartsWith Char.isAlpha l ∧ EndsWith Char.isAlphanum l ∧
    ∀ c ∈ l, c.isAlphanum = true ∨ c = '-'

/-- "Unless empty, MUST begin and end with an alphanumeric character … MAY
contain hyphens, underscores, dots, and alphanumerics in between." -/
def IsName (n : List Char) : Prop :=
  n = [] ∨ (StartsWith Char.isAlphanum n ∧ EndsWith Char.isAlphanum n ∧
    ∀ c ∈ n, c.isAlphanum = true ∨ c = '-' ∨ c = '_' ∨ c = '.')

/-- A key: a name alone, or "a series of labels separated by dots (`.`),
followed by a slash (`/`)", then a name. -/
inductive IsKey : List Char → Prop
  | bare {name : List Char} : IsName name → IsKey name
  | prefixed {labels : List (List Char)} {name : List Char} :
      labels ≠ [] → (∀ l ∈ labels, IsLabel l) → IsName name →
      IsKey (['.'].intercalate labels ++ '/' :: name)

theorem startsWith_cons (p : Char → Bool) (c : Char) (t : List Char) :
    StartsWith p (c :: t) ↔ p c = true := by
  constructor
  · rintro ⟨c', t', h, hp⟩; cases h; exact hp
  · intro h; exact ⟨c, t, rfl, h⟩

theorem endsWith_iff (p : Char → Bool) (l : List Char) :
    EndsWith p l ↔ (l.getLast?.map p).getD false = true := by
  constructor
  · rintro ⟨i, c, rfl, hp⟩; simp [hp]
  · intro h
    cases hl : l.getLast? with
    | none => rw [hl] at h; cases h
    | some c =>
      rw [hl] at h
      obtain ⟨i, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      exact ⟨i, c, rfl, h⟩

theorem labelOk_iff (l : List Char) : labelOk l = true ↔ IsLabel l := by
  cases l with
  | nil =>
    simp only [labelOk, Bool.false_eq_true, false_iff]
    rintro ⟨⟨c, t, h, _⟩, _⟩; cases h
  | cons c t =>
    simp only [labelOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      IsLabel, startsWith_cons, endsWith_iff, and_assoc]

theorem nameOk_iff (n : List Char) : nameOk n = true ↔ IsName n := by
  cases n with
  | nil => simp [nameOk, IsName]
  | cons c t =>
    simp only [nameOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      IsName, startsWith_cons, endsWith_iff, reduceCtorEq, false_or, and_assoc, or_assoc]

/-- `Char.isAlphanum` never holds of `/` or `.`. -/
theorem slash_not_alphanum : Char.isAlphanum '/' = false := by decide
theorem dot_not_alphanum : Char.isAlphanum '.' = false := by decide

theorem IsName.no_slash {n : List Char} (h : IsName n) : '/' ∉ n := by
  rcases h with rfl | ⟨_, _, hall⟩
  · simp
  · intro hm
    rcases hall _ hm with h | h | h | h
    · rw [slash_not_alphanum] at h; cases h
    all_goals cases h

theorem IsLabel.no_sep {l : List Char} (h : IsLabel l) : '/' ∉ l ∧ '.' ∉ l := by
  obtain ⟨_, _, hall⟩ := h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases hall _ hm with h | h
    · rw [slash_not_alphanum] at h; cases h
    · cases h
  · rcases hall _ hm with h | h
    · rw [dot_not_alphanum] at h; cases h
    · cases h

/-- A character that is not the separator and is in none of the pieces is not
in their join. -/
theorem not_mem_intercalate {x sep : Char} (hx : x ≠ sep) :
    ∀ ls : List (List Char), (∀ l ∈ ls, x ∉ l) → x ∉ [sep].intercalate ls
  | [], _ => by simp
  | [l], h => by rw [List.intercalate_singleton]; exact h l (by simp)
  | l :: l' :: ls, h => by
    rw [List.intercalate_cons_cons]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨h l (by simp), hx⟩,
      not_mem_intercalate hx (l' :: ls) (fun m hm => h m (List.mem_cons_of_mem _ hm))⟩

/-- **The checker decides exactly the specification's grammar.** -/
theorem validChars_iff (k : List Char) : validChars k = true ↔ IsKey k := by
  constructor
  · intro h
    unfold validChars split at h
    -- `intercalate_splitOn`: the pieces put back together are `k`.
    have hk := List.intercalate_splitOn (xs := k) '/'
    rcases hp : k.splitOn '/' with _ | ⟨name, _ | ⟨name', _ | ⟨_, _⟩⟩⟩
    · exact absurd hp (List.splitOn_ne_nil _ _)
    · rw [hp] at h hk
      simp only [List.intercalate_singleton] at hk
      subst hk
      exact .bare ((nameOk_iff _).mp h)
    · rw [hp] at h hk
      simp only [List.intercalate_cons_cons, List.intercalate_singleton] at hk
      subst hk
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      have hpre := List.intercalate_splitOn (xs := name) '.'
      rw [show name ++ ['/'] ++ name' = ['.'].intercalate (name.splitOn '.') ++ '/' :: name' by
        rw [hpre]; simp]
      exact .prefixed (List.splitOn_ne_nil _ _) (fun l hl => (labelOk_iff l).mp (h.1 l hl))
        ((nameOk_iff _).mp h.2)
    · rw [hp] at h; cases h
  · intro h
    cases h with
    | bare hn =>
      unfold validChars split
      rw [List.splitOn_eq_singleton hn.no_slash]
      exact (nameOk_iff _).mpr hn
    | @prefixed labels name hne hl hn =>
      have hpre : '/' ∉ ['.'].intercalate labels :=
        not_mem_intercalate (by decide) labels (fun l h => (hl l h).no_sep.1)
      unfold validChars split
      rw [List.splitOn_append_cons_self_of_not_mem hpre, List.splitOn_eq_singleton hn.no_slash]
      simp only
      rw [List.splitOn_intercalate '.' (fun l h => (hl l h).no_sep.2) hne]
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun l h => (labelOk_iff l).mpr (hl l h), (nameOk_iff _).mpr hn⟩

/-- **A key with no prefix is never reserved.** -/
theorem reservedChars_bare {name : List Char} (hn : IsName name) : reservedChars name = false := by
  unfold reservedChars split
  rw [List.splitOn_eq_singleton hn.no_slash]

/-- **"Any prefix where the second label is `modelcontextprotocol` or `mcp` is
reserved"**, and no other: on a well-formed prefixed key, `reservedChars`
holds exactly when the second label is one of the two. -/
theorem reservedChars_prefixed {labels : List (List Char)} {name : List Char}
    (hne : labels ≠ []) (hl : ∀ l ∈ labels, IsLabel l) (hn : IsName name) :
    reservedChars (['.'].intercalate labels ++ '/' :: name) = true ↔
      ∃ first second rest, labels = first :: second :: rest ∧
        (second = "modelcontextprotocol".toList ∨ second = "mcp".toList) := by
  have hpre : '/' ∉ ['.'].intercalate labels :=
    not_mem_intercalate (by decide) labels (fun l h => (hl l h).no_sep.1)
  unfold reservedChars split
  rw [List.splitOn_append_cons_self_of_not_mem hpre, List.splitOn_eq_singleton hn.no_slash]
  simp only
  rw [List.splitOn_intercalate '.' (fun l h => (hl l h).no_sep.2) hne]
  match labels with
  | [] => exact absurd rfl hne
  | [a] => simp
  | a :: b :: r =>
    simp only [Bool.or_eq_true, beq_iff_eq, List.cons.injEq]
    constructor
    · intro h; exact ⟨a, b, r, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩; exact h

/-! ### The property has teeth

The plausible wrong checker reads a prefix label as a DNS host label: the spec
asks for reverse-DNS prefixes, and RFC 1123 §2.1 lets a host label begin with a
digit (`3com.com`). MCP's rule is stricter — "Labels MUST start with a
letter" — so the host-label reading admits keys like `1a/x` the grammar
refuses. `keyGrammarSpec` exhibits it and refutes it. -/

/-- A label as a DNS host label: alphanumeric at both ends. -/
def hostLabelOk (l : List Char) : Bool :=
  match l with
  | [] => false
  | c :: _ =>
    c.isAlphanum && (l.getLast?.map Char.isAlphanum).getD false
      && l.all (fun c => c.isAlphanum || c == '-')

/-- `validChars` with host labels. -/
def hostValidChars (k : List Char) : Bool :=
  match split k with
  | none => false
  | some (none, name) => nameOk name
  | some (some labels, name) => labels.all hostLabelOk && nameOk name

def keyGrammarSpec : Formality.Spec (List Char → Bool) where
  prop v := ∀ k, v k = true ↔ IsKey k
  impl := validChars
  satisfies := validChars_iff
  counter := hostValidChars
  rejects h := by
    -- `List.splitOn`'s body is not exposed to this module, so the split is
    -- computed by its lemmas, and only the label and name checks by `decide`.
    have hs : (['1', 'a', '/', 'x'] : List Char).splitOn '/' = [['1', 'a'], ['x']] := by
      rw [show (['1', 'a', '/', 'x'] : List Char) = ['1', 'a'] ++ '/' :: ['x'] from rfl,
        List.splitOn_append_cons_self_of_not_mem (by decide),
        List.splitOn_eq_singleton (by decide)]
    have hd : (['1', 'a'] : List Char).splitOn '.' = [['1', 'a']] :=
      List.splitOn_eq_singleton (by decide)
    have h1 : hostValidChars ['1', 'a', '/', 'x'] = true := by
      simp only [hostValidChars, split, hs, hd]; decide
    have h2 : validChars ['1', 'a', '/', 'x'] = false := by
      simp only [validChars, split, hs, hd]; decide
    have := (validChars_iff _).mpr ((h _).mp h1)
    rw [h2] at this
    cases this

/-! ### The keys this package reads or writes — each spelled exactly once. -/

def protocolVersion : String := "io.modelcontextprotocol/protocolVersion"
def clientCapabilities : String := "io.modelcontextprotocol/clientCapabilities"
def clientInfo : String := "io.modelcontextprotocol/clientInfo"
def logLevel : String := "io.modelcontextprotocol/logLevel"
def serverInfo : String := "io.modelcontextprotocol/serverInfo"
def subscriptionId : String := "io.modelcontextprotocol/subscriptionId"
def progressToken : String := "progressToken"

/-- The JSON object key under which `_meta` itself lives. -/
def field : String := "_meta"

/-- **The key a tool's published effects document lives under** in its
descriptor's `_meta` (Kasper K4, 2026-11-28): a single-label prefix
`formality`, provider-neutral, no vendor domain in core. Written only by
`Mcp.effectsMeta`; `Mcp.Theory.effects_key` states the two facts the spec
asks of a key a server mints (well-formed, not reserved). -/
def effects : String := "formality/effects"

end MetaKey

/-! ## Implementation (client/server identity) -/

/-- `Implementation` — `name` and `version` required, the rest optional.
Self-reported by the sender; the spec says it SHOULD NOT drive behaviour or
security decisions, and nothing in this package reads it for either. -/
structure Implementation where
  name : String
  version : String
  title : Option String
  description : Option String
  websiteUrl : Option String
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

/-! ## Client capabilities -/

/-- `elicitation: { form?: {}, url?: {} }`. Both sub-objects are free-form
settings objects on the wire, so they are kept as JSON. -/
structure ElicitationCapability where
  -- The budget is the one a request's `_meta` gives a capability member:
  -- message 512 → `params` 511 → `_meta` 510 → capability object 509 →
  -- `elicitation` 508 → its members 507.
  form : Option (Bounded 507)
  url : Option (Bounded 507)
  -- Not `deriving ApiType`: a bounded JSON field has no lawful codec.
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms, BEq

/-- `sampling: { context?: {}, tools?: {} }` — deprecated in 2026-07-28. -/
structure SamplingCapability where
  context : Option (Bounded 507)
  tools : Option (Bounded 507)
  -- Not `deriving ApiType`: a bounded JSON field has no lawful codec.
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms, BEq

/-- What the client declared for THIS request. Never cached, never inferred
from an earlier request: the dispatcher receives it per request and has no
other source (`Mcp.Theory` states the statelessness property and exhibits the
caching server it excludes). -/
structure ClientCapabilities where
  /-- A capability's free-form half is bounded, not a bare `JsonValue`: it is
  echoed by `-32021` (`data.requiredCapabilities`), and a value that cannot fit
  a message must not be able to be declared in one. 508 is exactly the level a
  parsed 512-level request allows a direct member here. -/
  experimental : Option (Bounded 508)
  roots : Option (Bounded 508)
  sampling : Option SamplingCapability
  elicitation : Option ElicitationCapability
  extensions : Option (Bounded 508)
  -- Not `deriving ApiType`: a bounded JSON field has no lawful codec.
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms, BEq

namespace ClientCapabilities

/-- The empty declaration: "an empty object means the client supports no
optional capabilities". -/
def none : ClientCapabilities :=
  { experimental := .none, roots := .none, sampling := .none
    elicitation := .none, extensions := .none }

/-- Form-mode elicitation. The spec: "an empty capabilities object is
equivalent to declaring support for `form` mode only" — so `{}` counts, and
`{url: {}}` alone does not. -/
def elicitForm (c : ClientCapabilities) : Bool :=
  match c.elicitation with
  | some { form := some _, .. } => true
  | some { form := .none, url := .none } => true
  | _ => false

def elicitUrl (c : ClientCapabilities) : Bool :=
  match c.elicitation with
  | some { url := some _, .. } => true
  | _ => false

def hasSampling (c : ClientCapabilities) : Bool := c.sampling.isSome
def hasRoots (c : ClientCapabilities) : Bool := c.roots.isSome

/-- A client that declares form-mode elicitation and nothing else. -/
def withElicitForm : ClientCapabilities :=
  { ClientCapabilities.none with
    elicitation := some { form := some (Bounded.obj []), url := .none } }

end ClientCapabilities

/-! ## Logging level (deprecated, but still a typed field)

The eight levels are the specification's table (the logging page's §Log Levels),
which is RFC 5424 §6.2.1's severity list in reverse: `debug`
least severe, `emergency` most. The order is a `severity` number so the one
comparison the feature needs — "at or above the requested level" — is a
comparison of `Nat`s, and `LoggingLevel.admits` is its only use. -/

inductive LoggingLevel where
  | debug | info | notice | warning | error | critical | alert | emergency
  deriving DecidableEq, Repr, Inhabited, Hashable

def LoggingLevel.wire : LoggingLevel → String
  | .debug => "debug" | .info => "info" | .notice => "notice"
  | .warning => "warning" | .error => "error" | .critical => "critical"
  | .alert => "alert" | .emergency => "emergency"

def LoggingLevel.all : List LoggingLevel :=
  [.debug, .info, .notice, .warning, .error, .critical, .alert, .emergency]

def LoggingLevel.parse (s : String) : Option LoggingLevel :=
  LoggingLevel.all.find? (·.wire == s)

/-- The severity order, the specification's table's order: `debug` 0 …
`emergency` 7 (RFC 5424 §6.2.1 numbers the same severities 7 … 0). -/
def LoggingLevel.severity : LoggingLevel → Nat
  | .debug => 0 | .info => 1 | .notice => 2 | .warning => 3
  | .error => 4 | .critical => 5 | .alert => 6 | .emergency => 7

/-- **Is a message at `msg` to be sent to a request that asked for
`requested`?** "at or above the requested level": a request for `error`
receives `error`, `critical`, `alert` and `emergency` — and not `warning`. -/
def LoggingLevel.admits (requested msg : LoggingLevel) : Bool :=
  requested.severity ≤ msg.severity

theorem LoggingLevel.admits_iff (requested msg : LoggingLevel) :
    requested.admits msg = true ↔ requested.severity ≤ msg.severity :=
  decide_eq_true_iff

theorem LoggingLevel.admits_refl (l : LoggingLevel) : l.admits l = true := by
  simp [LoggingLevel.admits]

/-- The filter is monotone in the message's severity: once a request admits a
level it admits every level above it. -/
theorem LoggingLevel.admits_mono {requested a b : LoggingLevel} (h : requested.admits a = true)
    (hab : a.severity ≤ b.severity) : requested.admits b = true := by
  rw [LoggingLevel.admits_iff] at h ⊢
  omega

/-- Every level's wire word parses back to it: the encoder the client sends
and the decoder the server reads agree. -/
theorem LoggingLevel.parse_wire (l : LoggingLevel) : LoggingLevel.parse l.wire = some l := by
  cases l <;> rfl

/-- An unrecognised level is not a level: the conversion is a bijection on the
eight names (`LoggingLevel.parse_wire`), so the server's `-32602` for any
other string is the specification's "not a recognized log level". -/
theorem LoggingLevel.parse_none {s : String} : LoggingLevel.parse s = none →
    ∀ l : LoggingLevel, l.wire ≠ s := by
  intro h l hl
  have := LoggingLevel.parse_wire l
  rw [hl, h] at this
  cases this

instance : Json.Encode LoggingLevel := ⟨fun l => .str l.wire⟩
instance : Json.EncodeDepth LoggingLevel 1 := ⟨fun l => by cases l <;> exact Nat.le_refl _⟩

instance : Json.Decode LoggingLevel where
  decode
    | .str s => match LoggingLevel.parse s with
      | some l => .ok l
      | none => .error (.here (.other s!"unknown log level {s}"))
    | v => Json.mismatch .string v

/-- The level table's own numbers, as the specification prints it. The first
theorem is the order `severity` gives (`debug` least) and the second the
filter's two edges; the build stops if either moves. -/
theorem LoggingLevel.severity_table :
    LoggingLevel.all.map LoggingLevel.severity = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

theorem LoggingLevel.admits_edges :
    LoggingLevel.error.admits .critical = true ∧
    LoggingLevel.error.admits .warning = false := by decide

/-! ## The per-request fields -/

/-- The `_meta` a request carries, decoded. Both required fields are plain
(non-`Option`) fields: a `RequestMeta` without a protocol version or without
capabilities does not exist, so neither does a dispatch that forgot to check. -/
structure RequestMeta where
  protocolVersion : String
  clientCapabilities : ClientCapabilities
  clientInfo : Option Implementation
  logLevel : Option LoggingLevel
  /-- The token a progress notification echoes. Bounded at `MetaValue` (509):
  `_meta` is 510 and the token is its member, so a request parsed at 512 can
  always carry one — and a notification built from it cannot outgrow a
  message (`Mcp.Server.progressNotification`). -/
  progressToken : Option (Bounded 509)

/-- Why `_meta` was refused. Every constructor maps to `-32602`; they are kept
apart so the error message names the actual problem. -/
inductive MetaError where
  | paramsNotObject
  | metaMissing
  | metaNotObject
  /-- `params`, or `_meta` (`inMeta`), names the member `name` twice:
  formality-json's `json-unique-names`, refused before any member is read. -/
  | repeated (inMeta : Bool) (name : String)
  | missing (key : String)
  | illTyped (key : String) (why : String)
  deriving Repr, DecidableEq

def MetaError.describe : MetaError → String
  | .paramsNotObject => "params must be an object carrying _meta"
  | .metaMissing => s!"missing required {MetaKey.field}"
  | .metaNotObject => s!"{MetaKey.field} must be an object"
  | .repeated inMeta k =>
      s!"{if inMeta then MetaKey.field else "params"} names the member {k} more than once"
  | .missing k => s!"missing required {MetaKey.field} key {k}"
  | .illTyped k why => s!"{MetaKey.field} key {k} is ill-typed: {why}"

/-- The members of an object whose names are pairwise distinct, or why not:
`notObject` when `v` is not an object, `repeated k` when it names `k` twice
(formality-json's `json-unique-names`: a reader that kept the first `k` and
one that kept the last would read two different requests). -/
def distinctMembers (notObject : MetaError) (repeated : String → MetaError) (v : JsonValue) :
    Except MetaError (List (String × JsonValue)) :=
  match v with
  | .obj ms =>
    match Parse.firstRepeated (Json.names ms) with
    | some k => .error (repeated k)
    | none => .ok ms
  | _ => .error notObject

/-- Look up a key among an object's members, distinguishing absent from present.

The single generic member accessor of the package's request side: every call
passes a `MetaKey.*` definition, never a literal, and is made only on members
`distinctMembers` returned, so the first member of a name is the only one. -/
def objField? (ms : List (String × JsonValue)) (k : String) : Option JsonValue :=
  Json.member? ms k

/-- Decode the per-request fields from a request's `params`.

`params` absent counts as `_meta` absent — every 2026-07-28 request must carry
it, so a request with no `params` at all is malformed, not "empty". A `params`
or `_meta` object naming a member twice is refused (`MetaError.repeated`), as
is a capability object doing so anywhere inside it (formality-json's
`Decode JsonValue`). -/
def RequestMeta.decode (params : Option JsonValue) : Except MetaError RequestMeta := do
  let some p := params | throw .metaMissing
  let ps ← distinctMembers .paramsNotObject (.repeated false) p
  let some m := objField? ps MetaKey.field | throw .metaMissing
  let mo ← distinctMembers .metaNotObject (.repeated true) m
  let some v := objField? mo MetaKey.protocolVersion
    | throw (.missing MetaKey.protocolVersion)
  let .str version := v
    | throw (.illTyped MetaKey.protocolVersion "expected a string")
  let some c := objField? mo MetaKey.clientCapabilities
    | throw (.missing MetaKey.clientCapabilities)
  let caps ← match Json.decode (α := ClientCapabilities) c with
    | .ok caps => pure caps
    | .error e => throw (.illTyped MetaKey.clientCapabilities (toString e))
  let info ← match objField? mo MetaKey.clientInfo with
    | none => pure none
    | some j => match Json.decode (α := Implementation) j with
      | .ok i => pure (some i)
      | .error e => throw (.illTyped MetaKey.clientInfo (toString e))
  let level ← match objField? mo MetaKey.logLevel with
    | none => pure none
    | some (.str s) => match LoggingLevel.parse s with
      | some l => pure (some l)
      | none => throw (.illTyped MetaKey.logLevel s!"unknown level {s}")
    | some _ => throw (.illTyped MetaKey.logLevel "expected a string")
  let token ← match objField? mo MetaKey.progressToken with
    | none => pure none
    | some j => match Json.decode (α := Bounded 509) j with
      -- A token deeper than 509 cannot be echoed inside a message: refusing
      -- it here is the fail-closed answer to the echo-amplification question
      -- (a parsed 512-level request can never carry one this deep, so the
      -- refusal is unreachable for a message this package parses).
      | .ok b => pure (some b)
      | .error e => throw (.illTyped MetaKey.progressToken (toString e))
  return { protocolVersion := version, clientCapabilities := caps
           clientInfo := info, logLevel := level
           progressToken := token }

/-- Encode for sending. Used by the client; the encoder is the only producer of
these keys on the client side, so a client request cannot leave them out. The
keys are distinct `MetaKey`s, so the object names no member twice. -/
def RequestMeta.toJson (m : RequestMeta) : JsonValue :=
  .obj <|
    [(MetaKey.protocolVersion, .str m.protocolVersion),
     (MetaKey.clientCapabilities, Json.encode m.clientCapabilities)]
    ++ (match m.clientInfo with
        | some i => [(MetaKey.clientInfo, Json.encode i)] | none => [])
    ++ (match m.logLevel with
        | some l => [(MetaKey.logLevel, .str l.wire)] | none => [])
    ++ (match m.progressToken with
        | some t => [(MetaKey.progressToken, t.val)] | none => [])

end Mcp
