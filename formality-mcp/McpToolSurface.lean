-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server
public import ApiCompat.Compatible
public import ApiCompat.Wire
-- `JsonValue.pretty`, what the files are written with (was `Ndugueo.jsonPretty`).
public import Rfc8259.Pretty
public import Spec

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpToolSurface` — an MCP server's tools, as a surface two releases share

Slice S4 of the hot-upgrade work: the deploy permit's `mcp-tools` channel.
2026-11-10.

## Why this is a channel between releases

An MCP client learns a server's tools from `tools/list` and CACHES the answer:
Claude Code for its session, claude.ai's connector between refreshes, any
client built on the TypeScript SDK together with a compiled validator for
every `outputSchema`. Every tool sits behind one `POST /mcp`, so nothing in
the HTTP surface (`Ndugueo.Api`) sees a tool's arguments: a removed argument,
a retyped one, a tool that is gone are all invisible there, and each breaks
every client still holding the list it cached — silently, until the call.

So the tool list is a message channel between server releases, in both
directions:

| direction | the client cached | it now talks to | the question |
|---|---|---|---|
| forward | the RUNNING release's list | the NEW server | does the new server still serve what the old list taught? |
| rollback | the NEW release's list | the RUNNING (older) server, after a rollback | does the old server serve what clients learned from the new one? |

**Both are one relation, `Serves cached served`**, with the surfaces in
different seats: `forward running new = Serves running new`, `rollback
running new = Serves new running` (`rollback_is_forward_swapped`, `rfl`).

## What `Serves` says, in JSON-Schema terms

For every tool of the cached list there is a tool of the served list with the
same name, and

* **arguments** — every argument object the cached `inputSchema` admits is
  admitted by the served server, which validates against its own
  `inputSchema` (closed world: an argument it does not declare is refused,
  "Unknown property") and then decodes (`Mcp.Tool.decodeArgs`). That is
  exactly the model's `Reader.server`. So: no tool removed, no required
  argument added, no argument removed (the closed-world validator refuses the
  cached client's value) or retyped, no enumeration narrowed, no integer
  range narrowed.
* **results** — when the cached tool declared an `outputSchema`, the served
  tool still returns `structuredContent`, and everything it may EMIT (its
  closed schema, which its dispatcher validates against before sending) is
  admitted by the `outputSchema` the client CACHED, as that release PUBLISHED
  it. The reader is a client that validates (MCP 2026-07-28: "Clients SHOULD
  validate structured results against this schema"; the TypeScript SDK's
  client does). A release publishes its result schemas
  OPEN (`Entry.results = .open`), so **an added result field is compatible
  both ways** — an optional one; a newly REQUIRED one still breaks the
  rollback, because the old server does not send it. A release recorded
  before that rule published them closed (`.closed`), and its clients still refuse
  an added field until that release is retired. A new enumeration case and a
  widened integer range break in every era. A cached tool without an
  `outputSchema` validates nothing, and the served tool may add one.
* **trust** — the served tool may do nothing its cached annotations said it
  would not (`Trusts`): a tool a client cached as `readOnlyHint: true`, and
  may therefore auto-approve, does not now write. See "Annotations" below.

`Accept` (`ApiCompat.Shape`, formality-api-compat) is the meaning of "admits";
it is the same model Ndugueo's HTTP-surface gate is proved against.

## Annotations: a trust channel, judged one way

MCP `ToolAnnotations` are hints a client uses to decide what to ask the user
before calling: a tool cached as read-only may be auto-approved. A release
whose tool now promises less than the list a client cached is therefore a
**trust widening**, invisible to every acceptance relation: the call is
admitted and the result validates, and the user was never asked. So the
surface records each tool's annotations as published (`Hints`) and reads
them, with the spec's defaults, as four permissions (`Permission`):

| permission | the tool may… | granted when (spec default in brackets) |
|---|---|---|
| `modifies` | modify its environment | `readOnlyHint` is not `true` [false] |
| `destroys` | perform destructive updates | it modifies, and `destructiveHint` is not `false` [true] |
| `repeats` | have an additional effect when called again with the same arguments | it modifies, and `idempotentHint` is not `true` [false] |
| `reachesOut` | interact with an open world of external entities | `openWorldHint` is not `false` [true] |

`Trusts cached served`: every permission the served tool has, the cached one
had. A widening is a `Break`, so the ledger's rule refuses it at merge until
every release whose clients cached the narrower promise is retired, with the
reason no client still holds its list. A narrowing is forward-compatible and
one-way, judged at the deploy like an added tool. A list whose annotations
were not recorded (a `formality-mcp-tool-surface/1` file) is read as
promising nothing when cached and permitting everything when served — the
reading under which no unknown can hide a widening.

## What is decidable, and what this proves

* **`breaks_sound`**: `breaks cached served = []` → `Serves cached served`.
  The list IS the checker; an empty list is a proof, over every JSON value.
* **Sound, not complete.** A non-empty list may be conservative (the model's
  `problems` refuses a field an open-world source does not declare even when
  the target would take anything; fuel exhaustion is a refusal). Conservative
  is the direction a gate and a permit want: a false alarm costs a human a
  look, a false pass costs every client.
* **The decidable fragment is `Shape`**: what `deriving ApiType` emits —
  objects (closed, open-world, constructor tags), arrays, strings and
  enumerations, bounded integers, numbers, booleans, null, `oneOf`.
  `ApiCompat.ofSchema` translates exactly that and refuses the rest.
* **Outside it** — a recursive type (`$ref`), a tuple (`prefixItems`), a
  bounded float — the schema is recorded `unmodelled`, with its published
  JSON, and compared by EQUALITY: unchanged passes, any change is refused as
  unverifiable. That an unchanged published schema is validated the same way
  is an assumption about validators (a function of the schema text), not a
  theorem; `Carries` states it as the equality it is.

## The honest wall

* **Acceptance, not meaning.** `Serves` says the call is not refused and the
  result is not rejected. A tool whose arguments keep their types and change
  their meaning, or whose description now tells the model something else, is
  "compatible" here. Descriptions and titles are not recorded.
* **Annotations are claims, not proofs.** `Trusts` refuses a release whose
  annotations promise LESS than a cached list did; it cannot know whether the
  tool keeps the promise. Tying `readOnlyHint` to a proof that the tool's
  effect program cannot write is a design, not built here: `Authz.App` has no
  safety classification of its kinds, and a plain `Mcp.Tool`'s handler is an
  arbitrary monadic action.
* **That the server emits what its `outputSchema` says** is the dispatcher's
  runtime gate (`Mcp.Server`: output failing the schema is an internal error,
  never sent), and that `validateJson` agrees with `Accept` is Ndugueo's
  differential suite (`apitest`). Neither is a theorem here.
* **Whether a client honours `listCache`.** The server's cache hint bounds how
  long a CONFORMING client keeps a list; nothing bounds a client that ignores
  it, so the relation assumes the cached list lives forever.
* **A recorded surface is true of the code that wrote it** (the gate's
  freshness check at that commit). A ledger entry recorded after the fact is
  a claim, and the application records how it was established.
-/

open ApiCompat
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

namespace Mcp.ToolSurface

/-! ## The surface -/

/-- **Who reads a tool's arguments**: the server — `validateJson` against the
tool's own `inputSchema` (closed world), then the derived decoder
(`Mcp.Tool.decodeArgs`). The model's `Reader.server` is that reader exactly. -/
def argumentReader : Reader := .server

/-- **Who reads a tool's `structuredContent`**: a client that validates it
against the `outputSchema` it cached (the spec's SHOULD; the TypeScript SDK
does). A validator refuses an undeclared key of a closed object exactly as
the server's validator does, so it is `Reader.server`'s acceptance — NOT
the model's `Reader.client`, which models a bare derived decoder that ignores
extra keys. Choosing `.client` here would call an added result field
compatible; for a validating client it is not. -/
def resultReader : Reader := .server

/-- **How a release published its result schemas.** -/
inductive ResultSchemas where
  /-- Before result schemas were published open: every result object
  `additionalProperties: false`, so a validating client refuses any key the
  release did not declare. -/
  | closed
  /-- Since: no result object refuses an undeclared key
  (`ApiCompat.Direction.publish .response`). -/
  | «open»
  deriving DecidableEq, Repr, Inhabited

/-- A tool's `ToolAnnotations`, as published: each hint `none` when absent. -/
structure Hints where
  readOnly : Option Bool := none
  destructive : Option Bool := none
  idempotent : Option Bool := none
  openWorld : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- The hints a tool publishes (`title` is a display name, not a hint). -/
def Hints.ofAnnotations : Option ToolAnnotations → Hints
  | none => {}
  | some a => { readOnly := a.readOnlyHint, destructive := a.destructiveHint
                idempotent := a.idempotentHint, openWorld := a.openWorldHint }

/-- What a client may take a tool to do, from its annotations (the table in
the module docstring). -/
inductive Permission where
  | modifies
  | destroys
  | repeats
  | reachesOut
  deriving DecidableEq, Repr

def Permission.all : List Permission := [.modifies, .destroys, .repeats, .reachesOut]

theorem Permission.mem_all (p : Permission) : p ∈ Permission.all := by cases p <;> decide

/-- **What the annotations permit**, with the spec's defaults (MCP 2026-07-28
`ToolAnnotations`: `readOnlyHint` false, `destructiveHint` true,
`idempotentHint` false, `openWorldHint` true; the middle two "meaningful only
when readOnlyHint == false" — a tool that does not modify its environment
destroys nothing and is idempotent). -/
def Hints.permits (h : Hints) : Permission → Bool
  | .modifies => !(h.readOnly.getD false)
  | .destroys => !(h.readOnly.getD false) && h.destructive.getD true
  | .repeats => !(h.readOnly.getD false) && !(h.idempotent.getD false)
  | .reachesOut => h.openWorld.getD true

/-- **A tool with no annotations permits everything** — the spec's defaults
are the permissive ones, so an absent hint never reads as a promise. -/
theorem unannotated_permits_all : ∀ p, ({} : Hints).permits p = true := by
  intro p; cases p <;> rfl

/-- **`readOnlyHint: true` alone permits only reaching out** — it rules out
modifying, destroying and repeating, whatever the other two hints say. -/
theorem readOnly_permits (h : Hints) (hr : h.readOnly = some true) :
    h.permits .modifies = false ∧ h.permits .destroys = false ∧ h.permits .repeats = false := by
  simp [Hints.permits, hr]

/-- What a CACHED list promised: unrecorded annotations promise nothing. -/
def permitsCached : Option Hints → Permission → Bool
  | some h, p => h.permits p
  | none, _ => false

/-- What a SERVED tool may do: unrecorded annotations permit everything. -/
def permitsServed : Option Hints → Permission → Bool
  | some h, p => h.permits p
  | none, _ => true

/-- One tool, as a client learns it from `tools/list`: its name, its
arguments' shape, its result's shape when it declares structured output, how
that result's schema was published, and its annotations. -/
structure Entry where
  name : String
  input : Wire
  /-- `none`: unstructured (content blocks only, no `outputSchema`). The shape
  the server EMITS — the closed schema its dispatcher validates against. -/
  output : Option Wire
  /-- How the release published `output` to clients. The default is the
  conservative reading: a closed schema refuses more, so judging a cached
  entry as closed can only add breaks. -/
  results : ResultSchemas := .closed
  /-- The annotations, as published; `none` when they were not recorded
  (a `formality-mcp-tool-surface/1` file). `some {}` is a tool with none. -/
  hints : Option Hints := some {}
  /-- The footprint the tool's listing published under
  `_meta["formality/effects"]` — its kinds by published name (`Effects.Doc`'s
  `footprint`) — or `none` when it published no effects document. A client
  that read one may approve a call by it, as by a hint: see `FootprintTrusts`. -/
  effects : Option (List String) := none
  deriving Inhabited

/-- **What a client that cached this entry validates results against**: the
emitted shape as the release published it. -/
def Entry.publishedOutput (e : Entry) : Option Wire :=
  e.output.map fun w => match e.results with
    | .closed => w
    | .open => w.opened

/-- **An MCP server's tool surface**: its tools, sorted by name. -/
structure Surface where
  tools : List Entry
  deriving Inhabited

/-- The result shape a declaration publishes. -/
def outputWire : Returns → Option Wire
  | .content => none
  | .structured Out api => some (Wire.ofSchema (@Json.Schema.schemaOf Out api.toHasSchema))
  | .structuredDepth Out api _ _ _ _ => some (Wire.ofSchema (@Json.Schema.schemaOf Out api.toHasSchema))

/-- **One tool's entry, from the tool itself**: its arguments are THE input
schema (`Mcp.Tool.inputSchema`, the one `tools/list` publishes and
`decodeArgs` validates against — `Mcp.advertised_eq_validated`). -/
def Entry.ofTool {m : Type → Type u} (t : Tool m) : Entry :=
  { name := t.name.val, input := Wire.ofSchema t.inputSchema, output := outputWire t.returns
    results := .open, hints := some (Hints.ofAnnotations t.annotations)
    effects := t.effects.map (·.doc.footprint) }

/-- The result shape is the `outputSchema` the dispatcher validates against,
translated (published opened: `Mcp.descriptor_directions`). -/
theorem Entry.ofTool_output {m : Type → Type u} (t : Tool m) :
    (Entry.ofTool t).output = t.outputSchema?.map Wire.ofSchema := by
  -- `show` first: the entry's `effects` mentions `t.effects`, whose type is
  -- indexed by `t.returns`, so `cases t.returns` cannot generalize past it.
  show outputWire t.returns = _
  unfold Tool.outputSchema?
  cases t.returns <;> rfl

def Entry.le (a b : Entry) : Bool := decide (a.name ≤ b.name)

/-- A surface from entries, sorted by name. -/
def Surface.ofEntries (es : List Entry) : Surface := ⟨es.mergeSort Entry.le⟩

/-- **The surface of a tool list** — the list a server dispatches from. -/
def Surface.ofTools {m : Type → Type u} (ts : List (Tool m)) : Surface :=
  .ofEntries (ts.map Entry.ofTool)

/-- **…and of a `ToolSet`**: exactly what its `tools/list` lists. -/
def Surface.ofToolSet {m : Type → Type u} (ts : ToolSet m) : Surface := .ofTools ts.tools

/-- **Every entry is a dispatched tool's, and every dispatched tool has its
entry** — the surface is the dispatcher's list, reordered. -/
theorem mem_ofTools {m : Type → Type u} (ts : List (Tool m)) (e : Entry) :
    e ∈ (Surface.ofTools ts).tools ↔ ∃ t ∈ ts, Entry.ofTool t = e := by
  simp [Surface.ofTools, Surface.ofEntries, List.mem_mergeSort]

def Surface.names (s : Surface) : List String := s.tools.map (·.name)

/-! ## The relation -/

/-- **`r`, reading as `tgt`, admits everything a writer of `src` sends.** For
shapes in the model, over every JSON value. For a schema outside it, the
published schemas are equal — an assumption that a validator is a function of
the schema, not a theorem about acceptance. -/
def Carries (r : Reader) : Wire → Wire → Prop
  | .shape a, .shape b => ∀ v, Emits a v → Accept r b v
  | .unmodelled _ p, .unmodelled _ q => p = q
  | _, _ => False

/-- A cached result shape (as PUBLISHED) is honoured by a served one (as
EMITTED). -/
def ResultHonoured : Option Wire → Option Wire → Prop
  /- The cached tool declared no `outputSchema`: the client validates nothing. -/
  | none, _ => True
  /- It did, and the served tool returns no `structuredContent`. -/
  | some _, none => False
  /- What the served server returns, the cached schema admits. -/
  | some cached, some served => Carries resultReader served cached

/-- **The served tool may do nothing the cached annotations ruled out.** -/
def Trusts (cached served : Option Hints) : Prop :=
  ∀ p, permitsServed served p = true → permitsCached cached p = true

/-- **The served tool's published footprint is within the cached one.** A
client that cached a footprint may have approved calls by it ("this tool only
reads notes"); a served tool that may now perform a kind the cached document
did not list is a trust widening, like a hint's. A cached tool that published
no document promised nothing by it; a served tool that stops publishing one
(the cached did) has withdrawn the promise, which a client cannot tell from a
widening, so it is one. -/
def FootprintTrusts : Option (List String) → Option (List String) → Prop
  | none, _ => True
  | some _, none => False
  | some cached, some served => ∀ k ∈ served, k ∈ cached

/-- **A client that cached `c` is served by `s`**: same name, its arguments
admitted, its results valid against what it cached, and no trust widened —
neither by its annotations nor by its published footprint. -/
def EntryServes (c s : Entry) : Prop :=
  s.name = c.name ∧ Carries argumentReader c.input s.input ∧
    ResultHonoured c.publishedOutput s.output ∧ Trusts c.hints s.hints ∧
    FootprintTrusts c.effects s.effects

/-- **A client that cached `cached`'s list works against a server serving
`served`**: every tool it knows is there, takes what it learned to send,
returns what it learned to accept, and does nothing its annotations said it
would not. -/
def Serves (cached served : Surface) : Prop :=
  ∀ c ∈ cached.tools, ∃ s ∈ served.tools, EntryServes c s

/-- **Forward**: clients holding the running release's list, against the new server. -/
def Forward (running new : Surface) : Prop := Serves running new

/-- **Rollback**: clients holding the new release's list, against the running
(older) server once the host has gone back to it. -/
def Rollback (running new : Surface) : Prop := Serves new running

/-- The two directions are one relation with the seats swapped. -/
theorem rollback_is_forward_swapped (running new : Surface) :
    Rollback running new = Forward new running := rfl

/-! ## The checker: every way a cached client may fail -/

/-- Which half of a call. -/
inductive Part where
  | arguments
  | result
  deriving DecidableEq, Repr

def Part.root : Part → String
  | .arguments => "arguments"
  | .result => "structuredContent"

/-- One way a client holding a cached list fails against a served one. -/
inductive Break where
  /-- The cached tool is not served: the call is refused (`-32602`). -/
  | removed (tool : String)
  /-- A shape breach (`ApiCompat.Problem`), in the arguments (cached →
  served) or the result (served → cached). -/
  | shape (tool : String) (part : Part) (p : Problem)
  /-- A schema outside the model that is not unchanged. -/
  | unmodelled (tool : String) (part : Part) (why : String)
  /-- The cached tool declared an `outputSchema`; the served one returns no
  `structuredContent`, which a validating client refuses. -/
  | resultDropped (tool : String)
  /-- The served tool may do what the cached annotations ruled out (or, when
  `recorded` is false, the cached annotations are unknown and the served
  tool's permit it). -/
  | widened (tool : String) (p : Permission) (recorded : Bool)
  /-- The served tool's published footprint lists a kind the cached one did
  not: it may now do something a client approved it on the promise it would
  not. -/
  | footprintWidened (tool : String) (kind : String)
  /-- The cached tool published an effects document; the served one publishes
  none. -/
  | effectsDropped (tool : String)
  deriving Repr

/-- Every permission the served tool has and the cached one lacked. -/
def hintBreaks (tool : String) (cached served : Option Hints) : List Break :=
  Permission.all.filterMap fun p =>
    if permitsServed served p && !permitsCached cached p then some (.widened tool p cached.isSome)
    else none

/-- Every kind the served footprint lists and the cached one did not. -/
def footprintBreaks (tool : String) : Option (List String) → Option (List String) → List Break
  | none, _ => []
  | some _, none => [.effectsDropped tool]
  | some cached, some served =>
    (served.filter fun k => !cached.contains k).map (.footprintWidened tool ·)

/-- Problems of a wire pair. `src` is what is sent, `tgt` the reader's shape. -/
def wireBreaks (tool : String) (part : Part) (r : Reader) : Wire → Wire → List Break
  | .shape a, .shape b => (problemsFor r a b).map (.shape tool part ·)
  | .unmodelled _ p, .unmodelled why q =>
    if p == q then [] else [.unmodelled tool part s!"changed, and outside the model ({why})"]
  | .shape _, .unmodelled why _ => [.unmodelled tool part s!"now outside the model ({why})"]
  | .unmodelled why _, .shape _ => [.unmodelled tool part s!"was outside the model ({why})"]

/-- Problems of one cached tool against its served namesake. -/
def entryBreaks (c s : Entry) : List Break :=
  wireBreaks c.name .arguments argumentReader c.input s.input ++
  (match c.publishedOutput, s.output with
   | none, _ => []
   | some _, none => [.resultDropped c.name]
   | some co, some so => wireBreaks c.name .result resultReader so co) ++
  hintBreaks c.name c.hints s.hints ++
  footprintBreaks c.name c.effects s.effects

/-- **Every way a client that cached `cached` may fail against `served`.** -/
def breaks (cached served : Surface) : List Break :=
  cached.tools.flatMap fun c =>
    match served.tools.find? (·.name == c.name) with
    | none => [.removed c.name]
    | some s => entryBreaks c s

/-- The forward findings of a deploy. -/
def forwardBreaks (running new : Surface) : List Break := breaks running new

/-- The rollback findings of a deploy. -/
def rollbackBreaks (running new : Surface) : List Break := breaks new running

/-! ## Soundness -/

theorem wireBreaks_nil {tool : String} {part : Part} {r : Reader} :
    ∀ {a b : Wire}, wireBreaks tool part r a b = [] → Carries r a b
  | .shape a, .shape b, h => by
    simp only [wireBreaks, List.map_eq_nil_iff] at h
    exact fun v hv => problems_sound _ r a b v h hv
  | .unmodelled _ p, .unmodelled _ q, h => by
    simp only [wireBreaks] at h
    split at h
    · rename_i he; exact beq_iff_eq.mp he
    · cases h
  | .shape _, .unmodelled _ _, h => by simp [wireBreaks] at h
  | .unmodelled _ _, .shape _, h => by simp [wireBreaks] at h

theorem hintBreaks_nil {tool : String} {c s : Option Hints} (h : hintBreaks tool c s = []) :
    Trusts c s := by
  intro p hp
  have hm := Permission.mem_all p
  unfold hintBreaks at h
  rw [List.filterMap_eq_nil_iff] at h
  have := h p hm
  revert this
  cases hc : permitsCached c p <;> simp [hp]

theorem footprintBreaks_nil {tool : String} :
    ∀ {c s : Option (List String)}, footprintBreaks tool c s = [] → FootprintTrusts c s
  | none, _, _ => trivial
  | some _, none, h => by simp [footprintBreaks] at h
  | some cached, some served, h => by
    intro k hk
    simp only [footprintBreaks, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    have := h k hk
    simpa using this

theorem entryBreaks_nil {c s : Entry} (hn : s.name = c.name) (h : entryBreaks c s = []) :
    EntryServes c s := by
  unfold entryBreaks at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨ha, hr⟩, hh⟩, hf⟩ := h
  refine ⟨hn, wireBreaks_nil ha, ?_, hintBreaks_nil hh, footprintBreaks_nil hf⟩
  revert hr
  cases c.publishedOutput <;> cases s.output <;> simp [ResultHonoured]
  exact wireBreaks_nil

/-- **Soundness.** No break → every client holding the cached list is served:
every tool it knows exists, takes every argument object it was taught to
send, returns only what it was taught to accept, and may do nothing its
cached annotations ruled out. -/
theorem breaks_sound {cached served : Surface} (h : breaks cached served = []) :
    Serves cached served := by
  intro c hc
  have hc' := List.flatMap_eq_nil_iff.mp h c hc
  revert hc'
  cases hf : served.tools.find? (·.name == c.name) with
  | none => simp
  | some s =>
    intro he
    have hs := List.mem_of_find?_eq_some hf
    have hn := List.find?_some hf
    exact ⟨s, hs, entryBreaks_nil (beq_iff_eq.mp hn) he⟩

theorem forward_sound {running new : Surface} (h : forwardBreaks running new = []) :
    Forward running new := breaks_sound h

theorem rollback_sound {running new : Surface} (h : rollbackBreaks running new = []) :
    Rollback running new := breaks_sound h

/-! ## Teeth

A tool-surface checker maps a cached and a served surface to a verdict. The
property is soundness against `Serves`; the plausible wrong checker is the
one an ops script writes first — **"every tool name is still listed"**. It
calls a retyped argument compatible. -/

abbrev Checker := Surface → Surface → Bool

/-- A `true` verdict means every cached client is served. -/
def Sound (chk : Checker) : Prop := ∀ c s, chk c s = true → Serves c s

/-- The checker: no break. -/
def compatible : Checker := fun c s => (breaks c s).isEmpty

theorem compatible_sound : Sound compatible := fun _ _ h => breaks_sound (List.isEmpty_iff.mp h)

/-- **The counter: same tool names.** Every cached tool is still listed. -/
def sameNames : Checker := fun c s => c.tools.all fun t => s.names.contains t.name

/-- A tool `count` taking `{"n": <integer>}`, as an `Int` and then a `Nat`
(the model's `Teeth.countObj`): the argument kept its name and changed its type. -/
def countTool (lo : Option Int) : Surface :=
  ⟨[{ name := "count", input := .shape (Teeth.countObj lo), output := none }]⟩

theorem sameNames_retyped : sameNames (countTool none) (countTool (some 0)) = true := by decide

/-- The client that cached the `Int` version sends `{"n": -1}`; the server
that took `Nat` refuses it. -/
theorem retyped_not_served : ¬ Serves (countTool none) (countTool (some 0)) := by
  intro h
  obtain ⟨s, hs, _, hin, _⟩ := h _ (List.mem_singleton_self _)
  simp only [countTool, List.mem_singleton] at hs
  subst hs
  exact Teeth.minusOne_refused_by_nat (hin _ Teeth.minusOne_old)

theorem sameNames_unsound : ¬ Sound sameNames := fun h =>
  retyped_not_served (h _ _ sameNames_retyped)

/-- **The spec**: soundness against `Serves`, refuting "same tool names". -/
def compatibleSpec : Formality.Spec Checker where
  prop := Sound
  impl := compatible
  satisfies := compatible_sound
  counter := sameNames
  rejects := sameNames_unsound

/-- And the real checker names the breach. -/
theorem compatible_refuses_retyping :
    breaks (countTool none) (countTool (some 0)) =
      [.shape "count" .arguments ⟨[.field "n"], .range (none, none) (some 0, none)⟩] := by rfl

/-! ### Forward is not rollback

A tool added by the new release is forward-compatible (no client of the
running release knows it) and one-way: a client that learned it from the new
release calls it on the old server, which does not have it. -/

def oneTool : Surface := ⟨[{ name := "t", input := .shape (.obj .nil .closed), output := none }]⟩
def noTools : Surface := ⟨[]⟩

theorem added_tool_forward : Forward noTools oneTool := breaks_sound rfl

theorem added_tool_rollback : ¬ Rollback noTools oneTool := by
  intro h
  obtain ⟨_, hs, _⟩ := h _ (List.mem_singleton_self _)
  simp [noTools] at hs

/-! ### Results: published open

A result that gained an optional field `note`. Recorded as the server EMITS
it (closed); what a client checks it against depends on how the release it
cached PUBLISHED that schema. -/

def resultOld : Shape := .obj .nil .closed
def resultNew : Shape := .obj (.cons "note" false (.str none) .nil) .closed
/-- …and gained it as REQUIRED. -/
def resultNewReq : Shape := .obj (.cons "note" true (.str none) .nil) .closed

def whoTool (out : Shape) (results : ResultSchemas) : Surface :=
  ⟨[{ name := "who", input := .shape (.obj .nil .closed), output := some (.shape out), results }]⟩

/-- **An added optional result field is compatible forward…** -/
theorem added_result_field_forward :
    Forward (whoTool resultOld .open) (whoTool resultNew .open) := breaks_sound rfl

/-- **…and on rollback**: the old server does not send `note`, which the new
list made optional. -/
theorem added_result_field_rollback :
    Rollback (whoTool resultOld .open) (whoTool resultNew .open) := breaks_sound rfl

/-- **A newly REQUIRED result field still breaks the rollback**: a client that
learned the new list requires `note`, and the old server does not send it. -/
theorem added_required_result_field_rollback_breaks :
    rollbackBreaks (whoTool resultOld .open) (whoTool resultNewReq .open) =
      [.shape "who" .result ⟨[.field "note"], .missing⟩] := by rfl

/-- **Clients of a release published before #65 still refuse it**: they cached
`additionalProperties: false`. The ledger keeps refusing an added result
field until every such release is retired. This is also why `resultReader`
is a validating client and not the model's `Reader.client` (a bare decoder,
which ignores the key): `added_result_field_passes_bare_decoder`. -/
theorem added_result_field_breaks_closed_era :
    forwardBreaks (whoTool resultOld .closed) (whoTool resultNew .open) =
      [.shape "who" .result ⟨[.field "note"], .unknown⟩] := by rfl

theorem added_result_field_passes_bare_decoder :
    problemsFor .client resultNew resultOld = [] := by rfl

/-! ### Opening breaks nothing

The change itself, over EVERY surface: re-publishing a release's result
schemas open serves the clients that cached the closed list (forward), and
a server that still publishes them closed serves the clients that cached the
open list (rollback). Opening only admits more (`Shape.accept_opened`). -/

/-- The same surface, its result schemas published `r`. -/
def Surface.withResults (r : ResultSchemas) (s : Surface) : Surface :=
  ⟨s.tools.map fun e => { e with results := r }⟩

theorem carries_refl : ∀ w : Wire, Carries .server w w
  | .shape _ => fun _ hv => hv
  | .unmodelled _ _ => rfl

theorem carries_opened : ∀ w : Wire, Carries .server w w.opened
  | .shape _ => fun v hv => ApiCompat.Shape.accept_opened _ v hv
  | .unmodelled _ _ => rfl

theorem trusts_refl (h : Hints) : Trusts (some h) (some h) := fun _ hp => hp

theorem footprintTrusts_refl : ∀ f : Option (List String), FootprintTrusts f f
  | none => trivial
  | some _ => fun _ hk => hk

/-- **A served entry honours the same entry cached under either publication**
— the served side is judged by what it EMITS, which publication does not
change. -/
theorem entryServes_any_results (e : Entry) (r r' : ResultSchemas) (hh : e.hints.isSome) :
    EntryServes { e with results := r } { e with results := r' } := by
  refine ⟨rfl, carries_refl _, ?_, ?_, footprintTrusts_refl _⟩
  · simp only [Entry.publishedOutput]
    cases e.output with
    | none => trivial
    | some w =>
      cases r
      · exact carries_refl w
      · exact carries_opened w
  · obtain ⟨h, hh'⟩ := Option.isSome_iff_exists.mp hh
    simp only [hh']; exact trusts_refl h

theorem serves_withResults (s : Surface) (hh : ∀ e ∈ s.tools, e.hints.isSome) (r r' : ResultSchemas) :
    Serves (s.withResults r) (s.withResults r') := by
  intro c hc
  simp only [Surface.withResults, List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  exact ⟨{ e with results := r' }, List.mem_map.mpr ⟨e, he, rfl⟩, entryServes_any_results e r r' (hh e he)⟩

/-- **Publishing results open breaks no client.** For any surface whose annotations are
recorded, a release that publishes its results open after one that published
them closed (the same tools) is compatible both ways: clients that cached the
closed list are served by the new server, and clients that cached the open
list by the old one after a rollback. -/
theorem opening_breaks_nothing (s : Surface) (hh : ∀ e ∈ s.tools, e.hints.isSome) :
    Forward (s.withResults .closed) (s.withResults .open) ∧
      Rollback (s.withResults .closed) (s.withResults .open) :=
  ⟨serves_withResults s hh .closed .open, serves_withResults s hh .open .closed⟩

/-! ### Annotations: a widening is a break

A tool cached as read-only that now writes. Its arguments and result are
unchanged, so every acceptance relation calls it compatible; a client that
auto-approves read-only tools would run its writes without asking. -/

def readOnlyHints : Hints := { readOnly := some true, openWorld := some false }
def writesHints : Hints := { readOnly := some false, destructive := some false, openWorld := some false }

def noteTool (h : Hints) : Surface :=
  ⟨[{ name := "note", input := .shape (.obj .nil .closed), output := none, hints := some h }]⟩

/-- The checker names the permissions gained: it may modify, and (no
`idempotentHint`) a repeated call may have an additional effect. -/
theorem widening_breaks :
    forwardBreaks (noteTool readOnlyHints) (noteTool writesHints) =
      [.widened "note" .modifies true, .widened "note" .repeats true] := by rfl

/-- A narrowing (writes → read-only) is forward-compatible, and one-way. -/
theorem narrowing_forward : Forward (noteTool writesHints) (noteTool readOnlyHints) := breaks_sound rfl

theorem narrowing_rollback_breaks :
    rollbackBreaks (noteTool writesHints) (noteTool readOnlyHints) ≠ [] := by decide

theorem widened_not_served : ¬ Serves (noteTool readOnlyHints) (noteTool writesHints) := by
  intro h
  obtain ⟨s, hs, _, _, _, ht, _⟩ := h _ (List.mem_singleton_self _)
  simp only [noteTool, List.mem_singleton] at hs
  subst hs
  exact absurd (ht .modifies rfl) (by decide)

/-- **The plausible wrong checker: acceptance only** — the relation before
annotations were recorded, which reads every widening as compatible. -/
def acceptanceOnly : Checker := fun c s => (breaks c s).all fun
  | .widened .. => true
  | _ => false

theorem acceptanceOnly_unsound : ¬ Sound acceptanceOnly := fun h =>
  widened_not_served (h _ _ (by rfl))

/-- **The trust spec**: soundness against `Serves` (which includes `Trusts`),
refuting the acceptance-only checker. -/
def trustSpec : Formality.Spec Checker where
  prop := Sound
  impl := compatible
  satisfies := compatible_sound
  counter := acceptanceOnly
  rejects := acceptanceOnly_unsound

/-! ### Footprints: a widening is a break

A tool whose listing published the footprint `[notes.read]` now publishes
`[notes.read, notes.write]`. Its arguments, result and annotations may be
unchanged; a client that approved it on the published footprint would now let
it write. -/

def readsFootprint : List String := ["notes.read"]
def writesFootprint : List String := ["notes.read", "notes.write"]

def fpTool (fp : List String) : Surface :=
  ⟨[{ name := "note", input := .shape (.obj .nil .closed), output := none,
      effects := some fp }]⟩

/-- **The checker names the kind gained.** -/
theorem footprint_widening_breaks :
    forwardBreaks (fpTool readsFootprint) (fpTool writesFootprint) =
      [.footprintWidened "note" "notes.write"] := by rfl

/-- A narrowing is forward-compatible, and one-way. -/
theorem footprint_narrowing_forward : Forward (fpTool writesFootprint) (fpTool readsFootprint) :=
  breaks_sound rfl

theorem footprint_narrowing_rollback_breaks :
    rollbackBreaks (fpTool writesFootprint) (fpTool readsFootprint) ≠ [] := by decide

theorem footprint_widened_not_served : ¬ Serves (fpTool readsFootprint) (fpTool writesFootprint) := by
  intro h
  obtain ⟨s, hs, _, _, _, _, hf⟩ := h _ (List.mem_singleton_self _)
  simp only [fpTool, List.mem_singleton] at hs
  subst hs
  have := hf "notes.write" (by simp [writesFootprint])
  simp [readsFootprint] at this

/-- **The plausible wrong checker: a comparison that ignores footprints** — the
ledger before footprints were recorded, which reads every footprint widening
as compatible. -/
def ignoresFootprints : Checker := fun c s => (breaks c s).all fun
  | .footprintWidened .. | .effectsDropped .. => true
  | _ => false

theorem ignoresFootprints_unsound : ¬ Sound ignoresFootprints := fun h =>
  footprint_widened_not_served (h _ _ (by rfl))

/-- **The footprint spec**: soundness against `Serves` (which includes
`FootprintTrusts`), refuting the checker that ignores footprints. -/
def footprintSpec : Formality.Spec Checker where
  prop := Sound
  impl := compatible
  satisfies := compatible_sound
  counter := ignoresFootprints
  rejects := ignoresFootprints_unsound

/-! ## Words -/

def showRange : Option Int × Option Int → String
  | (lo, hi) =>
    let l := match lo with | some l => toString l | none => "-∞"
    let h := match hi with | some h => toString h | none => "∞"
    s!"[{l}, {h}]"

def renderPath (root : String) (segs : List Seg) : String :=
  root ++ String.join (segs.map Seg.render)

/-- A breach in words, for the part it was found in. In the arguments the
source is the CACHED shape and the target the served one; in the result the
served shape is the source and the cached one the target. -/
def describeBreach : Part → Breach → String
  | .arguments, .kind src tgt => s!"type changed from {src} to {tgt}"
  | .result, .kind src tgt => s!"type changed from {tgt} to {src}"
  | .arguments, .enumCases cs => s!"enum case(s) {cs} no longer accepted"
  | .result, .enumCases cs => s!"may return enum case(s) {cs}, which the cached schema refuses"
  | .arguments, .enumOpened => "became an enumeration (the cached schema allowed any string)"
  | .result, .enumOpened => "no longer an enumeration (the cached schema refuses unlisted strings)"
  | .arguments, .range s t => s!"integer range narrowed from {showRange s} to {showRange t}"
  | .result, .range s t => s!"integer range widened from {showRange t} to {showRange s}"
  | .arguments, .missing => "newly required (a cached client does not send it)"
  | .result, .missing => "no longer always returned (removed or made optional), and the cached schema requires it"
  | .arguments, .unknown => "no longer accepted (a removed argument: the server refuses arguments it does not declare)"
  | .result, .unknown => "a new field, which the cached schema refuses (that release published its result schema closed, before result schemas were published open)"
  | .arguments, .openSource => "no longer accepts unmodelled arguments"
  | .result, .openSource => "may carry unmodelled fields, which the cached schema refuses"
  | .arguments, .undeclaredOpen => "declared now, where the cached schema allowed anything (unverifiable; refused)"
  | .result, .undeclaredOpen => "required by the cached schema, and not declared by the served one (unverifiable; refused)"
  | .arguments, .noAlternative => "no alternative accepts what the cached schema allows"
  | .result, .noAlternative => "may return a form no alternative of the cached schema accepts"
  | _, .depth => "too deep to check (refused rather than guessed)"

def Permission.describe : Permission → String
  | .modifies => "may modify its environment"
  | .destroys => "may perform destructive updates"
  | .repeats => "may have an additional effect when called again"
  | .reachesOut => "may interact with an open world of external entities"

/-- The hint whose value grants the permission. -/
def Permission.hint : Permission → String
  | .modifies => "readOnlyHint is not true"
  | .destroys => "destructiveHint is not false"
  | .repeats => "idempotentHint is not true"
  | .reachesOut => "openWorldHint is not false"

def Break.describe : Break → String
  | .removed t => s!"`{t}` is gone (a cached client calls it and is refused, -32602)"
  | .shape t part p => s!"`{t}` {renderPath part.root p.path}: {describeBreach part p.breach}"
  | .unmodelled t part why => s!"`{t}` {part.root}: {why}; compatibility cannot be checked, so it is refused"
  | .resultDropped t =>
    s!"`{t}` no longer declares an outputSchema, and a client that cached one refuses a result without structuredContent"
  | .widened t p true =>
    s!"`{t}` now {p.describe} ({p.hint}), which its cached annotations ruled out: a client may approve the call without asking"
  | .widened t p false =>
    s!"`{t}` {p.describe} ({p.hint}), and the cached list's annotations were not recorded, so a widening cannot be ruled out"
  | .footprintWidened t k =>
    s!"`{t}` now publishes the effect kind `{k}`, which its cached footprint did not list: a client may approve the call without asking"
  | .effectsDropped t =>
    s!"`{t}` no longer publishes its effects document, which a client that cached one may have approved it by"

/-- Compatible changes worth a reviewer's eye (informational, unverified):
tools added, and tools whose recorded shapes changed. -/
def notes (cached served : Surface) : List String :=
  (served.tools.filter (fun s => !cached.names.contains s.name)).map (s!"`{·.name}` added") ++
  cached.tools.filterMap fun c =>
    match served.tools.find? (·.name == c.name) with
    | none => none
    | some s =>
      let same (a b : Wire) := jsonText a.toJson == jsonText b.toJson
      let changed := !same c.input s.input ||
        (c.output.map (jsonText ·.toJson)) != (s.output.map (jsonText ·.toJson))
      let narrowed := Permission.all.any fun p => permitsCached c.hints p && !permitsServed s.hints p
      if narrowed then some s!"`{c.name}` promises more in its annotations (one-way: a rollback widens it again)"
      else if changed then some s!"`{c.name}` changed compatibly" else none

/-! ## The files

* **`mcp-tools.json`** — today's surface, GENERATED from the dispatched tool
  list (`Gate.write`), a build output judged by its declaration's freshness
  test, so it cannot disagree with the code. What the deployment's permit check
  reads at a commit.
* **`mcp-tools.released.json`** — the ledger: the surfaces of releases, named
  by the deployed commit, written by `Gate.release` at a deploy (or, for a
  release that predates the files, recorded after the fact — `established`
  says how, and with what evidence). Not generated.

Both are format `formality-mcp-tool-surface/3`: per tool, how its result
schema was published (`results`), its annotations (`annotations`, `null`
when not recorded) and the footprint its listing published (`effects`, `null`
when it published no effects document). Format 2 — before footprints were
recorded — is still read, as publishing none. Format 1 — before result schemas were published open and
before annotations were recorded — is still read, as published closed with
annotations unrecorded; a release
carried over from it gets its annotations with `backfill-hints`, which
refuses unless the release's tools are served today unchanged.

## The ledger's rule — the forward half, at merge time

**Today's surface serves every unretired release's clients**
(`problems_nil_iff`): a client may still hold any list a deployed release
served, so today's must serve each — not only the last, because the result
direction does not compose (the model's `Teeth.response_not_compose`). A
release leaves the protected set only by `retire`, with the reason ("no
client can still hold it").

The rollback half is NOT a merge-time rule: adding a tool is legitimately
one-way (clients learn it), and refusing every added tool would refuse every
feature. It is judged at the deploy, where a one-way deploy is a stated
verdict, not a refusal (`Dev.Permit`). -/

/-- The format this build writes: format 2 plus each tool's published
footprint (`effects`, `null` when it published no effects document). -/
def formatTag : String := "formality-mcp-tool-surface/3"

/-- Format 2: before footprints were recorded. Still READ, its entries as
publishing no effects document — which no tool did before format 3. -/
def formatTagV2 : String := "formality-mcp-tool-surface/2"

/-- The format before result schemas were published open and before
annotations were recorded. Still READ: a
deployed tree's `mcp-tools.json` is in it, and the permit check reads that
tree's file. Its entries are read as published closed with annotations
unrecorded — which is what such a release did, and the reading under which no
unknown hides a break. -/
def formatTagV1 : String := "formality-mcp-tool-surface/1"

/-- Which format a file is in. -/
inductive Format where
  | v1
  | v2
  | v3
  deriving DecidableEq

namespace Key
def format : String := "format"
def tools : String := "tools"
def name : String := "name"
def input : String := "input"
def output : String := "output"
def results : String := "results"
def annotations : String := "annotations"
def readOnly : String := "readOnlyHint"
def destructive : String := "destructiveHint"
def idempotent : String := "idempotentHint"
def openWorld : String := "openWorldHint"
def releases : String := "releases"
def retired : String := "retired"
def established : String := "established"
def effects : String := "effects"
end Key

def ResultSchemas.name : ResultSchemas → String
  | .closed => "closed"
  | .open => "open"

def ResultSchemas.ofName? (n : String) : Option ResultSchemas :=
  [ResultSchemas.closed, .open].find? (·.name == n)

/-- **The file's objects**: members in ascending name order (`ApiCompat.sortedObj`),
the order these files were written in when they were `Lean.Json` (moving them
to the stack's value did not move the names, only the layout). -/
def fileObj (ms : List (String × JsonValue)) : JsonValue := sortedObj ms

/-- The hints as published: absent keys absent. -/
def Hints.toJson (h : Hints) : JsonValue :=
  let one (k : String) : Option Bool → List (String × JsonValue)
    | some b => [(k, .bool b)]
    | none => []
  fileObj (one Key.readOnly h.readOnly ++ one Key.destructive h.destructive ++
    one Key.idempotent h.idempotent ++ one Key.openWorld h.openWorld)

def Hints.ofJson (j : JsonValue) : Except String Hints := do
  let some kvs := (match j with | .obj kvs => some kvs | _ => none)
    | throw s!"`{Key.annotations}` must be an object"
  let known := [Key.readOnly, Key.destructive, Key.idempotent, Key.openWorld]
  for (k, _) in kvs do
    unless known.contains k do throw s!"`{Key.annotations}`: unknown hint `{k}`"
  let one (k : String) : Except String (Option Bool) :=
    match j.lookup k with
    | some (.bool b) => .ok (some b)
    | some _ => .error s!"`{Key.annotations}.{k}` must be a boolean"
    | none => .ok none
  return { readOnly := ← one Key.readOnly, destructive := ← one Key.destructive
           idempotent := ← one Key.idempotent, openWorld := ← one Key.openWorld }

def Entry.toJson (e : Entry) : JsonValue :=
  fileObj ([(Key.name, .str e.name), (Key.input, e.input.toJson),
    (Key.output, match e.output with | some w => w.toJson | none => .null),
    (Key.results, .str e.results.name)] ++
    [(Key.annotations, match e.hints with | some h => h.toJson | none => .null),
     (Key.effects, match e.effects with | some ks => .arr (ks.map .str) | none => .null)])

def toolsJson (s : Surface) : JsonValue := .arr (s.tools.map Entry.toJson)

def Surface.toJson (s : Surface) : JsonValue :=
  fileObj [(Key.format, .str formatTag), (Key.tools, toolsJson s)]

/-- The member `k` of `j`, which the file must have. -/
def member (j : JsonValue) (k : String) : Except String JsonValue :=
  match j.lookup k with
  | some v => .ok v
  | none => .error s!"missing `{k}`"

def str (j : JsonValue) (k : String) : Except String String :=
  match j.lookup k with
  | some (.str s) => .ok s
  | _ => .error s!"expected a string at `{k}`"

/-- A file naming a member twice, anywhere, is refused before it is read:
which of the two a reader keeps is the ambiguity formality-json's
`json-unique-names` refuses, and these files are ours to write without one. -/
def checkUnique (j : JsonValue) : Except String Unit :=
  match Json.repeatIn j with
  | some (_, k) => .error s!"the file names the member `{k}` more than once"
  | none => .ok ()

def checkFormat (j : JsonValue) : Except String Format := do
  let f ← str j Key.format
  if f == formatTag then return .v3
  if f == formatTagV2 then return .v2
  if f == formatTagV1 then return .v1
  throw s!"unknown format `{f}` (this build reads `{formatTag}`, `{formatTagV2}` and `{formatTagV1}`)"

/-- An entry. In format 2 `results` and `annotations` are required — a tool
with no annotations records `{}`, and `null` says they were NOT RECORDED (a
release carried over from format 1) — so a hand-edited file cannot drop a
recorded promise by omission. -/
def Entry.ofJson (fmt : Format) (fuel : Nat) (j : JsonValue) : Except String Entry := do
  let name ← str j Key.name
  let input ← Wire.ofJson fuel (← member j Key.input)
  let output ← match ← member j Key.output with
    | .null => pure none
    | w => some <$> Wire.ofJson fuel w
  match fmt with
  | .v1 => return { name, input, output, results := .closed, hints := none }
  | .v2 | .v3 =>
    let rn ← str j Key.results
    let some results := ResultSchemas.ofName? rn
      | throw s!"tool `{name}`: `{Key.results}` must be `closed` or `open`, not `{rn}`"
    let hints ← match ← member j Key.annotations with
      | .null => pure none
      | a => some <$> Hints.ofJson a
    -- Format 3 requires `effects` (`null`: no document published), so a
    -- hand-edited file cannot drop a recorded footprint by omission.
    let effects ← if fmt == .v2 then pure none else
      match ← member j Key.effects with
      | .null => pure none
      | .arr ks => some <$> ks.mapM fun
          | .str k => pure k
          | _ => throw s!"tool `{name}`: `{Key.effects}` must list strings"
      | _ => throw s!"tool `{name}`: `{Key.effects}` must be an array or null"
    return { name, input, output, results, hints, effects }

def toolsOfJson (fmt : Format) (fuel : Nat) (j : JsonValue) : Except String Surface := do
  match ← member j Key.tools with
  | .arr xs => return ⟨← xs.mapM (Entry.ofJson fmt fuel)⟩
  | _ => throw s!"`{Key.tools}` must be an array"

/-- Read a surface file. The fuel for nested shapes is the compact text's
length, which bounds every nesting depth the text can encode. -/
def Surface.ofJson (j : JsonValue) : Except String Surface := do
  checkUnique j
  let fmt ← checkFormat j
  toolsOfJson fmt (jsonText j).length j

/-- Does reading back the rendering reproduce it, byte for byte? The gate
refuses a surface for which it does not. CHECKED, not proved (Ndugueo's
`Surface.roundTrips` says why). -/
def Surface.roundTrips (s : Surface) : Bool :=
  match Surface.ofJson s.toJson with
  | .ok s' => jsonText s'.toJson == jsonText s.toJson
  | .error _ => false

/-- A released surface. -/
structure Release where
  /-- The deployed commit. -/
  name : String
  surface : Surface
  /-- Why no client can still hold it, once retired. -/
  retired : Option String := none
  /-- How this record was established, when it was not written by `release`
  at the deploy (a release that predates the files, or annotations recorded
  after the fact) — a claim, with its evidence, never a computation. -/
  established : Option String := none
  deriving Inhabited

/-- **The ledger**: released surfaces, oldest first. -/
structure Ledger where
  releases : List Release
  deriving Inhabited

def Release.toJson (r : Release) : JsonValue :=
  fileObj ([(Key.name, .str r.name), (Key.tools, toolsJson r.surface),
    (Key.retired, match r.retired with | some w => .str w | none => .null)] ++
    match r.established with
    | some w => [(Key.established, .str w)]
    | none => [])

def Release.ofJson (fmt : Format) (fuel : Nat) (j : JsonValue) : Except String Release := do
  let name ← str j Key.name
  let surface ← toolsOfJson fmt fuel j
  let retired ← match j.lookup Key.retired with
    | some (.str w) => if w.trimAscii.isEmpty then throw s!"release `{name}` retired without a reason" else pure (some w)
    | some .null => pure none
    | _ => throw s!"release `{name}`: `{Key.retired}` must be a string or null"
  let established ← match j.lookup Key.established with
    | some (.str w) => if w.trimAscii.isEmpty then throw s!"release `{name}`: an empty `{Key.established}`" else pure (some w)
    | none => pure none
    | _ => throw s!"release `{name}`: `{Key.established}` must be a string"
  return { name, surface, retired, established }

def Ledger.toJson (l : Ledger) : JsonValue :=
  fileObj [(Key.format, .str formatTag),
    (Key.releases, .arr (l.releases.map Release.toJson))]

def Ledger.ofJson (j : JsonValue) : Except String Ledger := do
  checkUnique j
  let fmt ← checkFormat j
  match ← member j Key.releases with
  | .arr xs => return ⟨← xs.mapM (Release.ofJson fmt (jsonText j).length)⟩
  | _ => throw s!"`{Key.releases}` must be an array"

/-- The ledger file beside a surface file: `x.json` → `x.released.json`. -/
def ledgerPath (path : String) : String :=
  if path.endsWith ".json" then (path.dropEnd 5).toString ++ ".released.json" else path ++ ".released"

/-- The release named by exactly this commit, if the ledger records one — how
the permit reads a release whose own tree predates the record. -/
def Ledger.find? (l : Ledger) (commit : String) : Option Release :=
  l.releases.find? (·.name == commit)

/-! ## The ledger's rule -/

def Ledger.unretired (l : Ledger) : List Release := l.releases.filter (·.retired.isNone)

/-- Every unretired release whose clients today's surface does not serve,
with how. -/
def problems (l : Ledger) (now : Surface) : List (String × Break) :=
  l.unretired.flatMap fun r => (breaks r.surface now).map (r.name, ·)

/-- **Empty problems: today's surface serves every unretired release's clients.** -/
theorem problems_nil_serves {l : Ledger} {now : Surface} (h : problems l now = []) :
    ∀ r ∈ l.unretired, Serves r.surface now := by
  intro r hr
  have := List.flatMap_eq_nil_iff.mp h r hr
  exact breaks_sound (List.map_eq_nil_iff.mp this)

def describeProblem : String × Break → String
  | (rel, b) => s!"clients of release {rel}: {b.describe}"

def render (j : JsonValue) : String := JsonValue.pretty j ++ "\n"

/-- **Record today's annotations for a release whose were not recorded.**
Refused unless every tool of the release is served today under its name with
the same recorded arguments and result, and none of its annotations were
recorded already. The equality is checked; that the annotations themselves
were the same is the claim `how` carries, kept in `established`. -/
def backfillHints (now : Surface) (r : Release) (how : String) : Except String Release := do
  let same (a b : Wire) := jsonText a.toJson == jsonText b.toJson
  let tools ← r.surface.tools.mapM fun e => do
    if e.hints.isSome then throw s!"`{e.name}` in release {r.name} has its annotations recorded already"
    let some t := now.tools.find? (·.name == e.name)
      | throw s!"`{e.name}` of release {r.name} is not served today"
    unless same e.input t.input && (e.output.map (jsonText ·.toJson)) == (t.output.map (jsonText ·.toJson)) do
      throw s!"`{e.name}` of release {r.name} is not served today with the same arguments and result"
    return { e with hints := t.hints }
  let note := s!"annotations recorded after the fact: {how}"
  return { r with surface := ⟨tools⟩
                  established := some (match r.established with | some w => s!"{w}; {note}" | none => note) }

/-! ## The gate executable

In `McpToolSurface.Gate`: it reports through the suite harness, which only
suites import. -/

end Mcp.ToolSurface
