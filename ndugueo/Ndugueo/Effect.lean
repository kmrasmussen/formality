-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Reads
public import Effects.Safety
public import Effects.Tool
public import Effects.Registry
public import Effects.Declared
public import Crypto.Prim.Core
public import Spec
public import Effects.Local
public import Ndugueo.Emission
public import Std.Sync.Mutex
public import Ndugueo.Async
public import Std.Async.ContextAsync
-- `Std.Time.Timestamp` (and `.now`) is all this module uses: the import names
-- that module, not `Std.Time` whole. The closure still holds all
-- of `Std.Time`, through upstream `Std.Async.Timer` (`Ndugueo.All` states it).
public import Std.Time.DateTime.Timestamp
public import Ndugueo.RequestTime
import all Ndugueo.RequestTime

public section
@[expose] section

/-!
# `Ndugueo.Effect` — what a handler may do, as data

The design goal (2026-11-09): *"my dream is formality to be able to affirm that
one is only doing reads etc"*; and the migration (2026-11-10): *"Yes, migrate
all"* — every
Ndugueo handler becomes a **program as data** (formality-effects
the handlers-as-programs design). This module is the framework's signature for
those
programs and its one interpreter.

## The signature

A handler's program (`Route.program`) is an `Effects.Program` over `sig`,
under the route's declared footprint (`Route.footprint`). Three kinds of
operation, each classified by RFC 9110 §9.2.1 (`safety`):

| operation | kind | safety | why |
|---|---|---|---|
| `read r` | `dbRead` | `observe` | `r : Orm.Reads α` holds SELECTs only, **by type** (`Orm.Reads.trace_reads`); run as one `BEGIN DEFERRED` transaction |
| `write t` | `dbWrite` | `mutate` | `t : Orm.Txn ε α` may issue any statement; run as one `BEGIN IMMEDIATE` transaction |
| `now` | `clock` | `observe` | the world's time, not state a request can change — modelled as environment (`World.clock`) |
| `nowMs` | `clock` | `observe` | the same clock in milliseconds — the SAME reading as `now`, its second and the millisecond within it (`World.clockSub`; `step_nowMs_div`) |
| `appNow` | `clock` | `observe` | the APPLICATION's clock — the wall clock unless the operator skews it (a flashcard app's study clock, offset from a file for an end-to-end drive); environment too (`World.appClock`) |
| `random n` | `entropy` | `observe` | `n` bytes from the CSPRNG — environment too (`World.entropy`, a stream the draw consumes); *storing* a drawn value is a write, and is classified as one |
| `cachedRead c rest` | `dbRead` | `observe` | **the cached-read rule**: ONE read transaction whose model is the read `c.readsWith rest` (the derived value and an uncached part of the same snapshot); the host may answer from memory (`Cached`), and the memory's coherence is the interpreter's obligation (`Ndugueo.EffectCache`) |
| `emit e` | `log` | `sink` | a structured event for the operator (`Ndugueo.Emission`): write-only, so no result depends on it; the model appends it to `World.emitted`, which is neither visible nor environment |
| `crypto o` | `entropy` when `o.draws`, else `compute` | `observe` | **a crypto primitive** (`Crypto.Prim.Op`): hash, HMAC, AES-256-GCM seal/open under a key named by purpose, RS256/ES256 verification (a `Verdict`, correct by type), timing-safe equality, random bytes, RS256/ES256 signing under a key named by purpose (a `Signed` value, correct by type, or a refusal). Answered natively by OpenSSL (`Crypto.Prim.Openssl.interp`, the app's `Caps.crypto`), on a Worker by WebCrypto; the model answers by the specification (`Crypto.Prim.standard`) under the world's keys (`World.keys`), which are environment |
| `declared d o` | `registered k` (`k = d.P.kind o`) | `k.safety` | an operation of a DECLARED primitive (formality-effects `Effects.Declared`): data only, performed on each host by the primitive's NAME — the native host's `Bound`, the Worker's driver. The model is `registered`'s: a lawful `Effects.Outside` |
| `registered P r o` | `registered k` (`k = P.kind o`) | `k.safety` | an operation of a primitive ANOTHER package registered (formality-effects `Effects.Registry`): outbound HTTP is the HTTP client layer's. Its class is the kind's own, proved against the primitive's `inert` predicate where the primitive is defined; in the model it runs against a lawful `Effects.Outside` (`World.outside`), which is visible |

The classification is per KIND, and a kind is per OPERATION TYPE, not a flag:
there is no `write` that "happens to be read-only". `Statement.mutation` is not
used anywhere here — it counts an INSERT as 0 (it measures append-only), the
trap the handlers-as-programs design records.

## Two interpreters, one program

* `exec h p` runs `p` with a full `Handlers m`; `execSafe h hε p` runs it with
  only a `ReadHandlers m` — no write handler exists to call — given a proof
  `hε` that the footprint mutates nothing. A write operation reaching
  `execSafe` is answered by `absurd`, so the program cannot hold one.
* At `ContextAsync`, the handlers are the app's capabilities (`Caps`): a
  `Reader` (built from an `Orm.Conn .readOnly`, opened `SQLITE_OPEN_READONLY`),
  a `Writer` and a clock. A safe route's interpreter is built from
  `Caps.readHandlers`, which holds the reader and the clock and nothing else.
* At `StateM World`, the handlers are the row model (`Handlers.model`), and
  `exec_model`/`execSafe_model` say that IS `Program.run` against `model` —
  so a theorem about `run` is a theorem about the interpreter the dispatcher
  calls (`Effects.Program.interp_stateM`).

## What is proved, and on what it rests

`wellClassified` discharges formality-effects' classification premise for
`model`, for EVERY answer function, relative to the ENVIRONMENT (`env`: the
clock and the entropy stream, which are not origin state and which the world
re-samples between requests): a read's rows are unchanged
(`Orm.Reads.commitOn_rows`), the clock is never changed, a draw consumes
entropy and touches nothing else. So `Effects.Program.safe_invisible_env`
applies to every program the dispatcher runs through `execSafe`: whatever
environment a later request is given, it computes what it would have had the
safe request never been served. What stays assumed, stated rather than
hidden:

* **SQLite behaves like `Orm.Rows`** — a SELECT changes no row, a write does
  what `Statement.exec` says. FFI; covered for writes by the authorization layer's
  `authzdiff`, and for reads, at a safe route, by the connection: the
  reader is opened read-only, so a write that reached it would fail inside
  SQLite.
* **The `Caps` an app supplies are honest** — `Reader.ofConn` (in
  `Ndugueo.EffectDb`) builds one from a read-only connection; a `Reader`
  built by hand from an arbitrary function is the app lying to the framework.
  The constructor is public because the framework core does not import SQLite
  (`Ndugueo.lean`'s decoupling).
* **Registered operations behave like their model.** A registered primitive
  (`Op.registered`, formality-effects `Effects.Registry`; outbound HTTP is
  the HTTP client layer's) is answered in the model by a lawful
  `Effects.Outside` — any one: the theorems quantify over all — whose law is
  RFC 9110 §9.2.1's allocation (an inert operation, a safe method's request,
  asks the peer for no change). That the live interpreter sends what the
  model says is the registrant's assumption, covered by its differential
  harness; that only pinned registrations exist is an audit (`#uses
  Effects.Registration.register` in the application's audit root), not a
  type. At `ContextAsync` a registered operation runs on a blocking task, as
  a database transaction does.
* **Time and entropy are the environment.** `World.clock` is fixed for one
  run (the `verifyTokenAt` pattern) and `World.entropy` is a stream of bytes;
  the theorems quantify over both. That the real CSPRNG's bytes are
  unpredictable is the OS's (`IO.getRandomBytes`), outside any Lean statement;
  what is proved is that drawing them changes no origin state.
-/

universe v

namespace Ndugueo

/-! The method's safety is `Method.isSafe` (`Ndugueo.OpenApi`), tied to the
parse layer's `Rfc9110.Method.isSafe` by `Method.isSafe_rfc9110` — one
statement of §9.2.1 in the framework (the design's "two `Method`
types" finding, closed there). -/

namespace Effect

/-! ## The signature -/

/-- The kinds a footprint is made of. -/
inductive Kind where
  /-- Read the application database: an `Orm.Reads`. -/
  | dbRead
  /-- Write the application database: an `Orm.Txn`. -/
  | dbWrite
  /-- Read the wall clock. -/
  | clock
  /-- Draw bytes from the CSPRNG (a state, a nonce, a PKCE verifier). -/
  | entropy
  /-- **An operation of a registered primitive** (formality-effects
  `Effects.Registry`), of kind `k`: the OS capability it uses and its §9.2.1
  class. The framework does not know the primitive; it knows the kind, and
  the kind carries its own class (`safety`). Outbound HTTP is
  `.registered HttpClient.egress` (`net-observe`: a request of a safe method)
  or `.registered HttpClient.egressAny` (`net-mutate`). -/
  | registered (k : Effects.Primitive.Kind)
  /-- **Emit a structured event to the operator's log** (`Effect.emit`): a
  `sink` — the log is state no operation reads back. -/
  | log
  /-- **A pure computation the host performs**: a crypto
  primitive that draws nothing (`Crypto.Prim.Op.draws = false`) — hashing,
  HMAC, opening a sealed box, verifying a signature, comparing in constant
  time. Its answer is a function of its arguments and the deployment's keys
  (`Crypto.Prim.Answers.deterministic`), so it observes the environment and
  changes nothing: `observe`, and in the model it touches no part of the
  world. A kind of its own rather than `entropy`, so a footprint says whether a
  route draws: a guard that opens a cookie is `[.compute]`, never `entropy`. -/
  | compute
  deriving DecidableEq, Repr

/-- How a kind is published (`x-formality-effects`, `Census.render`). -/
def Kind.name : Kind → String
  | .dbRead => "db-read" | .dbWrite => "db-write" | .clock => "clock"
  | .entropy => "entropy"
  | .registered k => k.name
  | .log => "log"
  | .compute => "compute"

/-! ## A read the host may answer from memory (the cached-read rule)

The cached-read rule (2026-11-12): a cached read is of kind
`dbRead`, its model is **the read itself**, and the host MAY answer it from
memory — whose coherence is the interpreter's obligation, not the program's.
Not a registered primitive: that would model the cache as an outside peer,
unrelated to the rows it caches, and classify a store read `env`, hiding it
from the at-most-one discipline.

A `Cached α` is a `Derivation α` — three things — and where to keep the
result:

* `key` — a cheap read whose answer determines the source (a flashcard app: the deck
  version; a parsed row: the row itself);
* `load k` — the source, read only when `k` is not in memory;
* `derive k s` — the value, a PURE function of the key and the source, however
  costly (a flashcard app: the DAG certificate, seconds; a photo app's census: a
  post's parsed facts — the parser's version is the code, so an in-memory cell
  needs no key for it);
* `cell` — the host's memory for it (`CacheCell`), or none.

The model is `reads := do let k ← key; let s ← load k; pure (derive k s)`:
ONE read transaction. The native interpreter (`Cached.runOn`) runs
`Derivation.probe memo` instead — the key, then the source only on a miss — in ONE read
transaction too, and derives AFTER it, outside the connection's lock;
`Ndugueo.EffectCache.probe_fresh` proves that computes what `reads` computes
at every snapshot the memory is coherent with. -/

/-- **The memory a host keeps for one cached read**: at most `capacity`
entries, newest first, and a lock so one request derives a missing value
while the others wait for it (a derivation can be seconds of CPU; N concurrent
ones of the same key are N times that). Private constructor and fields: the
only writer is `Cached.runOn`, so every entry is `(k, derive k s)` for a source
`s` that `load k` returned in a transaction whose `key` read `k` — the
invariant coherence rests on (`Ndugueo.EffectCache.Derivation.Derived`). -/
structure CacheMemory (κ α : Type) where
  private mk ::
  private entries : IO.Ref (List (κ × α))
  private building : Std.Mutex Unit
  /-- At most this many entries are kept (`0`: none, every read misses). -/
  capacity : Nat

/-- **Where a host keeps what a cached read derived**: memory, or none — a
host that holds nothing answers the read itself (the Worker, today; a test).
Either way the answer is the model's; memory only saves the work. -/
abbrev CacheCell (κ α : Type) := Option (CacheMemory κ α)

/-- **A cell with memory**, empty. An app makes one per cached read at boot
and keeps it in its environment, as it keeps a connection. -/
@[no_expose] def CacheCell.new {κ α : Type} (capacity : Nat := 1) : BaseIO (CacheCell κ α) := do
  return some ⟨← IO.mkRef [], ← Std.Mutex.new (), capacity⟩

/-- **A cell that holds nothing**: every cached read through it is the read. -/
def CacheCell.unheld {κ α : Type} : CacheCell κ α := none

/-- The value held for `k`, if any. -/
def memoOf {κ α : Type} [DecidableEq κ] (es : List (κ × α)) (k : κ) : Option α :=
  (es.find? (·.1 == k)).map (·.2)

/-- Hold `(k, a)` first, drop any older entry for `k`, keep at most `cap`. -/
def remember {κ α : Type} [DecidableEq κ] (cap : Nat) (k : κ) (a : α) (es : List (κ × α)) :
    List (κ × α) :=
  ((k, a) :: es.filter (·.1 != k)).take cap

/-- **A read whose value is derived**: a cheap `key`, the `load` it
determines, and a pure `derive` — the recipe of a cached read, without the
memory (so its theorems need no `IO` value: `Ndugueo.EffectCache`). -/
structure Derivation (α : Type) where
  Key : Type
  Src : Type
  keyEq : DecidableEq Key
  /-- The validator: a cheap read whose answer determines the source. -/
  key : Orm.Reads Key
  /-- The source, read only when the key is not in memory. -/
  load : Key → Orm.Reads Src
  /-- The value: pure, possibly costly. -/
  derive : Key → Src → α

/-- A derivation from its parts. -/
def Derivation.of {κ σ α : Type} [DecidableEq κ] (key : Orm.Reads κ) (load : κ → Orm.Reads σ)
    (derive : κ → σ → α) : Derivation α :=
  ⟨κ, σ, inferInstance, key, load, derive⟩

/-- **Its meaning, with `rest`: one read transaction** — the key, the source,
and `rest` (the uncached part of the same snapshot: a flashcard app's learner's
progress beside the cached catalogue), the value derived from the source. -/
def Derivation.readsWith {α ρ : Type} (d : Derivation α) (rest : d.Key → Orm.Reads ρ) :
    Orm.Reads (α × ρ) := do
  let k ← d.key
  let s ← d.load k
  let b ← rest k
  pure (d.derive k s, b)

/-- **Its meaning alone: the read itself**, one transaction. -/
def Derivation.reads {α : Type} (d : Derivation α) : Orm.Reads α := do
  let k ← d.key
  let s ← d.load k
  pure (d.derive k s)

/-- What the transaction of a cached read yields: a value from memory, or the
key and the source to derive one from — with `rest`'s answer either way. -/
inductive Probe (κ σ α ρ : Type) where
  | hit (a : α) (b : ρ)
  | miss (k : κ) (s : σ) (b : ρ)

/-- **The transaction a host with memory runs**: the key; the source only if
the memory holds nothing for it; `rest` always — in the SAME transaction, so
the cached value and the uncached part are of one snapshot. -/
def Derivation.probe {α ρ : Type} (d : Derivation α) (memo : d.Key → Option α)
    (rest : d.Key → Orm.Reads ρ) : Orm.Reads (Probe d.Key d.Src α ρ) := do
  let k ← d.key
  match memo k with
  | some a => do
    let b ← rest k
    pure (.hit a b)
  | none => do
    let s ← d.load k
    let b ← rest k
    pure (.miss k s b)

/-- After the transaction: the value, derived on a miss, and `rest`'s answer. -/
def Derivation.finish {α ρ : Type} (d : Derivation α) : Probe d.Key d.Src α ρ → α × ρ
  | .hit a b => (a, b)
  | .miss k s b => (d.derive k s, b)

/-- **A read the host may answer from memory**: a derivation and the cell the
host keeps its values in. Build one with `Cached.of`. -/
structure Cached (α : Type) where
  recipe : Derivation α
  cell : CacheCell recipe.Key α

/-- A cached read from its parts. -/
def Cached.of {κ σ α : Type} [DecidableEq κ] (cell : CacheCell κ α) (key : Orm.Reads κ)
    (load : κ → Orm.Reads σ) (derive : κ → σ → α) : Cached α :=
  ⟨Derivation.of key load derive, cell⟩

/-- **The model of a cached read: its recipe's read**, with `rest`. -/
def Cached.readsWith {α ρ : Type} (c : Cached α) (rest : c.recipe.Key → Orm.Reads ρ) :
    Orm.Reads (α × ρ) :=
  c.recipe.readsWith rest

/-- The model of a cached read alone. -/
def Cached.reads {α : Type} (c : Cached α) : Orm.Reads α := c.recipe.reads

/-! ### A cached read's algorithm, once, for every host

Until 2026-11-13 the algorithm lived in one place — `Cached.runOn`, the native
host's `IO` — and the Worker answered a cached read as the read (no memory).
It is now ONE function, `Derivation.runWith`, generic in the host's monad and
in what the host does with a cell's memory (`Memory`):

* natively, `n = IO`: the cell's `IO.Ref`, its lock (`Cached.runOn`);
* on a Worker, `n` is the request's program: reading and holding are
  module-local operations (`MemOp`), answered by the isolate itself
  (the Worker host's `handlersAt`, `Effects.Local`);
* in the model, `n` is a state monad over the entry list, where
  `Ndugueo.EffectCache.runWith_model` proves it computes the read and keeps
  every entry `Derived` — so the property the native docstring could only
  READ off the code ("`runOn` is the only writer, and writes only miss
  values") is now a theorem about the function every host runs. -/

/-- **What a host does with one cell's memory**, in its monad `n`: read the
entries, hold a value (`remember`ed at the cell's capacity), and run a miss's
re-check-then-hold exclusively — natively under the cell's lock, so N
concurrent misses derive once; on a Worker as it is, since an isolate runs one
call at a time and a request's program runs within one call. -/
structure Memory (n : Type → Type v) (κ α : Type) where
  held : n (List (κ × α))
  keep : κ → α → n Unit
  exclusive : {β : Type} → n β → n β

/-- **A cached read, at a host with memory**: ONE read transaction — the key,
the source only if `mem` holds nothing for it, `rest` always
(`Derivation.probe`) — then, on a miss, exclusively: the memory read again (a
request that waited finds what another derived), else `derive` OUTSIDE the
transaction and hold it. The only writer of a cell's memory on every host. -/
def Derivation.runWith {n : Type → Type v} [Monad n] {α ρ : Type} (d : Derivation α)
    (mem : Memory n d.Key α) (read : {β : Type} → Orm.Reads β → n (Except Orm.ReadErr β))
    (rest : d.Key → Orm.Reads ρ) : n (Except Orm.ReadErr (α × ρ)) := do
  let held ← mem.held
  match ← read (d.probe (@memoOf _ _ d.keyEq held) rest) with
  | .error e => pure (.error e)
  | .ok (.hit a b) => pure (.ok (a, b))
  | .ok (.miss k s b) =>
    mem.exclusive do
      let now ← mem.held
      match @memoOf _ _ d.keyEq now k with
      | some a => pure (.ok (a, b))
      | none =>
        let a := d.derive k s
        mem.keep k a
        pure (.ok (a, b))

/-- **An operation on a cell's memory** — the two `Derivation.runWith` asks of
a host: what the cell holds, and hold a value. A Worker's request program
performs them as MODULE-LOCAL operations (formality-effects `Effects.Local`):
answered by the isolate's own memory, never crossing to the platform. In
`Type 1`: the cell's key and value types are parameters. -/
inductive MemOp : Type 1 where
  /-- The entries the cell holds, newest first. -/
  | held {κ α : Type} (m : CacheMemory κ α)
  /-- Hold `(k, a)` (`remember`, at the cell's capacity). -/
  | keep {κ α : Type} (keyEq : DecidableEq κ) (m : CacheMemory κ α) (k : κ) (a : α)

/-- What a memory operation returns. -/
abbrev MemOp.Ret : MemOp → Type
  | @MemOp.held κ α _ => List (κ × α)
  | .keep .. => Unit

/-- **The memory operations, as a local signature** (`Effects.LocalSig`). -/
abbrev memSig : Effects.LocalSig.{1} := ⟨MemOp, MemOp.Ret⟩

/-- **Perform a memory operation** on the cell's `IO.Ref` — the ONE place a
cell's entries are read or written. Private, like `CacheMemory`'s fields: the
writers are `Derivation.runWith`'s hosts — `Cached.runOn` here, and the
Worker's isolate, which settles a request's `MemOp`s through this function,
reached by `import all Ndugueo.Effect` exactly as the hosts reach
`RequestTime.readMs` — so an application holding a cell cannot write an entry
that no transaction derived. -/
private def MemOp.perform : (o : MemOp) → BaseIO o.Ret
  | .held m => m.entries.get
  | .keep eq m k a => m.entries.modify (@remember _ _ eq m.capacity k a)

/-- **A cell's memory, natively**: its `IO.Ref` through `MemOp.perform`, its
lock for the miss. Private, for the reason `MemOp.perform` is. -/
private def CacheMemory.native {κ α : Type} (eq : DecidableEq κ) (m : CacheMemory κ α) :
    Memory IO κ α where
  held := liftM (MemOp.perform (.held m))
  keep k a := liftM (MemOp.perform (.keep eq m k a))
  exclusive act := m.building.atomically (liftM act)

/-- An operation a handler's program may request. In `Type 1`: `read` and
`write` carry a body whose result type is a parameter. -/
inductive Op : Type 1 where
  /-- Run a read as one read transaction. -/
  | read {α : Type} (r : Orm.Reads α)
  /-- Run a body as one write transaction. -/
  | write {ε α : Type} (t : Orm.Txn ε α)
  /-- The wall clock, in Unix seconds. -/
  | now
  /-- The wall clock, in Unix milliseconds: the same reading as `now`, never a
  second one (`step_nowMs_div`, `RequestTime.nowMs_div`). -/
  | nowMs
  /-- The application's clock, in Unix seconds (`Caps.appClock`). -/
  | appNow
  /-- `n` bytes from the CSPRNG. -/
  | random (n : Nat)
  /-- An operation `o` of the registered primitive `P`, performed by the
  registration `r` — the only `IO` a program can reach, and only through a
  mint pinned by `#uses Effects.Registration.register`. -/
  | registered (P : Effects.Primitive) (r : Effects.Registration P) (o : P.Op)
  /-- **A read the host may answer from memory** (the cached-read rule), with an uncached part
  `rest` of the same snapshot: ONE read transaction, whose model is
  `c.readsWith rest`. -/
  | cachedRead {α ρ : Type} (c : Cached α) (rest : c.recipe.Key → Orm.Reads ρ)
  /-- **Emit a structured event** to the operator's log. -/
  | emit (e : Emission)
  /-- **An operation of a declared primitive**: the declaration (a name and
  codecs, no `IO`) and the operation, performed by the host's primitive of
  that name. -/
  | declared (d : Effects.Declaration) (o : d.P.Op)
  /-- **A crypto primitive** (`Crypto.Prim.Op`), asked of the host: OpenSSL
  natively, WebCrypto on a Worker. -/
  | crypto (o : Crypto.Prim.Op)

/-- The kind of a crypto operation: `entropy` when it draws from the host's
CSPRNG (`aeadSeal`'s nonce, `random`), `compute` otherwise. -/
def cryptoKind (o : Crypto.Prim.Op) : Kind := if o.draws then .entropy else .compute

theorem cryptoKind_of_draws_false {o : Crypto.Prim.Op} (h : o.draws = false) :
    cryptoKind o = .compute := by simp [cryptoKind, h]

/-- Every operation is of one kind. Reducible, as `Op.Ret` and `sig` are: an
operation's membership proof is stated by its kind (`read`'s `Kind.dbRead ∈
ε`), and formality-effects' equations (`perform_eq`, `op_bind`, …), which a
proof cites now that the interpreter's body is hidden, match
such a program only if `sig.kind (.read r)` reduces to `Kind.dbRead` at the
transparency `simp` unifies at. -/
abbrev Op.kind : Op → Kind
  | .read _ => .dbRead
  | .write _ => .dbWrite
  | .now => .clock
  | .nowMs => .clock
  | .appNow => .clock
  | .random _ => .entropy
  | .registered P _ o => .registered (P.kind o)
  | .cachedRead _ _ => .dbRead
  | .emit _ => .log
  | .declared d o => .registered (d.P.kind o)
  | .crypto o => cryptoKind o

/-- What an operation returns: a transaction's outcome, as a value — a failed
read is not an exception, and a handler decides what it means. -/
abbrev Op.Ret : Op → Type
  | @Op.read α _ => Except Orm.ReadErr α
  | @Op.write ε α _ => Except (Orm.TxnErr ε) α
  | .now => Nat
  | .nowMs => Nat
  | .appNow => Nat
  | .random _ => ByteArray
  | .registered P _ o => P.Ret o
  | @Op.cachedRead α ρ _ _ => Except Orm.ReadErr (α × ρ)
  | .emit _ => Unit
  | .declared d o => d.P.Ret o
  | .crypto o => o.Ret

/-- **The framework's signature.** `abbrev`, so instance search sees
`sig.Kind` as `Kind` (the footprint literals are `List Kind`). -/
abbrev sig : Effects.Sig.{1} where
  Op := Op
  Ret := Op.Ret
  Kind := Kind
  kind := Op.kind
  kinds := [.dbRead, .dbWrite, .clock, .entropy, .log, .compute] ++ Effects.Primitive.Kind.all.map .registered
  mem_kinds k := by
    cases k with
    | registered k => exact List.mem_append_right _ (List.mem_map_of_mem (Effects.Primitive.Kind.mem_all k))
    | _ => decide

/-- **The classification table** — the one place a reviewer reads to know
what a safe route may do. -/
def safety : Kind → Effects.Safety
  | .dbRead => .observe
  | .dbWrite => .mutate
  | .clock => .observe
  | .entropy => .observe
  | .registered k => k.safety
  | .log => .sink
  | .compute => .observe

/-- A footprint over the framework's kinds. -/
abbrev Footprint := Effects.Footprint Kind

/-- **Ndugueo's classification, as `Effects.Classified`**: the
three things a listing publishes about a kind, each read off the table that
already exists — `safety` is `Effect.safety`, `name` is `Kind.name` (the spelling
`x-formality-effects` already uses), and a kind `reachesOut` exactly when it is a
registered primitive's kind whose capability is `net`: the only way the framework
talks beyond the host. Nothing is typed again, so `Effects.Doc.ofFootprint
classified ε` cannot disagree with the table `NoMutate` reads. -/
def classified : Effects.Classified where
  sig := sig
  safety := safety
  reachesOut
    | .registered ⟨.net, _⟩ => true
    | _ => false
  name := Kind.name

theorem classified_sig : classified.sig = sig := rfl
theorem classified_safety : classified.safety = safety := rfl
theorem classified_name : classified.name = Kind.name := rfl

/-- **A kind reaches out exactly when it is a net-capability registered kind.** -/
theorem classified_reachesOut_iff (k : Kind) :
    classified.reachesOut k = true ↔ ∃ s, k = .registered ⟨.net, s⟩ := by
  constructor
  · intro h
    cases k with
    | registered p =>
      cases p with
      | mk c s => cases c <;> simp [classified] at h ⊢
    | _ => simp [classified] at h
  · rintro ⟨s, rfl⟩; rfl

/-- A net kind reaches out (the `←` of `classified_reachesOut_iff`, at a
concrete kind). -/
theorem classified_egress_reachesOut :
    classified.reachesOut (.registered ⟨.net, .observe⟩) = true := rfl

/-- A handler's program. -/
abbrev Program (ε : Footprint) (α : Type) := Effects.Program sig ε α

/-! ## The operations, under any footprint that permits them -/

variable {ε : Footprint}

/-- Run a read transaction. -/
def read {α : Type} (r : Orm.Reads α) (h : Kind.dbRead ∈ ε := by decide) :
    Program ε (Except Orm.ReadErr α) :=
  Effects.Program.perform (σ := sig) (.read r) h

/-- Run a write transaction. Not available to a footprint a safe route may
declare: `dbWrite` is `mutate`. -/
def write {e α : Type} (t : Orm.Txn e α) (h : Kind.dbWrite ∈ ε := by decide) :
    Program ε (Except (Orm.TxnErr e) α) :=
  Effects.Program.perform (σ := sig) (.write t) h

/-- The wall clock, in Unix seconds. -/
def now (h : Kind.clock ∈ ε := by decide) : Program ε Nat :=
  Effects.Program.perform (σ := sig) .now h

/-- **The wall clock, in Unix milliseconds**: the reading `now` is the second
of (`nowMs / 1000 = now`, by the request's one reading — `RequestTime.nowMs_div`
natively and on a Worker, `step_nowMs_div` in the model). For what needs more
than a second's resolution — a log's timestamp, a latency, an ordering of
events within a second. A security deadline is still compared with `now`: an
`exp` is a NumericDate, in seconds (RFC 7519 §2). On a host whose clock reads
whole seconds (the Worker's) the millisecond within the second is `0`. Same
kind as `now`: it is the same clock. -/
def nowMs (h : Kind.clock ∈ ε := by decide) : Program ε Nat :=
  Effects.Program.perform (σ := sig) .nowMs h

/-- **The application's clock**, in Unix seconds: what the application's own
rules are judged against (a flashcard app: which cards are due). The wall clock
unless the deployment skews it for a test (`Caps.appClock`). A second
operation rather than a second meaning of `now`, because they are two facts:
authentication is judged by the world's time (a provider's token, a browser's
cookie), and a test that time-travels the application must not time-travel
sign-in. -/
def appNow (h : Kind.clock ∈ ε := by decide) : Program ε Nat :=
  Effects.Program.perform (σ := sig) .appNow h

/-- `n` bytes from the CSPRNG. An observation of the environment: drawing a
nonce is not a state change; storing it is (`write`). -/
def random (n : Nat) (h : Kind.entropy ∈ ε := by decide) : Program ε ByteArray :=
  Effects.Program.perform (σ := sig) (.random n) h

/-- **Perform an operation of a registered primitive** — outbound HTTP, say
(the HTTP client layer's registration). Its kind is the primitive's, so a
footprint must name it (`.registered HttpClient.egress`), and on a safe route
`safeOk` refuses a mutating one exactly as it refuses `dbWrite`. -/
def call {P : Effects.Primitive} (r : Effects.Registration P) (o : P.Op)
    (h : Kind.registered (P.kind o) ∈ ε := by decide) : Program ε (P.Ret o) :=
  Effects.Program.perform (σ := sig) (.registered P r o) h

/-- **A read the host may answer from memory, with an uncached part of the
same snapshot** (the cached-read rule): ONE read transaction, of kind `dbRead`, whose meaning is
`c.readsWith rest` on every host. What makes a cache and the at-most-one
discipline compatible: a route that needs shared, costly data AND per-request
rows (a flashcard app's catalogue and a learner's progress) reads both in one
transaction, so it never combines two snapshots. -/
def cachedReadWith {α ρ : Type} (c : Cached α) (rest : c.recipe.Key → Orm.Reads ρ)
    (h : Kind.dbRead ∈ ε := by decide) : Program ε (Except Orm.ReadErr (α × ρ)) :=
  Effects.Program.perform (σ := sig) (.cachedRead c rest) h

/-- **A read the host may answer from memory** (the cached-read rule), alone. -/
def cachedRead {α : Type} (c : Cached α) (h : Kind.dbRead ∈ ε := by decide) :
    Program ε (Except Orm.ReadErr α) :=
  (·.map (·.1)) <$> cachedReadWith c (fun _ => pure ()) h

/-- **Emit a structured event** to the operator's log: a `sink`, so a safe
method's program may emit. -/
def emit (e : Emission) (h : Kind.log ∈ ε := by decide) : Program ε Unit :=
  Effects.Program.perform (σ := sig) (.emit e) h

/-- **Perform an operation of a declared primitive** — outbound HTTP on both
hosts (the HTTP client layer's declaration). Its kind is the primitive's, as
`call`'s is; the operation holds only data. -/
def perform {d : Effects.Declaration} (o : d.P.Op)
    (h : Kind.registered (d.P.kind o) ∈ ε := by decide) : Program ε (d.P.Ret o) :=
  Effects.Program.perform (σ := sig) (.declared d o) h

/-- **Ask the host for a crypto primitive** (`Crypto.Prim.Op`): of kind
`entropy` when it draws, `compute` otherwise (`cryptoKind`), so a footprint
names it as it names a draw. -/
def crypto (o : Crypto.Prim.Op) (h : cryptoKind o ∈ ε := by decide) : Program ε o.Ret :=
  Effects.Program.perform (σ := sig) (.crypto o) h

/-- **A crypto primitive that draws nothing**, under a footprint holding
`compute` — what a guard asks (open a cookie, verify a signature): no
`entropy` in its footprint. -/
def compute (o : Crypto.Prim.Op) (hd : o.draws = false) (h : Kind.compute ∈ ε := by decide) :
    Program ε o.Ret :=
  crypto o (by rw [cryptoKind_of_draws_false hd]; exact h)

/-- **What a per-request refresh may do** (`App.refresh`): read the clock and
the database, nothing else. -/
def refreshFootprint : Footprint := [.clock, .dbRead]

/-- …which mutates nothing, so the refresh is interpreted by `execSafe`. -/
theorem refreshFootprint_noMutate : Effects.NoMutate safety refreshFootprint := by decide

/-- **The refresh, as `classified` publishes it, is read-only and reaches
nowhere**: the classification the document is generated from (`Effects.Doc.ofFootprint
classified`) agrees with the table `execSafe` admits the refresh by. Kernel-checked
rather than a `#guard`, so no interpreter runs and nothing below `classified`
needs to be `meta`. -/
theorem classified_refresh_noMutate :
    Effects.NoMutate classified.safety refreshFootprint := refreshFootprint_noMutate

theorem classified_refresh_reachesNowhere :
    refreshFootprint.any classified.reachesOut = false := rfl

/-! ## Exemptions

The exemption rule (2026-11-10): a protocol that MANDATES a state-changing request on a
safe method gets a reviewed entry here, citing its section — never a flag a
route author sets. The enum is closed: adding a constructor is the review
event, recorded in formality-effects' `Effects` documentation. -/

/-- A reason a route on a safe method may declare a mutating footprint. -/
inductive Exemption where
  /-- **RFC 6749 §4.1.2**: the authorization response reaches the client's
  redirection endpoint as a query on a browser redirect, so the endpoint is a
  `GET` that redeems the code (a state change at the authorization server) and
  starts a session. Bound by `state` (§10.12) and PKCE (RFC 7636). Where the
  provider supports `response_mode=form_post` the callback is a `POST` and
  needs no exemption; this rule prefers it. -/
  | oauthRedirection
  deriving DecidableEq, Repr

/-- The section an exemption rests on, as published. -/
def Exemption.citation : Exemption → String
  | .oauthRedirection => "RFC 6749 §4.1.2"

/-! ## Interpreters -/

/-- What each operation does in a monad `m`: the full set. -/
structure Handlers (m : Type → Type v) where
  read : {α : Type} → Orm.Reads α → m (Except Orm.ReadErr α)
  write : {e α : Type} → Orm.Txn e α → m (Except (Orm.TxnErr e) α)
  now : m Nat
  nowMs : m Nat
  appNow : m Nat
  random : Nat → m ByteArray
  /-- A registered primitive's operation. -/
  registered : {P : Effects.Primitive} → Effects.Registration P → (o : P.Op) → m (P.Ret o)
  /-- A read the host may answer from memory; its meaning is `c.readsWith rest`. -/
  cachedRead : {α ρ : Type} → (c : Cached α) → (c.recipe.Key → Orm.Reads ρ) → m (Except Orm.ReadErr (α × ρ))
  /-- Put an event on the operator's log. -/
  emit : Emission → m Unit
  /-- A declared primitive's operation, by the primitive's name. -/
  declared : (d : Effects.Declaration) → (o : d.P.Op) → m (d.P.Ret o)
  /-- A crypto primitive (OpenSSL natively, WebCrypto on a Worker). -/
  crypto : (o : Crypto.Prim.Op) → m o.Ret

/-- What a safe route's interpreter is built from: reading and the clock.
There is no `write` field, so an interpreter built from one cannot write
whatever program it is handed. A registered operation reaches it only with a
non-mutating kind (`ReadHandlers.op`), so `registered` is only ever asked for
an operation its primitive proved inert. -/
structure ReadHandlers (m : Type → Type v) where
  read : {α : Type} → Orm.Reads α → m (Except Orm.ReadErr α)
  now : m Nat
  nowMs : m Nat
  appNow : m Nat
  random : Nat → m ByteArray
  registered : {P : Effects.Primitive} → Effects.Registration P → (o : P.Op) → m (P.Ret o)
  cachedRead : {α ρ : Type} → (c : Cached α) → (c.recipe.Key → Orm.Reads ρ) → m (Except Orm.ReadErr (α × ρ))
  emit : Emission → m Unit
  declared : (d : Effects.Declaration) → (o : d.P.Op) → m (d.P.Ret o)
  crypto : (o : Crypto.Prim.Op) → m o.Ret

/-- Forget the write handler. -/
def Handlers.toRead {m : Type → Type v} (h : Handlers m) : ReadHandlers m :=
  { read := h.read, now := h.now, nowMs := h.nowMs, appNow := h.appNow, random := h.random, registered := h.registered
    cachedRead := h.cachedRead, emit := h.emit, declared := h.declared, crypto := h.crypto }

/-- Each operation, by the full handlers. -/
def Handlers.op {m : Type → Type v} (h : Handlers m) : (o : Op) → m o.Ret
  | .read r => h.read r
  | .write t => h.write t
  | .now => h.now
  | .nowMs => h.nowMs
  | .appNow => h.appNow
  | .random n => h.random n
  | .registered _ r o => h.registered r o
  | .cachedRead c rest => h.cachedRead c rest
  | .emit e => h.emit e
  | .declared d o => h.declared d o
  | .crypto o => h.crypto o

/-- Each operation of a footprint that mutates nothing, by the read handlers.
A `write` is unreachable: its kind is in `ε` (`hk`), and `ε` holds no
`mutate` kind (`hε`), so `absurd` answers it. -/
def ReadHandlers.op {m : Type → Type v} (h : ReadHandlers m) (hε : Effects.NoMutate safety ε) :
    (o : Op) → sig.kind o ∈ ε → m o.Ret
  | .read r, _ => h.read r
  | .write _, hk => absurd rfl (hε _ hk)
  | .now, _ => h.now
  | .nowMs, _ => h.nowMs
  | .appNow, _ => h.appNow
  | .random n, _ => h.random n
  | .registered _ r o, _ => h.registered r o
  | .cachedRead c rest, _ => h.cachedRead c rest
  | .emit e, _ => h.emit e
  | .declared d o, _ => h.declared d o
  | .crypto o, _ => h.crypto o

/-- **Run a program with the full handlers.** -/
def exec {m : Type → Type v} [Monad m] (h : Handlers m) {α : Type} (p : Program ε α) : m α :=
  p.interp h.op

/-- **Run a program that mutates nothing, with the read handlers only.** -/
def execSafe {m : Type → Type v} [Monad m] (h : ReadHandlers m) (hε : Effects.NoMutate safety ε)
    {α : Type} (p : Program ε α) : m α :=
  p.interpIn (h.op hε)

/-- A finished program executes to its value — `Program.interp_done` at the
handlers. Cited where a host proves something of a program it knows is
finished, now that formality-effects hides the interpreter's body
. -/
theorem exec_done {m : Type → Type v} [Monad m] (h : Handlers m) {α : Type} (a : α) :
    exec h (.done a : Program ε α) = pure a :=
  Effects.Program.interp_done _ _

/-- …and with the read handlers: the default `App.refresh` (`.done`) leaves
the environment as it was, which is ndugueo-native's `envFor_default`. -/
theorem execSafe_done {m : Type → Type v} [Monad m] (h : ReadHandlers m)
    (hε : Effects.NoMutate safety ε) {α : Type} (a : α) :
    execSafe h hε (.done a : Program ε α) = pure a :=
  Effects.Program.interpIn_done _ _

/-! ## Capabilities, at `ContextAsync` -/

/-- **The capability to read the application database.** Build one with
`Reader.ofConn` (`Ndugueo.EffectDb`) from a connection opened read-only. -/
structure Reader where
  read : {α : Type} → Orm.Reads α → IO (Except Orm.ReadErr α)

/-- The capability to write it. `Writer.ofConn` (`Ndugueo.EffectDb`). -/
structure Writer where
  write : {e α : Type} → Orm.Txn e α → IO (Except (Orm.TxnErr e) α)

/-- Current wall-clock Unix time in seconds, clamped at 0 — the same reading
`Crypto.unixNow` takes (formality-crypto), stated here because the framework
core does not depend on formality-crypto. -/
def wallClock : IO Nat := do
  let secs := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  return if secs < 0 then 0 else secs.toNat

/-- **Current wall-clock Unix time in milliseconds**, clamped at 0: what a
request's one reading is taken from (`Caps.clockMs`). -/
def wallClockMs : IO Nat := do
  let ms := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
  return if ms < 0 then 0 else ms.toNat

/-- What an app's programs are interpreted with (`App.effects`). -/
structure Caps where
  reader : Reader
  writer : Writer
  /-- **The world's clock, in Unix milliseconds**: the ONE clock both `now`
  and `nowMs` are answered from outside a request; inside one, the request's
  reading is (`reading`, `Caps.at_nowIO`, `Caps.at_nowMsIO`).
  It was `clock`, in seconds, until 2026-11-29; renamed with its unit, so a
  deployment still setting a seconds clock does not compile rather than
  reading as a time in January 1970. -/
  clockMs : IO Nat := wallClockMs
  /-- **The request's reading, when these capabilities are at one**
  (`Caps.at`): `now` and `nowMs` are then answered from it — `pure t.now`,
  `pure t.nowMs`, one reading (`RequestTime.nowMs_div`). A field rather than
  only `clockMs := pure t.nowMs`, because `now` derived from that by `<$>`
  is not provably `pure t.now`: Lean 4.35 has no `LawfulMonad (EST ε σ)`, and
  `EST.pure`/`EST.bind` are not exposed, so `f <$> pure x = pure (f x)` is not
  provable at `IO`. `none` outside a request (a caller running a program on
  capabilities it built itself): then each clock operation reads `clockMs`
  afresh. Only a request can supply one: `RequestTime` has no public mint. -/
  reading : Option RequestTime := none
  /-- The application's clock (`appNow`). The wall clock unless a deployment
  skews it; a test stack reads an offset from a file on every call,
  and an unreadable one FAILS the request rather than reading as zero. -/
  appClock : IO Nat := wallClock
  /-- The CSPRNG: `IO.getRandomBytes`, Lean core's, which reads the operating
  system's (`getrandom(2)` on Linux). A field so a test can script it; an app
  has no reason to replace it. -/
  entropy : Nat → IO ByteArray := fun n => IO.getRandomBytes n.toUSize
  /-- Where a program's emissions go (`Effect.emit`). Standard output, one JSON
  line, flushed — what `Ndugueo.Sink.stdout` prints for `Event.emitted`; the
  native server routes it to the app's own sink (`App.sink`) instead. -/
  emit : Emission → IO Unit := fun e => do
    let out ← IO.getStdout
    out.putStr (e.render ++ "\n")
    out.flush
  /-- **The declared primitives this host binds** (formality-effects
  `Effects.Bound`): each with its registration, performed by name. None by
  default: a declared operation is then refused, loudly. -/
  natives : Effects.Bound := .none
  /-- **The crypto host**: natively
  `Crypto.Prim.Openssl.interp root` for the deployment's root key — the app
  supplies it, because the framework core names no extern. By default every
  crypto operation is REFUSED, loudly: an app that declares no root key and
  runs a program asking to open a cookie answers `500`, never a made-up
  verdict (a verification's answer is a `Verdict`, which no default can
  construct). -/
  crypto : (o : Crypto.Prim.Op) → IO o.Ret := fun o =>
    throw (IO.userError s!"this app supplies no crypto host (Ndugueo.Effect.Caps.crypto); a program asked for {o.name}")

/-- An app with no database: a database operation is answered with an error
that names the missing declaration — loud, never an empty result. The clock is
the wall clock. -/
def Caps.none : Caps where
  reader := ⟨fun _ => pure (.error (.db (.sqlite
    "this app declares no database (Ndugueo.App.effects); a program read it")))⟩
  writer := ⟨fun _ => pure (.error (.db (.sqlite
    "this app declares no database (Ndugueo.App.effects); a program wrote it")))⟩

/-- A blocking `IO` action, off the event loop (`spawnBlocking`). -/
@[inline] def blocking {α : Type} (act : IO α) : Std.Async.ContextAsync α :=
  liftM (m := Std.Async.Async) (spawnBlocking act)

/-- **The capabilities, at one request's time.** Both clocks answer the
dispatcher's reading (`Ndugueo.RequestTime`) instead of reading again: so a
program's `now`, the refresh's `now` and the guard's `ctx.isBefore` all see ONE
reading per request — what the model already says (`World.clock` is fixed for
one run, `step`'s `.now`). Until 2026-11-10 each `now` read the wall clock
afresh, so two reads in one request could disagree, and a refreshed
environment's `now` was a different reading from any the handler took.

`appClock`'s failure semantics are kept: the dispatcher's reading calls it, so
an unreadable skewed clock still fails the request rather than reading as zero. -/
def Caps.at (c : Caps) (t : RequestTime) : Caps :=
  { c with reading := some t, clockMs := pure t.nowMs, appClock := pure t.appNow }

/-- **What `now` reads**: the request's reading, else `clockMs`'s second. -/
def Caps.nowIO (c : Caps) : IO Nat :=
  match c.reading with
  | some t => pure t.now
  | Option.none => (· / 1000) <$> c.clockMs

/-- **What `nowMs` reads**: the request's reading, else `clockMs`. -/
def Caps.nowMsIO (c : Caps) : IO Nat :=
  match c.reading with
  | some t => pure t.nowMs
  | Option.none => c.clockMs

/-- **The dispatcher's reading of these capabilities' clocks** — each read once.
The one call of `RequestTime.readMs` (private to `Ndugueo.RequestTime`), so
the live reading is of the very clocks a program's `now`/`nowMs`/`appNow` read.
Private, like `RequestTime.readMs`: `NdugueoNative.Server` reaches it by `import all`.
A public one would let an application read a `RequestTime` at boot and keep
it — the frozen clock this type exists to rule out. -/
private def Caps.readTime (c : Caps) : IO RequestTime :=
  RequestTime.readMs c.clockMs c.appClock

/-- **A cached read, natively** (the cached-read rule): `Derivation.runWith` at `IO`, over the
cell's `IO.Ref` and lock (`CacheMemory.native`) — ONE read transaction through
`r`, the source read only on a miss, `derive` OUTSIDE the transaction by one
request at a time per cell; a cell that holds nothing reads `c.readsWith rest`,
the model. The memory is written through `MemOp.perform` alone (private, as
`CacheMemory`'s fields are), and only by `runWith`'s miss path — which
`Ndugueo.EffectCache.runWith_model` proves holds only `Derived` values and
computes the read at every coherent snapshot. -/
@[no_expose] def Cached.runOn {α ρ : Type} (c : Cached α) (rest : c.recipe.Key → Orm.Reads ρ)
    (r : Reader) : IO (Except Orm.ReadErr (α × ρ)) :=
  match c.cell with
  | none => r.read (c.recipe.readsWith rest)
  | some mem => c.recipe.runWith (mem.native c.recipe.keyEq) r.read rest

/-- **A declared operation, natively**: by name, through `natives`; a
refusal (no primitive of that name here, or one whose wire disagrees) is
thrown — a deployment that did not bind what its routes declare answers
`500`, never a made-up value. -/
@[no_expose] def Caps.declaredOn (c : Caps) (d : Effects.Declaration) (o : d.P.Op) : IO (d.P.Ret o) := do
  match ← c.natives.perform d o with
  | .ok x => pure x
  | .error r => throw (IO.userError r.toString)

/-- **The real handlers**: the capabilities, each database transaction on a
dedicated blocking task (a `Reads` or `Txn` body cannot await, so one blocking
unit is the whole transaction — `Orm/Txn.lean`). -/
def Caps.handlers (c : Caps) : Handlers Std.Async.ContextAsync where
  read r := blocking (c.reader.read r)
  write t := blocking (c.writer.write t)
  now := liftM (m := IO) c.nowIO
  nowMs := liftM (m := IO) c.nowMsIO
  appNow := liftM (m := IO) c.appClock
  random n := liftM (m := IO) (c.entropy n)
  registered r o := blocking (r.run o)
  cachedRead q rest := blocking (q.runOn rest c.reader)
  emit e := liftM (m := IO) (c.emit e)
  declared d o := blocking (c.declaredOn d o)
  crypto o := liftM (m := IO) (c.crypto o)

/-- **A safe route's real handlers**: the reader and the clock. The writer is
not reachable from here. -/
def Caps.readHandlers (c : Caps) : ReadHandlers Std.Async.ContextAsync where
  read r := blocking (c.reader.read r)
  now := liftM (m := IO) c.nowIO
  nowMs := liftM (m := IO) c.nowMsIO
  appNow := liftM (m := IO) c.appClock
  random n := liftM (m := IO) (c.entropy n)
  registered r o := blocking (r.run o)
  cachedRead q rest := blocking (q.runOn rest c.reader)
  emit e := liftM (m := IO) (c.emit e)
  declared d o := blocking (c.declaredOn d o)
  crypto o := liftM (m := IO) (c.crypto o)

theorem Caps.handlers_toRead (c : Caps) : c.handlers.toRead = c.readHandlers := rfl

/-- **At a request's time, `now` and `nowMs` are the request's one reading**
(and so agree: `RequestTime.nowMs_div`). Regression theorems for the shape a
millisecond clock invites — a second read of the clock for `nowMs`, which
across a second boundary lies in the next second: `nowMsIO` would then not be
`pure t.nowMs`. The handlers' form is `Ndugueo.TimeTheory`'s. -/
theorem Caps.at_nowIO (c : Caps) (t : RequestTime) : (c.at t).nowIO = pure t.now := rfl

theorem Caps.at_nowMsIO (c : Caps) (t : RequestTime) : (c.at t).nowMsIO = pure t.nowMs := rfl

/-- At a request's time, the clock itself answers the request's one reading. -/
theorem Caps.at_clockMs (c : Caps) (t : RequestTime) : (c.at t).clockMs = pure t.nowMs := rfl

/-! ## The model -/

/-- **The world a program runs against**, in the model: the database's rows —
the origin server's state — the environment (the time and an entropy stream),
and the state of the OUTSIDE: every peer a registered operation talks to
(`Effects.Outside`), of a type `Ω` the outside chooses. The rows and the
outside are visible; the environment is not. -/
structure World (Ω : Type) where
  rows : Orm.Rows
  clock : Nat
  /-- **The millisecond within the second `clock`**: the world's clock is ONE
  reading, a second and a millisecond within it (`nowMs` answers their
  composition, `RequestTime.unixMs`). Not a second clock: a milliseconds field
  beside `clock` could disagree with it, and this cannot (`step_nowMs_div`). -/
  clockSub : Fin 1000 := 0
  /-- The application's clock (`appNow`). -/
  appClock : Nat
  /-- The CSPRNG's output, a byte at a time; a draw takes from the front. -/
  entropy : Nat → UInt8
  /-- The peers' state: what registered operations observe and change. -/
  outside : Ω
  /-- **What the programs emitted**, oldest first (`Effect.emit`). Neither
  visible (`World.visible`) nor environment (`env`): no operation reads it, so
  no later result depends on it — the meaning of `sink`. -/
  emitted : List Emission := []
  /-- **The deployment's AEAD key per purpose** (`Crypto.Prim.Op.aeadSeal p`
  names its key by purpose; the host resolves it): environment, like the
  clocks — no operation changes it, and a theorem about a later request
  quantifies over it. -/
  keys : Crypto.Purpose → ByteArray := fun _ => .empty

/-- `n` bytes from the front of a stream. -/
def World.draw (s : Nat → UInt8) (n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => s i⟩

/-- **A crypto primitive, in the model**: answered by the SPECIFICATION
(`Crypto.Prim.standard`) under the world's keys; a nonce or random bytes from
the front of the entropy stream, which the draw consumes. So every model answer
is a correct one (`step_crypto_answers`), and every theorem stated over
`Crypto.Prim.Answers` applies inside a route's proof. Noncomputable: the
specification does not run (formality-crypto, slice 1b). -/
noncomputable def cryptoStep {Ω : Type} : (o : Crypto.Prim.Op) → World Ω → o.Ret × World Ω
  | .sha256 _, w => (⟨_, rfl⟩, w)
  | .hmacSha256 k m, w => (Crypto.Prim.standard.hmacSha256 k m, w)
  | .aeadSeal p a pt, w =>
    let n := World.draw w.entropy Crypto.Aead.nonceBytes
    (⟨n, Crypto.Prim.standard.aesGcm.encrypt (w.keys p) n a pt⟩,
      { w with entropy := fun i => w.entropy (i + Crypto.Aead.nonceBytes) })
  | .aeadOpen p a b, w => (Crypto.Prim.standard.aesGcm.openBox (w.keys p) a b, w)
  | .rs256Verify _ _ _, w => (⟨_, rfl⟩, w)
  | .es256Verify _ _ _ _, w => (⟨_, rfl⟩, w)
  | .timingSafeEqual a b, w => (Crypto.Prim.standard.timingSafeEqual a b, w)
  | .random n, w => (World.draw w.entropy n, { w with entropy := fun i => w.entropy (i + n) })
  -- The model holds no signing key: it refuses every signature,
  -- a correct answer (`Crypto.Prim.Answers.sign`), and touches nothing.
  | .rs256Sign _ _ _, w => (none, w)
  | .es256Sign _ _ _, w => (none, w)

theorem World.draw_size (s : Nat → UInt8) (n : Nat) : (World.draw s n).size = n := by
  simp [World.draw, ByteArray.size]

/-- **Every model answer to a crypto operation is a correct one**: the
specification's, under the world's keys (`Crypto.Prim.Answers`). -/
theorem step_crypto_answers {Ω : Type} (o : Crypto.Prim.Op) (w : World Ω) :
    Crypto.Prim.Answers Crypto.Prim.standard w.keys o (cryptoStep o w).1 := by
  cases o with
  | aeadSeal p a pt => exact ⟨World.draw_size _ _, rfl⟩
  | random n => exact World.draw_size _ _
  | _ => first | rfl | trivial

/-- The answer function a model is run under: what each statement returns,
from the rows it runs against. -/
abbrev Answers := Orm.Rows → (s : Orm.Statement) → s.Result

/-- **What each operation does to the world.** A read and a write are both
run as transactions on the rows (`Orm.Txn.commitOn`), with `ans` answering
each statement from the rows it runs against — a parameter, so every theorem
holds for every answer function. The clock is read, never written; a draw
takes `n` bytes from the entropy stream and leaves the rest. A registered
operation is answered by the outside `O` — also a parameter, so every theorem
holds for every lawful outside — and touches nothing else. -/
noncomputable def step (ans : Answers) (O : Effects.Outside) : (o : Op) → World O.Ω → o.Ret × World O.Ω
  | .read r, w => let x := r.commitOn ans w.rows; (x.1, { w with rows := x.2 })
  | .write t, w => let x := t.commitOn ans w.rows; (x.1, { w with rows := x.2 })
  | .now, w => (w.clock, w)
  | .nowMs, w => (unixMs w.clock w.clockSub, w)
  | .appNow, w => (w.appClock, w)
  | .random n, w => (World.draw w.entropy n, { w with entropy := fun i => w.entropy (i + n) })
  | .registered P _ o, w =>
    let x := O.answer P o w.outside; (x.1, { w with outside := x.2 })
  | .cachedRead c rest, w => let x := (c.readsWith rest).commitOn ans w.rows; (x.1, { w with rows := x.2 })
  | .emit e, w => ((), { w with emitted := w.emitted ++ [e] })
  | .declared d o, w =>
    let x := O.answer d.P o w.outside; (x.1, { w with outside := x.2 })
  | .crypto o, w => cryptoStep o w

/-- The model, for an answer function and an outside. -/
noncomputable def model (ans : Answers) (O : Effects.Outside) : Effects.Model sig where
  State := World O.Ω
  step := step ans O

/-- **A read changes nothing**: the world after it is the world before
(`Orm.Reads.commitOn_rows`). -/
theorem step_read_rows (ans : Answers) (O : Effects.Outside) {α : Type}
    (r : Orm.Reads α) (w : World O.Ω) : (step ans O (.read r) w).2 = w := by
  show ({ w with rows := (r.commitOn ans w.rows).2 } : World O.Ω) = w
  rw [Orm.Reads.commitOn_rows]

/-- **A cached read IS its read, in the model** — on every world, for every
answer function: the memory is the interpreter's, never the model's. -/
theorem step_cachedRead (ans : Answers) (O : Effects.Outside) {α ρ : Type} (c : Cached α)
    (rest : c.recipe.Key → Orm.Reads ρ) (w : World O.Ω) :
    step ans O (.cachedRead c rest) w = step ans O (.read (c.readsWith rest)) w := rfl

/-- **An emission changes the world only by appending itself to the log.** -/
theorem step_emit (ans : Answers) (O : Effects.Outside) (e : Emission) (w : World O.Ω) :
    step ans O (.emit e) w = ((), { w with emitted := w.emitted ++ [e] }) := rfl

/-- **The environment**: the clocks and the entropy stream. Not origin state —
the world re-samples both between requests — so a theorem about a later
request quantifies over it (`Effects.Program.safe_invisible_env`). -/
noncomputable def env (ans : Answers) (O : Effects.Outside) : Effects.Environment (model ans O) where
  E := (Nat × Fin 1000) × Nat × (Nat → UInt8) × (Crypto.Purpose → ByteArray)
  get w := ((w.clock, w.clockSub), w.appClock, w.entropy, w.keys)
  set w e := { w with clock := e.1.1, clockSub := e.1.2, appClock := e.2.1, entropy := e.2.2.1, keys := e.2.2.2 }
  get_set _ _ := rfl

/-- What a later request can depend on: the origin server's state, the rows,
and the peers' state — a later request can ask a peer what an earlier one did
to it. -/
def World.visible {Ω : Type} (w : World Ω) : Orm.Rows × Ω := (w.rows, w.outside)

/-- **The classification premise, discharged** — for every answer function
and every lawful outside, relative to the environment: a read leaves the rows
as they were (`Orm.Reads.commitOn_rows`), the clock is never changed, a draw
changes only the entropy stream, and a registered operation of a non-mutating
kind leaves the outside as it was (`Effects.Outside.answer_nonMutating`: the
registration's own obligation; a cached read is its read, and a declared
operation is answered like a registered one). Its one `sink`, `emit`, changes
only `World.emitted`, which the visible state does not contain and no
operation reads — so the `sink` clause is what the model says, not what it
hides. The table `safety` is not a claim this module asks a reader to trust;
it is checked against the model here. -/
theorem wellClassified (ans : Answers) (O : Effects.Outside) :
    Effects.WellClassifiedIn (σ := sig) safety (model ans O) World.visible (env ans O) where
  observe o w h := by
    cases o with
    | read r =>
      have hw := step_read_rows ans O r (w : World O.Ω)
      show (step ans O (.read r) w).2 = { (w : World O.Ω) with
        clock := (step ans O (.read r) w).2.clock, clockSub := (step ans O (.read r) w).2.clockSub
        appClock := (step ans O (.read r) w).2.appClock
        entropy := (step ans O (.read r) w).2.entropy, keys := (step ans O (.read r) w).2.keys }
      rw [hw]
      rfl
    | write t => simp [safety] at h
    | now => rfl
    | nowMs => rfl
    | appNow => rfl
    | random n => rfl
    | registered P r o =>
      have hω := O.answer_nonMutating (o := o) (by simp_all [safety]) (w : World O.Ω).outside
      simp only [model, step, env, hω] <;> rfl
    | cachedRead c rest =>
      have hw := step_read_rows ans O (c.readsWith rest) (w : World O.Ω)
      show (step ans O (.read (c.readsWith rest)) w).2 = { (w : World O.Ω) with
        clock := (step ans O (.read (c.readsWith rest)) w).2.clock
        clockSub := (step ans O (.read (c.readsWith rest)) w).2.clockSub
        appClock := (step ans O (.read (c.readsWith rest)) w).2.appClock
        entropy := (step ans O (.read (c.readsWith rest)) w).2.entropy
        keys := (step ans O (.read (c.readsWith rest)) w).2.keys }
      rw [hw]
      rfl
    | emit e => simp [safety] at h
    | declared d o =>
      have hω := O.answer_nonMutating (o := o) (by simp_all [safety]) (w : World O.Ω).outside
      simp only [model, step, env, hω] <;> rfl
    | crypto o => cases o <;> rfl
  sink o w h := by
    cases o with
    | registered P r o =>
      have hω := O.answer_nonMutating (o := o) (by simp_all [safety]) (w : World O.Ω).outside
      simp only [model, step, World.visible, hω]
    | emit e => rfl
    | declared d o =>
      have hω := O.answer_nonMutating (o := o) (by simp_all [safety]) (w : World O.Ω).outside
      simp only [model, step, World.visible, hω]
    | crypto o => cases o <;> simp [safety, Op.kind, cryptoKind, Crypto.Prim.Op.draws] at h
    | _ => simp [safety] at h
  congr o s t hv he := by
    obtain ⟨rs, cs, xs, es, os, ms, ks⟩ := s
    obtain ⟨rt, ct, xt, et, ot, mt, kt⟩ := t
    simp only [World.visible, Prod.mk.injEq] at hv
    simp only [env, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := hv
    cases o with
    | crypto o => cases o <;> exact ⟨rfl, rfl, rfl⟩
    | _ => exact ⟨rfl, rfl, rfl⟩
  set_visible _ _ := rfl

/-! ### `compute` versus `entropy`: the classification of a crypto operation has teeth

Both kinds are `observe`, so `wellClassified` alone would not notice a crypto
operation filed under the wrong one. What separates them is the model: a
`compute` operation leaves the world exactly as it was — not even the entropy
stream moves — while a draw consumes it. So a footprint that says `compute`
promises a route that draws nothing, which a guard's footprint relies on. -/

/-- **A `compute` operation changes nothing in the model**, for every answer
function, outside and world. -/
theorem step_compute_inert (ans : Answers) (O : Effects.Outside) {o : Crypto.Prim.Op}
    (h : cryptoKind o = .compute) (w : World O.Ω) : (step ans O (.crypto o) w).2 = w := by
  cases o <;> first | rfl | simp [cryptoKind, Crypto.Prim.Op.draws] at h

/-- A crypto kind table, observed at its verdict. -/
abbrev CryptoKinds := Crypto.Prim.Op → Kind

/-- **The property**: every crypto operation a table files under `compute`
leaves the model's world unchanged. -/
def ComputeIsInert (k : CryptoKinds) : Prop :=
  ∀ (ans : Answers) (O : Effects.Outside) (o : Crypto.Prim.Op) (w : World O.Ω),
    k o = .compute → (step ans O (.crypto o) w).2 = w

/-- **`cryptoKind`'s Spec.** The plausible wrong table is "crypto is pure
computation": every primitive `compute`. It is refuted by sealing, which draws
its nonce from the entropy stream — a route that seals under it would declare
no `entropy` while consuming it. -/
noncomputable def computeSpec : Formality.Spec CryptoKinds where
  prop := ComputeIsInert
  impl := cryptoKind
  satisfies _ _ _ _ h := step_compute_inert _ _ h _
  counter := fun _ => .compute
  rejects h := by
    let w0 : World Unit := { rows := [], clock := 0, appClock := 0, entropy := fun i => i.toUInt8, outside := () }
    have := congrArg World.entropy
      (h (fun _ s => Orm.Statement.noRows s) Effects.Outside.still (.aeadSeal ⟨""⟩ .empty .empty) w0 rfl)
    have := congrFun this 0
    simp [w0, step, cryptoStep, Crypto.Aead.nonceBytes] at this

/-- **The model's millisecond clock is the seconds clock's reading**: the
second `nowMs` lies in is what `now` answers, in every world. -/
theorem step_nowMs_div (ans : Answers) (O : Effects.Outside) (w : World O.Ω) :
    (step ans O .nowMs w).1 / 1000 = (step ans O .now w).1 :=
  unixMs_div _ _

/-- Both clock reads leave the world as it was. -/
theorem step_nowMs (ans : Answers) (O : Effects.Outside) (w : World O.Ω) :
    step ans O .nowMs w = (unixMs w.clock w.clockSub, w) := rfl

/-- **One reading**, as a property of how `nowMs` is answered from a world:
the second it lies in is the world's clock, `now`'s answer. -/
def NowMsIsNowsReading (f : World Unit → Nat) : Prop := ∀ w, f w / 1000 = w.clock

/-- **`nowMs`'s Spec.** The plausible wrong answer is a SECOND reading of the
clock — what a host does that reads its seconds clock for `now` and its
millisecond clock again for `nowMs`: across a second boundary the second
reading is in the next second, `(clock + 1) * 1000 + δ`. It is refuted at the
epoch, where the two readings name seconds `0` and `1`. `impl` is the model's
answer, `step`'s (`step_nowMs`), for every answer function and outside. -/
def nowMsSpec : Formality.Spec (World Unit → Nat) where
  prop := NowMsIsNowsReading
  impl w := unixMs w.clock w.clockSub
  satisfies w := unixMs_div w.clock w.clockSub
  counter w := (w.clock + 1) * 1000
  rejects h := by
    have h0 : ((0 : Nat) + 1) * 1000 / 1000 = 0 :=
      h { rows := [], clock := 0, appClock := 0, entropy := fun _ => 0, outside := () }
    omega

/-- The model's handlers, at the state monad. -/
noncomputable def Handlers.model (ans : Answers) (O : Effects.Outside) : Handlers (StateM (World O.Ω)) where
  read r := fun w => pure (step ans O (.read r) w)
  write t := fun w => pure (step ans O (.write t) w)
  now := fun w => pure (step ans O .now w)
  nowMs := fun w => pure (step ans O .nowMs w)
  appNow := fun w => pure (step ans O .appNow w)
  random n := fun w => pure (step ans O (.random n) w)
  registered r o := fun w => pure (step ans O (.registered _ r o) w)
  cachedRead c rest := fun w => pure (step ans O (.cachedRead c rest) w)
  emit e := fun w => pure (step ans O (.emit e) w)
  declared d o := fun w => pure (step ans O (.declared d o) w)
  crypto o := fun w => pure (step ans O (.crypto o) w)

/-- **`exec` at the model is `run`.** -/
theorem exec_model (ans : Answers) (O : Effects.Outside) {α : Type} (p : Program ε α)
    (w : World O.Ω) : (exec (Handlers.model ans O) p).run w = p.run (model ans O) w := by
  have : (Handlers.model ans O).op = fun o w => ((model ans O).step o w : o.Ret × World O.Ω) := by
    funext o w; cases o <;> rfl
  unfold exec
  rw [this]
  exact Effects.Program.interp_stateM (model ans O) p w

/-- **`execSafe` at the model is `run`.** -/
theorem execSafe_model (ans : Answers) (O : Effects.Outside)
    (hε : Effects.NoMutate safety ε) {α : Type} (p : Program ε α) (w : World O.Ω) :
    (execSafe (Handlers.model ans O).toRead hε p).run w = p.run (model ans O) w := by
  unfold execSafe
  refine Effects.Program.interpIn_stateM (model ans O) p _ ?_ w
  intro o
  cases o with
  | read r => intro _ _; rfl
  | write t => intro h; exact absurd rfl (hε _ h)
  | now => intro _ _; rfl
  | nowMs => intro _ _; rfl
  | appNow => intro _ _; rfl
  | random n => intro _ _; rfl
  | registered P r o => intro _ _; rfl
  | cachedRead c rest => intro _ _; rfl
  | emit e => intro _ _; rfl
  | declared d o => intro _ _; rfl
  | crypto o => intro _ _; rfl

end Effect

end Ndugueo
