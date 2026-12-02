-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Ready
public import Spec
public meta import Std.Net.Addr -- shake: keep (`native_decide` evaluates `Std.Net.IPv4Addr` in the `BaseUrl` spot checks)
import KernelDecide
public meta import KernelDecide
import all Ndugueo.Diagnostics
import all Ndugueo.Error
import all Ndugueo.OpenApi
import all Ndugueo.Origin
import all Ndugueo.Reads
import all Ndugueo.Ready
import all Ndugueo.Route
import all Ndugueo.Schema
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section

/-!
# What is proved about the startup gate, and what is NOT

`Ndugueo.Ready`'s central claim is a **made-unrepresentable** one: `runReady`
takes a `Ready cfg α`, the constructor is `private`, and `Ready.check` — the
only mint — runs the application's precondition first. There is no theorem here
for that, and there should not be: a theorem would quantify over `Ready` values,
and if a `Ready` could be forged the theorem would be true while the server
still started unchecked. The type is what makes the property vacuity-proof, so
the type is where the guarantee belongs. `Mock.Theory` records the same
reasoning about `Signer`, and it is the reasoning that decides which half of
this file is code and which half is prose.

What is left over is what this file proves. Three things survived the question
"could a plausible implementation get this wrong while still typechecking?",
and one candidate did not — it is recorded in `§ The theorem not written`
because a rejected theorem is as much a finding as an accepted one.
-/

namespace Ndugueo
namespace ReadyTheory

open Formality

/-! ## 1. A failed precondition yields no `Ready`

### Why this is not vacuous, which was the first thing to check

`Ready.check` is `IO`-valued, and an `IO` action's result is not a term a
theorem can inspect — the friction `Mock.Theory` and `Ndugueo.Theory.refusalSpec`
both hit. So the property is stated one layer down, over the **decision**: the
function from a precondition's outcome to what the server does with it.

That is not a reformulation for convenience. It is where the plausible mistake
lives. `Ready.check`'s body is

```lean
match ← check with
| .ok a    => return .ok (Ready.mk a)
| .error e => return .error e
```

and the mistake available to whoever writes that is in the **second** line, not
the first: `| .error _ => return .ok (Ready.mk default)`. It typechecks the
moment `α` has an `Inhabited` instance, which `Unit` does, which every
`Ready cfg Unit` app has. That is `startAnywayDecision` below, and it is the
reason this section exists rather than being waved away as "the type handles
it".
-/

/-- What a gate decides, given a precondition's outcome: `none` means refuse,
`some a` means serve with this evidence.

Stated over `Option α` rather than over `Ready`, because `Ready`'s constructor
is private and a counterexample must be *writable* to be a counterexample. A
`counter` that cannot be constructed proves nothing about what a caller could
do; it proves only that this file is inside the privacy boundary. Phrasing the
decision over the payload keeps the counterexample honest — it is exactly the
implementation someone with access to `Ready.mk` would write, and the person
with that access is whoever next edits `Ndugueo/Ready.lean`. -/
abbrev GateDecision (α : Type) := Except StartupError α → Option α

/-- **The rule: a failed precondition must not yield evidence.**

Quantified over every `StartupError`, so it is not a claim about one failure —
a missing database, an unusable key and an unreachable peer are all covered. -/
def RefusesOnFailure {α : Type} (d : GateDecision α) : Prop :=
  ∀ e : StartupError, d (Except.error e) = Option.none

/-- The real decision, and the one `Ready.check` implements: evidence only from
the `.ok` branch. -/
def realDecision {α : Type} : GateDecision α
  | Except.ok a => some a
  | Except.error _ => Option.none

theorem realDecision_refuses {α : Type} : RefusesOnFailure (@realDecision α) := by
  intro e; rfl

/-- **The plausible wrong implementation.**

"The check failed but we have a default, start anyway and log it" — which is
what `Inhabited` makes available and what a reviewer optimising for uptime asks
for. It reproduces the original defect exactly: the port binds, and the app
serves against evidence nothing established.

`Unit` is the instantiation that matters, because `Ready cfg Unit` is the shape
of every app whose precondition is a *probe* rather than a load — the
reachability case — and there `default : Unit` is not even suspicious-looking.
That is what makes this the refactor someone would really make rather than a
strawman. -/
def startAnywayDecision {α : Type} [Inhabited α] : GateDecision α
  | Except.ok a => some a
  | Except.error _ => some default

/-- **The negative half.** -/
theorem startAnywayDecision_violates :
    ¬ RefusesOnFailure (@startAnywayDecision Unit _) := by
  intro h
  have := h { precondition := "database schema", detail := "drift", remedy := "" }
  simp [startAnywayDecision] at this

/-- **The spec, bundled.** `Formality.Spec` requires the rejected implementation
as a field, so this cannot be written without exhibiting one. -/
def gateSpec : Spec (GateDecision Unit) :=
  { prop := RefusesOnFailure
  , impl := realDecision
  , satisfies := realDecision_refuses
  , counter := startAnywayDecision
  , rejects := startAnywayDecision_violates }

/-- The two decisions agree wherever the distinction does not arise, so
`gateSpec` isolates the real difference rather than reflecting two functions
that differ everywhere. Without this, a `counter` of `fun _ => some default`
would satisfy the structure while saying nothing about the `.ok` path. -/
theorem gate_agrees_on_success (a : Unit) :
    realDecision (Except.ok a) = startAnywayDecision (Except.ok a) := rfl

/-! ## 2. Composition short-circuits, and reports the FIRST failure

`Precondition.andThen` sequences, and the reason is in its docstring: an app
cannot check its schema before it has opened its database, so a gate
that ran both and reported both would report a consequence beside its cause.

The plausible wrong implementation is not "run them in the wrong order" — nobody
writes that. It is **collect both errors and report them together**, which is
what a linter does, is friendlier, and is what a reviewer will suggest. So the
property has to be about *which* error comes out. -/

/-- A composition strategy, stated over the outcomes rather than over `IO`, for
the reason § 1 gives. -/
abbrev Compose := Except StartupError Unit → Except StartupError Unit
    → Except StartupError Unit

/-- **The rule: when the first precondition fails, its error is what surfaces —
whatever the second did.**

The `∀ second` is the load-bearing quantifier. A strategy that reported the
first error only when the second succeeded would satisfy a weaker statement and
still tell an operator to go and fix a consequence. -/
def ReportsFirstFailure (c : Compose) : Prop :=
  ∀ (e : StartupError) (second : Except StartupError Unit),
    c (Except.error e) second = Except.error e

/-- What `Precondition.andThen` does, as a value. -/
def sequential : Compose
  | Except.error e, _ => Except.error e
  | Except.ok _, r => r

theorem sequential_reports_first : ReportsFirstFailure sequential := by
  intro e second; rfl

/-- **The plausible wrong implementation**: run both regardless and report the
*last* error seen, which is what a naive "collect them all then take the worst"
collapses to. A blog app's shape makes this concrete — open the database
(fails), verify the schema against the connection you do not have (also fails),
and the operator is shown the schema error. -/
def lastErrorWins : Compose
  | first, Except.ok _ => first
  | _, Except.error e => Except.error e

theorem lastErrorWins_violates : ¬ ReportsFirstFailure lastErrorWins := by
  intro h
  have := h { precondition := "database", detail := "no such file", remedy := "" }
             (Except.error { precondition := "schema", detail := "drift", remedy := "" })
  simp [lastErrorWins] at this

def composeSpec : Spec Compose :=
  { prop := ReportsFirstFailure
  , impl := sequential
  , satisfies := sequential_reports_first
  , counter := lastErrorWins
  , rejects := lastErrorWins_violates }

/-- And they agree when nothing fails, so the spec is not separating two
strategies that differ on every input. -/
theorem compose_agrees_on_success :
    sequential (Except.ok ()) (Except.ok ()) = lastErrorWins (Except.ok ()) (Except.ok ()) := rfl

/-! ## 3. `Bind` refuses exactly what `parseIPv4` refuses

The framework's own precondition, and the fourth instance of the pattern: `run`
took `host : String`, parsed it inside, and threw. These theorems say the
capability has not quietly widened what is accepted — a `Bind` that accepted
`"localhost"` by falling back to loopback would be the `parseIPv4` silent-success
defect returning through a new door, and that defect has its own regression
theorems in `Ndugueo.Theory` for exactly this reason. -/

theorem bind_rejects_non_dotted_quad :
    (Bind.parse? "localhost" 8100).isNone = true
    ∧ (Bind.parse? "256.0.0.1" 8100).isNone = true
    ∧ (Bind.parse? "1.2.3" 8100).isNone = true
    ∧ (Bind.parse? "" 8100).isNone = true := by
  kernel_decide

/-- And it accepts what it should, so the refusals above are not a `Bind` that
refuses everything. Both halves are needed: this tree has already found three
gates passing vacuously. -/
theorem bind_accepts_dotted_quad :
    (Bind.parse? "127.0.0.1" 8100).isSome = true
    ∧ (Bind.parse? "0.0.0.0" 8100).isSome = true := by
  kernel_decide

/-- The retained `host` is the string the operator wrote, not a re-rendering of
the parsed address. A `Bind` whose `origin` said `127.0.0.1` when the operator
asked for `0.0.0.0` is the shape of the original `run` defect: a log line
claiming something the listener did not do. -/
theorem bind_origin_is_what_was_asked_for :
    (Bind.parse? "0.0.0.0" 9000).map Bind.origin = some "http://0.0.0.0:9000" := by
  kernel_decide

/-- The default is loopback, and it is the *same* loopback `parse?` produces.
Two constructors for one address is two facts that can drift, and this one is
easy to drift: `Bind.loopback` writes the octets out by hand because it has no
string to parse, so nothing but this theorem stops the two from disagreeing.

Quantified over every port rather than checked at one, which is what forced it
to be a real proof: `native_decide` cannot close a goal with a free variable,
and the honest response was to prove it rather than to weaken the statement to
a port someone picked. The proof is `rfl` after reducing `parseIPv4` on the
literal, which is the whole content — the two constructions really are the same
term once the parse has run. -/
theorem loopback_agrees_with_parse (port : UInt16) :
    some (Bind.loopback port) = Bind.parse? "127.0.0.1" port := by
  have h : parseIPv4 "127.0.0.1" = some (Std.Net.IPv4Addr.ofParts 127 0 0 1) := by
    kernel_decide
  simp [Bind.parse?, Bind.loopback, h]

/-! ## 3a. `BaseUrl` has no default — the 2026-09-16 regression theorems

The defect these pin, in one line: two applications each read
`getEnvOr "…_BASE_URL" s!"http://localhost:{port}"`, so an unset variable
produced a **plausible but invented** public address. It survived startup,
disagreed with the bound `127.0.0.1` on cookie scope, and failed three redirects
later in another package as *"no pending login for this state."*

The first repair considered was to derive the base URL from the `Bind`. These
theorems exist partly to record why that was **rejected**: it reconciles two
values, when the real finding is that the process does not hold the fact at all.
Behind a proxy a derived answer is confidently wrong, which is the same defect
wearing better clothes.

So the property is not *"the advertised host equals the bound host"* — that is
false for any real deployment. It is the stronger and simpler one: **there is no
way to obtain a `BaseUrl` without an explicit value.** -/

/-- **The regression theorem. No input to `require` invents a base URL.**

Quantified over the variable name, which is what makes it a theorem rather than
a test: at *no* call site, for *no* variable, does an unset environment variable
yield a `BaseUrl`. The `getEnvOr` shape cannot be reconstructed.

This is the one that would have stopped the incident. Under it, the two sites
could not have started at all without being told their own address — the failure
would have been a refusal to bind, naming the unset variable, instead of a login
that broke in a different package. -/
theorem baseUrl_absent_is_refused (varName : String) :
    ∀ b, BaseUrl.require varName none ≠ .ok b := by
  intro b
  simp [BaseUrl.require]

/-- The refusal is not vacuous: a value the operator DID supply is accepted.

Both halves are needed. A `require` that refused everything would satisfy the
theorem above and be useless, and this tree has already found three gates
passing vacuously. -/
theorem baseUrl_present_is_accepted :
    (BaseUrl.require "RL_BASE_URL" (some "http://127.0.0.1:19821")).toOption.isSome = true
    ∧ (BaseUrl.require "RL_BASE_URL"
        (some "https://app.example.com")).toOption.isSome = true := by
  native_decide

/-- **The counter-implementation, in the discipline `Formality.Spec` asks for:
the mistake that was actually made.**

This is `getEnvOr` — the literal shape one site used before
the fix, reconstructed here so the property has something to reject. It is not a
strawman; it is the line that was in the tree, and every part of it reads as
reasonable. -/
def inventingRequire (_varName : String) (opt : Option String) (port : UInt16)
    : Except StartupError BaseUrl :=
  match opt with
  -- THE DEFECT: a fact the process does not have, supplied anyway.
  | none => match BaseUrl.parse? s!"http://localhost:{port}" with
            | some b => .ok b
            | none => .error { precondition := "public base URL", detail := "unreachable" }
  | some raw => match BaseUrl.parse? raw with
                | some b => .ok b
                | none => .error { precondition := "public base URL", detail := raw }

/-- **The property has teeth: it rejects the implementation that was shipped.**

`baseUrl_absent_is_refused` holds of `BaseUrl.require` and provably **fails** of
`inventingRequire`. That is the separation `Formality.Spec`'s `counter` field
exists to force, obtained here without the dependency — `ndugueo` does
not depend on the build gate, and adding one for a single structure is the
ceremony `Spec`'s own docstring warns against.

Note what this rules out that a test could not: not "the default was
`localhost`" — which a reviewer would fix by changing it to `127.0.0.1`, leaving
the defect intact — but **the existence of any fallback at all**.

The witness is never written down, and it **cannot be**: `BaseUrl.mk` is
`private`, so neither a constructor application nor `⟨…⟩` elaborates here. The
proof instead destructs the value `inventingRequire` itself produced. That is
the encapsulation which makes `baseUrl_absent_is_refused` worth proving, charging
this proof two extra lines — the trade working as intended, and worth recording
because the obvious phrasing does not compile. -/
theorem inventing_is_rejected :
    ¬ (∀ b, inventingRequire "RL_BASE_URL" none 19821 ≠ .ok b) := by
  intro h
  -- `inventingRequire` on an unset variable succeeds: it manufactures the very
  -- base URL the process had no way to know. Whatever that value is, `h` says
  -- the result cannot equal `.ok` of it — so producing it is the contradiction.
  have hb : (inventingRequire "RL_BASE_URL" none 19821).toOption.isSome = true := by
    native_decide
  match hres : inventingRequire "RL_BASE_URL" none 19821 with
  | .ok b => exact h b hres
  | .error _ => rw [hres] at hb; simp [Except.toOption] at hb

/-- A trailing slash is refused rather than trimmed, and a path is refused.

A provider compares `redirect_uri` **byte for byte** (RFC 6749 §3.1.2), so
`…:8200` and `…:8200/` differing only in a character a trim would hide is a
login that fails at the provider with a message about an unregistered URI. One
spelling, refused loudly, beats two quietly merged. -/
theorem baseUrl_rejects_trailing_slash_and_path :
    (BaseUrl.parse? "http://127.0.0.1:8200/").isNone = true
    ∧ (BaseUrl.parse? "http://127.0.0.1:8200/app").isNone = true
    ∧ (BaseUrl.parse? "127.0.0.1:8200").isNone = true
    ∧ (BaseUrl.parse? "ftp://127.0.0.1:8200").isNone = true
    ∧ (BaseUrl.parse? "").isNone = true := by
  native_decide

/-- The URL built from a base is the base plus the path, with no second
formatting fact in between. This is what makes the `redirect_uri` sent to the
provider and the address the browser lands on one value. -/
theorem baseUrl_url_is_concatenation :
    (BaseUrl.parse? "http://127.0.0.1:19821").map (BaseUrl.url · "/callback")
      = some "http://127.0.0.1:19821/callback" := by
  native_decide

/-- **The cookie-scope diagnostic fires on exactly the 2026-09-16
configuration**, and stays quiet on the ones that are fine.

The third conjunct is the one that keeps this from being over-eager: a proxied
deployment advertises a name it did not bind, which is correct and must not
warn. That is why this is a diagnostic and not a gate — refusing here would
break a real deployment. -/
theorem mismatch_warns_on_the_incident :
    ((BaseUrl.parse? "http://localhost:19821").map
      (fun b => (BaseUrl.mismatchWarning? b (Bind.loopback 19821)).isSome))
        = some true
    ∧ ((BaseUrl.parse? "http://127.0.0.1:19821").map
      (fun b => (BaseUrl.mismatchWarning? b (Bind.loopback 19821)).isSome))
        = some false
    ∧ ((BaseUrl.parse? "https://app.example.com").map
      (fun b => (BaseUrl.mismatchWarning? b (Bind.loopback 19821)).isSome))
        = some false := by
  native_decide

/-! ## 4. A refusal says what to do about it

Not a deep property, and included because the 2026-09-14 incident turned on it.
The message the app produced was correct, precise, and unactionable:
`Connection refused` meant nothing without knowing a Docker container fronted
that port. `StartupError.remedy` exists to carry that, and these theorems say it
actually reaches the output — a `remedy` field that `message` ignored would be a
comment with a type. -/

theorem message_carries_remedy :
    StartupError.message
        { precondition := "provider reachable", detail := "x:9443: refused"
        , remedy := "is the rp-tls container running?" }
      = "precondition failed: provider reachable: x:9443: refused\n  try: is the rp-tls container running?" := by
  rfl

/-- An absent remedy adds no empty line — a trailing `try:` with nothing after
it reads as truncated output and sends an operator looking for the rest. -/
theorem message_omits_absent_remedy :
    StartupError.message { precondition := "schema", detail := "drift", remedy := "" }
      = "precondition failed: schema: drift" := by
  rfl

/-- Distinct preconditions stay distinct in the output. `Mock.Theory` records
why this is worth a theorem: the field failure was `opensslUnavailable` while
every initial hypothesis was `keyUnusable`, and an operator shown only
"startup failed" spends the evening on the wrong one. -/
theorem distinct_preconditions_read_differently :
    StartupError.message { precondition := "database schema", detail := "d" }
      ≠ StartupError.message { precondition := "signing key", detail := "d" } := by
  decide

/-! ## The mutation that SURVIVED, and what it means

Seven mutations were run against this design on 2026-09-14, with every `.olean`
under `Ndugueo/` deleted first — a stale one has already made a mutation suite
in this tree report "all killed" while measuring a corrupt import, and a suite
that cannot be wrong is not a suite.

| # | mutation | result |
|---|---|---|
| M1 | `Ready.check` fabricates `default` evidence on failure | killed |
| M2 | `realDecision` becomes the lenient gate | killed — `realDecision_refuses` |
| M3 | `sequential` reports the last error, not the first | killed — `sequential_reports_first` |
| M4 | `Bind.parse?` falls back to loopback for an unparseable host | killed — `bind_rejects_non_dotted_quad` |
| M5 | **`runReady` ignores `cfg` and binds `:1` instead** | **SURVIVED** |
| M6 | `serveWithPreconditions` logs and returns `0` on failure | SURVIVED |
| M7 | `StartupError.message` drops the remedy | killed — `message_carries_remedy` |
| M8 | `message` drops the precondition name | killed — `message_carries_remedy` |

**M1 is killed for a weaker reason than it looks.** It does not fail at a
theorem; it fails because fabricating evidence needs `[Inhabited α]`, which
`Ready.check` does not ask for, so the mutation cannot be written without also
widening the signature. That is a real obstacle and a shallow one — the widening
is a one-line edit a reviewer would wave through. It is why `gateSpec` exists
anyway: M2 runs the same mutation at the layer where it *is* writable, and there
it is killed by a proof.

### M5, which is the finding

`runReady` receives a `Ready cfg α` and binds `cfg.socketAddress`. Replacing
that with `(Bind.loopback 1).socketAddress` — a well-typed edit, no signature
change, no `sorry` — **builds green**. The evidence is demanded, held, and then
ignored.

This is the project's rule appearing in a new place: *you cannot prove that a
function is called*, and here not even that a value in scope is used. `runReady`
returns `IO Unit`, so no property of its result can distinguish a listener on
`cfg` from a listener on anything else. Two theorems in this tree have already
been written against exactly this wall and both survived reverting the code they
claimed to pin.

**What this costs and what it does not.** M5 does not reopen the incidents this
module was built for — a server bound to the wrong *port* fails visibly and
immediately, which is the opposite of the silent-500 class. What it does mean is
that the guarantee is precisely *"the check ran before `runReady` was called"*
and not *"the server that is listening is the one the check was for"*. The `cfg`
index buys the first and not the second, and a reader who assumed otherwise
would be assuming more than the type says. Recording it here rather than
shipping a design that reads stronger than it is.

**What would close it** is not a theorem. It is an effect-typed dispatcher where
binding a socket is an operation the type tracks, so `serveOn` could require the
address it binds to be the one the evidence names. That is `formality-effects`,
which this tree's plan already names, and it is the same answer `Ndugueo.Theory`
reaches for the `perRequest` gap. Two independent findings pointing at one
missing layer is the useful part of the result.

TheoDD-comment-required: not provable — "the address bound is the address the
  evidence was established for" is a property of an `IO` action's effects, not
  of any term, and Lean 4.33 has no effect discipline that could state it.
  Covered by `runReady`'s body being three tokens long with `cfg` its only
  source of an address, and by this table, which has been *seen to fail* for
  five of its eight rows and seen not to fail for two — both facts load-bearing,
  because a check never seen to fail is not yet a check.

### M6, which is honest rather than surprising

`serveWithPreconditions` returning `0` on a failed check is a real mutation and
nothing catches it. But note what it cannot do: it cannot *serve*. There is no
`Ready` on that branch and therefore no way to reach `runReady`, so the worst
available mutation turns a refusal into a silent clean exit — visible as "the
server is not there" rather than as "the server is there and wrong". That is the
failure direction this module is for, and it is the difference between M6 and
the incidents in the header. Left unpinned deliberately: a theorem about the
exit code would constrain a number, not the thing that matters.

## The theorem not written

A fourth property was drafted and discarded, and recording it is more useful
than a fourth `Spec` that says nothing.

**The draft:** *"`runReady` does not bind a socket before the check has run."*

**Why it cannot be written.** `runReady` returns an `IO Unit`, and whether that
action opened a socket is not visible in the term. This is the project's rule
verbatim — *you cannot prove that a function is called* — and the tree has
already paid for ignoring it twice, with two true, kernel-checked theorems that
kept passing after the dispatcher they claimed to pin was reverted.

**Why nothing is lost.** The property the draft was reaching for is carried by
the *type*: `runReady`'s second argument is a `Ready cfg α`, so the check has
run before the call is even made — not because `runReady` is well behaved, but
because the caller could not have produced its argument otherwise. That is
strictly stronger than the theorem would have been, which is the general reason
"made unrepresentable" outranks "regression theorem added" in the project's
list.

The test the project gives for whether a property has teeth — *does violating it
change something observable in the result?* — answers this cleanly. Violating
"the check ran" changes nothing observable about `runReady`'s result, so no
proof effort would have pinned it. Violating "a failed check yields no
evidence" changes `realDecision`'s output, so § 1 is provable. The two questions
have different answers, and the file is split along exactly that line.

TheoDD-comment-required: made unrepresentable — the central claim (`runReady`
  cannot be called without a `Ready`, and `Ready` cannot exist without the
  check having run) is carried by `Ready`'s `private mk ::` and its single
  mint, so no theorem is offered for it and none would be stronger. The three
  residues that a *plausible implementation* could still get wrong — a gate
  that fabricates evidence on failure, a composition that reports the wrong
  error, a `Bind` that widens what `parseIPv4` accepts — are pinned above, two
  of them as `Formality.Spec`s with the refactor someone would really make as
  the `counter`.
-/

/-! ## Axiom audit -/

#print axioms realDecision_refuses
#print axioms startAnywayDecision_violates
#print axioms gate_agrees_on_success
#print axioms sequential_reports_first
#print axioms lastErrorWins_violates
#print axioms compose_agrees_on_success
#print axioms bind_rejects_non_dotted_quad
#print axioms bind_accepts_dotted_quad
#print axioms bind_origin_is_what_was_asked_for
#print axioms loopback_agrees_with_parse
-- The 2026-09-16 base-URL theorems. Listed here deliberately: an audit that
-- omits the newest theorems is the "audit whose library excluded 27 of the
-- theorems it was supposed to cover" the project records, and adding a
-- theorem without adding its line is how that happens.
#print axioms baseUrl_absent_is_refused
#print axioms baseUrl_present_is_accepted
#print axioms inventing_is_rejected
#print axioms baseUrl_rejects_trailing_slash_and_path
#print axioms baseUrl_url_is_concatenation
#print axioms mismatch_warns_on_the_incident
#print axioms message_carries_remedy
#print axioms message_omits_absent_remedy
#print axioms distinct_preconditions_read_differently

end ReadyTheory
end Ndugueo
