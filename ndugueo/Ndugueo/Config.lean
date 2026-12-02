-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Ready
public import Ndugueo.Diagnostics
public import Std.Do.Triple.SpecLemmas

public section
@[expose] section

/-!
# `Ndugueo.Config` — configuration in which a default is not expressible

*Built 2026-09-16, after the third instance of one defect was found by clicking
a link.*

## The defect, in three instances

Every one has the same shape: `getEnvOr KEY fallback`, where the fallback
**invents a fact the process cannot know**. The invented answer is plausible
enough to survive startup and fail much later, somewhere confusing.

| site | the invented fact | how it failed |
|---|---|---|
| a site's `Main.lean` | `BASE_URL` ← `http://localhost:{port}` | the deployment layer binds and advertises `127.0.0.1`. **Browsers scope cookies by origin and treat those as different**, so the OAuth state cookie was never sent back and the callback failed with *"no pending login for this state"* — an accurate message about a configuration that was invented. |
| two sites | `MOCK_BACKCHANNEL` ← a fixed `https://localhost:9443` | the container behind it had been dead three days. The server started happily; login was rejected. |
| a mock authorization server | the key check used `pathExists` — defaulting to *"the key is fine"* | it failed at the first request with a bare `500`, under a comment promising it would fail at startup. |

**A default that is wrong fails loudly. A default that is plausible-but-wrong is
the defect**, because it makes a missing fact look like a present one.

## Why this is the framework's problem and not three app bugs

Ndugueo provided **no configuration layer at all** — grep confirmed it: the only
`getEnv` occurrences under `Ndugueo/` were macro elaboration in `Deriving.lean`
and `Attr.lean`, unrelated to runtime config. So three applications
each wrote their **own** `def getEnvOr`, and each independently
reproduced the same hazard. Three authors invented the same defect because the
framework never offered anything better.

That is the finding. One missing type, not three app bugs.

## The rule: a setting is required, or it does not exist

The first draft of this module drew a line between settings that may have
defaults (a port, a log level, a database filename) and settings that may not (a
public base URL, a peer's address, a key). The line was rejected:

> *"i dont see the use for defaults in general, its an outdated concept."*

Tested against the three cases that line was drawn to protect, he is right, and
the rule that replaces it is both simpler and stronger:

* **The listen port.** The deployment layer already assigns ports per instance,
  and a defaulted `8200` is exactly what made two stacks collide before it
  existed. A default here means *"someone else decided"*, which is the objection.
* **A log level.** Genuinely inert — but "nothing breaks if it is wrong" is the
  weakest imaginable argument for keeping an entire mechanism.
* **A database filename.** Defaults to a **relative path**, so *where the process
  happened to be started* silently decides where the data lives. The same
  invisibility as the base URL, slower to bite.

One inert example and two that have already caused problems here. So:
**`Setting.defaulted` does not exist.** There is no bucket to assign a new
setting to, no judgement call at the type level, and no argument six months from
now about whether something is "really" defaultable.

What this buys beyond the removed defect: **the value moves to where it
belongs.** What was a default becomes an explicit value in the stack
declaration, which is where the deployment layer already puts ports, databases
and keys (its per-instance declaration wires all three today). The fact
stops being invented by the process and starts being stated by whoever actually
knows it.

### The cost, stated rather than hidden

Every app needs every value supplied, so `compose` must carry them all, and a
human running a binary directly has more to type or more to script.

**That case is precisely the one that has been breaking.** All three incidents
came from a hand-started server inheriting invented defaults, so the friction is
pointing at something real. But a design whose cost is unstated reads as a
design whose cost was not noticed, so: the cost is real, it falls on the
hand-start path, and it is the price of that path no longer being able to lie.

## `derived` is not a default, and the difference is the whole distinction

Two constructors besides `required` exist — `derived`, here, and `optional`
(2026-11-10, with `Ndugueo.Settings`; its docstring says why it is not one
either) — and each took some care to decide it is not a default wearing
another name.

```
Setting.required "RL_BASE_URL"                        -- the operator must say
Setting.derived  "RL_SESSION_KEY" reason generate     -- the process makes it true
```

A **default** answers an unknowable question with a guess that may be wrong.
`http://localhost:8200` is a *claim about how a browser reaches this process*,
and the process has no way to check it; something else in the world decides
whether it is true, and it was false.

A **derived** value is different in kind: the process manufactures it and
*thereby makes the fact true*. `Crypto.randomBytes 32` does not guess at a
session key — after it runs, that genuinely **is** the key, it genuinely signs
those sessions, and nothing elsewhere in the world can disagree. There is no
external fact for it to be wrong about.

The test, and it is mechanical: **can anything outside this process contradict
the value?** If yes it is a guess and must be `required`. If no, the process is
the authority and may derive it.

`derived` takes a **reason string**, the way `Tls.Policy.insecure` and
`Transport.plaintext` already do, so every use is greppable and a reviewer sees
the claim being made. The reason is also logged at startup, so an operator reads
*why* a value they did not supply exists. That is what keeps `derived` from
becoming the loophole `defaulted` would have been: it costs a sentence, and the
sentence is about authority rather than convenience.

## Why the errors accumulate

`load` collects **every** problem rather than stopping at the first, because
the alternative is: fix `RL_BASE_URL`, restart, learn `RL_MOCK_URL` is also
missing, fix, restart, learn `RL_DB` is missing. Three boots to learn what one
could have told you — the same reason a compiler reports all type errors rather
than stopping at the first.

This borrows the accumulating applicative from the runtime package's
`Runtime.Config`, which had the idea first. It is
reimplemented here rather than depended on for one reason: `Runtime.Config`
offers `strD`, `natD`, `boolD` and `port` — **four defaulting readers**, which
is the API this module exists to refuse. Depending on it would put the defect
back on the path it was removed from. The overlap is about forty lines and the
divergence is the point of the work.

TheoDD-comment-required: made unrepresentable — `Setting` has no constructor
  taking a fallback value, so `getEnvOr "RL_BASE_URL" "http://localhost:8200"`
  has no counterpart on this API: there is no function to call and no argument
  position to put the string in. The defect has no inhabitant rather than being
  ruled out by a review comment or a theorem someone must remember to apply.
  The residue — that a *supplied* value may still be wrong — is **not provable**
  and is treated under `What a type cannot do` below.

## What a type cannot do

A type can force a caller to supply a value. **It cannot make the value
correct.** An operator who sets `RL_BASE_URL=http://wrong-host:1234` still gets
a broken login, and this module will start the server without complaint, because
nothing in this process can check a claim about how a browser reaches it.

What is removed is the **silent** default — the part that made the fault
invisible. Before, the fact was invented by a process with no authority to
invent it and no record that it had. Now the fact is stated by whoever deployed
the thing, it appears in the startup log, and a wrong one is a wrong answer to a
question that was actually asked.

That is a real narrowing and not a closure, and the difference is worth being
precise about: **this converts an invisible failure into a visible one, and
converts nothing into a correct one.**
-/

namespace Ndugueo

/-! ## 1. What can be wrong with one setting -/

/--
A setting that could not be read.

Carries the key name and, for `invalid`, what was expected — **never the value**,
because an invalid value may itself be a secret. A malformed password is still a
password, and it would end up in the startup error that gets logged. This is
`Runtime.ConfigError`'s rule and it is right.
-/
inductive ConfigError where
  /-- Required, and not set. -/
  | missing (key : String) (what : String) (remedy : String)
  /-- Set, but not usable as the type asked for. -/
  | invalid (key : String) (reason : String)
deriving Repr, DecidableEq, Inhabited

/-- One line, for the refusal an operator reads.

`what` and `remedy` are carried because `RL_BASE_URL: required, but not set` is
true, unactionable, and exactly the shape of message the 2026-09-14 incident
produced. An operator needs to know *what the value is for* before they can
supply one. -/
def ConfigError.render : ConfigError → String
  | .missing k what remedy =>
      let base := s!"  {k}: required, but not set\n      it is: {what}"
      if remedy.isEmpty then base else base ++ s!"\n      set it to: {remedy}"
  | .invalid k r => s!"  {k}: {r}"

/-! ## 2. Accumulation

`Validated` is `Except` with an accumulating applicative. The `.errors, .errors`
case concatenating rather than picking one is the single line that turns three
restarts into one.

A `Monad` instance is deliberately **not** provided: `bind` cannot accumulate
(the second computation does not exist until the first succeeds), and having one
in scope would let `do`-notation silently short-circuit — reintroducing the
defect this section exists to fix, invisibly. `Runtime.Config` records the same
reasoning and it is worth repeating rather than cross-referencing. -/

/-- Either the value, or **every** error. -/
inductive Validated (α : Type) where
  | ok (value : α)
  | errors (es : List ConfigError)
deriving Repr, Inhabited, DecidableEq

namespace Validated

def map (f : α → β) : Validated α → Validated β
  | .ok a => .ok (f a)
  | .errors es => .errors es

/-- **The accumulating `seq`.** Note the last case concatenates. -/
def seq : Validated (α → β) → Validated α → Validated β
  | .ok f, .ok a => .ok (f a)
  | .ok _, .errors es => .errors es
  | .errors es, .ok _ => .errors es
  | .errors e1, .errors e2 => .errors (e1 ++ e2)

instance : Functor Validated where map := Validated.map
instance : Applicative Validated where
  pure := .ok
  seq f a := Validated.seq f (a ())

end Validated

/-! ## 3. `Setting` — the type with no default

### The shape, and why two constructors rather than one function

The alternative considered and rejected was a single reader with an optional
fallback argument:

```lean
def get (key : String) (fallback : Option String := none) : ...
```

It is wrong for the reason the whole module exists: the fallback is *available*
at every call site, so writing the defect stays a matter of remembering not to.
An optional argument is a default with extra steps.

With two constructors and no `defaulted`, there is no overload that accepts a
fallback for a setting the process cannot know — the argument position does not
exist. That is the `Tls.Policy` move: replacing `insecureTls : Bool` with a type
*"removed four call sites that each had to remember to branch — the best
outcome, because there is nothing left to forget."*
-/

/--
**A declared setting.** Either the operator supplies it, or the process
manufactures it and says why it has the authority to, or the process runs
without it and says what its absence means.

There is deliberately no `defaulted`: no constructor takes a fallback VALUE.
`optional`'s `unset` is prose an operator reads, not a value a reader returns. See the module
docstring for why the knowable/unknowable line was drawn and then abandoned in
favour of the simpler rule.
-/
inductive Setting where
  /--
  **The operator must supply it.** Absence stops the server before it binds.

  `what` says what the value is for and `remedy` says what a plausible one looks
  like; both appear in the refusal, because a message naming a variable an
  operator has never heard of is precise and useless.
  -/
  | required (key : String) (what : String) (remedy : String := "")
  /--
  **The process manufactures it, and thereby makes it true.**

  Not a default. A default guesses at an external fact; this creates the fact.
  `Crypto.randomBytes 32` does not guess at a session key — afterwards that
  genuinely *is* the key. The test is mechanical: *can anything outside this
  process contradict the value?* If yes, it is a guess, and it belongs in
  `required`.

  `reason` is mandatory and greppable, following `Tls.Policy.insecure` and
  `Transport.plaintext`. It is logged at startup so an operator reads why a
  value they did not supply exists. The reason is what stops this constructor
  becoming the loophole `defaulted` would have been.

  An operator may still supply the key, in which case `generate` is not run —
  which is the right precedence: a stated fact beats a manufactured one.
  -/
  | derived (key : String) (what : String) (reason : String)
  /--
  **The process runs without it, and `unset` says what absence means.**

  Not a default either, and the distinction is the same one `derived` draws.
  An optional setting's absence is an *answer the app acts on* — no mock
  provider is registered, the real clock is used, the standards' value for an
  absent member applies — and `unset` states that answer where an operator
  reads it, rather than leaving it in a `getD` at some call site.

  It is also the shape of a setting required only under another one's value
  (`ST_CLOCK_OFFSET_FILE`, needed when `ST_CLOCK=offset-file`): declared
  optional, with `unset` naming the condition, and read with
  `Env.required` where the condition holds.

  Reading one as an `Option` is allowed only for this constructor
  (`Env.optional`'s `by decide` side condition), so a `required` setting cannot
  be read as `Option` and given a value at the call site — the default would
  have to be declared here, in the open, as an `optional` whose `unset` says so.

  Added 2026-11-10 with `Ndugueo.Settings` (the typed declaration): until then
  every app that had such a setting read it with a bare `IO.getEnv` or `src "…"`
  outside any declaration, which is how an authorization server
  lost its `OAUTH_AS_RESOURCES_FILE` setting.
  -/
  | optional (key : String) (what : String) (unset : String)

/-- The variable an operator sets. -/
def Setting.key : Setting → String
  | .required k _ _ => k
  | .derived k _ _ => k
  | .optional k _ _ => k

/-- What the value is for. Appears in the refusal and in the startup log. -/
def Setting.what : Setting → String
  | .required _ w _ => w
  | .derived _ w _ => w
  | .optional _ w _ => w

/-- What to set it to, for the refusal: a `required` setting's remedy, and for
an `optional` one read as required (its condition held) what its absence would
have meant. -/
def Setting.remedy : Setting → String
  | .required _ _ r => r
  | .derived _ _ _ => ""
  | .optional _ _ u => s!"(unset: {u})"

/-- Declared `optional`: the only kind `Env.optional` reads. -/
def Setting.isOptional : Setting → Bool
  | .optional .. => true
  | _ => false

/-- Declared `derived`: the only kind `Env.derivedChecked` reads. -/
def Setting.isDerived : Setting → Bool
  | .derived .. => true
  | _ => false

/-- One line of help: the variable, its kind, what it is for. -/
def Setting.describe : Setting → String
  | .required k w r => s!"{k}  required — {w}" ++ (if r.isEmpty then "" else s!" (e.g. {r})")
  | .derived k w r => s!"{k}  derived if unset — {w} ({r})"
  | .optional k w u => s!"{k}  optional — {w}; unset: {u}"

/-! ## 4. Reading

`Source` is a function rather than `IO.getEnv` directly, so the whole layer is
testable without a process environment — **Lean 4.33 has no `setEnv`, so a test
literally cannot arrange "this variable is set" any other way.** Same reasoning
as `OpenRouter.loadKeyFrom`'s `lookupEnv` parameter and `Runtime.Config`'s
`Env`. -/

/-- Where settings are read from. -/
abbrev Source := String → Option String

/-- Build a `Source` from a literal list — the test constructor. -/
def Source.ofList (kvs : List (String × String)) : Source := fun k =>
  (kvs.find? (·.1 == k)).map (·.2)

/- There is no `Source.ofProcess`. A `Source` filled from the process
environment needed a list of names beside the string lookups, and on
2026-11-10 a merge dropped one name from such a list in an authorization server, so the
setting read as unset in production. An app snapshots its environment with
`Env.ofProcess σ` (`Ndugueo.Settings`), which takes no list; `Source` survives
as the test constructor below `Env` and as the type `Env.sourceFor` bridges
to. The last caller, the standards catalogue, moved to `Settings` and the
function was deleted on 2026-11-10. -/

/--
Read a `required` setting.

**An empty value counts as missing.** Exporting `RL_BASE_URL=""` to "clear" it
is a normal thing to do, and it should fail loudly rather than produce
`http://` + `/callback` and a login that breaks three layers away. This is
`OpenRouter.normalizeKey`'s rule and `Runtime.secret`'s.
-/
def required (src : Source) (key what : String) (remedy : String := "")
    : Validated String :=
  match src key with
  | none => .errors [.missing key what remedy]
  | some v =>
      let t := v.trimAscii.toString
      if t.isEmpty then .errors [.missing key what remedy] else .ok t

/--
Read a required setting **into its own type**.

The composition point with `Ndugueo.BaseUrl` and anything like it. `required`
answers *"was it supplied?"*; `parse` answers *"is it well-formed?"*, and a
setting that is present but unparseable is a `.invalid` rather than a success
carrying a string nobody validated.

This is the difference between the two halves of the problem, and both are
needed. `Setting` removes the **invented** value; a parser removes the
**malformed** one. Neither can tell whether a well-formed supplied value is the
*right* one — see "What a type cannot do".

`reason` is the parser's complaint, and it must not contain the value: an
invalid value may itself be a secret (a malformed password is still a password)
and this string is logged.
-/
def requiredParsed {α : Type} (src : Source) (key what : String)
    (remedy : String) (reason : String) (parse : String → Option α)
    : Validated α :=
  match required src key what remedy with
  | .errors es => .errors es
  | .ok v =>
      match parse v with
      | some a => .ok a
      | none => .errors [.invalid key reason]

/--
Read a setting the process may manufacture.

`generate` runs **only** when the operator supplied nothing, so a stated value
always wins over a derived one. The reason is logged either way, because an
operator reading a log should be able to tell which of the two happened without
inspecting their own environment.

`IO`-valued because manufacturing is an effect — generating a key, reading a
clock. That is also why this is not a `Validated`: there is nothing to
accumulate, since a derived setting cannot fail to be present.

**Polymorphic in the value type, and that is not generality for its own sake.**
The first version returned `String`, which forced a site's session key —
32 bytes from a CSPRNG — through `String.fromUTF8!`. That panics on invalid
UTF-8 (`Init/Data/String/Basic.lean:192`), and random bytes are almost never
valid UTF-8, so every boot without `RL_SESSION_KEY` set would have crashed at
startup. `parse` takes the supplied text to the value's own type, so binary
settings never round-trip through `String`.

TheoDD-comment-required: not worth a theorem — "these bytes are valid UTF-8" is
  a property of a specific random draw, not of any term, and the defect is
  removed by the signature rather than ruled out: with `α` abstract there is no
  `String` for a caller to decode. (Key material, the case that bit, now goes
  through `derivedChecked`, whose parser can refuse.)
-/
def derived {α : Type} (src : Source) (key _what reason : String)
    (parse : String → α) (generate : IO α) : IO α :=
  match src key with
  | some v =>
      if v.trimAscii.toString.isEmpty then do
        logLine s!"config: {key} set but empty; deriving instead ({reason})"
        generate
      else pure (parse v)
  | none => do
      logLine s!"config: {key} derived — {reason}"
      generate

/-- The `String` case, which is the common one. -/
def derivedString (src : Source) (key what reason : String)
    (generate : IO String) : IO String :=
  derived src key what reason id generate

/-! `derivedBytes` stood here until 2026-10-20: `derived` with `parse :=
String.toUTF8`, "an operator types a passphrase and gets its encoding". That
was the defect: `RL_SESSION_KEY=changeme` became an 8-byte HMAC key
and the server started. A parse that cannot fail cannot refuse a weak secret.
Key material now goes through `derivedChecked`, with the key type's own parser
(`Crypto.RootKey.parse`, via the sign-in layer's `rootKeySetting`). -/

/--
**A setting the process may manufacture, whose supplied value can be wrong.**

`derived` with a parser that can fail, and so a refusal: the shape of key
material, where the process may generate a key when the operator gave none, but
a key the operator DID give must meet a rule (`Crypto.RootKey.parse`: canonical
base64url, at least 32 bytes) — and one that does not is a startup error, not a
key.

Two deliberate differences from `derived`:

* **Set-but-empty is handed to `parse`, not treated as absent.** For a value
  that can be wrong, an empty one is an operator mistake to report
  (`KEY=$(cat missing-file)`), not an absence to paper over by generating —
  which for a key would silently sign everyone out on every restart.
* **The value is never logged**, supplied or generated. The parser's
  complaint IS shown (it is the refusal's detail), so `ε`'s `ToString` must not
  echo its input — `Crypto.RootKeyError` carries lengths, never content.

TheoDD-comment-required: made unrepresentable — the parser's result type is
  `Except ε α`, so a key type whose parser refuses weak input cannot be read
  through this function and come out accepted; there is no
  `String → ByteArray` left in this module for a caller to reach for.
-/
def derivedChecked {α ε : Type} [ToString ε] (src : Source) (key what reason : String)
    (parse : String → Except ε α) (remedy : String) (generate : IO α) :
    IO (Except StartupError α) :=
  match src key with
  | none => do
      logLine s!"config: {key} derived — {reason}"
      return .ok (← generate)
  | some v =>
      match parse v with
      | .ok a => do
          logLine s!"config: {key} supplied (value not logged)"
          return .ok a
      | .error e =>
          return .error { precondition := what, detail := s!"{key} is set, but {e}", remedy }

/-! ## 5. Refusing, through `Ndugueo.Ready`

Configuration reading is a startup precondition, so it surfaces through the path
that already exists rather than through a second parallel mechanism. A missing
setting produces a `StartupError` exactly as an unreachable peer does, gets the
same *"refusing to start, here is the remedy"* treatment, and reaches the port
through the same `Ready` gate that `serveWithPreconditions` demands.

That is deliberate and it is the instruction: `Ready` already refuses to bind a
port when a precondition fails, and a config layer that exited on its own would
be a second answer to a question the framework had already answered. -/

/-- Render every problem as the message a refusing server writes. -/
def renderConfigErrors (es : List ConfigError) : String :=
  let n := es.length
  let header := s!"{n} setting" ++ (if n == 1 then "" else "s") ++
    " could not be read:"
  String.intercalate "\n" (header :: es.map ConfigError.render)

/--
**Turn a `Validated` configuration into a precondition.**

The bridge into `Ndugueo.Ready`. Compose it with the app's other preconditions
using `Precondition.andThen`, and hand the result to `serveWithPreconditions` —
so a missing setting refuses to start by the same route, and with the same
message quality, as a drifted schema or a dead back channel.
-/
def Precondition.configured {α : Type} (v : Validated α)
    : IO (Except StartupError α) :=
  match v with
  | .ok a => return .ok a
  | .errors es =>
      return .error
        { precondition := "configuration"
        , detail := renderConfigErrors es
        , remedy := "supply each setting named above. A setting is absent \
            only where its declaration says so (`optional`, stating what \
            absence means). `compose` supplies them from the stack \
            declaration; a hand-started binary must supply them itself." }

end Ndugueo
