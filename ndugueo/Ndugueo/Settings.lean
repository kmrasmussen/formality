-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Config

public section

/-!
# `Ndugueo.Settings` — an app's settings, declared as a type

*Built 2026-11-10, the night a dropped list entry took production down.*

## The defect, and its class

`Ndugueo.Config` made a *default* unwritable, but it read settings through
`Source := String → Option String`, filled by `Source.ofProcess keys` from a
list each app kept by hand. Two facts, agreeing by convention:

* the list of names the snapshot reads, and
* the string literals the readers look up (`required src "RL_DB" …`).

A name in the second but not the first reads as *absent*. On 2026-11-10 a merge
in an authorization server resolved a conflict on the list's last line and
dropped
`"OAUTH_AS_RESOURCES_FILE"`; every reader of it then saw `none`, which was that
setting's *absent* case, so the authorization server booted cleanly with an
empty resource registry and every dependent service went down (401 at
introspection). Its boot-time settings module fixed that one
server. This module is the fix lifted to the layer every app reads through.

The same class was live in every app built on Ndugueo, in three shapes:

| shape | where (2026-11-10) |
|---|---|
| a hand list beside literal lookups | six applications, each appending its own names (`settings.map key ++ ["SESSION_KEY"]`), or keeping a second list beside the first |
| a bare `IO.getEnv "…"` outside any list | three applications, reading database paths, issuer URLs and client credentials directly |
| a declaration and a reader that restate the same prose | four applications: `settings` and `readConfig` each carried `what` and `remedy`, and had already drifted apart |

## What replaces it

An app declares its settings as an **enumeration** and gives it a `Settings`
instance: for each constructor, its `Setting` — the environment name, whether it
is `required`, `optional` or `derived`, and what it is for (the prose that
already fed boot errors and help text, now stated once).

```lean
inductive Var where | db | baseUrl | sessionKey
  deriving DecidableEq

instance : Ndugueo.Settings Var where
  setting
    | .db => .required "RL_DB" "this instance's SQLite database file" "an absolute path"
    | …
  all := [.db, .baseUrl, .sessionKey]
  complete := by intro s; cases s <;> decide
  namesNodup := by kernel_decide
```

Then:

* **`Env.ofProcess Var` takes no list.** It snapshots `Settings.all`, which
  `complete` proves holds every constructor; the function that could be handed
  another list (`Env.fetch`) is private to this module. The list that was
  dropped from no longer exists as a separate fact *in any app*.
* **A setting is read as `env.required .db`**, and a name the enumeration lacks
  is not a term: `env.required .dbb` does not elaborate. No string reaches the
  reader, so a misspelling is a compile error rather than a silent `none`.
* **`Env.optional` reads only a setting declared `optional`** (a `by decide`
  side condition on the declaration). A `required` setting cannot be read as
  an `Option` and given a value with `getD` at the call site; a default would
  have to be declared, as an `optional` whose `unset` says what absence means,
  where a reviewer and the help text see it. `Env.derivedChecked` likewise
  reads only a `derived` one.
* **The prose is read from the declaration.** `env.required .db` reports the
  declared `what` and `remedy`, so the refusal and the help cannot disagree.

`SettingsTheory` proves the snapshot complete (`snapshot_all`), characterises
exactly which snapshots are faithful (`faithful_iff_covers`: those that read
every setting), and bundles it as `snapshotSpec`, a `Formality.Spec` whose
counter is the declared list with one name missing — the deployed defect, for
any app and any dropped setting.

TheoDD-comment-required: made unrepresentable — a setting is a constructor of
  the app's enumeration, so reading an undeclared name has no well-typed form
  (pinned by `test/UndeclaredSetting.lean`'s `#guard_msgs`), and no app holds a
  list of names to drop one from: `Env.ofProcess` reads `Settings.all`, proved
  complete by the instance. What remains is a line, not a theorem:
  `Env.ofProcess` passes `Settings.all` to the private `fetch` (a property of
  an `IO` result cannot say which list it consulted — the project's rule, "You
cannot
  prove that a function is called"). `snapshotSpec` pins the pure half, and
  mutation S1 in `tool/mutations.sh` the line.

## What a type cannot do

* **The declared name is still a string**, matched by convention with whatever
  sets it — the deployment layer's stack declaration, a systemd unit, a shell. A
  typo in the *declaration* (`.required "RL_BASE_ULR" …`) compiles; for a
  `required` setting it refuses to boot (loud), for an `optional` one it reads
  as unset (silent). Closing that needs the setter to read the declaration —
  compose importing each app's `Settings` instance — which this package does
  not do.
* **An app may still call `IO.getEnv` directly.** Nothing in Lean stops a
  module from reaching the process environment; that is an effect-tracking
  gap (of the effect discipline), not a settings gap. After this change no app
  in Ndugueo's tree does.
* **Libraries that take a `Source` and a variable name** (the sign-in layer's
  `rootKeySetting`, `rootKeySettingOrFile`) are fed through `Env.sourceFor`,
  with names computed from the declaration. The bridge is typed on the app's
  side and stringly inside the library: a framework gap, and the shape that
  closes it is the library taking `(env : Env σ) (s : σ)` instead of a name.
-/

namespace Ndugueo

@[expose] section

/--
**An app's settings, declared as a type** — the analogue of `Route.reads`.

`σ` is the app's enumeration of the variables it reads. `setting` gives each its
declaration; `all` lists them, `complete` proves the list holds every one, and
`namesNodup` that no two name the same variable (one variable, one
declaration, so a `required` and an `optional` reading of it cannot coexist).
-/
class Settings (σ : Type) where
  /-- Each setting's declaration: name, kind, and what it is for. -/
  setting : σ → Setting
  /-- Every setting. The snapshot reads exactly these. -/
  all : List σ
  /-- **`all` is complete**: a constructor added without its entry here stops
  this proof, so the snapshot cannot silently omit it. -/
  complete : ∀ s, s ∈ all
  /-- No two settings name the same variable. -/
  namesNodup : (all.map fun s => (setting s).key).Nodup

namespace Settings

variable {σ : Type} [Settings σ]

/-- The variable's name in the process environment, from its declaration. -/
def name (s : σ) : String := (setting s).key

/-- The help text: one line per declared setting, in declaration order. What an
app prints for `--help`, and what an operator reads to learn the whole
configuration surface without grepping for string literals. -/
def help (σ : Type) [Settings σ] : List String :=
  (all : List σ).map fun s => (setting s).describe

/-- No two settings are the same constructor (from `namesNodup`). -/
theorem all_nodup : (all : List σ).Nodup :=
  List.Pairwise.of_map (fun s => (setting s).key)
    (fun _ _ h e => h (congrArg (fun s => (setting s).key) e)) namesNodup

end Settings

end

/-! The environment is NOT exposed: its constructor and field are private, so
its bodies cannot be (a module's exposed body may not name a private
declaration). Apps read it through the functions below; `SettingsTheory`
unfolds them with `import all`. -/

/--
**The environment, as an app declared it**: a value (or none) per declared
setting.

A structure with a private constructor rather than `σ → Option String`, so the
raw function is not an app's to apply: values come out through the readers
below, which carry the declared prose and enforce the declared kind. -/
structure Env (σ : Type) where
  private mk ::
  private value : σ → Option String

namespace Env

variable {σ : Type} [Settings σ] [DecidableEq σ]

/-- **What a snapshot of `vars` holds**, as a plain function: a setting not in
`vars` reads as absent. This is the shape of the defect (a setting read but not
snapshotted reads as absent), kept as a function of `vars` so `SettingsTheory`
can state which lists are faithful without a raw accessor on `Env` (which
would be the `Option` reading of a required setting that `Env.optional`
refuses). -/
def snapshotValue (vars : List σ) (lookup : String → Option String) (s : σ) : Option String :=
  if s ∈ vars then lookup (Settings.name s) else none

/-- **The snapshot of `vars`.** No app calls it with a list of its own: the only
caller is `fetch`, and the only caller of `fetch` is `ofProcess`. -/
def snapshot (vars : List σ) (lookup : String → Option String) : Env σ :=
  ⟨snapshotValue vars lookup⟩

/-- Read `vars` from the process environment. Private: an app cannot pick the
list, which is the point. -/
private def fetch (vars : List σ) : IO (Env σ) := do
  let vals ← vars.mapM fun s => return (Settings.name s, ← IO.getEnv (Settings.name s))
  return snapshot vars fun n => (vals.lookup n).join

/-- **The process environment, every declared setting.** No list argument: the
snapshot is `Settings.all`, which the instance proved complete. That this line
passes `Settings.all` and not another list is the one fact here a theorem
cannot see (mutation S1). -/
def ofProcess (σ : Type) [Settings σ] [DecidableEq σ] : IO (Env σ) :=
  fetch (Settings.all (σ := σ))

/-- The test constructor: the values given, every other setting unset. -/
def ofList (kvs : List (σ × String)) : Env σ := ⟨fun s => kvs.lookup s⟩

/-- A `Source` answering for the one setting `s`, under its declared name. -/
private def sourceOne (env : Env σ) (s : σ) : Source :=
  fun n => if n == Settings.name s then env.value s else none

/-- **Read a setting the operator must supply** (or one declared `optional`
whose condition holds — `ST_CLOCK_OFFSET_FILE` when `ST_CLOCK=offset-file`).
The refusal carries the declared name, `what` and remedy. -/
def required (env : Env σ) (s : σ) : Validated String :=
  Ndugueo.required (env.sourceOne s) (Settings.name s) (Settings.setting s).what
    (Settings.setting s).remedy

/-- **Read a required setting into its own type.** `reason` is the parser's
complaint and must not contain the value (it is logged; a malformed secret is
still a secret). -/
def requiredParsed {α : Type} (env : Env σ) (s : σ) (reason : String)
    (parse : String → Option α) : Validated α :=
  Ndugueo.requiredParsed (env.sourceOne s) (Settings.name s) (Settings.setting s).what
    (Settings.setting s).remedy reason parse

/-- **Read a required setting through a parser that says why it refused** — the
shape of a type whose parser has its own error (`Oauth.RedirectUri.parse`).
The parser's complaint becomes the refusal's reason, so it too must not
contain the value. -/
def requiredChecked {α : Type} (env : Env σ) (s : σ) (parse : String → Except String α) :
    Validated α :=
  match env.required s with
  | .errors es => .errors es
  | .ok v =>
    match parse v with
    | .ok a => .ok a
    | .error reason => .errors [.invalid (Settings.name s) reason]

/-- **Read a setting declared `optional`**, as the operator gave it (not
trimmed, and `""` is present: what an empty value means is the app's to say,
as `MB_MOCK_URL=""` does).

The side condition is the guardrail: a `required` setting has no `Option`
reading, so its absence cannot be turned into a value at the call site. -/
def optional (env : Env σ) (s : σ)
    (_h : (Settings.setting s).isOptional = true := by
      first | decide | fail "this setting is not declared `optional` — a required setting has no \
        `Option` reading (read it with `Env.required`), and a default must be declared: make it \
        `.optional` with an `unset` that says what absence means") : Option String :=
  env.value s

/-- **Read an `optional` setting into its own type**: absent is `ok none`,
present-but-malformed is an error that accumulates with the rest. -/
def optionalParsed {α : Type} (env : Env σ) (s : σ) (reason : String)
    (parse : String → Option α)
    (_h : (Settings.setting s).isOptional = true := by
      first | decide | fail "this setting is not declared `optional` — read a required one with \
        `Env.requiredParsed`") : Validated (Option α) :=
  match env.value s with
  | none => .ok none
  | some v =>
    match parse v with
    | some a => .ok (some a)
    | none => .errors [.invalid (Settings.name s) reason]

/-- **Read a setting the process may manufacture** (`Ndugueo.derivedChecked`),
declared `derived`, with its declared `what` and `reason`. -/
def derivedChecked {α ε : Type} [ToString ε] (env : Env σ) (s : σ)
    (parse : String → Except ε α) (remedy : String) (generate : IO α)
    (_h : (Settings.setting s).isDerived = true := by
      first | decide | fail "this setting is not declared `derived` — only a `.derived` setting, \
        with its stated reason, may be manufactured when unset") :
    IO (Except StartupError α) :=
  let reason := match Settings.setting s with
    | .derived _ _ r => r
    | _ => ""
  Ndugueo.derivedChecked (env.sourceOne s) (Settings.name s) (Settings.setting s).what
    reason parse remedy generate

/-- **The environment of a component**: a module that declares its own settings
type `τ` (a photo app's storage declares its bucket variable) embedded in the
app's
`σ` by a constructor (`Var.s3`). The app snapshots once; the component reads
its part through its own type.

The side condition says the embedding keeps each declaration — name, kind and
prose — so the component reads, under its own name, exactly the variable the
app snapshotted. For an app whose `setting` maps `.s3 v` to
`Settings.setting v`, the default tactic proves it. -/
def component {τ : Type} [Settings τ] (env : Env σ) (f : τ → σ)
    (_h : ∀ t, Settings.setting (f t) = Settings.setting t := by intro t; cases t <;> rfl) :
    Env τ :=
  ⟨fun t => env.value (f t)⟩

/-- **A `Source` answering for `ss` only, under their declared names** — the
bridge to a library that still takes a `Source` and a variable name
(the sign-in layer's `rootKeySetting`, `rootKeySettingOrFile`). Pass it names
computed from the declaration (`Settings.name .sessionKey`), never literals.

Only settings that are not `required` may cross: a required one has
`Env.required`, and handing its raw value to a library would be the `Option`
reading `Env.optional` refuses.

FRAMEWORK GAP: the library side is stringly; the sign-in layer should take
`(env : Env σ) (s : σ)` and this bridge then goes. -/
def sourceFor (env : Env σ) (ss : List σ)
    (_h : ss.all (fun s => (Settings.setting s).isOptional || (Settings.setting s).isDerived)
      = true := by
        first | decide | fail "only `optional` and `derived` settings cross into a `Source`; read \
          a required one with `Env.required`") : Source :=
  fun n => match ss.find? (Settings.name · == n) with
    | some s => env.value s
    | none => none

end Env

end Ndugueo
