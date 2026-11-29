-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc6749

public section
@[expose] section

/-!
# Reading the OAuth credentials without leaking them

Deliberately modelled on the OpenRouter client's key loader, whose
discipline is worth restating because it is the whole value of this module.

## The rules this module enforces

1. **The secret never appears in an error value.** Every constructor of
   `ConfigError` carries a *variable name* or a *file path* — never credential
   material. There is no `ConfigError.badSecret (s : String)` and there must
   never be one: errors get logged, and a logged secret is a leaked secret. Not
   even a prefix; a client id's prefix may identify the project it belongs
   to.

2. **Nothing here writes to disk.** We only ever read.

3. **`ClientSecret` is a one-field structure with no `Repr` and no `ToString`**
   (defined in `Oauth.Rfc6749`). `#eval`-ing one, or splicing it into an
   `s!"..."`, is a **compile error** rather than a disclosure. `grep -rn
   '\.secret'` lists every place the raw bytes are touched.

## Lookup order, and why

Environment first here, unlike `OpenRouter.Key` which prefers a file. The reason
is deployment shape rather than principle: this runs as a systemd user service,
where credentials arrive through `EnvironmentFile=` (mode 600, not world
readable) and a dotfile in `$HOME` is the *less* controlled location. The file
fallback stays for local development.

An EMPTY or whitespace-only value is treated as ABSENT, not as an empty secret —
an empty `CLIENT_SECRET=` line is a half-finished setup, and falling through
produces a comprehensible error instead of a doomed request.

## What is deliberately NOT validated

The client id's *shape* is not checked. A format assertion here would be a
guess about a provider's namespace that breaks the moment it changes, and a
malformed id fails loudly at the authorization endpoint anyway. A package that
knows one provider's shape may check it above this loader.

## Provider-neutral

Nothing here names a provider. The application (or a provider package built on
this one) says which variables hold its credentials (`CredentialsSource`), and
what comes back is a `ClientCredentials` — the three facts a registration
decides: id, secret, redirect URI. The issuer, the scopes and everything else a
provider publishes are not credentials and are not read here; they join the
credentials in `providerConfig`.
-/

namespace Oauth

/-- Why the OAuth configuration could not be assembled.

    Note what these can hold: a variable name, a path, an OS error string.
    Never credential material. -/
inductive ConfigError where
  /-- A required variable was unset or empty in every source we looked at. -/
  | missing (envVar : String) (path : String)
  /-- The credentials file exists but could not be read. -/
  | unreadable (path : String) (reason : String)
  /-- The redirect URI was found but is not an `Oauth.RedirectUri` (relative,
  with a fragment, `http` to another machine, …). Refused when the
  configuration is built, so a deployment configured with one does not start,
  rather than starting and refusing every login. -/
  | redirectUri (envVar : String) (reason : RedirectRefusal)
  deriving Repr, Inhabited

def ConfigError.toString : ConfigError → String
  | .missing envVar path =>
      s!"no {envVar}. Set it in the environment, or put {envVar}=<value> in {path} (chmod 600)."
  | .unreadable path reason =>
      s!"could not read the credentials file {path}: {reason}"
  | .redirectUri envVar reason => s!"{envVar} is not a redirect URI this client may use: {reason.describe}"

instance : ToString ConfigError := ⟨ConfigError.toString⟩

/-- **Where one client's credentials are read from**: the names of the three
variables (or credentials-file keys) holding the client id, the client secret
and the callback URL.

The application names them; this package has no default, because a default is a
provider's (or a deployment's) choice, and a package that ships one has taken it
for everybody. A provider package ships its own value of this type. -/
structure CredentialsSource where
  clientIdVar : String
  clientSecretVar : String
  redirectUriVar : String
  deriving Repr, DecidableEq, Inhabited

/-- What a client's registration decides: its id, its secret, and the callback
URL it registered. Not a configuration (`OAuthConfig` also needs the provider's
issuer and scopes), so nothing provider-specific is read to build one.

The secret is an `Oauth.ClientSecret` (no `Repr`, no `ToString`), so this
structure derives neither: printing one is a compile error. -/
structure ClientCredentials where
  clientId : String
  clientSecret : ClientSecret
  redirectUri : RedirectUri

/-- The credentials together with a provider's facts: the one place an
`OAuthConfig` is assembled from what was read. -/
def ClientCredentials.toConfig (c : ClientCredentials) (issuer : Issuer)
    (scopes : List String := ["openid"]) : OAuthConfig :=
  providerConfig c.clientId c.clientSecret c.redirectUri issuer scopes

/-- The credentials directory, relative to `$HOME`, named for the package. -/
def credentialsDir : String := ".config/formality-oauth"

/-- Credentials file locations: `$HOME/.config/formality-oauth/credentials`.

    If `$HOME` is unset we return relative paths rather than failing: the reads
    then simply find nothing and the environment is used, which is the right
    outcome in the odd environments where `$HOME` is missing. -/
def credentialsSearchPath : IO (List String) := do
  let dirs := [credentialsDir]
  match ← IO.getEnv "HOME" with
  | none => pure (dirs.map (s!"{·}/credentials"))
  | some h => pure (dirs.map (fun d => s!"{h}/{d}/credentials"))

/-- The location named in error messages, which is where a user should create
    the file.

    A user told to create a file should be told to create it in the place the
    project actually documents. -/
def defaultCredentialsPath : IO String := do
  pure ((← credentialsSearchPath).headD s!"{credentialsDir}/credentials")

/-- Normalise a raw value: take the first line, strip `\r`, trim, and treat an
    empty result as absent.

    Trimming matters more than it looks. A secret pasted from a browser often
    carries a trailing space, and a file made with `echo` ends in a newline;
    either one sent verbatim produces an `invalid_client` that looks exactly
    like a wrong secret — an hour of debugging for a stray byte. -/
def normalizeValue (raw : String) : Option String :=
  let firstLine := (raw.splitOn "\n").headD ""
  let trimmed := (firstLine.replace "\r" "").trimAscii.toString
  if trimmed.isEmpty then none else some trimmed

/-- Parse a `KEY=value` credentials file into pairs.

    Blank lines and `#` comments are skipped. Only the first `=` splits, so a
    value may contain `=`. Whitespace around the key is trimmed; whitespace
    around the value is trimmed by `normalizeValue` at the point of use.

    Quotes are **not** stripped. A shell-style `KEY="value"` would give a secret
    with literal quotes — but stripping them would make a secret that genuinely
    starts and ends with `"` unrepresentable. Failing loudly on a wrong secret
    beats silently mangling a right one. This is documented in the sample file
    the error message points at. -/
def parseCredentialsFile (contents : String) : List (String × String) :=
  (contents.splitOn "\n").filterMap fun line =>
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none
    else match l.splitOn "=" with
      | [] => none
      | [_] => none
      | k :: rest => some (k.trimAscii.toString, String.intercalate "=" rest)

/-- Read the credentials file if present. A MISSING file is `ok []` — an
    expected state we recover from. A file that exists but cannot be read IS an
    error: falling through would report "no credentials" while a perfectly good
    file sits there with the wrong mode. -/
def readCredentialsFile (path : String) : IO (Except ConfigError (List (String × String))) := do
  if !(← System.FilePath.pathExists path) then return .ok []
  match ← (IO.FS.readFile path).toBaseIO with
  | .error e => return .error (.unreadable path (toString e))
  | .ok raw => return .ok (parseCredentialsFile raw)

/--
Find one value: environment first, then the credentials file.

`lookupEnv` is a parameter rather than a hardwired `IO.getEnv` because Lean 4.33
core has **no `setEnv`** — a test cannot otherwise arrange "the variable is set",
and the environment path is exactly the one most worth testing. Production
passes `IO.getEnv` and nothing changes. (The same reasoning, and the same
workaround, as `OpenRouter.loadKeyFrom`.)
-/
def findValue (envVar : String) (fileEntries : List (String × String))
    (lookupEnv : String → IO (Option String)) : IO (Option String) := do
  match ← lookupEnv envVar with
  | some raw =>
    match normalizeValue raw with
    | some v => return some v
    | none => pure ()   -- set but empty: fall through to the file
  | none => pure ()
  match (fileEntries.find? (fun p => p.1 == envVar)).map Prod.snd with
  | some raw => return normalizeValue raw
  | none => return none

/--
Read one client's credentials from the variables `source` names.

`redirectUri` may be supplied by the caller (a server usually knows its own
public URL) or read from `source.redirectUriVar`. A missing value is an error
naming the *variable*, never a value.
-/
def loadClientCredentialsFrom (source : CredentialsSource) (path : String)
    (lookupEnv : String → IO (Option String))
    (redirectUriOverride : Option String := none)
    : IO (Except ConfigError ClientCredentials) := do
  let entries ← match ← readCredentialsFile path with
    | .error e => return .error e
    | .ok es => pure es
  let some clientId ← findValue source.clientIdVar entries lookupEnv
    | return .error (.missing source.clientIdVar path)
  let some secret ← findValue source.clientSecretVar entries lookupEnv
    | return .error (.missing source.clientSecretVar path)
  let redirectUri ← match redirectUriOverride with
    | some r => pure (some r)
    | none => findValue source.redirectUriVar entries lookupEnv
  let some redirect := redirectUri
    | return .error (.missing source.redirectUriVar path)
  match RedirectUri.parse redirect with
  | .error e => return .error (.redirectUri source.redirectUriVar e)
  | .ok r => return .ok { clientId, clientSecret := { secret }, redirectUri := r }

/-- The production loader: the variables `source` names, then
`$HOME/.config/formality-oauth/credentials`.

    The first *existing* file wins; if none exists we still call the loader on
    the preferred path, so a `missing` error names the location a user should
    create. -/
def loadClientCredentials (source : CredentialsSource)
    (redirectUriOverride : Option String := none)
    : IO (Except ConfigError ClientCredentials) := do
  let candidates ← credentialsSearchPath
  let mut chosen := ← defaultCredentialsPath
  for p in candidates do
    if ← System.FilePath.pathExists p then
      chosen := p
      break
  loadClientCredentialsFrom source chosen (fun n => liftM (IO.getEnv n)) redirectUriOverride

end Oauth
