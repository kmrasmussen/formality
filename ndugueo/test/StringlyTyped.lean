-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check

public section
@[expose] section

/-!
# The stringly-typed gate

Reaching into HTTP with a string literal is a defect. That rule
was written on 2026-09-09 and **broken the same hour, in this framework**, by
the person who wrote it: `Envelope.body : Option (String × String)` with
`"content-type"` and `"text/html; charset=utf-8"` spelled out at the call site.

The lesson is not "try harder". Every discipline that actually held today was
mechanical — the axiom audit, the `native_decide` ratchet, a broken proof
failing the build. Nothing prose-based caught anything, because prose is
consulted by someone who remembers to, and the moment you most need a rule is
the moment you are concentrating on something else.

So this is a gate. It counts the HTTP names spelled as string literals in the
framework and fails the build when the count rises. Not zero — the count is a
**ratchet**, exactly like `native_decide`: today's number is a debt, and the
build stops if the debt grows. Setting it to zero today would mean disabling it
today.

## What is NOT a violation

Defining the vocabulary. `Rfc9110.MediaType.html` has to say
`"text/html"` somewhere, once, in the module that owns the RFC. The defect is
*re-spelling* it at a call site, where nothing checks it and a typo is silent.

That distinction is why this counts occurrences in `Ndugueo/` and not in
`formality-parse`.

It is also why the definitions in `vocabularyDefs` below are exempt. Some
vocabulary genuinely has to live in `Ndugueo/` rather than in an RFC module --
`reservedHeaderNames` is the list of header names the framework refuses from
the untyped channel, and it exists precisely SO THAT those names are spelled
once instead of at every call site. Counting it would penalise the fix and
push the next person to inline the strings instead, which is backwards.

The exemption is a WHITELIST of definitions, not a comment marker. A marker
was tried first and rejected: appending it to an ordinary call site silenced
the gate, so the exemption would have been a hole anyone could open by typing
a comment. A whitelist has to be edited in this file to grow.

It also skips `Theory.lean`. A theorem *about* a media type has to name the
string it renders to -- `MediaType.html.render = "text/html; charset=utf-8"` is
the assertion, and there is no way to state it without the literal. Counting
that would penalise the one thing the rule wants: pinning the spelling with a
proof rather than repeating it at call sites. The gate flagged its own
regression theorem on the first run, which is how this exemption was found.

`KernelChecked.lean` is skipped for the same reason (2026-11-17): it holds only theorems — closed kernel evaluations moved out of
`Theory.lean` because they run another package's hidden bodies — and
`form_decodes_plus_as_space` must spell the field it asserts about.
-/



/-- HTTP names that have, or should have, a type.

**Widened 2026-09-09 to the OAuth/OIDC parameter names.** The original list
watched the response side -- content type, location, set-cookie -- and was blind
to `"state"`, `"nonce"`, `"code"`, `"provider"`, `"login_hint"` and the cookie
names. Those are the ones where a typo is not a cosmetic bug: a misspelled
`"state"` lookup returns `none`, `none` reads as "absent", and absent CSRF state
takes the permissive branch. The gate was watching the names whose failure is
visible and ignoring the names whose failure is silent and security-relevant. -/
def watched : List String :=
  [ -- response-side names (the original list)
    "content-type", "Content-Type"
  , "set-cookie", "Set-Cookie"
  , "location", "Location"
  , "text/html", "application/json", "text/plain"
    -- request-side header names
  , "cookie", "Cookie"
    -- OAuth 2.0 / OIDC parameters: RFC 6749 §4.1, OIDC Core §3.1.2.1
  , "state", "nonce", "code", "provider", "login_hint"
  , "redirect_uri", "client_id", "client_secret"
  , "grant_type", "response_type", "scope"
  , "code_verifier", "code_challenge" ]

/-- The count as of 2026-09-09, when this gate was written.

Ten, not the eight a quick `grep` suggested -- the gate found two more on its
first run, which is the argument for a gate over a grep in one line.

Every one is a debt with a named owner:
  - `contentTypeFor` and its table: needs `Rfc9110.MediaType`
  - the envelope's `location` / `set-cookie` headers: need a header-name type
  - `Envelope.body`'s content type: the one that prompted this gate
  - OpenApi's `"application/json"`: the document's own vocabulary, arguably fine

Lower it when a debt is paid. Raising it requires saying why in the commit, and
"it was quicker" is not a why.

**2026-09-27: 11 → 7.** Paid, found by building a language app (which serves a
`.js` and a `.png` from its static dir): `contentTypeFor`'s table became
`staticMediaType : String → MediaType`, and both `"content-type"` header sites
now use `contentTypeHeader`. Note that `main` was at **12** before this change,
over its own cap of 11 — the twelfth hit is `ReadyTheory.lean`'s
`precondition := "provider reachable"`, prose inside a test value that happens
to begin with the watched word `"provider"`. The gate was red and nothing ran
it; `lake build` does not build `StringlyTyped`, only CI's `lake exe stringly`
does. The false positive is left counted rather than exempted, because an
exemption for "a string that merely starts with a watched word" is exactly the
hole the whitelist design refuses.

**2026-10-15.** `Ndugueo.Event` briefly pushed the count to 8 — its
event name `"cookies-rejected"` and a `?code=` example both tripped the watched
words — and both were renamed rather than exempted; the Server-Timing field
name is spelled once, as vocabulary (`serverTimingFieldName`). The cap stays
at 7: the streaming work brought it there with OpenApi's
`contentMediaType`.

**2026-10-18: 7 → 6.** `Envelope.cookies` became typed and the
`("set-cookie", c)` literal in `applyEnvelope` became `setCookieFieldName`.

**2026-10-22: 6 → 5.** `responseHeaders`' `("location", loc)` became
`locationFieldName`, spelled once beside `setCookieFieldName`. -/
def stringlyCap : Nat := 5

/-- Lines that DEFINE the vocabulary, exempt from the count.

Matched as **exact definition prefixes**, not as a free-form marker. That
distinction is the whole design: a `-- STRINGLY-VOCABULARY:` comment anyone
could append would let any call site silence the gate by typing a magic
comment, which is a hole rather than an exemption. This list names the specific
definitions that are allowed to spell these strings, so adding one is a visible
edit to the CHECKER -- reviewable in the diff, and impossible to do by accident
while writing a handler.

Verified: appending the old free-form marker to `def probeB : String := "state"`
silenced the gate (exit 0). With this list it does not, because the line is not
one of these definitions.

Each entry is a definition whose whole purpose is to spell a name ONCE so that
call sites can refer to it instead. -/
def vocabularyDefs : List String :=
  [ "def reservedHeaderNames : List String :="
    -- Added 2026-09-27 with typed request headers (`Ndugueo.Reads`). Each is
    -- the ONE spelling of a name every other site now refers to; the change
    -- also REMOVED a call-site literal (`Header.Name.ofString! "cookie"` in
    -- `Server.handle`), which is the debt this exemption exists to let people
    -- pay down.
  , "def cookieFieldName : Header.Name :="
  , "def contentTypeFieldName : Header.Name :="
  , "def ParamLocation.name : ParamLocation → String"
  , "def cookieSchemeKeyPrefix : String :="
  , "def serverTimingFieldName : Std.Http.Header.Name :="
    -- Added 2026-10-18 with typed `Set-Cookie`: the one spelling
    -- `reservedHeaderNames` and `responseHeaders` share. It REMOVED the
    -- call-site literal in `applyEnvelope`.
  , "def setCookieFieldName : String :="
    -- Added 2026-10-22 with the typed security headers: the one
    -- spelling `reservedHeaderNames` and `responseHeaders` share. It REMOVED
    -- the call-site literal in `responseHeaders`.
  , "def locationFieldName : String :="
    -- Added 2026-11-11 with typed credential refusals (rfc9110-11.4-1): the
    -- one spelling of the cookie-session challenge's auth-scheme, which every
    -- credential cookie's refusal must name (`CredentialKind.fits`). It
    -- REMOVED the literal `"Cookie"` from two call sites in the sign-in layer
    -- and two in this package's tests.
  , "def cookieChallengeScheme : String :=" ]

/-- The lines of a file that are code, with documentation removed.

Widening the list to the OAuth names made this necessary. `Ndugueo/Query.lean`
is the module that *closed* the typed-query defect, and its docstring quotes the
bad pattern it replaced -- `ctx.query.find? (fun (k, _) => k == "provider")` --
in order to explain it. Counting that would flag the fix as the defect, which is
the same trap the `Theory.lean` exemption above exists for: a gate must not
penalise the act of writing down what it is enforcing.

Per-line detection is not enough, and that is the whole point of this function.
The offending lines sit *inside* a `/-! ... -/` block but carry no comment
marker of their own -- they are ordinary prose, indistinguishable from code by
looking at one line. So this tracks block-comment depth across the file and
drops everything inside, plus `--` line comments.

Nesting is counted rather than flagged, because Lean block comments nest. -/
def codeLines (text : String) : List String := Id.run do
  let mut out : List String := []
  let mut depth : Nat := 0
  for line in text.splitOn "\n" do
    let t := line.trimAscii.toString
    -- Count openers and closers on this line to track nesting.
    let opens := (t.splitOn "/-").length - 1
    let closes := (t.splitOn "-/").length - 1
    let startedInside := depth > 0
    depth := depth + opens - min closes (depth + opens)
    -- A line is code only if it was outside a block AND did not open one.
    -- Vocabulary definitions are exempt; see `vocabularyDefs` and the header.
    -- Filtered here so the scan and anything else that reads these lines cannot disagree
    -- about what is exempt.
    let exempt := vocabularyDefs.any (fun d => (t.splitOn d).length > 1)
    if !startedInside && opens == 0 && !t.startsWith "--" && !exempt then
      out := out ++ [line]
  return out

-- The scan runs as the executable below, `stringly`, which the gate runs as a
-- suite. Until 2026-11-16 a `run_cmd` here ran it at ELABORATION too, walking
-- `Ndugueo/` relative to the compiler's working directory: an input the build
-- does not know (Lake replays this module after an edit in `Ndugueo/`, so the
-- check went stale — the reason the executable exists) and a working directory
-- only Lake provides (under Bazel the compiler runs in its execroot, and the
-- build failed "no such file or directory: Ndugueo"). The executable is the
-- stronger check of the two: it also refuses a scan that read no file.
-- TheoDD-comment-required: made unrepresentable — the scan has one home, the
-- suite, whose inputs (this package's files) both gates declare; a
-- compile-time copy cannot drift from it because there is none.

/-- The same scan, as an executable, so CI re-runs it on every build rather than
only when this file changes.

Reported through `Check` since 2026-10-11, as TWO checks. The second is the
ratchet. The first is new: the scan walks `Ndugueo/` relative to the working
directory, and a scan that reads no files finds no literals. A missing
directory used to throw (a non-zero exit, so not silent); an EMPTY or
reorganised one — every module moved, or renamed off `.lean` — passed with a
count of 0, and `0 ≤ cap` is not evidence of anything. -/
def main : IO UInt32 := do
  let root : System.FilePath := "Ndugueo"
  let mut n := 0
  let mut files := 0
  let mut lines : Array String := #[]
  if ← root.isDir then
    for e in ← root.walkDir do
      if e.extension == some "lean" && e.fileName != some "Theory.lean"
          && e.fileName != some "KernelChecked.lean" then
        files := files + 1
        for line in codeLines (← IO.FS.readFile e) do
          for w in watched do
            if (line.splitOn ("\"" ++ w)).length > 1 then
              n := n + 1
              lines := lines.push s!"  {e}: {line.trimAscii}"
  Check.main "stringly"
    [ ("stringly-typed HTTP names in Ndugueo/", do
        Check.check s!"the scan read Ndugueo/*.lean ({files} files) — a scan of nothing passes any cap"
          (files > 0) s!"no .lean files under {root} from {← IO.currentDir}"
        Check.check s!"HTTP names spelled as string literals: {n} (cap {stringlyCap})"
          (n ≤ stringlyCap)
          s!"STRINGLY-TYPED RATCHET: {n} literals, cap {stringlyCap}\n{"\n".intercalate lines.toList}") ]
