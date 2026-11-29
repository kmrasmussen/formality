-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.TokenSurface
public import Oauth.Rfc.Rfc9068
public import Oauth.Rfc.Rfc7662

public section
@[expose] section

/-!
# `Oauth.TokenFormats` — this package's token formats, recorded from the code that mints and reads them

The token surface (`Oauth.TokenSurface`) of the formats formality-oauth
defines, both halves:

| format | minted by (writer) | read by (reader) |
|---|---|---|
| `rfc9068-access-token` | `AccessClaims.toJson` under `mintHeader` | `claimsOfJson`, then `validate`; the PEP compares the grant copies (`Authz.loadGrant`) |
| `rfc9701-introspection-active` | `jwtClaims` around `Response.toJson (.active _)`, under `jwtHeader` | `envelopeOfClaims`, `checkEnvelope`, then `decodeResponse` |
| `rfc9701-introspection-inactive` | the same around `{"active":false}` | the same; an inactive answer reads `active` only |

The introspection answer is two formats because `Response` is a sum: a
reader requires `iss` of an active answer and nothing of an inactive one,
and one format could not say both.

## The writer's half is computed

`writesOf` runs the real writer on one sample per branch of it — every
combination of the optional members (`scope` empty or not, `acr`, `auth_time`,
`cnf` — RFC 9449's binding, since 2026-11-12 —, `authorization_details` empty
or not) — puts each through the wire
(`JsonValue.printD`, then `Jose.Json.parse`, the verifier's own parser) and
reads off each member's name and kind. A member present in every sample is
`always`, else `sometimes`. That the samples cover every branch of the writer
is a claim reviewed in this file, not a theorem (the writers branch on three
or four fields each; the samples are their product).

## The reader's half is declared, and checked against the reader

Each reader's NAME list is the reader's own (`claimNames`, `envelopeNames`,
`memberNames`); a name with no declaration fails the gate. The declaration
(kinds, need, binding) is checked by `selfChecks` against the real decoder:

* every writer sample is read back — for the access token through `validate`
  too, under a sample expectation;
* a required claim removed is refused; an optional one removed is read;
* for EVERY kind, a value of that kind in the claim is read exactly when the
  declaration admits it (both directions: a declaration more permissive than
  its reader would make the checker unsound; one less permissive, noisy);
* an undeclared claim is ignored (RFC 7519 §4; for the access token this is
  also a theorem, `claimsOfJson_congr`);
* the `typ` rule agrees with the reader on five spellings.

**What is not checked by them**: `Binding`. That the PEP compares `sub`,
`client_id`, `grant_id` and `scope` with the grant row is `Authz.loadGrant`
(`loadGrant_ok` states it), a package above this one; it is declared here
because the token-as-reference design (F6(b)) is this package's.

## `legacy`: the release running on 2026-11-10 (`0b450230`)

The readers before 2026-11-10's decision-#55 follow-ups are kept in this
package as `AccessToken.Legacy` and `Introspection.Legacy`, to state what
changed (`refines_legacy`, `refines_legacy_envelope`). For the permit they are
something else too: **the running release's readers**, the baseline a deploy
from `0b450230` is judged against. `legacySurface` records them, and
`legacySelfChecks` checks those declarations against the `Legacy` code the
same way — so the backfilled ledger entry is generated from code, not typed.
(The access token's claim reader did not change; its `typ` comparison did:
the exact strings `at+jwt` and `application/at+jwt`.)
-/

open Lean Jose Oauth.TokenSurface Oauth.AccessToken Oauth.Introspection

namespace Oauth.TokenFormats

/-! ## The wire, as the reader sees it -/

/-- A writer's JSON as the verifier parses it. -/
def wire (j : JsonValue) : JsonValue := (Jose.Json.parse j.printD).getD .null

def members : JsonValue → List (String × JsonValue)
  | .obj fs => fs
  | _ => []

/-- **The writer's half of one part**, from its output on every branch sample. -/
def writesOf (samples : List (List (String × JsonValue))) : List Written :=
  let pairs := (samples.flatMap fun s => s.map fun (n, v) => (n, kindOf v)).eraseDups
  pairs.map fun (n, k) =>
    { name := n, kind := k
      presence := if samples.all (fun s => s.any fun (n', v') => n' == n && kindOf v' == k)
                  then .always else .sometimes }

def strMember (j : JsonValue) (n : String) : String := ((j.lookup n).bind JsonValue.asString?).getD ""

/-- The header's halves: what the writer's header says, and the reader's rule. -/
def headerOf (written : JsonValue) (typRule : TypRule) (algs : List String) : Header :=
  let h := wire written
  { typ := strMember h "typ", typRule, alg := strMember h "alg", algs
    kidWritten := (h.lookup "kid").isSome, kidNeed := .optional }

/-- The reader's declarations for a name list; `none` for a name the
declaration misses (the gate refuses it). -/
def readsOf (names : List String) (decl : String → Option Read) : List Read := names.filterMap decl

def declaredAll (names : List String) (decl : String → Option Read) : Bool := names.all (decl · |>.isSome)

/-! ## Samples -/

def sampleIssuer : Issuer := .ofLiteral "https://as.example"
def sampleResource : ResourceIndicator := .ofLiteral "https://rs.example/mcp"
def sampleKid : String := "k1"
def sampleScope : ScopeSet := ⟨[⟨"mcp", by decide⟩], by simp⟩
def sampleAcr : Rfc9470.Acr := ⟨"https://refeds.org/profile/sfa"⟩
def bools : List Bool := [false, true]
/-- RFC 9449 Figure 9's `jkt` (a well-formed SHA-256 thumbprint). -/
def sampleJkt : Jose.JwkThumbprint := ⟨"0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I"⟩

/-- One access token per branch of `AccessClaims.toJson`; `cnf` (RFC 9449
§6.1) bound by default, so the full sample carries every member. -/
def accessSample (scope acr authTime : Bool) (cnf : Bool := true) : AccessClaims :=
  { iss := sampleIssuer, sub := .ofNoColon "1" (by decide), aud := [.ofResource sampleResource], clientId := .ofOpaque "c", iat := 1000
    exp := 2000, jti := "j", grantId := 7, scope := if scope then sampleScope else ∅
    acr := if acr then some sampleAcr else none, authTime := if authTime then some 900 else none
    cnf := if cnf then some sampleJkt else none }

/-- **An access token as the writer is handed it**: the claims and the actor
chain (`AccessClaims.toJsonWith`). -/
structure MintSample where
  claims : AccessClaims
  act : List ClientId

def MintSample.toJson (m : MintSample) : JsonValue := m.claims.toJsonWith m.act

/-- The actor chain of an `act` branch (RFC 8693 §4.1): the current actor —
the token's own `client_id`, as an exchange mints it — and one prior actor
nested inside. -/
def sampleAct : List ClientId := [.ofOpaque "c", .ofOpaque "parent"]

/-- One token per branch of `AccessClaims.toJsonWith`: every combination of
`scope`, `acr`, `auth_time`, `cnf` and `act`. -/
def accessSamples : List MintSample :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.flatMap fun k => bools.map fun d =>
    ⟨accessSample a b c k, if d then sampleAct else []⟩

/-- One active answer per branch of `Response.toJson`; `details` picks an
empty or a one-entry `authorization_details` (the AS's encoder writes an
array of objects). -/
def activeSample (scope acr authTime : Bool) (cnf : Bool := true) : ActiveClaims Bool :=
  { iss := sampleIssuer, sub := .ofNoColon "1" (by decide), aud := [.ofResource sampleResource], clientId := .ofOpaque "c", iat := 1000
    exp := 2000, scope := if scope then sampleScope else ∅, grantId := 7, authorizationDetails := scope
    grantor := ("https://idp.example", "g"), acr := if acr then some sampleAcr else none
    authTime := if authTime then some 900 else none, cnf := if cnf then some sampleJkt else none }

def encDetails (b : Bool) : JsonValue :=
  if b then .arr [.obj [("type", .str "x")]] else .arr []

def activeSamples : List (ActiveClaims Bool) :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun k => activeSample a b c k

def rsClient : ClientId := .ofOpaque "rs"

def envelopeOf (resp : JsonValue) : JsonValue := jwtClaims sampleIssuer rsClient 1000 resp

/-- A details decoder that reads any array: the application's decoder (a
scope-only resource server's `scopeOnly` reads `[]` only) is not this
package's to record. -/
def anyArray : DetailsDecoder Unit := fun
  | .arr _ => .ok ()
  | _ => .error "not an array"

/-! ## The reader declarations -/

/-- **The access token's reader**, claim by claim: `claimsOfJson`'s reading,
`validate`'s decisions, and the PEP's comparisons with the grant row
(`Authz.loadGrant`: `grant_id` names the row; `client_id`, `sub`, `scope`
must equal its client, tenant and scopes). -/
def accessRead : String → Option Read
  | "iss" => some ⟨"iss", [.string], .required, .decided⟩
  | "sub" => some ⟨"sub", [.string], .required, .stored "grant.tenant"⟩
  | "aud" => some ⟨"aud", [.string, .strings], .required, .decided⟩
  | "client_id" => some ⟨"client_id", [.string], .required, .stored "grant.client"⟩
  | "iat" => some ⟨"iat", [.number], .required, .decided⟩
  | "exp" => some ⟨"exp", [.number], .required, .decided⟩
  | "nbf" => some ⟨"nbf", [.number], .optional, .decided⟩
  | "jti" => some ⟨"jti", [.string], .required, .carried⟩
  | "grant_id" => some ⟨"grant_id", [.natural], .required, .stored "grant.row"⟩
  | "scope" => some ⟨"scope", [.string], .optional, .stored "grant.scopes"⟩
  | "acr" => some ⟨"acr", [.string], .optional, .decided⟩
  | "auth_time" => some ⟨"auth_time", [.natural], .optional, .decided⟩
  | "cnf" => some ⟨"cnf", [.object], .optional, .decided⟩
  | _ => none

/-- The envelope's reader (RFC 9701 §5; `envelopeOfClaims`, `checkEnvelope`). -/
def envelopeRead : String → Option Read
  | "iss" => some ⟨"iss", [.string], .required, .decided⟩
  | "aud" => some ⟨"aud", [.string, .strings], .required, .decided⟩
  | "iat" => some ⟨"iat", [.number], .required, .decided⟩
  | "exp" => some ⟨"exp", [.number], .optional, .decided⟩
  | "nbf" => some ⟨"nbf", [.number], .optional, .decided⟩
  | "token_introspection" => some ⟨"token_introspection", [.object], .required, .carried⟩
  | _ => none

/-- The envelope's reader before 2026-11-10 (`Introspection.Legacy`): four
names, `iat` an integer. -/
def legacyEnvelopeRead : String → Option Read
  | "iss" => some ⟨"iss", [.string], .required, .decided⟩
  | "aud" => some ⟨"aud", [.string, .strings], .required, .decided⟩
  | "iat" => some ⟨"iat", [.natural], .required, .decided⟩
  | "token_introspection" => some ⟨"token_introspection", [.object], .required, .carried⟩
  | _ => none

/-- An active answer's members (`decodeMembers`; the scopes the resource
server acts on are the ANSWER's, `Authz.Introspected.scopeSourceSpec`, so
nothing here is compared with a copy). `token_type` is checked for
duplicates and not read: any kind. -/
def activeRead : String → Option Read
  | "active" => some ⟨"active", [.boolean], .required, .decided⟩
  | "iss" => some ⟨"iss", [.string], .required, .decided⟩
  | "sub" => some ⟨"sub", [.string], .required, .carried⟩
  | "aud" => some ⟨"aud", [.string, .strings], .required, .decided⟩
  | "client_id" => some ⟨"client_id", [.string], .required, .carried⟩
  | "iat" => some ⟨"iat", [.natural], .required, .carried⟩
  | "exp" => some ⟨"exp", [.natural], .required, .decided⟩
  | "scope" => some ⟨"scope", [.string], .optional, .carried⟩
  | "grant_id" => some ⟨"grant_id", [.natural], .required, .carried⟩
  | "authorization_details" => some ⟨"authorization_details", [.array], .optional, .carried⟩
  | "token_type" => some ⟨"token_type", Kind.all, .optional, .carried⟩
  | "grantor_iss" => some ⟨"grantor_iss", [.string], .required, .carried⟩
  | "grantor_sub" => some ⟨"grantor_sub", [.string], .required, .carried⟩
  | "acr" => some ⟨"acr", [.string], .optional, .carried⟩
  | "auth_time" => some ⟨"auth_time", [.natural], .optional, .carried⟩
  | "cnf" => some ⟨"cnf", [.object], .optional, .decided⟩
  | _ => none

/-- An inactive answer: `active`, and nothing else is read (RFC 7662 §2.2). -/
def inactiveNames : List String := ["active"]

def inactiveRead : String → Option Read
  | "active" => some ⟨"active", [.boolean], .required, .decided⟩
  | _ => none

/-! ## The formats -/

def accessId : String := "rfc9068-access-token"
def activeId : String := "rfc9701-introspection-active"
def inactiveId : String := "rfc9701-introspection-inactive"

def accessTypRule : TypRule := .mediaType atJwtTyp
def legacyAccessTypRule : TypRule := .exact [atJwtTyp, "application/at+jwt"]
def envelopeTypRule : TypRule := .mediaType jwtTyp
def legacyEnvelopeTypRule : TypRule := .exact [jwtTyp, jwtMediaType]

/-- The algorithms the verifiers read: the AS publishes one RSA key, and
`Jose.verify` takes the algorithm from the key, never the token. -/
def readAlgs : List String := [Jose.Alg.rs256.wire]

def accessFormat (typRule : TypRule) : TokenSurface.Format where
  id := accessId
  header := headerOf (mintHeader sampleKid) typRule readAlgs
  parts := [{ name := "claims"
              writes := writesOf (accessSamples.map fun c => members (wire c.toJson))
              reads := readsOf AccessToken.claimNames accessRead }]

def activeResponses : List JsonValue := activeSamples.map fun c => (ResponseOf.active c).toJson encDetails

def inactiveResponse : JsonValue := (ResponseOf.inactive : Response Bool).toJson encDetails

def answerFormat (id : String) (typRule : TypRule) (responses : List JsonValue)
    (envReads : List Read) (memberReads : List Read) : TokenSurface.Format where
  id := id
  header := headerOf (jwtHeader sampleKid) typRule readAlgs
  parts := [ { name := "claims"
               writes := writesOf (responses.map fun r => members (wire (envelopeOf r)))
               reads := envReads }
           , { name := "claims.token_introspection"
               writes := writesOf (responses.map fun r => members (wire r))
               reads := memberReads } ]

/-- **This package's token surface, today.** -/
def surface : Surface :=
  ⟨[ accessFormat accessTypRule
   , answerFormat activeId envelopeTypRule activeResponses
       (readsOf Introspection.envelopeNames envelopeRead) (readsOf memberNames activeRead)
   , answerFormat inactiveId envelopeTypRule [inactiveResponse]
       (readsOf Introspection.envelopeNames envelopeRead) (readsOf inactiveNames inactiveRead) ]⟩

/-- **The surface of `0b450230`**, from the `Legacy` readers this package
keeps: the access token's `typ` compared exactly, the envelope's four names
and integer `iat`. The writers did not change. -/
def legacySurface : Surface :=
  ⟨[ accessFormat legacyAccessTypRule
   , answerFormat activeId legacyEnvelopeTypRule activeResponses
       (readsOf Introspection.Legacy.envelopeNames legacyEnvelopeRead) (readsOf memberNames activeRead)
   , answerFormat inactiveId legacyEnvelopeTypRule [inactiveResponse]
       (readsOf Introspection.Legacy.envelopeNames legacyEnvelopeRead) (readsOf inactiveNames inactiveRead) ]⟩

/-! ## The self-checks: each declaration against its reader -/

/-- A value of kind `k`. -/
def sampleOf : Kind → JsonValue
  | .string => .str "x"
  | .natural => .num 7
  | .number => .num ⟨75, 1⟩
  | .boolean => .bool true
  | .null => .null
  | .strings => .arr [.str "x"]
  | .array => .arr [.num 1]
  | .object => .obj []

def without (fs : List (String × JsonValue)) (n : String) : List (String × JsonValue) :=
  fs.filter (·.1 != n)

def setMember (fs : List (String × JsonValue)) (n : String) (v : JsonValue) : List (String × JsonValue) :=
  if fs.any (·.1 == n) then fs.map fun (k, w) => if k == n then (k, v) else (k, w) else fs ++ [(n, v)]

/-- **One part's declarations against a decoder** over a full sample (every
declared claim present). Each check is named for the gate's report. -/
def partChecks (fmt : String) (decode : List (String × JsonValue) → Bool)
    (full : List (String × JsonValue)) (reads : List Read) : List (String × Bool) :=
  [(s!"{fmt}: the full sample is read", decode full),
   (s!"{fmt}: an undeclared claim is ignored", decode (full ++ [("x-undeclared", .num 1)]))] ++
  reads.flatMap fun rd =>
    let gone := decode (without full rd.name)
    [(s!"{fmt} {rd.name}: {rd.need.name}, and removing it is {if gone then "read" else "refused"}",
      match rd.need with | .required => !gone | .optional => gone)] ++
    Kind.all.map fun k =>
      let orig := full.lookup rd.name
      let v := match orig with
        | some o => if kindOf o == k then o else sampleOf k
        | none => sampleOf k
      let declared := rd.kinds.any (·.admits k)
      (s!"{fmt} {rd.name}: a {k.name} is {if declared then "read" else "refused"}, as declared",
        decode (setMember full rd.name v) == declared)

/-- The `typ` rule against the reader, on five spellings. -/
def typChecks (fmt : String) (rule : TypRule) (expected : String) (reads : String → Bool) : List (String × Bool) :=
  [expected, expected.toUpper, "application/" ++ expected, "JWT", "at+jwt; v=1"].map fun s =>
    (s!"{fmt}: typ `{s}` is {if rule.ok s then "read" else "refused"}, as the reader does", rule.ok s == reads s)

def sampleExpected : Expected := .ofRemote sampleIssuer sampleResource

def accessDecoded? : Option Decoded := (claimsOfJson (some atJwtTyp) (wire (⟨accessSample true true true, sampleAct⟩ : MintSample).toJson)).toOption

/-- The full access-token sample: every branch's members, and `nbf`. -/
def accessFull : List (String × JsonValue) :=
  members (wire (⟨accessSample true true true, sampleAct⟩ : MintSample).toJson) ++ [("nbf", .num 900)]

def accessChecks (rule : TypRule) (validateTyp : Decoded → Bool) : List (String × Bool) :=
  [("access token: every claim name the reader reads is declared", declaredAll AccessToken.claimNames accessRead)] ++
  accessSamples.map (fun c =>
    (s!"access token: the writer's branch (scope {!c.claims.scope.toList.isEmpty}, acr {c.claims.acr.isSome}, \
       auth_time {c.claims.authTime.isSome}, cnf {c.claims.cnf.isSome}, act {!c.act.isEmpty}) \
       is read and validated",
     (claimsOfJson (some atJwtTyp) (wire c.toJson) >>= fun d => validate sampleExpected d 1500).isOk)) ++
  partChecks "access token" (fun fs => (claimsOfJson (some atJwtTyp) (.obj fs)).isOk) accessFull
    (readsOf AccessToken.claimNames accessRead) ++
  typChecks "access token" rule atJwtTyp fun s => match accessDecoded? with
    | some d => validateTyp { d with typ := some s }
    | none => false

def rsIdentity : RsIdentity := { expected := sampleExpected, client := rsClient, skew := .maximum }

/-- The full envelope sample, around a full active answer. -/
def envelopeFull : List (String × JsonValue) :=
  members (wire (envelopeOf ((ResponseOf.active (activeSample true true true)).toJson encDetails))) ++
  [("exp", .num 2000), ("nbf", .num 900)]

def activeFull : List (String × JsonValue) := members (wire ((ResponseOf.active (activeSample true true true)).toJson encDetails))

def isActive : Except IntrospectionError (Response Unit) → Bool
  | .ok (.active _) => true
  | _ => false

def isInactive : Except IntrospectionError (Response Unit) → Bool
  | .ok .inactive => true
  | _ => false

/-- Both introspection formats, against an envelope reader — today's or the
legacy one: `envDecode` reads the envelope and decodes the answer it carries
(syntax: the kind checks — `envelopeOfClaims` alone takes any value for
`token_introspection`, the answer's decoder refuses all but an object),
`envOk` reads and checks it (the writer's branches and `typ`). -/
def answerChecks (envNames : List String) (envDecl : String → Option Read) (rule : TypRule)
    (envDecode : List (String × JsonValue) → Bool)
    (envOk : Option String → List (String × JsonValue) → Bool) : List (String × Bool) :=
  [("introspection: every envelope name the reader reads is declared", declaredAll envNames envDecl),
   ("introspection: every member name the reader reads is declared", declaredAll memberNames activeRead)] ++
  activeResponses.map (fun r =>
    ("introspection: an active branch is read (envelope checked, members decoded)",
     envOk (some jwtTyp) (members (wire (envelopeOf r))) && isActive (decodeResponse anyArray (wire r)))) ++
  [("introspection: the inactive answer is read as inactive",
    envOk (some jwtTyp) (members (wire (envelopeOf inactiveResponse))) &&
      isInactive (decodeResponse anyArray (wire inactiveResponse)))] ++
  partChecks "introspection envelope" envDecode envelopeFull (readsOf envNames envDecl) ++
  partChecks "introspection active" (fun fs => isActive (decodeResponse anyArray (.obj fs))) activeFull
    (readsOf memberNames activeRead) ++
  partChecks "introspection inactive" (fun fs => isInactive (decodeResponse anyArray (.obj fs)))
    (members (wire inactiveResponse)) (readsOf inactiveNames inactiveRead) ++
  typChecks "introspection" rule jwtTyp fun s => envOk (some s) envelopeFull

/-- Today's envelope reader: decoded and checked at the instant it was signed. -/
def envelopeOk (typ : Option String) (fs : List (String × JsonValue)) : Bool :=
  match envelopeOfClaims typ (.obj fs) with
  | .ok e => (checkEnvelope rsIdentity 1000 e).isOk
  | .error _ => false

def legacyEnvelopeOk (typ : Option String) (fs : List (String × JsonValue)) : Bool :=
  match Introspection.Legacy.envelopeOfClaims typ (.obj fs) with
  | .ok e => (Introspection.Legacy.checkEnvelope 60 rsIdentity 1000 e).isOk
  | .error _ => false

/-- **Today's declarations, against today's readers.** -/
def selfChecks : List (String × Bool) :=
  accessChecks accessTypRule (fun d => (validate sampleExpected d 1500).isOk) ++
  answerChecks Introspection.envelopeNames envelopeRead envelopeTypRule
    (fun fs => match envelopeOfClaims (some jwtTyp) (.obj fs) with
      | .ok e => (decodeResponse anyArray e.response).isOk
      | .error _ => false) envelopeOk

/-- **The backfill's declarations, against the `Legacy` readers.** -/
def legacySelfChecks : List (String × Bool) :=
  accessChecks legacyAccessTypRule (fun d => (AccessToken.Legacy.validateWith 60 audienceContains sampleExpected d 1500).isOk) ++
  answerChecks Introspection.Legacy.envelopeNames legacyEnvelopeRead legacyEnvelopeTypRule
    (fun fs => match Introspection.Legacy.envelopeOfClaims (some jwtTyp) (.obj fs) with
      | .ok e => (decodeResponse anyArray e.response).isOk
      | .error _ => false) legacyEnvelopeOk

end Oauth.TokenFormats
