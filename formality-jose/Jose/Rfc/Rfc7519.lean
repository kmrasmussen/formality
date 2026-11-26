-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
-- `StringOrUri` (§2): "any value containing a ':' … MUST be a URI [RFC3986]",
-- decided by formality-rfc3986's parser, whose language is the RFC's `URI`
-- rule (`Rfc3986.Uri.parse?_isSome_iff`). Reached through formality-parse.
public import Rfc3986.Reference
public import Rfc4648.Encoding

public section

/-!
# JWS Compact Serialization and JWT parsing (RFC 7515, RFC 7519)

## The one design decision that matters

A JWT is three base64url segments joined by dots. *Parsing* it is easy.
The vulnerability is that parsing looks like it produced something
trustworthy — a record with an `email` field is extremely tempting to read.
Every real-world JWT catastrophe is a program that read claims it had not
verified.

So this module makes that a **type error**:

* `UnverifiedJwt` is what parsing produces. It has a header and a *raw payload*
  and there is **no function from it to `Claims`**.
* `VerifiedJwt jwks` (`Jose.Rfc7515`) is the only thing carrying claims. Its
  constructor is private to that module, and — the part that does not rest on
  privacy — it carries a **proof field** stating that parsing and
  signature-checking its token under `jwks` produced exactly its header and
  claims. That equation bottoms out in the standards' verification functions
  (`Crypto.Rs256.verifySpec`, `Crypto.Es256.verifySpec`), uninterpreted
  constants, so for a real token the kernel cannot discharge it: the only way
  to obtain the proof is to run the check through a host whose answers carry
  it (`Jose.verify` natively, `Jose.verifyByPrim` through the crypto effect).
  `#mints Jose.VerifiedJwt` in `Jose.All` pins `Jose.verifyBy` as the only
  mint.

Until 2026-10-15 this paragraph said `VerifiedJwt` "has no public `mk` in the
sense that matters" and cited a theorem (`acceptance_implies_all_checks`) that
did not exist; the constructor was public and the type derived `Inhabited`, so
`{ header := h, claims := c }` was a verified JWT (`PRIVATE-AUDIT.md`, O2).

TheoDD-comment-required: made unrepresentable — `VerifiedJwt jwks` carries
`certified : verifyCompact jwks token = .ok (header, claims)`, so a value with
claims its token's signature does not cover has no inhabitant: the bypasses
`private mk ::` does not stop (`by constructor`, `extends`) reach the same
undischargeable goal. Pinned by the `#guard_msgs` forgery in `Jose.lean`.

## Base64url, and why decoding is strict

Segments are base64url **without padding** (RFC 7515 §2, "BASE64URL(OCTETS)").
`Rfc4648.decode .base64urlUnpadded` is strict and canonical: it rejects `+`, `/`, `=`,
whitespace, an impossible `n % 4 == 1` length, and non-zero padding bits. That
last rule is load-bearing here — a lax decoder admits two spellings of the same
signature bytes, and a check done on the *string* would then be bypassable.

## What is deliberately NOT here

* **JWE (encrypted tokens).** Google does not issue them and we do not accept
  them. A five-segment token is rejected as malformed rather than half-handled.
* **Anything reading `alg` to choose a verifier.** See `Jose/Rfc/Rfc7515/Core.lean`.

## The time claims (§2, §4.1.4–§4.1.6): one check, below

`exp`, `nbf` and `iat` are decided once, here, by `checkTime` — a total
function of the claims set, a `now` the caller passes, and a `TimePolicy`
whose `Leeway` cannot exceed 60 s by type. Every validator on the stack is
meant to call it (the OpenID Connect layer's `Oidc.checkIdToken` does since
2026-11-10; the OAuth layer's RFC 9068 check is the proposed follow-up).
What is proved of it is `Jose.Theory.Time`.
-/


/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

* **Spelling** — `StringOrUri.toJson`, `StringOrUri.ofUri`, `TimeClaim.name`,
  `timeClaimNames`.
* **The time rule** — `checkExp`, `checkNotBefore`, `TimeClaims.check`
  (RFC 7519 §4.1.4–4.1.6 over values already read; dependents decide it on
  literal claims), the arithmetic it is stated in (`NumericDate.scale`,
  `ofNat`, `floor`, `ceil`) and the leeway constants (`Leeway.zero`,
  `maximum`); `JsonValue.asNumericDate?`, a selector like `Jose.Json`'s.
* **Derived decidable equality.**
* **Hidden** — every reader: `readHeader`, `readKid`, `readClaims`,
  `compactSegments`, `parseSegments`, `parseJwt`, `StringOrUri.ofString?`,
  `Leeway.ofSeconds?`, `readTimeClaim`, `readTimeClaims`, `checkTime`; their
  laws are `Jose.Theory.Read`'s and `Jose.Theory.Time`'s (`readKid_ok`,
  `parseSegments_of`, `readTimeClaims_of`, `checkTime_ok_iff`, …). -/

namespace Jose

/-! ## JWS Compact Serialization -/

/-- Why a token could not be parsed. Carries no token content: these strings end
    up in logs, and a logged token is a session-hijacking credential. -/
inductive JwtParseError where
  /-- Not exactly three dot-separated segments. (A five-segment JWE lands here.) -/
  | wrongSegmentCount (found : Nat)
  /-- A segment was empty. -/
  | emptySegment
  /-- A segment was not valid, canonical, unpadded base64url. -/
  | badBase64 (segment : String)
  /-- A decoded segment was not UTF-8. -/
  | notUtf8 (segment : String)
  /-- A decoded segment was not JSON, or not a JSON *object*. -/
  | badJson (segment : String)
  /-- The header or the claims set names a member twice — at any depth
      (`JsonValue.DeepDistinct`). RFC 7515 §4 / §10.12 (Header Parameter
      names) and RFC 7519 §4 (Claim Names): "MUST either reject … or use a
      JSON parser that returns only the lexically last duplicate member
      name"; this package rejects. Nested objects are the declared
      strengthening (I-JSON, RFC 7493 §2.3; see `Jose.Json`). Names the
      segment, never the member: the name is token content. -/
  | duplicateMember (segment : String)
  /-- The header's `kid` is present and not a string. RFC 7515 §4.1.4: "Its
      value MUST be a case-sensitive string"; a number, `null`, an array or an
      object is a malformed header. Before 2026-11-19 such a `kid` was read as
      "no kid" and dropped (`lookup "kid" >>= asString?`), so a token every
      conforming verifier refuses was accepted here and every key of the set
      was tried. -/
  | kidNotString
  /-- The header carries `crit` (RFC 7515 §4.1.11). Every name it may
      legitimately list is an extension "that MUST be understood and
      processed", and this package implements none, so every such JWS is
      invalid; a malformed `crit` (empty, naming a parameter RFC 7515 or JWA
      define, repeated, or naming an absent parameter) is refused under the
      section's "Recipients MAY consider the JWS to be invalid". -/
  | critical
  deriving Repr, @[expose] DecidableEq, Inhabited

def JwtParseError.toString : JwtParseError → String
  | .wrongSegmentCount n => s!"expected 3 JWS segments, found {n}"
  | .emptySegment => "a JWS segment was empty"
  | .badBase64 seg => s!"{seg} segment is not canonical unpadded base64url"
  | .notUtf8 seg => s!"{seg} segment is not UTF-8"
  | .badJson seg => s!"{seg} segment is not a JSON object"
  | .duplicateMember seg => s!"{seg} segment names a member twice (RFC 7515 §4, RFC 7519 §4)"
  | .kidNotString => "header kid is not a string (RFC 7515 §4.1.4)"
  | .critical => "header carries crit: no JWS extension is implemented here (RFC 7515 §4.1.11)"

instance : ToString JwtParseError := ⟨JwtParseError.toString⟩

/-- A JOSE header (RFC 7515 §4). Only the parameters we act on are named. -/
structure JoseHeader where
  /-- `alg` — the algorithm the *token* claims. **Never** use this to select a
      verifier; see `Jose/Rfc/Rfc7515/Core.lean`. Kept so it can be *compared* against the
      expected algorithm and rejected on mismatch. -/
  alg : String
  /-- `kid` — which key of the issuer's JWKS signed this. A hint for key
      selection, not a security decision: a wrong `kid` just fails to verify. -/
  kid : Option String
  /-- `typ`, if present. -/
  typ : Option String
  /-- The raw header object, for anything else a caller needs. -/
  raw : JsonValue
  deriving Inhabited, Repr

/--
A syntactically well-formed JWT **whose signature has not been checked**.

There is deliberately **no accessor returning claims** from this type. The
payload is available only as `payloadJson`, and the naming is meant to make a
reviewer stop: anything read from it is attacker-controlled. The only supported
route to claims is `Jose.verify`, which parses the token itself and produces a
`VerifiedJwt`.
-/
structure UnverifiedJwt where
  /-- The parsed JOSE header. Reading `alg`/`kid` before verification is safe
      and necessary (key selection), which is why the header IS exposed. -/
  header : JoseHeader
  /-- The payload as JSON — **UNVERIFIED**. Do not read claims from this. -/
  payloadJson : JsonValue
  /-- The exact bytes the signature covers: `BASE64URL(header) ++ "." ++
      BASE64URL(payload)` (RFC 7515 §5.2 step 8). Kept verbatim from the input
      rather than re-serialized, so a re-encoding difference cannot change what
      was signed. -/
  signingInput : ByteArray
  /-- The decoded signature octets. -/
  signature : ByteArray
  deriving Inhabited

/-! ### The header and the claims set: what a JOSE object must be

The segments are decoded by `parseSegments`; these two functions are the
rules RFC 7515 §4 and RFC 7519 §4 add to "a JSON object". Separate so that
`Jose.Theory` can state them of the readers `parseJwt` runs, and the `Spec`s
there can name the readers they rule out. -/

/-- **A header's `kid`, if present, must be a string** (RFC 7515 §4.1.4: "Its
value MUST be a case-sensitive string"). Absent is `none`; present and a
string is `some`; anything else is `JwtParseError.kidNotString` — refused,
never read as "no kid". Separate from `readHeader` so that its law
(`Jose.Theory.readKid_ok`) is about one function; `typ` is deliberately not
held to this (§4.1.9 has no MUST, and nothing here decides on it).

TheoDD-comment-required: regression theorem added — `readKid_ok_str`,
`readHeader_ok_kid_string`, `parseJwt_kid_string` and `kidStringSpec`; J54
(the selector instead of the rule) stops the build at `readKid_ok` (checked
2026-11-19). -/
def readKid (hJson : JsonValue) : Except JwtParseError (Option String) :=
  match hJson.lookup "kid" with
  | none => pure none
  | some k =>
    match k.asString? with
    | some s => pure (some s)
    | none => throw .kidNotString

/--
**Read a JOSE Header** (RFC 7515 §4) from its decoded JSON object.

* **Names are distinct, at every depth** (§4, §10.12): "JWS parsers MUST
  either reject JWSs with duplicate Header Parameter names or use a JSON
  parser that returns only the lexically last duplicate member name".
  Rejected — the first branch. `{"alg":"RS256","alg":"none"}` is RS256 to a
  first-wins reader and `none` to an ECMAScript one; that disagreement is the
  attack, and refusing it leaves nothing for two readers to disagree about
  (`Jose.Theory.parseJwt_header_lexically_last`). Since 2026-11-19 the rule is
  `JsonValue.DeepDistinct`: an object nested in the header — the `jwk`
  parameter DPoP's proof carries, most of all — is held to it too.
* **`alg` is present** (§4.1.1, "MUST be present … MUST be understood"). A
  header without a string `alg` is malformed, not "alg: none".
* **`kid`, if present, is a string** (§4.1.4: "Its value MUST be a
  case-sensitive string"). A `kid` that is a number, `null`, an array or an
  object is refused (`JwtParseError.kidNotString`) rather than read as "no
  kid": the header is malformed, and a malformed header must not be accepted
  with its malformation dropped. `typ` is *not* held to this: §4.1.9 says its
  value "is a case-insensitive string" without a MUST, and nothing here
  decides anything on it.
* **`crit` is understood** (§4.1.11): this package implements no extension, so
  a header carrying `crit` at all is refused (`JwtParseError.critical`). The
  §4 rule "unless listed as a critical Header Parameter, … all Header
  Parameters not defined by this specification MUST be ignored" is then the
  rule for every header that reaches a verifier: `kid` and `alg` are read,
  everything else ignored (`Jose.Theory.readHeader_congr`).
-/
def readHeader (hJson : JsonValue) : Except JwtParseError JoseHeader := do
  if _h : hJson.DeepDistinct then pure () else throw (.duplicateMember "header")
  let alg ← match hJson.lookup "alg" >>= JsonValue.asString? with
    | some a => pure a | none => throw (.badJson "header")
  if hJson.names.contains "crit" then throw .critical
  let kid ← readKid hJson
  return { alg, kid, typ := hJson.lookup "typ" >>= JsonValue.asString?, raw := hJson }

/--
**Read a JWT Claims Set** (RFC 7519 §4) from its decoded JSON object: "The
Claim Names within a JWT Claims Set MUST be unique; JWT parsers MUST either
reject JWTs with duplicate Claim Names or use a JSON parser that returns only
the lexically last duplicate member name". Rejected, for every claim — not
only the security claims `Oidc.hasDuplicateSecurityClaim` and the RFC 9068
reader refuse, which until 2026-11-10 left `email` twice read first-wins —
**and at every depth** (`JsonValue.DeepDistinct` since 2026-11-19): a claims
set such as `{"cnf":{"jkt":"a","jkt":"b"}}` is refused, because the object
inside `cnf` is read by one component first-wins and by an ECMAScript peer
last-wins. That depth is the declared strengthening (I-JSON, RFC 7493 §2.3);
`Jose.Json` says what it costs and why.

No claim is *read* here: a claim this package does not understand is ignored
by never being looked at (RFC 7519 §4), and the ones a validator understands
are its own business (`Oidc.checkIdToken`, `Oauth.AccessToken.validate`).
-/
def readClaims (pJson : JsonValue) : Except JwtParseError JsonValue := do
  if _h : pJson.DeepDistinct then pure () else throw (.duplicateMember "payload")
  return pJson

/-- **The `.`-separated segments of a compact serialization** (RFC 7515
§7.1), in order — core's `String.split` on the character `.`, whose theory
says what it returns: three dot-free strings joined by `.` split back into
exactly those three (`Jose.Theory.compactSegments_three`, from core's
`String.toList_split_intercalate`).

Until 2026-11-11 `parseSegments` called the legacy `String.splitOn "."`,
which has no lemmas at all; that, and nothing about JOSE, is why the
producer's read-back (`Jose.Rfc.Rfc7515.Sign`) could not be stated. The two
agree on every input — both split at every `.`, keeping empty segments
(`"a..b"` is `["a", "", "b"]`, refused below as `emptySegment`) — and
`josetest` runs the reader on real tokens. -/
def compactSegments (token : String) : List String :=
  (token.split '.').toList.map (·.copy)

/-- The three segments of a JWS Compact Serialization, decoded: the header
and payload as JSON **objects** (any other JSON value is `badJson`), the
signing input verbatim, and the signature octets. No JOSE rule is applied
yet — that is `readHeader` / `readClaims`. -/
def parseSegments (token : String) :
    Except JwtParseError (JsonValue × JsonValue × ByteArray × ByteArray) := do
  let parts := compactSegments token
  let (h, p, s) ← match parts with
    | [h, p, s] => pure (h, p, s)
    | other => throw (.wrongSegmentCount other.length)
  if h.isEmpty || p.isEmpty || s.isEmpty then throw .emptySegment
  let hBytes ← match Rfc4648.decode .base64urlUnpadded h with
    | some b => pure b | none => throw (.badBase64 "header")
  let pBytes ← match Rfc4648.decode .base64urlUnpadded p with
    | some b => pure b | none => throw (.badBase64 "payload")
  let sBytes ← match Rfc4648.decode .base64urlUnpadded s with
    | some b => pure b | none => throw (.badBase64 "signature")
  let hStr ← match String.fromUTF8? hBytes with
    | some x => pure x | none => throw (.notUtf8 "header")
  let pStr ← match String.fromUTF8? pBytes with
    | some x => pure x | none => throw (.notUtf8 "payload")
  let hJson ← match Json.parse hStr with
    | some (.obj f) => pure (JsonValue.obj f)
    | _ => throw (.badJson "header")
  let pJson ← match Json.parse pStr with
    | some (.obj f) => pure (JsonValue.obj f)
    | _ => throw (.badJson "payload")
  -- The signing input verbatim from the input: everything before the LAST dot.
  return (hJson, pJson, (h ++ "." ++ p).toUTF8, sBytes)

/--
Parse a JWS Compact Serialization (RFC 7515 §7.1) into its three parts.

**Parsing is not validation.** The result is an `UnverifiedJwt`; nothing here
checks a signature, an issuer, or an expiry. What it does check is that the
header and the claims set are JOSE objects at all (`readHeader`,
`readClaims`): names distinct, `alg` present, no `crit`.
-/
def parseJwt (token : String) : Except JwtParseError UnverifiedJwt := do
  let (hJson, pJson, signingInput, signature) ← parseSegments token
  let header ← readHeader hJson
  let payloadJson ← readClaims pJson
  return { header, payloadJson, signingInput, signature }

/-! ## StringOrURI (§2)

"A JSON string value, with the additional requirement that while arbitrary
string values MAY be used, any value containing a ":" character MUST be a
URI [RFC3986]." The registered claims that are StringOrURIs are `iss`
(§4.1.1), `sub` (§4.1.2) and `aud` (§4.1.3).

Until 2026-11-11 nothing on the stack had this type: the issuers' `iss` and
`sub`/`aud` were configured `String`s, URLs by deployment rather than by type,
so a value such as `tenant:42 west` — a colon, and not a URI — was a claim the
stack could write (RFC7519-MATRIX `2/string-or-uri`). The adopters since:
`Oauth.Subject` holds one (2026-11-23), `Oauth.Issuer.toClaim` and
`OidcOp.IdClaims.iss`/`.sub` are ones, and every `aud` the OAuth layer *reads*
is validated against §2 (`Oauth.Audience.ofWire?`). It is §2 exactly, neither
stricter nor looser (`ofString?_isSome_iff`): a value without `:` is any
string, a value with one is accepted exactly when it is in the language of
RFC 3986's `URI` rule — an absolute URI, fragment allowed, not a relative
reference. -/

/-- **A StringOrURI value** (RFC 7519 §2): a string which, if it contains
`:`, is a URI. The constructor is public: the second field is the rule, so
no value breaks it. -/
structure StringOrUri where
  /-- The string. -/
  value : String
  /-- §2: "any value containing a ":" character MUST be a URI [RFC3986]". -/
  uri_of_colon : ':' ∈ value.toList → Rfc3986.Grammar.URI.Lang value.toList

namespace StringOrUri

/-- **Read a StringOrURI** from a string: `none` exactly when it contains `:`
and is not a URI (`Rfc3986.Uri.parse?`, whose language is RFC 3986 §3's
`URI`). -/
def ofString? (s : String) : Option StringOrUri :=
  if hc : ':' ∈ s.toList then
    if hu : (Rfc3986.Uri.parse? s).isSome then
      some ⟨s, fun _ => Rfc3986.Uri.parse?_isSome_iff.mp hu⟩
    else none
  else some ⟨s, fun h => absurd h hc⟩

/-- A URI is a StringOrURI — the issuer identifier case (`iss` is an `https`
URL by RFC 8414 §2 and OIDC Discovery §3). -/
@[expose] def ofUri (u : Rfc3986.Uri) : StringOrUri := ⟨u.toString, fun _ => Rfc3986.Uri.lang_toString u⟩

/-- **A string with no `:` is a StringOrURI** — §2 constrains only values
*containing* `:` ("any value containing a \":\" character MUST be a URI").
The constructor for an identifier source that is ours and whose spelling is
known colon-free: a decimal account id (`Authz.tenantSubject`), a fixed
fixture. -/
@[expose] def ofNoColon (s : String) (h : ':' ∉ s.toList) : StringOrUri :=
  ⟨s, fun hc => absurd hc h⟩

/-- `ofNoColon` keeps the string it was given. -/
theorem ofNoColon_value (s : String) (h : ':' ∉ s.toList) : (ofNoColon s h).value = s := rfl

/-- The equality the protocol compares is equality of the strings
(`Oauth.AccessToken.AccessClaims` derives `DecidableEq`): the proof field is a
`Prop`, so proof irrelevance makes equal values equal. Exposed so that a
dependent package's `decide` can reduce it — a claims fixture whose `sub` is a
`StringOrUri` is checked by `decide`. -/
theorem eq_iff_value {a b : StringOrUri} : a = b ↔ a.value = b.value :=
  ⟨fun e => congrArg StringOrUri.value e, fun h => by cases a; cases b; simp_all⟩

@[expose] instance : DecidableEq StringOrUri := fun a b =>
  match decEq a.value b.value with
  | isTrue h => isTrue (eq_iff_value.mpr h)
  | isFalse h => isFalse (fun e => h (eq_iff_value.mp e))

instance : Hashable StringOrUri := ⟨fun v => hash v.value⟩
instance : Repr StringOrUri := ⟨fun v _ => repr v.value⟩
instance : ToString StringOrUri := ⟨value⟩

/-- The claim value, as JSON: a string (§2, "A JSON string value"). -/
@[expose] def toJson (v : StringOrUri) : JsonValue := .str v.value

/-- **`ofString?` is §2, exactly**: it accepts a string if and only if the
string has no `:` or is a URI — so the type refuses nothing the RFC allows
and admits nothing it forbids. -/
theorem ofString?_isSome_iff (s : String) :
    (ofString? s).isSome ↔ (':' ∈ s.toList → Rfc3986.Grammar.URI.Lang s.toList) := by
  unfold ofString?
  split
  · rename_i hc
    split
    · rename_i hu
      exact ⟨fun _ _ => Rfc3986.Uri.parse?_isSome_iff.mp hu, fun _ => rfl⟩
    · rename_i hu
      refine ⟨fun h => ?_, fun hl => absurd (Rfc3986.Uri.parse?_isSome_iff.mpr (hl hc)) hu⟩
      simp at h
  · rename_i hc
    exact ⟨fun _ h => absurd h hc, fun _ => rfl⟩

/-- `ofString?` keeps the string it was given. -/
theorem ofString?_value {s : String} {v : StringOrUri} (h : ofString? s = some v) : v.value = s := by
  unfold ofString? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

/-- `ofUri` writes the URI's own text. -/
theorem ofUri_value (u : Rfc3986.Uri) : (ofUri u).value = u.toString := rfl

/-- **A StringOrURI written in code**, its parse decided by the kernel — the
claim-side twin of `Oauth.Issuer.ofLiteral`. -/
def ofLiteral (s : String) (h : (ofString? s).isSome = true := by decide) : StringOrUri :=
  match e : ofString? s with
  | some v => v
  | none => absurd h (by simp [e])

/-- **A literal StringOrURI is the string written** — without evaluating the
parser (`ofString?_value`), so a statement about a fixture costs no kernel run
of RFC 3986. -/
@[simp] theorem ofLiteral_value (s : String) (h : (ofString? s).isSome = true) :
    (ofLiteral s h).value = s := by
  unfold ofLiteral
  split
  · rename_i v e; exact ofString?_value e
  · exfalso; simp_all

end StringOrUri

/-! ## NumericDate (§2) and the time claims (§4.1.4 `exp`, §4.1.5 `nbf`, §4.1.6 `iat`)

JOSE rung T5 (2026-11-10). Until then RFC 7519's time rules lived in two
validators, neither of them JOSE: the OpenID Connect layer's `checkExpiry` (a leeway of
any `Nat`) and the OAuth layer's RFC 9068 check (no leeway), each reading
`exp` with `JsonValue.asNat?` — and **neither read `nbf`**, so a JWT was
accepted before its not-before time (RFC7519-MATRIX F1, F2). The rule now has
one home, the lowest layer that knows what a claims set is.

### The three decisions (coordinator decision #44, taken while Kasper was away)

* **Leeway.** One configured bound, `Leeway`, at most `Leeway.maxSeconds`
  (60 s) *by type*, applied identically to `exp`, `nbf` and a future `iat`.
  RFC 7519 §4.1.4/§4.1.5: "Implementers MAY provide for some small leeway,
  usually no more than a few minutes" — 60 s is inside "a few minutes", and
  the bound is a field, not a default a caller can raise by passing a bigger
  `Nat`.
* **Fractional NumericDates are accepted** (§2: "non-integer values can be
  represented"), held **exactly** (`NumericDate`: the JSON number's decimal
  value, never a float) and **rounded conservatively**: `exp` down
  (`NumericDate.floor` — a token never lives longer than it says), `nbf` and
  `iat` up (`NumericDate.ceil` — a token never starts earlier than it says).
  Until 2026-11-10 `1300819380.5` was refused as "no `exp`", a refusal of
  conforming input (RFC7519-MATRIX F3).
* **Time is a parameter.** `now` is Unix seconds, passed in; nothing here
  reads a clock (CLAUDE.md, "Time as a modelled effect";
  `Crypto.verifyTokenAt` is the pattern).

### One declared strengthening: a future `iat` is refused

RFC 7519 §4.1.6 gives `iat` no processing rule. `checkTime` refuses a token
whose `iat` is later than `now + leeway`. The attack it blocks: a relying
party that bounds a token's age (`now - iat ≤ maxAge`, OIDC Core §3.1.3.7
clause 10) is told nothing by a future `iat` — `now - iat` is negative, so
the bound holds for any age at all, and a token minted with a far-future
`iat` (a skewed issuer, or a forger with a stolen key) defeats every
max-age rule until its `exp`. With the refusal, `iat` is a second not-before
(`Jose.Theory.Time.check_mono` names both), and a max-age check means what
it says. OIDC Core clause 10 permits it ("tokens that were issued too far
away from the current time"); RFC 9068 is silent. Declared here (D-T5); accepted by the coordinator, decision #44.
-/

/-- **A NumericDate** (RFC 7519 §2): "A JSON numeric value representing the
number of seconds from 1970-01-01T00:00:00Z UTC until the specified UTC
date/time, ignoring leap seconds … non-integer values can be represented."

Held **exactly**, as the decimal value the JSON number denotes:
`mantissa / 10 ^ exponent` seconds — the representation formality-rfc8259's
`number` produces (`Lean.JsonNumber`'s fields, under names of our own). Never
a binary float: a rounding error in `exp` is a token that lives longer. -/
structure NumericDate where
  /-- The digits, signed. -/
  mantissa : Int
  /-- How many of them are after the decimal point. -/
  exponent : Nat
  deriving @[expose] DecidableEq, Repr, Inhabited

namespace NumericDate

/-- `10 ^ exponent`, the denominator of the value. -/
@[expose] def scale (d : NumericDate) : Int := (10 : Int) ^ d.exponent

/-- A whole number of seconds. -/
@[expose] def ofNat (n : Nat) : NumericDate := ⟨n, 0⟩

/-- **Rounded down**, to whole seconds: the rounding for `exp`. -/
@[expose] def floor (d : NumericDate) : Int := d.mantissa / d.scale

/-- **Rounded up**, to whole seconds: the rounding for `nbf` and `iat`. -/
@[expose] def ceil (d : NumericDate) : Int := -((-d.mantissa) / d.scale)

end NumericDate

/-- A NumericDate claim value: a JSON **number** (§4.1.4: "Its value MUST be
a number containing a NumericDate value") — a string, `null` or anything else
is `none`, and so is malformed, never absent.

A JSON number is its exact value (`Rfc8259.Decimal`), so this is a
renaming of fields: `1300819380.5`, `1.3008193805E9` and `1300819380` are
read as what they denote. Until 2026-11-11 the value held a number's spelling
and this function re-parsed it with the umbrella `Rfc8259.parse`
(`Lean.Json`); same results, one parser fewer. Integer values are what they
were (`Jose.Theory.Time.asNumericDate?_nat`). `@[expose]`: a selector over a
value already read, like `Jose.JsonValue.asNat?` (that module says why). -/
@[expose] def JsonValue.asNumericDate? : JsonValue → Option NumericDate
  | .num n => some ⟨n.mantissa, n.exponent⟩
  | _ => none

/-- The most clock skew any validator on this stack tolerates, in seconds:
coordinator decision #44 (2026-11-10, taken while Kasper was away; he may
revise it — this is the one place to). -/
abbrev Leeway.maxSeconds : Nat := 60

/-- **The leeway** for clock skew (RFC 7519 §4.1.4, §4.1.5): at most
`Leeway.maxSeconds`, by type. -/
structure Leeway where
  /-- Seconds. -/
  seconds : Nat
  /-- "usually no more than a few minutes" (§4.1.4), made a bound. -/
  bounded : seconds ≤ Leeway.maxSeconds := by decide

namespace Leeway

/-- No leeway. -/
@[expose] def zero : Leeway := ⟨0, by decide⟩

/-- The most leeway a validator may grant, and what the OpenID Connect layer's relying
party grants (its default before 2026-11-10 was the same 60 s). -/
@[expose] def maximum : Leeway := ⟨maxSeconds, by decide⟩

/-- A leeway from configuration: `none` above the bound — refused, never
clamped, so a misconfiguration is seen rather than silently narrowed. -/
def ofSeconds? (s : Nat) : Option Leeway :=
  if h : s ≤ maxSeconds then some ⟨s, h⟩ else none

instance : Inhabited Leeway := ⟨zero⟩

end Leeway

/-- Whether a token without `exp` may be accepted. RFC 7519 §4.1.4: "Use of
this claim is OPTIONAL" — for a profile to decide; OIDC Core §2 and RFC 9068
§2.2 make it REQUIRED, and a token that never expires is what an attacker
wants, so `required` is the default. -/
inductive ExpRule where
  | required
  | optional
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- **A validator's time policy**: the leeway, and whether `exp` is required. -/
structure TimePolicy where
  leeway : Leeway
  exp : ExpRule := .required
  deriving Inhabited

/-- The three time claims. -/
inductive TimeClaim where
  | exp
  | nbf
  | iat
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- Its Claim Name (§4.1.4–§4.1.6). -/
@[expose] def TimeClaim.name : TimeClaim → String
  | .exp => "exp"
  | .nbf => "nbf"
  | .iat => "iat"

/-- **Every claim name `checkTime` reads.** Nothing else in a claims set can
change its verdict (`Jose.Theory.Time.checkTime_congr`, RFC 7519 §4's
"claims that are not understood … MUST be ignored"). -/
@[expose] def timeClaimNames : List String := ["exp", "nbf", "iat"]

/-- Why a token is outside its time window. The instants are times, not
token content worth hiding (the `JwtParseError` rule is about content that
could be a credential), and are what an operator needs to see clock skew. -/
inductive TimeError where
  /-- No `exp`, and the policy requires one. -/
  | missingExpiry
  /-- The claim is present and not a NumericDate. -/
  | malformed (claim : TimeClaim)
  /-- §4.1.4: `now` is not before `exp` (rounded down) plus the leeway. -/
  | expired (exp : Int) (now : Nat)
  /-- §4.1.5: `now` plus the leeway is before `nbf` (rounded up). -/
  | notYetValid (nbf : Int) (now : Nat)
  /-- D-T5: `now` plus the leeway is before `iat` (rounded up). -/
  | issuedInFuture (iat : Int) (now : Nat)
  deriving Repr, @[expose] DecidableEq, Inhabited

def TimeError.toString : TimeError → String
  | .missingExpiry => "the token has no exp claim"
  | .malformed c => s!"the {c.name} claim is not a NumericDate (RFC 7519 §2)"
  | .expired e n => s!"expired at {e} (now {n})"
  | .notYetValid b n => s!"not valid before {b} (now {n})"
  | .issuedInFuture i n => s!"issued in the future, at {i} (now {n})"

instance : ToString TimeError := ⟨TimeError.toString⟩

/-- The time claims of a claims set, read (`readTimeClaims`). -/
structure TimeClaims where
  exp : Option NumericDate
  nbf : Option NumericDate
  iat : Option NumericDate
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- One time claim: absent is `none`; present and a NumericDate is `some`;
present and anything else is `malformed`. -/
def readTimeClaim (claims : JsonValue) (c : TimeClaim) : Except TimeError (Option NumericDate) :=
  match claims.lookup c.name with
  | none => .ok none
  | some v =>
    match v.asNumericDate? with
    | some d => .ok (some d)
    | none => .error (.malformed c)

/-- **Read the three time claims.** Reads `exp`, `nbf` and `iat` and nothing
else. (The claims set's names are distinct by the time a validator sees it —
`Jose.Theory.VerifiedJwt.claims_lexically_last` — so the first-wins `lookup`
is the only reading there is.) -/
def readTimeClaims (claims : JsonValue) : Except TimeError TimeClaims := do
  let exp ← readTimeClaim claims .exp
  let nbf ← readTimeClaim claims .nbf
  let iat ← readTimeClaim claims .iat
  return { exp, nbf, iat }

/-- §4.1.4: "the current date/time MUST be before the expiration date/time
listed in the "exp" claim", with the leeway, `exp` rounded **down**. -/
@[expose] def checkExp (p : TimePolicy) (now : Nat) : Option NumericDate → Except TimeError Unit
  | none =>
    match p.exp with
    | .required => .error .missingExpiry
    | .optional => .ok ()
  | some e =>
    if (now : Int) < e.floor + p.leeway.seconds then .ok () else .error (.expired e.floor now)

/-- A not-before rule — §4.1.5's for `nbf` ("the current date/time MUST be
after or equal to the not-before date/time"), D-T5's for `iat` — with the
leeway, the instant rounded **up**. -/
@[expose] def checkNotBefore (leeway : Leeway) (now : Nat) (err : Int → TimeError) :
    Option NumericDate → Except TimeError Unit
  | none => .ok ()
  | some b => if b.ceil ≤ (now : Int) + leeway.seconds then .ok () else .error (err b.ceil)

/-- **The time window's decision**, over time claims already read.

`@[expose]`, with `checkExp` and `checkNotBefore`: this is RFC
7519 §4.1.4–4.1.6's rule itself, over values already read — no parsing — and
dependents decide it on literal claims (an RFC 7523 assertion check's Specs
refute their counters by evaluating it), like RFC 9110's tables. What reads
the claims (`readTimeClaims`, `checkTime`) is hidden behind `Jose.Theory.Time`'s
laws. -/
@[expose] def TimeClaims.check (p : TimePolicy) (now : Nat) (t : TimeClaims) : Except TimeError Unit := do
  checkExp p now t.exp
  checkNotBefore p.leeway now (.notYetValid · now) t.nbf
  checkNotBefore p.leeway now (.issuedInFuture · now) t.iat

/-- **RFC 7519's time window, at the JOSE layer**: read `exp`, `nbf`, `iat`
from a claims set and decide them at `now`. Returns the claims read, for a
validator that records them. Total; reads no clock. -/
def checkTime (p : TimePolicy) (now : Nat) (claims : JsonValue) : Except TimeError TimeClaims := do
  let t ← readTimeClaims claims
  t.check p now
  return t

end Jose
