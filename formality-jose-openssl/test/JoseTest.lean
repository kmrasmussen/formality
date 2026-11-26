-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Sign
public import Check
public import Rfc8259.JsonText
import Rfc8259.ValueFastEq
public import Jose.Theory
public import JoseOpenssl.Rfc.Rfc7515.HeaderJwk
public import Jose.Rfc.Rfc7638
public import CryptoOpenssl.Hmac
public import Crypto.Sha256
public import JoseOpenssl.Rfc.Rfc7515.Openssl
public import JoseOpenssl.Rfc.Rfc7518.Openssl
public import Jose.Rfc.Rfc7638.Core
-- No `Lean.Json`: the byte references against the `Lean.Json` emitters run
-- at build time, in `Jose.Rfc.Rfc7515.SignLeanJson` (the JWS header) and
-- `Jose.LeanJson` (the JWK Set), which only `Jose.All` imports; the Wycheproof
-- corpus is read by the stack's own JSON reader.

public section
@[expose] section

/-!
# formality-jose test suite

Exits NON-ZERO on any failure; the count reaches the gate as a typed
`Check.Outcome` through `Check.reportCounts`.

The JOSE checks: the JSON reader's hardening (the reader is formality-parse's
member-list parser, `Json.parse`), JWK Set parsing rejections, Google's real
JWKS, the required key sizes, ES256 against the published corpus, and the time
window. Checks that drive signed ID-token fixtures through verification belong
with the identity layer and live where those fixtures are.
-/

open Jose

/-- **This suite's SHA-256 is the pure backend** — FIPS 180-4's definition,
compiled. The suite tests JOSE against the specification; that OpenSSL's
SHA-256 is the specification is formality-crypto's to test (`cryptotest`: NIST
CAVP and the differential), and every backend is the pure one
(`Crypto.Sha256.Backend.eq_pure`), so nothing here depends on which. -/
instance : Crypto.Sha256.Backend := .pure


abbrev Counters := IO.Ref (Nat × Nat)

def check (c : Counters) (name : String) (ok : Bool) : IO Unit := do
  let (p, f) ← c.get
  if ok then c.set (p + 1, f)
  else
    c.set (p, f + 1)
    IO.eprintln s!"  FAIL: {name}"

def checkEq {α : Type} [BEq α] [ToString α] (c : Counters) (name : String) (actual expected : α)
    : IO Unit := do
  if actual == expected then check c name true
  else
    check c name false
    IO.eprintln s!"    expected: {expected}"
    IO.eprintln s!"    actual:   {actual}"


/-! ## 6. Google's real JWKS parses

Not a mock: the actual document fetched from
`https://www.googleapis.com/oauth2/v3/certs` on 2026-09-05, saved in
`spec/google-jwks.json`. This guards against our parser working only on
JWKS documents we ourselves generated.
-/

/-- **The JWK Set document as a server serves it**: `Rfc8259.jsonText` of the
document, the stack's own printer — not a `Lean.Json` body, whose tree map
sorted the members. Every check below that reads a published set back reads
THIS text. What it is against the `Lean.Json` document it replaced — the same
JSON value, members reordered — is a build-time differential,
`Jose.LeanJson`. -/
def servedJwks (s : PublishedJwks) : String :=
  Rfc8259.jsonText s.toJson

/-- The served text is formality-rfc8259's printer's, and it reads back
through `parseJwks` as the set we verify with. -/
def checkJwksBytes (c : Counters) (label : String) (s : PublishedJwks) : IO Unit := do
  match Rfc8259.JsonValue.print s.toJson with
  | some text =>
    checkEq c s!"{label}: the served text is the printer's" (servedJwks s) text
    check c s!"{label}: printed Lean-free, the set reads back as toJwkSet"
      ((parseJwks text).toOption == some s.toJwkSet)
  | none => check c s!"{label}: the set prints" false

def runGoogleJwksTest (c : Counters) : IO Unit := do
  IO.println "Google's real JWKS"
  let path := "spec/google-jwks.json"
  if !(← System.FilePath.pathExists path) then
    IO.eprintln s!"  SKIP: {path} not found"
    return
  let doc ← IO.FS.readFile path
  match parseJwks doc with
  | .error e => check c s!"Google's real JWKS parses ({e})" false
  | .ok set =>
    check c "Google's real JWKS parses" true
    check c "Google's JWKS yields at least one usable RS256 key" (set.keys.length ≥ 1)
    -- Every key Google publishes for ID tokens is RSA-2048 — and so passes
    -- RFC 7518 §3.3's floor, with nothing refused.
    check c "every key in Google's JWKS has a 256-byte modulus (RSA-2048)"
      (set.keys.all (fun k => (k.key.rsa?.map (·.n.size)) == some 256))
    check c "every key in Google's JWKS is exactly 2048 bits"
      (set.keys.all (fun k => (k.key.rsa?.map (Crypto.Rs256.bitLength ·.n)) == some 2048))
    check c "every key in Google's JWKS is bound to RS256"
      (set.keys.all (fun k => k.alg == .rs256))
    check c "Google's JWKS has no refused key" set.refused.isEmpty
    check c "every key in Google's JWKS is named by a kid"
      (set.keys.all (fun k => k.kid.isSome))
    -- Selecting by a kid that is present finds exactly that key.
    match set.keys.head? with
    | none => check c "Google JWKS head" false
    | some k =>
      checkEq c "selecting by a present kid returns exactly one key"
        (selectKeys set k.kid).length 1
      checkEq c "selecting by an absent kid returns none"
        (selectKeys set (some "no-such-kid-exists")).length 0


/-! ## 10. JSON parser hardening

The parser runs on attacker-controlled bytes, so its rejections matter.
-/

def runJsonTests (c : Counters) : IO Unit := do
  IO.println "JSON parser"
  check c "parses a simple object" (Json.parse "{\"a\":1}").isSome
  -- `Json.parse` IS formality-parse's member-list parser (`Jose.Json.parse_eq`),
  -- and the tree-map parser is that one followed by `toJson`
  -- (`Rfc8259.ListJson.parse_eq`), so agreement is a theorem.
  -- These run the one case the two views are built to disagree on.
  match Json.parse "{\"exp\":1,\"exp\":9999999999}" with
  | none => check c "duplicate exp parses" false
  | some v =>
    checkEq c "duplicate exp stays observable" (v.countKey "exp") 2
  -- …where `Lean.Json`'s tree map collapses it: why JOSE reads the list
  -- (`Jose.LeanJson`, at build time).
  -- The two limits RFC 8259 §9 permits and the shared parser sets: nesting
  -- 512, exponent below 1000. Both are refusals for JOSE.
  let nest (n : Nat) := String.join (List.replicate n "[") ++ String.join (List.replicate n "]")
  check c "512 levels of nesting parse" (Json.parse (nest 512)).isSome
  check c "513 levels of nesting are REFUSED (RFC 8259 §9 limit)" (Json.parse (nest 513)).isNone
  check c "an exponent of 999 parses" (Json.parse "{\"x\":1e999}").isSome
  check c "an exponent of 1000 is REFUSED (RFC 8259 §9 limit)" (Json.parse "{\"x\":1e1000}").isNone
  -- A number is its exact value: `1E3` is 1000, and `1.0` keeps its scale
  -- (⟨10, 1⟩) and is not an integer to `asNat?`.
  match Json.parse "{\"exp\":1E3,\"one\":1.0,\"neg\":-1,\"big\":100000000000000000000}" with
  | some v =>
    check c "a number is its value: 1E3 is 1000" (v.lookup "exp" == some (.num 1000))
    checkEq c "asNat? reads 1E3 as the integer it denotes" (v.lookup "exp" >>= JsonValue.asNat?) (some 1000)
    check c "1.0 keeps its scale (⟨10, 1⟩) …" (v.lookup "one" == some (.num ⟨10, 1⟩))
    check c "… and asNat? REFUSES it: a fraction is malformed, not rounded" (v.lookup "one" >>= JsonValue.asNat?).isNone
    check c "asNat? REFUSES a negative" (v.lookup "neg" >>= JsonValue.asNat?).isNone
    check c "asNat? REFUSES 10^20 (the twenty-digit bound)" (v.lookup "big" >>= JsonValue.asNat?).isNone
    checkEq c "asIntegralNat? reads 1.0 as the integer it denotes"
      (v.lookup "one" >>= JsonValue.asIntegralNat?) (some 1)
    checkEq c "asIntegralNat? reads 1E3 as 1000"
      (v.lookup "exp" >>= JsonValue.asIntegralNat?) (some 1000)
    check c "asIntegralNat? REFUSES a negative"
      (v.lookup "neg" >>= JsonValue.asIntegralNat?).isNone
    check c "asIntegralNat? REFUSES 10^20 (the twenty-digit bound)"
      (v.lookup "big" >>= JsonValue.asIntegralNat?).isNone
  | none => check c "the numbers parse as JSON" false
  match Json.parse "{\"half\":1.5,\"seconds\":3600.0}" with
  | some v =>
    checkEq c "asIntegralNat? reads 3600.0 as the 3600 seconds it denotes"
      (v.lookup "seconds" >>= JsonValue.asIntegralNat?) (some 3600)
    check c "asIntegralNat? REFUSES 1.5: a fraction is malformed, not rounded"
      (v.lookup "half" >>= JsonValue.asIntegralNat?).isNone
  | none => check c "the decimal numbers parse" false
  -- RFC 7515 §10.13: the G clef, as a surrogate pair and raw, is one character.
  check c "a surrogate pair is one non-BMP character"
    (Json.parse "\"\\uD834\\uDD1E\"" == some (.str "𝄞"))
  check c "a raw non-BMP character is itself" (Json.parse "\"𝄞\"" == some (.str "𝄞"))
  check c "parses nested structures" (Json.parse "{\"a\":[1,{\"b\":null}]}").isSome
  check c "parses an escaped string" (Json.parse "{\"a\":\"x\\ny\"}").isSome
  check c "parses a unicode escape" (Json.parse "{\"a\":\"\\u00e9\"}").isSome

  -- Rejections.
  check c "REJECTS trailing content after the value"
    (Json.parse "{\"a\":1}{\"a\":2}").isNone
  check c "REJECTS an unterminated string" (Json.parse "{\"a\":\"x}").isNone
  check c "REJECTS an unterminated object" (Json.parse "{\"a\":1").isNone
  check c "REJECTS a trailing comma in an object" (Json.parse "{\"a\":1,}").isNone
  check c "REJECTS a trailing comma in an array" (Json.parse "[1,]").isNone
  check c "REJECTS a leading zero in a number" (Json.parse "{\"a\":01}").isNone
  check c "REJECTS an unpaired surrogate" (Json.parse "{\"a\":\"\\ud800\"}").isNone
  check c "REJECTS an unknown escape" (Json.parse "{\"a\":\"\\q\"}").isNone
  check c "REJECTS a bare unquoted word" (Json.parse "{a:1}").isNone
  check c "REJECTS the empty string" (Json.parse "").isNone

  -- Deep nesting must terminate rather than hang. If the parser were `partial`
  -- and non-terminating, this test would never return.
  let deep := String.join (List.replicate 500 "[") ++ String.join (List.replicate 500 "]")
  let _ := Json.parse deep
  check c "deeply nested input terminates (does not hang)" true

  -- Numeric claims: exp must be an integer, not a float.
  match Json.parse "{\"exp\":1700000000}" with
  | some v =>
    checkEq c "an integer exp is read"
      (v.lookup "exp" >>= JsonValue.asNat?) (some 1700000000)
  | none => check c "an integer exp is read" false
  match Json.parse "{\"exp\":1.7}" with
  | some v =>
    check c "a fractional exp is REJECTED by asNat?"
      (v.lookup "exp" >>= JsonValue.asNat?).isNone
  | none => check c "a fractional exp parses as JSON" false

  -- Duplicate detection.
  match Json.parse "{\"aud\":\"a\",\"aud\":\"b\"}" with
  | some v =>
    checkEq c "countKey sees a duplicated key" (v.countKey "aud") 2
  | none => check c "duplicate keys parse (then get rejected)" false


/-! ## JWKS parsing rejections -/

def runJwksTests (c : Counters) : IO Unit := do
  IO.println "JWKS parsing"
  check c "a non-JSON document is rejected"
    (match parseJwks "not json" with | .error .badJson => true | _ => false)
  check c "a document with no keys array is rejected"
    (match parseJwks "{\"foo\":1}" with | .error .noKeysArray => true | _ => false)
  -- Since ES256 (2026-11-09) a P-256 key is a candidate, so one without its
  -- coordinates is REPORTED, where before it was silently ignored.
  checkEq c "a P-256 key with no coordinates yields noUsableKeys, reporting the missing x"
    (match parseJwks "{\"keys\":[{\"kty\":\"EC\",\"crv\":\"P-256\"}]}" with
     | .error e => some e | .ok _ => none)
    (some (.noUsableKeys [{ kid := none, reason := .missingMember "x" }]))
  check c "a P-384 key set yields noUsableKeys, not reported (another curve: not ours)"
    (match parseJwks "{\"keys\":[{\"kty\":\"EC\",\"crv\":\"P-384\",\"x\":\"AA\",\"y\":\"AA\"}]}" with
     | .error (.noUsableKeys []) => true | _ => false)
  -- Not RS256 candidates: ignored, and NOT reported (RFC 7517 §5).
  check c "a key marked use=enc is dropped, and not reported"
    (match parseJwks "{\"keys\":[{\"kty\":\"RSA\",\"use\":\"enc\",\"n\":\"AQAB\",\"e\":\"AQAB\"}]}" with
     | .error (.noUsableKeys []) => true | _ => false)
  check c "a key marked alg=RS512 is dropped, and not reported"
    (match parseJwks "{\"keys\":[{\"kty\":\"RSA\",\"alg\":\"RS512\",\"n\":\"AQAB\",\"e\":\"AQAB\"}]}" with
     | .error (.noUsableKeys []) => true | _ => false)
  -- RFC 7517 §4.3 (J-N3, 2026-11-19): a key that states key_ops without
  -- "verify" is not used to verify. formality-cose refuses the same rule under
  -- the same name (Cose.UseError.keyOpsWithoutVerify).
  checkEq c "a signing-only key (key_ops: [\"sign\"]) is dropped, not used to verify (RFC 7517 §4.3)"
    (match parseJwks "{\"keys\":[{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",
       \"kid\":\"sign-only\",\"key_ops\":[\"sign\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}]}" with
     | .error (.noUsableKeys rs) => rs.map (·.kid)
     | _ => [])
    [some "sign-only"]
  check c "a key with key_ops naming verify is a candidate as before"
    (match parseJwks "{\"keys\":[{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",
       \"kid\":\"v\",\"key_ops\":[\"verify\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}]}" with
     | .error (.noUsableKeys rs) =>
       rs.map (·.reason) != [.keyOpsWithoutVerify] && rs.map (·.reason) == [.unfit (.modulusTooShort 17)]
     | _ => false)
  -- RFC 7517 §4.3's other sentence (2026-11-22): when a JWK states both `use`
  -- and `key_ops`, they MUST be consistent. `use: sig` beside an encryption
  -- operation is refused however the rest of the key reads.
  let reasonsOf (jwk : String) : List JwkRefusal :=
    match parseJwks s!"\{\"keys\":[{jwk}]}" with
    | .error (.noUsableKeys rs) => rs.map (·.reason)
    | _ => []
  checkEq c "use: sig beside key_ops [\"verify\",\"encrypt\"] is REFUSED as inconsistent (RFC 7517 §4.3)"
    (reasonsOf "{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"mix\",
       \"key_ops\":[\"verify\",\"encrypt\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}")
    [.useKeyOpsInconsistent "sig" "encrypt"]
  checkEq c "use: enc beside key_ops [\"verify\"] is REFUSED too, not ignored (the other direction)"
    (reasonsOf "{\"kty\":\"RSA\",\"use\":\"enc\",\"kid\":\"mix2\",
       \"key_ops\":[\"verify\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}")
    [.useKeyOpsInconsistent "enc" "verify"]
  check c "an agreeing pair is not the consistency rule (use: sig, key_ops [\"sign\",\"verify\"]: only unfit)"
    ((reasonsOf "{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"ok\",
       \"key_ops\":[\"sign\",\"verify\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}")
      == [JwkRefusal.unfit (.modulusTooShort 17)])
  check c "an extension operation contradicts neither use (use: sig, key_ops [\"verify\",\"custom\"])"
    ((reasonsOf "{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"ext\",
       \"key_ops\":[\"verify\",\"custom\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}")
      == [JwkRefusal.unfit (.modulusTooShort 17)])
  -- The duplicate rule sits with the `key_ops` gate, so a key the candidate
  -- rules already refuse is reported for that: the order is the report's.
  check c "a duplicated key_ops on an unfit key is reported as unfit (the candidate rules decide first)"
    ((reasonsOf "{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"dup-unfit\",
       \"key_ops\":[\"verify\",\"verify\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}")
      == [JwkRefusal.unfit (.modulusTooShort 17)])
  -- RFC 7517 §4.5 (2026-11-22): a JWK's `kid` is a case-sensitive string; a
  -- non-string one is refused, never read as an absent `kid`. The fit-key
  -- form of that check is in the key-size tests below (on a modulus the RSA
  -- reader accepts, so §4.5's gate is what refuses it); here the key material
  -- is what fails first, which is this reader's stated order.
  check c "control: a JWK with NO kid is a candidate as before (unfit, not kidNotString)"
    ((reasonsOf "{\"kty\":\"RSA\",\"n\":\"AQAB\",\"e\":\"AQAB\"}")
      == [JwkRefusal.unfit (.modulusTooShort 17)])
  check c "a non-string kid on a key for another purpose is IGNORED, not reported (RFC 7517 §5)"
    (match parseJwks "{\"keys\":[{\"kty\":\"RSA\",\"use\":\"enc\",\"kid\":42,\"n\":\"AQAB\",\"e\":\"AQAB\"}]}" with
     | .error (.noUsableKeys []) => true | _ => false)


/-! ## Private key material — refused when received, absent when published

**Regression.** Until 2026-10-16 `parseJwks` read `n`/`e` and ignored `d`,
`p`, `q`, `dp`, `dq`, `qi`: RFC 7517 Appendix A.2's private key set parsed as a
usable key set. The fixture is that appendix, transcribed whitespace-free into
`spec/rfc7517-a2-private-jwks.json`.

Each refusal has a negative control beside it — the same key without its
private members parses — so a refusal for some unrelated reason (a bad `n`, a
wrong `use`) cannot pass for this one.
-/

/-- Google's first real modulus, base64url, read from `spec/google-jwks.json`:
for the checks that need a fit modulus but are about something else. -/
def googleN : IO String := do
  match Json.parse (← IO.FS.readFile "spec/google-jwks.json") >>= (·.lookup "keys") with
  | some (.arr (k :: _)) =>
    match k.lookup "n" >>= JsonValue.asString? with
    | some n => return n
    | none => throw (IO.userError "google-jwks.json: first key has no n")
  | _ => throw (IO.userError "google-jwks.json: no keys")

def isPrivateRefusal (r : Except JwksError JwkSet) (kid : Option String) : Bool :=
  match r with | .error (.privateKeyMaterial k) => k == kid | _ => false

def runPrivateMemberTests (c : Counters) : IO Unit := do
  IO.println "JWKS private key material"
  let path := "spec/rfc7517-a2-private-jwks.json"
  let doc ← IO.FS.readFile path
  check c "RFC 7517 A.2 (EC + RSA private keys) is REFUSED, naming the first offender"
    (isPrivateRefusal (parseJwks doc) (some "1"))
  let items := match Json.parse doc >>= (·.lookup "keys") with
    | some (.arr items) => items | _ => []
  let rsa := items.filter fun k => (k.lookup "kty" >>= JsonValue.asString?) == some "RSA"
  check c "the fixture has its RSA private key" (rsa.length == 1)
  -- THE regression: this exact input returned `.ok` with one usable key.
  check c "A.2's RSA private key alone is REFUSED (old parser: accepted, d ignored)"
    (isPrivateRefusal (jwksOfKeys rsa) (some "2011-04-29"))
  let privateNames := ["d", "p", "q", "dp", "dq", "qi"]
  let strip : JsonValue → JsonValue
    | .obj fs => .obj (fs.filter fun (n, _) => !privateNames.contains n)
    | v => v
  check c "control: the same RSA key, private members stripped, IS usable"
    (match jwksOfKeys (rsa.map strip) with | .ok s => s.keys.length == 1 | _ => false)
  -- One leaked key poisons the set: Google's real keys plus A.2's RSA key.
  if let some g := Json.parse (← IO.FS.readFile "spec/google-jwks.json") >>= (·.lookup "keys") then
    match g with
    | .arr gks =>
      check c "control: Google's real keys alone are usable" (match jwksOfKeys gks with | .ok _ => true | _ => false)
      check c "Google's real keys + one leaked private key: the WHOLE set is refused"
        (isPrivateRefusal (jwksOfKeys (gks ++ rsa)) (some "2011-04-29"))
    | _ => check c "Google's JWKS has a keys array" false
  check c "an oct key with k (a published symmetric secret) is REFUSED"
    (isPrivateRefusal (parseJwks "{\"keys\":[{\"kty\":\"oct\",\"k\":\"AAAA\"}]}") none)
  check c "a duplicated kty cannot hide d (every kty is read, not the first)"
    (isPrivateRefusal (parseJwks "{\"keys\":[{\"kty\":\"x\",\"kty\":\"RSA\",\"n\":\"AQAB\",\"e\":\"AQAB\",\"d\":\"AQAB\"}]}") none)
  -- (With a real 2048-bit modulus: `n = AQAB` is a 17-bit "key" the old
  -- parser accepted.)
  check c "per-kty precision: an RSA key's unregistered member named k is NOT private"
    (match parseJwks s!"\{\"keys\":[\{\"kty\":\"RSA\",\"k\":\"x\",\"n\":\"{← googleN}\",\"e\":\"AQAB\"}]}" with
     | .ok s => s.keys.length == 1 | _ => false)

  -- Publishing: what we serve, our own parser reads back as the set we verify with.
  match parseJwks doc, jwksOfKeys (rsa.map strip) with
  | _, .ok s =>
    let some published := PublishedJwks.ofKeys?
        (s.keys.filterMap fun k => k.key.rsa?.map fun pk => { kid := k.kid.getD "k", key := .rs256 pk })
      | check c "Google's RSA keys have distinct kids, so they form a publishable set" false
    let served := servedJwks published
    checkJwksBytes c "Google's RSA keys, published" published
    match parseJwks served with
    | .error e => check c s!"our published JWKS parses with our own parser ({e})" false
    | .ok back =>
      check c "published JWKS reads back as exactly the verifier's key set"
        (back.keys.map (fun k => (k.kid, k.key.rsa?.map (·.n.toList), k.key.rsa?.map (·.e.toList), k.alg)) ==
         published.toJwkSet.keys.map (fun k => (k.kid, k.key.rsa?.map (·.n.toList), k.key.rsa?.map (·.e.toList), k.alg)))
    match Json.parse served >>= (·.lookup "keys") with
    | some (.arr ks) =>
      -- In order: the served text is printed from `PublicJwk.members`
      -- (a `Lean.Json` body sorted them, and this check compared the names
      -- as a set).
      check c "every published key carries exactly the public member names, in order"
        (ks.all fun k => k.names == publicMemberNames .rs256)
    | _ => check c "published JWKS has a keys array" false
  | _, .error _ => check c "control key for the publishing round trip" false


/-! ## RSA verification keys under 2048 bits are refused

**Regression.** Until 2026-11-07 `parseJwk` accepted a modulus of any size and
`Crypto.rs256Verify` verified under it, so a token signed with a 1024-bit key
was accepted by every relying party on the stack. RFC 7518 §3.3: "A key of
size 2048 bits or larger MUST be used with these algorithms."

**The keys are real and made here, by OpenSSL, at run time** — 1024, 2047 and
2048 bits, in this invocation's `FL_SCRATCH`, deleted with it. No private key
is committed. Each refusal has its control beside it: OpenSSL's own CLI
verifies the short key's signature (so the refusal is ours, not OpenSSL's),
and a 2048-bit key made the same way verifies end to end.

`openssl` comes from the dev shell (`nix develop`), as it does for the gate. A
run without it FAILS rather than skips: a skipped regression check is the
vacuous gate CLAUDE.md warns about.
-/


/-- Run `openssl` with `args`; stdout on success, the reason on failure. -/
def openssl (args : Array String) : IO (Except String String) := do
  try
    let o ← IO.Process.output { cmd := "openssl", args }
    if o.exitCode == 0 then return .ok o.stdout
    return .error s!"openssl {args.toList.headD ""} exited {o.exitCode}: {o.stderr.trimAscii}"
  catch e => return .error s!"openssl not runnable ({e}); run inside `nix develop`"

/-- A fresh RSA key of `bits` bits, made by OpenSSL in the scratch directory:
its PEM path and its modulus. `e` is OpenSSL's default, checked to be 65537. -/
def genRsa (bits : Nat) : IO (Except String (System.FilePath × ByteArray)) := do
  let pem ← Check.Scratch.path s!"rsa{bits}.pem"
  let r ← openssl #["genpkey", "-algorithm", "RSA", "-pkeyopt", s!"rsa_keygen_bits:{bits}", "-out", pem.toString]
  if let .error e := r then return .error e
  let .ok mod ← openssl #["rsa", "-in", pem.toString, "-noout", "-modulus"] | return .error "openssl rsa -modulus"
  let .ok text ← openssl #["rsa", "-in", pem.toString, "-noout", "-text"] | return .error "openssl rsa -text"
  unless (text.splitOn "publicExponent: 65537 (0x10001)").length == 2 do
    return .error "OpenSSL did not use e = 65537"
  let hex := (mod.trimAscii.dropPrefix "Modulus=").toString
  match Rfc4648.decode .base16 hex with
  | some n => return .ok (pem, n)
  | none => return .error s!"unparsable modulus {hex.take 16}"

/-- RS256-sign `message` with the PEM key at `pem`, by `openssl dgst`. -/
def opensslSign (pem : System.FilePath) (tag message : String) : IO (Except String ByteArray) := do
  let msg ← Check.Scratch.path s!"{tag}.msg"
  let sig ← Check.Scratch.path s!"{tag}.sig"
  IO.FS.writeFile msg message
  match ← openssl #["dgst", "-sha256", "-sign", pem.toString, "-out", sig.toString, msg.toString] with
  | .error e => return .error e
  | .ok _ => return .ok (← IO.FS.readBinFile sig)

/-- Does `openssl dgst -verify` accept `sig` over `message` under `pem`'s public half? -/
def opensslVerifies (pem : System.FilePath) (tag message : String) : IO Bool := do
  let pub ← Check.Scratch.path s!"{tag}.pub.pem"
  let msg ← Check.Scratch.path s!"{tag}.msg"
  let sig ← Check.Scratch.path s!"{tag}.sig"
  IO.FS.writeFile msg message
  let .ok _ ← openssl #["pkey", "-in", pem.toString, "-pubout", "-out", pub.toString] | return false
  match ← openssl #["dgst", "-sha256", "-verify", pub.toString, "-signature", sig.toString, msg.toString] with
  | .ok out => return out.trimAscii == "Verified OK"
  | .error _ => return false

def b64u (b : ByteArray) : String := Rfc4648.encodeString .base64urlUnpadded b

/-- An RS256 JWK with these members (`n`, `e` already base64url). -/
def rsaJwk (kid n e : String) : String :=
  s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"{kid}\",\"n\":\"{n}\",\"e\":\"{e}\"}"

def readingOf (jwk : String) : Option JwkReading := (Json.parse jwk).map parseJwk

def refusalOf (jwk : String) : Option RefusedJwk :=
  match readingOf jwk with | some (.refused r) => some r | _ => none

def isUsable (jwk : String) : Bool :=
  match readingOf jwk with | some (.usable _) => true | _ => false

/-- A compact RS256 JWS over a fixed payload, header naming `kid`. -/
def signedToken (pem : System.FilePath) (kid : String) : IO (Except String String) := do
  let header := b64u s!"\{\"alg\":\"RS256\",\"kid\":\"{kid}\"}".toUTF8
  let payload := b64u "{\"sub\":\"x\"}".toUTF8
  let input := s!"{header}.{payload}"
  return (← opensslSign pem s!"jws-{kid}" input).map fun sig => s!"{input}.{b64u sig}"

def runKeySizeTests (c : Counters) : IO Unit := do
  IO.println "RSA verification key size (RFC 7518 §3.3)"
  let fail (what : String) (e : String) := check c s!"{what} ({e})" false
  let .ok (pem1024, n1024) ← genRsa 1024 | fail "OpenSSL makes a 1024-bit key" "see above"
  let .ok (pem2047, n2047) ← genRsa 2047 | fail "OpenSSL makes a 2047-bit key" "see above"
  let .ok (pem2048, n2048) ← genRsa 2048 | fail "OpenSSL makes a 2048-bit key" "see above"
  checkEq c "fixture: the 1024-bit modulus is 128 octets" n1024.size 128
  let _ := pem2047

  -- The control: OpenSSL itself accepts a 1024-bit RS256 signature, so the
  -- floor is ours to enforce — nothing beneath this package would.
  match ← opensslSign pem1024 "short" "short-key message" with
  | .error e => fail "OpenSSL signs with the 1024-bit key" e
  | .ok _ =>
    check c "control: OpenSSL's CLI VERIFIES the 1024-bit key's signature (the floor is not OpenSSL's)"
      (← opensslVerifies pem1024 "short" "short-key message")

  -- The refusals, each with its reason and kid.
  let jwk1024 := rsaJwk "short-1024" (b64u n1024) "AQAB"
  let jwk2047 := rsaJwk "short-2047" (b64u n2047) "AQAB"
  let jwk2048 := rsaJwk "fit-2048" (b64u n2048) "AQAB"
  checkEq c "a real 1024-bit JWK is REFUSED as 1024 bits, by kid (old parser: usable)"
    (refusalOf jwk1024) (some { kid := some "short-1024", reason := .unfit (.modulusTooShort 1024) })
  checkEq c "a real 2047-bit JWK is REFUSED: the boundary is exact"
    (refusalOf jwk2047) (some { kid := some "short-2047", reason := .unfit (.modulusTooShort 2047) })
  check c "control: a real 2048-bit JWK made the same way is usable" (isUsable jwk2048)
  -- RFC 7517 §4.3 (J-N3, 2026-11-19): a fit key whose publisher said it is for
  -- signing is dropped and REPORTED, where before 2026-11-19 it verified.
  let signOnly := s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"sign-only\",
    \"key_ops\":[\"sign\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}"
  checkEq c "a FIT key with key_ops: [\"sign\"] is refused, and reported as keyOpsWithoutVerify"
    (refusalOf signOnly) (some { kid := some "sign-only", reason := .keyOpsWithoutVerify })
  check c "control: the same key with key_ops: [\"sign\",\"verify\"] is usable"
    (isUsable s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"both\",
      \"key_ops\":[\"sign\",\"verify\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
  -- RFC 7517 §4.3's consistency sentence (2026-11-22): a FIT key naming
  -- `verify` beside an encryption operation was *usable* before — J-N3's rule
  -- saw `verify` and stopped — and is refused now.
  checkEq c "a FIT key with use: sig and key_ops: [\"verify\",\"encrypt\"] is refused as inconsistent"
    (refusalOf s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"mixed\",
      \"key_ops\":[\"verify\",\"encrypt\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
    (some { kid := some "mixed", reason := .useKeyOpsInconsistent "sig" "encrypt" })
  check c "control: use: sig with key_ops: [\"verify\",\"sign\"] is usable (both are the sig use)"
    (isUsable s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"sig-ops\",
      \"key_ops\":[\"verify\",\"sign\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
  -- RFC 7517 §4.3 (2026-11-23): "Duplicate key operation values
  -- MUST NOT be present in the array." A fit key naming `verify` twice was
  -- usable before (it names `verify`, so J-N3's rule stopped there); the member
  -- is malformed, so the key is dropped and REPORTED, not pressed into service.
  checkEq c "a FIT key with key_ops: [\"verify\",\"verify\"] is refused as keyOpsDuplicate"
    (refusalOf s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"dup\",
      \"key_ops\":[\"verify\",\"verify\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
    (some { kid := some "dup", reason := .keyOpsDuplicate "verify" })
  checkEq c "a duplicated signing-only list is reported as the duplicate, not as missing verify"
    (refusalOf s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"dup2\",
      \"key_ops\":[\"sign\",\"sign\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
    (some { kid := some "dup2", reason := .keyOpsDuplicate "sign" })
  check c "a duplicated key_ops on a key for another purpose is IGNORED, not reported (RFC 7517 §5)"
    (match parseJwks "{\"keys\":[{\"kty\":\"RSA\",\"use\":\"enc\",
       \"key_ops\":[\"encrypt\",\"encrypt\"],\"n\":\"AQAB\",\"e\":\"AQAB\"}]}" with
     | .error (.noUsableKeys []) => true | _ => false)
  match parseJwks s!"\{\"keys\":[
      \{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"dup\",
        \"key_ops\":[\"verify\",\"verify\"],\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"},
      \{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"good\",
        \"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}
    ]}" with
  | .ok s =>
    check c "a set keeps the distinct key and reports the duplicated one"
      (s.keys.map (·.kid) == [some "good"]
        && s.refused.map (·.reason) == [.keyOpsDuplicate "verify"])
  | .error _ => check c "a set keeps the distinct key and reports the duplicated one" false
  -- RFC 7517 §4.5 (2026-11-22): the kid of a key we would use is a string.
  checkEq c "a FIT key whose kid is a number is refused as kidNotString, not read as unnamed"
    (refusalOf s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":42,
      \"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
    (some { kid := none, reason := .kidNotString })
  check c "control: the same fit key with no kid is usable (an unnamed key is legal)"
    (isUsable s!"\{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",
      \"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
  -- RFC 7517 §4.2 (2026-11-23): the `use` of a key we would use is a string.
  -- Before this, a non-string `use` was read as *no* `use` — the widest
  -- statement of purpose a key can make — so a key whose publisher may have
  -- meant `enc` was pressed into service verifying (the §4.5 shape, one gate
  -- earlier).
  checkEq c "a FIT key whose use is a number is refused as useNotString, not read as no use"
    (refusalOf s!"\{\"kty\":\"RSA\",\"use\":42,\"alg\":\"RS256\",\"kid\":\"num-use\",
      \"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
    (some { kid := some "num-use", reason := .useNotString })
  check c "...and use: null, an array and an object are the same rule (none is a string)"
    (["null", "[\"sig\"]", "{\"a\":1}"].all fun u =>
      (refusalOf s!"\{\"kty\":\"RSA\",\"use\":{u},\"alg\":\"RS256\",\"kid\":\"bad-use\",
        \"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}")
        == some { kid := some "bad-use", reason := .useNotString })
  check c "control: use: enc is not a defect — the key is IGNORED, not reported (RFC 7517 §5)"
    (match readingOf s!"\{\"kty\":\"RSA\",\"use\":\"enc\",\"alg\":\"RS256\",\"kid\":\"enc-key\",
      \"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}" with
     | some .ignored => true | _ => false)
  check c "control: a non-string use on a key for another purpose is IGNORED, not reported"
    (match readingOf s!"\{\"kty\":\"oct\",\"use\":42,\"kid\":\"some-hmac\",
      \"k\":\"AAAA\"}" with
     | some .ignored => true | _ => false)
  -- The set's per-key rule: a bad-use key is dropped and REPORTED, the rest
  -- stands (RFC 7517 §5).
  match parseJwks s!"\{\"keys\":[
      \{\"kty\":\"RSA\",\"use\":42,\"alg\":\"RS256\",\"kid\":\"bad-use\",\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"},
      \{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"good\",\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}
    ]}" with
  | .ok s =>
    check c "a set with one bad-use key keeps the other, and reports the bad one"
      (s.keys.map (·.kid) == [some "good"] && s.refused.map (·.reason) == [.useNotString])
  | .error _ => check c "a set with one bad-use key keeps the other, and reports the bad one" false
  -- The set's per-key rule: a bad-kid key is dropped and REPORTED, the rest
  -- stands (RFC 7517 §5).
  match parseJwks s!"\{\"keys\":[
      \{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":7,\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"},
      \{\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"good\",\"n\":\"{b64u n2048}\",\"e\":\"AQAB\"}
    ]}" with
  | .ok s =>
    check c "a set with one bad-kid key keeps the other, and reports the bad one"
      (s.keys.map (·.kid) == [some "good"] && s.refused.map (·.reason) == [.kidNotString])
  | .error _ => check c "a set with one bad-kid key keeps the other, and reports the bad one" false
  -- Leading zero octets do not count: RFC 7518 §6.3.1.1 forbids them, and a
  -- size-by-octets rule would count this 1024-bit key as 2048 (the non-minimal
  -- encoding itself is not refused).
  let padded := ByteArray.mk (Array.replicate 128 0) ++ n1024
  checkEq c "the 1024-bit modulus padded to 256 octets with zeros is still refused as 1024 bits"
    (refusalOf (rsaJwk "padded" (b64u padded) "AQAB"))
    (some { kid := some "padded", reason := .unfit (.modulusTooShort 1024) })

  -- The set: the short key is dropped and REPORTED; the rest stands.
  let doc (ks : List String) := s!"\{\"keys\":[{",".intercalate ks}]}"
  match parseJwks (doc [jwk1024, jwk2048]) with
  | .error e => fail "a set with one short and one fit key is accepted" (toString e)
  | .ok set =>
    check c "a set with a short and a fit key is accepted, keeping only the fit one"
      (set.keys.map (·.kid) == [some "fit-2048"])
    checkEq c "...and reports the short one, with its kid and reason"
      set.refused [{ kid := some "short-1024", reason := .unfit (.modulusTooShort 1024) }]
    -- End to end: a token the short key signed is refused, though OpenSSL
    -- would verify it; one the fit key signed verifies.
    match ← signedToken pem1024 "short-1024", ← signedToken pem2048 "fit-2048" with
    | .ok shortTok, .ok fitTok =>
      checkEq c "THE regression: a JWT signed by the 1024-bit key is refused (its key is not in the set)"
        (match verifyCompactOpenssl set shortTok with | .error e => some e | .ok _ => none)
        (some (.signature .unknownKeyId))
      check c "control: a JWT signed by the 2048-bit key verifies"
        (match verifyCompactOpenssl set fitTok with | .ok _ => true | .error _ => false)
    | _, _ => fail "OpenSSL signs the test JWTs" "see above"
  checkEq c "a set whose ONLY RS256 key is short: noUsableKeys, naming it"
    (match parseJwks (doc [jwk1024]) with | .error e => some e | .ok _ => none)
    (some (.noUsableKeys [{ kid := some "short-1024", reason := .unfit (.modulusTooShort 1024) }]))
  -- Google's real keys plus one short key: Google's keys survive.
  match Json.parse (← IO.FS.readFile "spec/google-jwks.json") >>= (·.lookup "keys"), Json.parse jwk1024 with
  | some (.arr gks), some short =>
    match jwksOfKeys (gks ++ [short]), jwksOfKeys gks with
    | .ok withShort, .ok alone =>
      check c "Google's real keys + one short key: every Google key is kept"
        (withShort.keys.map (·.kid) == alone.keys.map (·.kid))
      checkEq c "...and the short one is reported" withShort.refused.length 1
    | _, _ => check c "Google's real keys + one short key: the set is accepted" false
  | _, _ => check c "Google's JWKS and the short JWK parse as JSON" false

  let googleN ← googleN
  -- Exponents (RFC 8017 §3.1), under Google's real 2048-bit modulus. `e = 1`
  -- is the one that matters: OpenSSL verifies a forgery under it.
  checkEq c "e = 1 (AQ) is REFUSED: under it every hash encoding is its own signature"
    (refusalOf (rsaJwk "e1" googleN "AQ")) (some { kid := some "e1", reason := .unfit (.exponentTooSmall 1) })
  checkEq c "e = 65536 (even) is REFUSED"
    (refusalOf (rsaJwk "e-even" googleN "AQAA")) (some { kid := some "e-even", reason := .unfit .exponentEven })
  check c "e = 3 (Aw) is usable: RFC 8017 allows it, and refusing it would refuse a conforming peer"
    (isUsable (rsaJwk "e3" googleN "Aw"))
  checkEq c "a 9-octet e is REFUSED (the verifier's 64-bit bound, stated rather than silent)"
    (refusalOf (rsaJwk "e9" googleN (b64u (ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 1]))))
    (some { kid := some "e9", reason := .unfit (.exponentTooLong 9) })
  -- Malformed candidates are reported too (before: silently dropped).
  checkEq c "an RS256 candidate with no n is REFUSED as missing n"
    (refusalOf "{\"kty\":\"RSA\",\"kid\":\"no-n\",\"e\":\"AQAB\"}")
    (some { kid := some "no-n", reason := .missingMember "n" })
  checkEq c "an RS256 candidate whose n is not base64url is REFUSED as such"
    (refusalOf (rsaJwk "bad-n" "not*base64" "AQAB")) (some { kid := some "bad-n", reason := .notBase64url "n" })



/-! ## ES256 (RFC 7518 §3.4, §6.2) and the algorithm bound to the key

**Wycheproof, through the JWS path.** All 262 cases of
`ecdsa_secp256r1_sha256_p1363_test.json` — the IEEE P1363 `r ‖ s` encoding,
which is JOSE's — vendored byte-identical from the C2SP commit formality-crypto
pins (`test/wycheproof/PROVENANCE.md`; the suite re-checks the SHA-256). Each
group's key enters as a JWK — Wycheproof's own `publicKeyJwk` where it gives
one, else built from `wx`/`wy` — through `parseJwks`; each case is then
decided by `checkSignature` under a header saying `ES256`, so the key's
binding, the `R ‖ S` reader and OpenSSL's ECDSA are all on the path. What is
not on it is `parseJwt`'s segment splitting: a Wycheproof message is arbitrary
octets and a compact JWS's signing input is `BASE64URL(header).BASE64URL(payload)`,
so no compact token has a Wycheproof message as its signing input. The
compact path is driven end to end by the OpenSSL checks below instead.

**End to end with OpenSSL.** A P-256 key made at run time in `FL_SCRATCH`
(no private key committed), a compact JWS signed by `openssl dgst` — whose
signature is DER, converted to `R ‖ S` by formality-crypto's `Sig.Der.toRaw`
— and the refusals beside it: the DER form itself, a wrong length, the header
naming the other algorithm, HS256 with the EC point as the MAC key, and EC JWKs
off the curve or with a coordinate of the wrong size.
-/

/-- Lower-case hex, as Wycheproof writes it. -/
def unhex (h : String) : ByteArray := (Rfc4648.decode .base16Lower h).getD .empty

/-- A big-endian integer's octets, re-written as exactly 32 (Wycheproof's
`wx`/`wy` are ASN.1 INTEGER contents: a leading `00` when the top bit is set,
and occasionally shorter). `none` if it does not fit. -/
def coord32 (b : ByteArray) : Option ByteArray :=
  let v := Crypto.BigEndian.ofBytes b.data.toList
  if v < 256 ^ 32 then some ⟨(Crypto.BigEndian.toBytes 32 v).toArray⟩ else none

/-- A string member of a corpus object (`""` when absent): the corpus is read
by the stack's JSON value (a `Lean.Json` tree before). -/
def jsonStr (j : JsonValue) (k : String) : String := (j.strMember k).getD ""

/-- A natural-number member of a corpus object (`0` when absent). -/
def jsonNat (j : JsonValue) (k : String) : Nat := ((j.lookup k).bind JsonValue.asNat?).getD 0

/-- An array member of a corpus object (`[]` when absent). -/
def jsonArr (j : JsonValue) (k : String) : List JsonValue :=
  match j.lookup k with | some (.arr xs) => xs | _ => []

/-- An ES256 JWK with these coordinates (already base64url) and extra members. -/
def ecJwk (kid x y : String) (extra : String := "") : String :=
  s!"\{\"kty\":\"EC\",\"crv\":\"P-256\",\"kid\":\"{kid}\",\"x\":\"{x}\",\"y\":\"{y}\"{extra}}"

/-- A header-only `UnverifiedJwt`: what `checkSignature` decides on. -/
def jwsOf (alg : String) (kid : Option String) (input sig : ByteArray) : UnverifiedJwt :=
  { header := { alg, kid, typ := none, raw := .obj [] }, payloadJson := .obj []
  , signingInput := input, signature := sig }

/-- The SHA-256 the PROVENANCE file records for the vendored corpus. -/
def p1363Sha256 : String := "c60de693930e386c3a5472d08081623ef8504decc54b38ac01ec6b2a2575c986"

def runEs256Wycheproof (c : Counters) : IO Unit := do
  IO.println "ES256 JWS: Wycheproof P1363 through parseJwks + checkSignature"
  let path : System.FilePath := "test" / "wycheproof" / "ecdsa_secp256r1_sha256_p1363_test.json"
  if !(← path.pathExists) then
    check c s!"{path} is present (a missing corpus is a failure, not a skip)" false
    return
  let bytes ← IO.FS.readBinFile path
  checkEq c "the vendored corpus is byte-identical to formality-crypto's pinned copy (SHA-256)"
    (Rfc4648.encodeString .base16Lower (Crypto.Sha256.hash bytes)) p1363Sha256
  let some text := String.fromUTF8? bytes | check c "the corpus is UTF-8" false
  let some j := Json.parse text | check c "the corpus parses as JSON" false
  let groups := jsonArr j "testGroups"
  let declared := jsonNat j "numberOfTests"
  let mut seen := 0
  let mut agree := 0
  let mut accepted := 0
  let mut valid := 0
  let mut viaWycheproofJwk := 0
  let mut mismatchRefused := 0
  for g in groups do
    let pk := (g.lookup "publicKey").getD .null
    let (some x, some y) := (coord32 (unhex (jsonStr pk "wx")), coord32 (unhex (jsonStr pk "wy")))
      | check c "a group's key fits 32-octet coordinates" false
    let ours := ecJwk "wp" (b64u x) (b64u y)
    -- Wycheproof's own JWK, where it gives one, with our kid: its x/y spelling is
    -- the test, and it must name the same point as wx/wy.
    let jwkDoc ← match g.lookup "publicKeyJwk" with
      | some jwk@(.obj _) =>
        viaWycheproofJwk := viaWycheproofJwk + 1
        let wjx := jsonStr jwk "x"
        let wjy := jsonStr jwk "y"
        unless wjx == b64u x && wjy == b64u y do
          check c s!"Wycheproof's JWK names the group's point (x {wjx})" false
        pure (ecJwk "wp" wjx wjy)
      | _ => pure ours
    let set ← match parseJwks s!"\{\"keys\":[{jwkDoc}]}" with
      | .ok s => pure s
      | .error e => check c s!"the group's key is a usable ES256 JWK ({e})" false; continue
    unless set.keys.map (·.alg) == [.es256] do
      check c "the group's key is bound to ES256" false
    let tests := jsonArr g "tests"
    for t in tests do
      seen := seen + 1
      let tc := jsonNat t "tcId"
      let msg := unhex (jsonStr t "msg")
      let sig := unhex (jsonStr t "sig")
      let expected := jsonStr t "result" == "valid"
      if expected then valid := valid + 1
      let verdict := (checkSignatureOpenssl (jwsOf "ES256" (some "wp") msg sig) set) matches .ok ()
      if verdict then accepted := accepted + 1
      if verdict == expected then agree := agree + 1
      else check c s!"Wycheproof tc {tc} ({jsonStr t "comment"}): verdict {verdict}, Wycheproof says {jsonStr t "result"}" false
      -- The same octets under a header naming RS256: refused before any
      -- cryptography, because the key is bound to ES256.
      if (checkSignatureOpenssl (jwsOf "RS256" (some "wp") msg sig) set) matches .error (.keyAlgorithmMismatch .rs256) then
        mismatchRefused := mismatchRefused + 1
  checkEq c "every declared case is read" seen declared
  checkEq c "every verdict is Wycheproof's" agree seen
  checkEq c "exactly the valid cases are accepted" accepted valid
  check c "the corpus has both outcomes" (valid > 0 && valid < seen)
  check c "Wycheproof's own JWKs were read (not only ours)" (viaWycheproofJwk > 100)
  checkEq c "every case under an RS256 header is refused as keyAlgorithmMismatch" mismatchRefused seen
  IO.println s!"  {seen} cases, {accepted} accepted; {viaWycheproofJwk} of {groups.length} keys from Wycheproof's JWK"

/-- A fresh P-256 key, made by OpenSSL in the scratch directory: its PEM path
and its uncompressed point's coordinates. -/
def genP256 (tag : String) : IO (Except String (System.FilePath × ByteArray × ByteArray)) := do
  let pem ← Check.Scratch.path s!"{tag}.pem"
  let der ← Check.Scratch.path s!"{tag}.pub.der"
  if let .error e ← openssl #["genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", pem.toString] then
    return .error e
  if let .error e ← openssl #["pkey", "-in", pem.toString, "-pubout", "-outform", "DER", "-out", der.toString] then
    return .error e
  let spki ← IO.FS.readBinFile der
  -- A P-256 SubjectPublicKeyInfo ends in the 65-octet uncompressed point 04 ‖ x ‖ y.
  let pt := spki.extract (spki.size - 65) spki.size
  unless spki.size == 91 && pt.get! 0 == 4 do return .error s!"unexpected SPKI ({spki.size} octets)"
  return .ok (pem, pt.extract 1 33, pt.extract 33 65)

def runEs256EndToEnd (c : Counters) : IO Unit := do
  IO.println "ES256 JWS end to end (OpenSSL-made key, compact serialization)"
  let fail (what e : String) := check c s!"{what} ({e})" false
  let .ok (pem, x, y) ← genP256 "es" | fail "OpenSSL makes a P-256 key" "see above"
  let jwk := ecJwk "es" (b64u x) (b64u y) ",\"use\":\"sig\",\"alg\":\"ES256\""
  let .ok set := parseJwks s!"\{\"keys\":[{jwk}]}" | fail "the P-256 JWK parses" "refused"
  check c "the P-256 JWK is usable, bound to ES256" (set.keys.map (·.alg) == [.es256])
  let header := b64u "{\"alg\":\"ES256\",\"kid\":\"es\"}".toUTF8
  let payload := b64u "{\"sub\":\"x\"}".toUTF8
  let input := s!"{header}.{payload}"
  let .ok der ← opensslSign pem "es-jws" input | fail "OpenSSL signs the signing input" "see above"
  let .ok d := Crypto.Es256.Sig.Der.parse der | fail "OpenSSL's signature is strict DER" "Sig.Der.parse refused it"
  let raw := d.toRaw.bytes
  checkEq c "the JWS signature is R ‖ S, 64 octets (RFC 7518 §3.4)" raw.size 64
  let token := s!"{input}.{b64u raw}"
  match verify set token with
  | .ok v =>
    checkEq c "an OpenSSL-signed ES256 JWS verifies into a VerifiedJwt" v.header.alg "ES256"
  | .error e => fail "an OpenSSL-signed ES256 JWS verifies" (toString e)
  let refusal (tok : String) : Option JwtError :=
    match verifyCompactOpenssl set tok with | .error e => some e | .ok _ => none
  checkEq c "the DER signature itself is REFUSED: a JWS signature is R ‖ S, not DER"
    (refusal s!"{input}.{b64u der}") (some (.signature .badSignature))
  checkEq c "63 octets of R ‖ S are REFUSED (\"MUST be a 64-octet sequence\")"
    (refusal s!"{input}.{b64u (raw.extract 0 63)}") (some (.signature .badSignature))
  checkEq c "a 65th octet is REFUSED"
    (refusal s!"{input}.{b64u (raw.push 0)}") (some (.signature .badSignature))
  -- Malleability, accepted by decision (Crypto.Es256.derHighSSpec): (r, n − s) verifies too.
  let other := (Crypto.Es256.Sig.Raw.mk d.signature.negS).bytes
  check c "(r, n − s) also verifies: a signature does not identify a JWS (accepted, not refused)"
    ((refusal s!"{input}.{b64u other}").isNone && other != raw)
  -- The algorithm is the key's.
  let rsHeader := b64u "{\"alg\":\"RS256\",\"kid\":\"es\"}".toUTF8
  checkEq c "a header saying RS256 naming the ES256 key is REFUSED as keyAlgorithmMismatch"
    (refusal s!"{rsHeader}.{payload}.{b64u raw}") (some (.signature (.keyAlgorithmMismatch .rs256)))
  -- HS256 with the public point as the MAC secret: the classic forgery, here.
  let hsHeader := b64u "{\"alg\":\"HS256\",\"kid\":\"es\"}".toUTF8
  let hsInput := s!"{hsHeader}.{payload}"
  let mac := Crypto.hmacSha256 (ByteArray.mk #[4] ++ x ++ y) hsInput.toUTF8
  checkEq c "HS256 MACed with the EC public point is REFUSED as unsupportedAlgorithm"
    (refusal s!"{hsInput}.{b64u mac}") (some (.signature (.unsupportedAlgorithm "HS256")))
  -- An RSA set: an ES256 token naming an RSA kid is refused before verification.
  let rsaSet ← match parseJwks (← IO.FS.readFile "spec/google-jwks.json") with
    | .ok s => pure s | .error _ => pure { keys := [] }
  match rsaSet.keys.head? with
  | some k =>
    let kid := k.kid.getD ""
    let h := b64u s!"\{\"alg\":\"ES256\",\"kid\":\"{kid}\"}".toUTF8
    checkEq c "an ES256 token naming Google's RSA key is REFUSED as keyAlgorithmMismatch"
      (match verifyCompactOpenssl rsaSet s!"{h}.{payload}.{b64u raw}" with | .error e => some e | .ok _ => none)
      (some (.signature (.keyAlgorithmMismatch .es256)))
  | none => check c "Google's JWKS has a key" false
  -- A mixed set, no kid: the ES256 token finds the EC key and only it.
  let mixed ← match Json.parse (← IO.FS.readFile "spec/google-jwks.json") >>= (·.lookup "keys"),
      Json.parse (ecJwk "es" (b64u x) (b64u y)) with
    | some (.arr gks), some e => pure (jwksOfKeys (gks ++ [e]))
    | _, _ => pure (.error .badJson)
  match mixed with
  | .ok m =>
    let nh := b64u "{\"alg\":\"ES256\"}".toUTF8
    let .ok nsig ← opensslSign pem "es-nokid" s!"{nh}.{payload}" | fail "OpenSSL signs" "see above"
    let .ok nd := Crypto.Es256.Sig.Der.parse nsig | fail "strict DER" "refused"
    check c "Google's RSA keys + one EC key, no kid: the ES256 token verifies"
      ((verifyCompactOpenssl m s!"{nh}.{payload}.{b64u nd.toRaw.bytes}") matches .ok _)
  | .error e => fail "Google's RSA keys + one EC key form a set" (toString e)
  -- JWK refusals and ignores (RFC 7518 §6.2.1, RFC 7517 §4.4).
  let yOff := (Crypto.BigEndian.ofBytes y.data.toList + 1) % 256 ^ 32
  let yOffB : ByteArray := ⟨(Crypto.BigEndian.toBytes 32 yOff).toArray⟩
  checkEq c "a P-256 JWK with y moved off the curve is REFUSED as notOnCurve (invalid-curve key)"
    (refusalOf (ecJwk "off" (b64u x) (b64u yOffB))) (some { kid := some "off", reason := .notOnCurve })
  checkEq c "the point (0, 0) is REFUSED as notOnCurve"
    (refusalOf (ecJwk "zero" (b64u ⟨Array.replicate 32 0⟩) (b64u ⟨Array.replicate 32 0⟩)))
    (some { kid := some "zero", reason := .notOnCurve })
  checkEq c "a 31-octet x is REFUSED, not re-padded (RFC 7518 §6.2.1.2)"
    (refusalOf (ecJwk "short" (b64u (x.extract 1 32)) (b64u y))) (some { kid := some "short", reason := .coordinateLength "x" 31 })
  checkEq c "a 33-octet y (a leading zero) is REFUSED"
    (refusalOf (ecJwk "long" (b64u x) (b64u (ByteArray.mk #[0] ++ y)))) (some { kid := some "long", reason := .coordinateLength "y" 33 })
  checkEq c "a P-256 JWK without crv is REFUSED as missing crv"
    (refusalOf s!"\{\"kty\":\"EC\",\"kid\":\"nocrv\",\"x\":\"{b64u x}\",\"y\":\"{b64u y}\"}")
    (some { kid := some "nocrv", reason := .missingMember "crv" })
  check c "a P-256 key marked alg=ES384 is ignored (another algorithm), not reported"
    ((readingOf (ecJwk "es384" (b64u x) (b64u y) ",\"alg\":\"ES384\"")) matches some .ignored)
  check c "a P-256 key marked alg=RS256 is ignored: alg cannot move a key to another type's algorithm"
    ((readingOf (ecJwk "ecrs" (b64u x) (b64u y) ",\"alg\":\"RS256\"")) matches some .ignored)
  check c "an RSA key marked alg=ES256 is ignored, symmetrically"
    ((readingOf (rsaJwk "rses" (← googleN) "AQAB" |>.replace "\"RS256\"" "\"ES256\"")) matches some .ignored)
  check c "a P-256 key marked use=enc is ignored"
    ((readingOf (ecJwk "enc" (b64u x) (b64u y) ",\"use\":\"enc\"")) matches some .ignored)
  check c "a P-256 JWK carrying d is refused whole"
    ((parseJwks s!"\{\"keys\":[{ecJwk "priv" (b64u x) (b64u y) ",\"d\":\"AAAA\""}]}") matches .error (.privateKeyMaterial _))

/-! ## Signing: `Jose.signCompact` under an algorithm-indexed key

The theorems (`Jose.Jws.alg`, `Jws.verifies`, `Jws.readHeader`,
`Jws.readsBack`, `Jws.verify_accepts`) hold of every `Jws`. `Jws.readsBack`
is proved (`Jws.headerReadsBack`, since 2026-11-11; until then `signCompact` earned it by
running `parseJwt` on what it built; these checks re-run that reading on real
OpenSSL keys, for both algorithms, and the whole relying-party path after
it — including the header members the theorem does not compare. -/

def signRoundTrip {a : Alg} (c : Counters) (k : SigningKey IO a) (other : VerificationKey) : IO Unit := do
  let name := a.wire
  let kid := s!"{name.toLower}-key"
  let payload := "{\"sub\":\"x\",\"n\":1}".toUTF8
  let j ← signCompact k { typ := some "JWT", kid := some kid } payload
  let tok := j.compact
  check c s!"{name}: Jws.verifies, re-run on the bytes" (k.verificationKey.verifyOpenssl j.input j.signature.bytes)
  checkEq c s!"{name}: the verification key is bound to the signer's algorithm"
    k.verificationKey.alg.wire name
  match parseJwt tok with
  | .ok jwt =>
    checkEq c s!"{name}: ReadsBack — the parsed header names the signer's algorithm" jwt.header.alg name
    check c s!"{name}: ReadsBack — the parsed kid and typ are ours"
      (jwt.header.kid == some kid && jwt.header.typ == some "JWT")
    check c s!"{name}: ReadsBack — the parsed signing input and signature are ours"
      (jwt.signingInput == j.input && jwt.signature == j.signature.bytes)
    -- `ReadsBack.raw` (a theorem since 2026-11-11): the whole header, in order.
    check c s!"{name}: ReadsBack — the parsed header is ours, member for member"
      (jwt.header.raw == j.protectedHeader)
  | .error e => check c s!"{name}: the signed token parses ({e})" false
  let set : JwkSet := { keys := [⟨some kid, k.verificationKey⟩] }
  match verify set tok with
  | .ok v => checkEq c s!"{name}: the RP's verify accepts it into a VerifiedJwt" v.header.alg name
  | .error e => check c s!"{name}: the RP's verify accepts it ({e})" false
  let refused (s : JwkSet) (t : String) : Bool := (verifyCompactOpenssl s t).toOption.isNone
  check c s!"{name}: under another key of the same algorithm it is REFUSED"
    (refused { keys := [⟨some kid, other⟩] } tok)
  let cs := j.compact.toList
  let tampered := String.ofList (cs.dropLast ++ [if cs.getLast? == some 'A' then 'Q' else 'A'])
  check c s!"{name}: a changed signature segment is REFUSED" (refused set tampered)
  -- The header the counter writes (`constantAlgWriter`: RS256 whatever the key)
  -- over this key's signature: accepted only when the key is RS256.
  -- (`constantAlgWriter a h` is `h.value .rs256`: the header an RS256 key writes.)
  let constHdr := segments .rs256 { typ := some "JWT", kid := some kid } payload
  let constTok := s!"{constHdr}.{base64urlSegment j.signature.bytes}"
  check c s!"{name}: the constant-alg header over this key's signature is accepted iff the key is RS256"
    ((verifyCompactOpenssl set constTok).toOption.isSome == (a == .rs256))

/-! ## Publishing ES256 keys (RFC 7518 §6.2.1)

`Jose.Theory.PublicJwk.parseJwk_reads_back`, `PublishedJwks.jwksOfKeys_reads_back`
and `Jws.checkSignature_published` say what a published EC key is, as a
`JsonValue`; these run the served text — `jsonText`, our JSON parser,
`parseJwks` — over real OpenSSL keys, and the coordinate
rule (`coordinateSpec`) on the witness whose `x` starts with a zero octet. -/

/-- The JWK text a key publishes, read back by our JSON parser. -/
def servedJwk (k : PublicJwk) : Option JsonValue :=
  match Json.parse (servedJwks (PublishedJwks.mk [k])) >>= (·.lookup "keys") with
  | some (.arr [v]) => some v
  | _ => none

def runEs256PublishTests (c : Counters) (rkey : SigningKey IO .rs256)
    (ek ek2 : Crypto.Es256.Signer IO) : IO Unit := do
  IO.println "Publishing ES256 keys (RFC 7518 §6.2.1)"
  let ekey : SigningKey IO .es256 := .es256 ek
  let pub := ekey.publicJwk "ec-1"
  let set := PublishedJwks.mk [pub]
  let served := servedJwks set
  checkJwksBytes c "ES256 set" set
  match servedJwk pub with
  | some v =>
    checkEq c "ES256: the served JWK says kty EC" (v.strMember "kty") (some "EC")
    checkEq c "ES256: …crv P-256" (v.strMember "crv") (some "P-256")
    checkEq c "ES256: …alg ES256, the signer's index" (v.strMember "alg") (some "ES256")
    checkEq c "ES256: …use sig" (v.strMember "use") (some "sig")
    let octets (n : String) := (v.strMember n >>= Rfc4648.decode .base64urlUnpadded).map (·.size)
    check c "ES256: x and y decode to 32 octets each (§6.2.1.2/§6.2.1.3)"
      (octets "x" == some 32 && octets "y" == some 32)
    check c "ES256: no d, and no member outside publicMemberNames .es256"
      (v.names.all (publicMemberNames .es256).contains && !v.names.contains "d" &&
        (publicMemberNames .es256).all v.names.contains)
  | none => check c "ES256: the published set has one key" false
  match parseJwks served with
  | .ok back =>
    check c "ES256: the served set reads back as exactly toJwkSet (nothing refused)"
      (back == set.toJwkSet)
    let j ← signCompact ekey { typ := some "JWT", kid := some "ec-1" } "{\"sub\":\"e\"}".toUTF8
    check c "ES256: a token signed by the key verifies under the served set"
      (verifyCompactOpenssl back j.compact).toOption.isSome
    let other ← signCompact (SigningKey.es256 ek2) { kid := some "ec-1" } "{}".toUTF8
    check c "ES256: a token by another P-256 key under the same kid is REFUSED"
      (verifyCompactOpenssl back other.compact).toOption.isNone
  | .error e => check c s!"ES256: the served set parses ({e})" false
  -- A rotation set holding both algorithms: each token verifies under its own key.
  match PublishedJwks.ofKeys? [rkey.publicJwk "rsa-1", ekey.publicJwk "ec-1"] with
  | some both =>
    checkJwksBytes c "RS256 + ES256 set" both
    match parseJwks (servedJwks both) with
    | .ok back =>
      check c "RS256 + ES256 in one published set: read back as toJwkSet" (back == both.toJwkSet)
      let jr ← signCompact rkey { kid := some "rsa-1" } "{}".toUTF8
      let je ← signCompact ekey { kid := some "ec-1" } "{}".toUTF8
      check c "RS256 + ES256: each token verifies under the served set"
        ((verifyCompactOpenssl back jr.compact).toOption.isSome && (verifyCompactOpenssl back je.compact).toOption.isSome)
      let jx ← signCompact ekey { kid := some "rsa-1" } "{}".toUTF8
      check c "RS256 + ES256: an ES256 token naming the RSA key's kid is REFUSED (keyAlgorithmMismatch)"
        (match verifyCompactOpenssl back jx.compact with
         | .error (.signature (.keyAlgorithmMismatch .es256)) => true | _ => false)
    | .error e => check c s!"RS256 + ES256: the served set parses ({e})" false
  | none => check c "RS256 + ES256 with distinct kids form a PublishedJwks" false
  check c "an RSA and an EC key under one kid are not a PublishedJwks (RFC 7517 §4.5)"
    (PublishedJwks.ofKeys? [rkey.publicJwk "k", ekey.publicJwk "k"]).isNone
  -- §6.2.1.2 on the key one in 256 is: x starts with a zero octet.
  let w : PublicJwk := { kid := "w", key := .es256 Theory.witnessEcKey }
  match servedJwk w with
  | some v =>
    let x := v.strMember "x" >>= Rfc4648.decode .base64urlUnpadded
    check c "witness (x = 2^247 + 1): x is published in 32 octets, leading zero kept"
      (x.map (·.toList) == some Theory.witnessEcX.1)
    check c "witness: the served JWK reads back as the verifier key"
      ((parseJwk v).usable? == some w.toVerifierKey)
  | none => check c "witness: the published set has one key" false
  -- The counter (`minimalCoordMembers`, Base64urlUInt for x): our reader refuses it.
  let bad : JsonValue := .obj ((Theory.minimalCoordMembers w).map fun (n, v) => (n, .str v))
  check c "witness by the Base64urlUInt writer: REFUSED as a 31-octet x"
    ((parseJwk bad).refused?.map (·.reason) == some (.coordinateLength "x" 31))

/-- **The signers the signing checks run under** — two RS256 and two ES256
keys a host holds. The suite is generic over them: which backend signs is the
composition root's choice (`test/JoseTestMain.lean`, OpenSSL), never this
module's, so this module names no signing backend. -/
structure TestSigners where
  rs : Crypto.Rs256.Signer IO
  rs2 : Crypto.Rs256.Signer IO
  es : Crypto.Es256.Signer IO
  es2 : Crypto.Es256.Signer IO

def runSignTests (c : Counters) (keys : TestSigners) : IO Unit := do
  IO.println "JWS signing (Jose.signCompact, algorithm-indexed keys)"
  -- The header is printed by formality-rfc8259's Lean-free printer, byte for
  -- byte what the `Lean.Json` printer wrote before: `JwsHeader.text_eq_printD`
  -- for every header, and the grid executes at build time
  -- (`JwsHeader.leanGrid`, `Jose.Rfc.Rfc7515.SignLeanJson`).
  let rk := keys.rs
  let rk2 := keys.rs2
  signRoundTrip c (.rs256 rk) (SigningKey.rs256 rk2).verificationKey
  let ek := keys.es
  let ek2 := keys.es2
  signRoundTrip c (.es256 ek) (SigningKey.es256 ek2).verificationKey
  let j ← signCompact (.es256 ek) {} "{}".toUTF8
  checkEq c "ES256: the JWS signature is R ‖ S, 64 octets (RFC 7518 §3.4), not DER" j.signature.bytes.size 64
  -- RFC 7519 §7.1: a payload no relying party reads as a JWT Claims Set is
  -- refused by the builder (`ClaimsSet`, checked before signing), not emitted.
  let refusedPayload (label : String) (payload : ByteArray) : IO Unit := do
    let r ← (signCompact (.es256 ek) {} payload).toBaseIO
    check c s!"signCompact REFUSES a payload that is {label}" (r matches .error _)
  refusedPayload "not JSON" "x".toUTF8
  refusedPayload "a JSON array, not an object" "[]".toUTF8
  refusedPayload "an object naming a claim twice (RFC 7519 §4)" "{\"a\":1,\"a\":2}".toUTF8
  refusedPayload "not UTF-8" ⟨#[0x7b, 0xff, 0x7d]⟩
  refusedPayload "empty" ByteArray.empty
  -- RS256 under the JWK Set we publish (Jws.checkSignature_published).
  let rkey : SigningKey IO .rs256 := .rs256 rk
  let jr ← signCompact rkey { kid := some "op-1" } "{}".toUTF8
  let published := (PublishedJwks.mk [rkey.publicJwk "op-1"]).toJwkSet
  let reread := (parseJwks (servedJwks (PublishedJwks.mk [rkey.publicJwk "op-1"]))).toOption
  check c "RS256: accepted under the published JWK Set, read back through the RP's JWKS parser"
    ((reread.map fun s => (verifyCompactOpenssl s jr.compact).toOption.isSome) == some true)
  check c "RS256: accepted under PublishedJwks.toJwkSet" (verifyCompactOpenssl published jr.compact).toOption.isSome
  check c "RS256: the published verifier key is the signer's verification key"
    (published.keys.map (·.key) == [rkey.verificationKey])
  runEs256PublishTests c rkey ek ek2

/-! ## Duplicate names and `crit` (RFC 7515 §4, §4.1.11, §10.12; RFC 7517 §4, §5;
RFC 7519 §4)

The theorems (`Jose.Theory.parseJwt_header_distinct`, `parseJwt_no_crit`,
`parseJwk_duplicate`, `jwksOfJson_duplicate`, the `Spec`s) say what every
accepted object is; these drive the real string path end to end, through the
base64url and UTF-8 layers the theorems take as given. -/

/-- A compact token from header and payload JSON text and a dummy signature:
enough for `parseJwt`, which checks no signature. -/
def tokenOf (header payload : String) : String :=
  s!"{b64u header.toUTF8}.{b64u payload.toUTF8}.{b64u ⟨#[0]⟩}"

def parseErr (t : String) : Option JwtParseError :=
  match parseJwt t with | .error e => some e | .ok _ => none

def runDuplicateAndCritTests (c : Counters) : IO Unit := do
  IO.println "duplicate names and crit"
  check c "a well-formed header and claims set parse"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"kid\":\"k\"}" "{\"sub\":\"x\"}")).isNone)
  checkEq c "{\"alg\":\"RS256\",\"alg\":\"none\"} is REFUSED, not read first-wins (RFC 7515 §4)"
    (parseErr (tokenOf "{\"alg\":\"RS256\",\"alg\":\"none\"}" "{\"sub\":\"x\"}")).isSome true
  check c "…as duplicateMember \"header\""
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"alg\":\"none\"}" "{\"sub\":\"x\"}")) == some (.duplicateMember "header"))
  check c "a repeated unknown header parameter is refused too"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"x\":1,\"x\":2}" "{\"sub\":\"x\"}")) == some (.duplicateMember "header"))
  check c "a claims set naming email twice is REFUSED (RFC 7519 §4), not only the security claims"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"email\":\"a@x\",\"email\":\"b@x\"}")) == some (.duplicateMember "payload"))
  -- Since 2026-11-19 (Kasper's J-N1 decision) duplicates are refused at every
  -- depth, not only at the claims set's own level: I-JSON (RFC 7493 §2.3),
  -- a declared strengthening of RFC 7519 §4. The attack: a nested object with a
  -- repeated name is read first-wins here and last-wins by an ECMAScript peer.
  check c "a claim's VALUE naming a member twice is REFUSED too (I-JSON, declared strengthening)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"sub\":\"x\",\"ext\":{\"a\":1,\"a\":2}}"))
      == some (.duplicateMember "payload"))
  check c "…and DPoP's cnf claim is covered: {\"cnf\":{\"jkt\":\"a\",\"jkt\":\"b\"}} is refused"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"cnf\":{\"jkt\":\"a\",\"jkt\":\"b\"}}"))
      == some (.duplicateMember "payload"))
  check c "an object nested in the HEADER is covered as well (DPoP's jwk parameter)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"jwk\":{\"kty\":\"RSA\",\"n\":\"AA\",\"n\":\"BB\"}}"
        "{\"sub\":\"x\"}")) == some (.duplicateMember "header"))
  check c "duplicates at three levels are refused (any depth)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"a\":{\"b\":{\"c\":1,\"c\":2}}}"))
      == some (.duplicateMember "payload"))
  check c "an unknown claim whose value is a clean nested object is still ignored (RFC 7519 §4)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"sub\":\"x\",\"ext\":{\"a\":1,\"b\":[{\"c\":2}]}}")).isNone)
  -- RFC 7515 §4.1.4: "Its value MUST be a case-sensitive string." Until
  -- 2026-11-19 a non-string kid was read as "no kid" and every key was tried.
  check c "a kid that is null is REFUSED, not read as no kid (RFC 7515 §4.1.4)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"kid\":null}" "{\"sub\":\"x\"}")) == some .kidNotString)
  check c "a kid that is a number is refused"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"kid\":42}" "{\"sub\":\"x\"}")) == some .kidNotString)
  check c "a kid that is an array is refused"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"kid\":[\"k\"]}" "{\"sub\":\"x\"}")) == some .kidNotString)
  check c "control: an absent kid is fine (use of the parameter is OPTIONAL)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"sub\":\"x\"}")).isNone)
  check c "control: a string kid is fine"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"kid\":\"k\"}" "{\"sub\":\"x\"}")).isNone)
  check c "a header carrying crit is REFUSED (RFC 7515 §4.1.11: no extension is implemented)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"crit\":[\"exp\"],\"exp\":1}" "{\"sub\":\"x\"}")) == some .critical)
  check c "crit: [] (which producers MUST NOT write) is refused"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"crit\":[]}" "{\"sub\":\"x\"}")) == some .critical)
  check c "crit naming a parameter JWS defines is refused (the §4.1.11 MAY, taken)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"crit\":[\"alg\"]}" "{\"sub\":\"x\"}")) == some .critical)
  check c "a header crit only in the CLAIMS is not a header parameter: accepted"
    ((parseErr (tokenOf "{\"alg\":\"RS256\"}" "{\"sub\":\"x\",\"crit\":[\"exp\"]}")).isNone)
  check c "unknown header parameters are ignored (RFC 7515 §4)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"x-vendor\":{\"a\":[1,2]},\"jku\":\"https://e\"}" "{\"sub\":\"x\"}")).isNone)
  check c "insignificant whitespace in the header and claims is accepted (RFC 7515 §3)"
    ((parseErr (tokenOf " {\n\t\"alg\" : \"RS256\" }\r\n" "{ \"sub\" :\"x\" } ")).isNone)
  check c "trailing characters after the header object are refused (RFC 7515 §10.12)"
    ((parseErr (tokenOf "{\"tag\":\"value\",\"alg\":\"RS256\"}ABCD" "{\"sub\":\"x\"}")) == some (.badJson "header"))
  check c "a G clef as a surrogate-pair escape is one code point (RFC 7515 §10.13)"
    (match parseJwt (tokenOf "{\"alg\":\"RS256\",\"kid\":\"\\uD834\\uDD1E\"}" "{\"sub\":\"x\"}") with
     | .ok j => j.header.kid == some (String.singleton (Char.ofNat 0x1D11E))
     | .error _ => false)
  check c "an unpaired surrogate is refused (RFC 7515 §10.13's alternative)"
    ((parseErr (tokenOf "{\"alg\":\"RS256\",\"kid\":\"\\uD834\"}" "{\"sub\":\"x\"}")) == some (.badJson "header"))
  -- JWK Sets.
  let n ← googleN
  let good := rsaJwk "good" n "AQAB"
  check c "a JWK Set with two keys members is REFUSED (RFC 7517 §5)"
    ((parseJwks s!"\{\"keys\":[{good}],\"keys\":[]}") matches .error (.duplicateMember "keys"))
  check c "unknown JWK Set members are ignored (RFC 7517 §5)"
    ((parseJwks s!"\{\"keys\":[{good}],\"x-meta\":\{\"a\":1,\"a\":2}}") matches .ok _)
  let dupN := s!"\{\"kty\":\"RSA\",\"kid\":\"dupn\",\"n\":\"{n}\",\"n\":\"AQAB\",\"e\":\"AQAB\"}"
  checkEq c "a JWK naming n twice is REFUSED, reporting the name (RFC 7517 §4)"
    (refusalOf dupN) (some { kid := some "dupn", reason := .duplicateMember "n" })
  checkEq c "a JWK naming kid twice is reported under neither kid"
    (refusalOf s!"\{\"kty\":\"RSA\",\"kid\":\"a\",\"kid\":\"b\",\"n\":\"{n}\",\"e\":\"AQAB\"}")
    (some { kid := none, reason := .duplicateMember "kid" })
  check c "a JWK with a repeated kty is reported even if one value is not ours"
    ((refusalOf s!"\{\"kty\":\"oct\",\"kty\":\"RSA\",\"n\":\"{n}\",\"e\":\"AQAB\"}").isSome)
  match parseJwks s!"\{\"keys\":[{dupN},{good}]}" with
  | .ok s =>
    check c "the duplicate-named key is dropped, the rest of the set stands (RFC 7517 §5)"
      (s.keys.map (·.kid) == [some "good"])
    check c "…and the dropped key is reported"
      (s.refused == [{ kid := some "dupn", reason := .duplicateMember "n" }])
  | .error e => check c s!"a set with one duplicate-named key loads ({e})" false
  check c "unknown JWK members are ignored (RFC 7517 §4)"
    (isUsable s!"\{\"kty\":\"RSA\",\"kid\":\"u\",\"n\":\"{n}\",\"e\":\"AQAB\",\"x-note\":\{\"a\":1,\"a\":2}}")
  -- What we publish: distinct kids by type; `ofKeys?` refuses a clash.
  match parseJwks s!"\{\"keys\":[{good}]}" with
  | .ok s =>
    let pubs := s.keys.filterMap fun k => k.key.rsa?.map fun pk => ({ kid := "same", key := .rs256 pk } : PublicJwk)
    check c "two published keys with one kid are not a PublishedJwks (RFC 7517 §4.5)"
      ((PublishedJwks.ofKeys? (pubs ++ pubs)).isNone)
    check c "one is"
      ((PublishedJwks.ofKeys? pubs).isSome)
  | .error e => check c s!"the good key loads ({e})" false

/-! ## T5: the time window (RFC 7519 §2, §4.1.4–§4.1.6)

Through the real reader: each claims set is a JSON text parsed by
`Json.parse`, so a NumericDate's spelling goes through the same parser a
token's would. -/

def timeOf (claims : String) (now : Nat) (p : TimePolicy := ⟨Leeway.zero, .required⟩) :
    Option (Except TimeError TimeClaims) :=
  (Json.parse claims).map (checkTime p now)

def timeOk (claims : String) (now : Nat) (p : TimePolicy := ⟨Leeway.zero, .required⟩) : Bool :=
  match timeOf claims now p with
  | some (.ok _) => true
  | _ => false

def timeErr (claims : String) (now : Nat) (p : TimePolicy := ⟨Leeway.zero, .required⟩) :
    Option TimeError :=
  match timeOf claims now p with
  | some (.error e) => some e
  | _ => none

def runTimeTests (c : Counters) : IO Unit := do
  IO.println "the time window (T5)"
  let l60 : TimePolicy := ⟨Leeway.maximum, .required⟩
  -- exp (§4.1.4): before, at, after; with and without leeway.
  check c "exp: before it, accepted" (timeOk "{\"exp\":100}" 99)
  check c "exp: at it, refused (\"on or after\")" (timeErr "{\"exp\":100}" 100 == some (.expired 100 100))
  check c "exp: 59 s after, accepted under 60 s leeway" (timeOk "{\"exp\":100}" 159 l60)
  check c "exp: 60 s after, refused under 60 s leeway" (!timeOk "{\"exp\":100}" 160 l60)
  -- exp optional only by policy.
  check c "no exp, required: missingExpiry" (timeErr "{\"sub\":\"x\"}" 0 == some .missingExpiry)
  check c "no exp, optional: accepted" (timeOk "{\"sub\":\"x\"}" 0 ⟨Leeway.zero, .optional⟩)
  check c "exp as a string: malformed, not absent"
    (timeErr "{\"exp\":\"100\"}" 0 == some (.malformed .exp))
  check c "exp null: malformed" (timeErr "{\"exp\":null}" 0 == some (.malformed .exp))
  -- nbf (§4.1.5): F1's defect, refused now.
  check c "nbf: one second early, refused (F1)"
    (timeErr "{\"exp\":200,\"nbf\":100}" 99 == some (.notYetValid 100 99))
  check c "nbf: at it, accepted (\"after or equal\")" (timeOk "{\"exp\":200,\"nbf\":100}" 100)
  check c "nbf: 60 s early, accepted under 60 s leeway" (timeOk "{\"exp\":200,\"nbf\":100}" 40 l60)
  check c "nbf: 61 s early, refused under 60 s leeway" (!timeOk "{\"exp\":200,\"nbf\":100}" 39 l60)
  check c "nbf malformed, even when exp is fine" (timeErr "{\"exp\":200,\"nbf\":true}" 150 == some (.malformed .nbf))
  -- iat in the future (D-T5).
  check c "iat: a second ahead, refused" (timeErr "{\"exp\":200,\"iat\":101}" 100 == some (.issuedInFuture 101 100))
  check c "iat: in the past, accepted" (timeOk "{\"exp\":200,\"iat\":50}" 100)
  check c "iat: 60 s ahead, accepted under 60 s leeway" (timeOk "{\"exp\":200,\"iat\":160}" 100 l60)
  -- Fractional NumericDates (§2; F3): accepted, rounded conservatively.
  check c "exp 1300819380.5 is a NumericDate (F3)"
    ((Json.parse "{\"exp\":1300819380.5}").bind (fun v => v.lookup "exp" >>= JsonValue.asNumericDate?)
      == some ⟨13008193805, 1⟩)
  check c "exp 10.5 at second 10: refused (rounded down to 10)" (timeErr "{\"exp\":10.5}" 10 == some (.expired 10 10))
  check c "exp 10.5 at second 9: accepted" (timeOk "{\"exp\":10.5}" 9)
  check c "nbf 10.5 at second 10: refused (rounded up to 11)"
    (timeErr "{\"exp\":100,\"nbf\":10.5}" 10 == some (.notYetValid 11 10))
  check c "nbf 10.5 at second 11: accepted" (timeOk "{\"exp\":100,\"nbf\":10.5}" 11)
  check c "exp 1E3 reads as 1000" (timeOk "{\"exp\":1E3}" 999 && !timeOk "{\"exp\":1E3}" 1000)
  check c "exp 1.0e3 reads as 1000" (timeOk "{\"exp\":1.0e3}" 999 && !timeOk "{\"exp\":1.0e3}" 1000)
  check c "exp -1: before the epoch, expired at 0" (timeErr "{\"exp\":-1}" 0 == some (.expired (-1) 0))
  check c "exp -0.5 rounds down to -1" (timeErr "{\"exp\":-0.5}" 0 == some (.expired (-1) 0))
  -- Integers read as `asNat?` reads them (what our issuers write), through
  -- the printed text: `.ofNat n` prints as `Nat.repr n` and reads back.
  check c "integers agree with asNat?, through the printed text"
    ([0, 1, 59, 1300819380, 4102444800, 10 ^ 19].all fun n =>
      let v : JsonValue := .num (.ofNat n)
      Rfc8259.JsonValue.print v == some (Nat.repr n) &&
      (Json.parse (Nat.repr n) >>= JsonValue.asNumericDate?) == some (.ofNat n) &&
      (Json.parse (Nat.repr n) >>= JsonValue.asNat?) == some n)
  -- RFC 7519 §4: unknown claims change nothing.
  check c "an unknown claim does not change the verdict"
    ((timeOf "{\"exp\":100,\"nbf\":50,\"x-custom\":{\"exp\":0}}" 75).map Except.toOption
      == (timeOf "{\"exp\":100,\"nbf\":50}" 75).map Except.toOption)
  -- The leeway bound is a type: 61 is not a Leeway.
  check c "Leeway.ofSeconds? 60 is a leeway, 61 is not"
    ((Leeway.ofSeconds? 60).isSome && (Leeway.ofSeconds? 61).isNone)

/-- RFC 7518 §2 / §6.3.1.2: what we publish is Base64urlUInt — minimal octets,
65537 as `AQAB` — whatever octets the key was built from; and our reader takes
a non-minimal key for its value (declared, `Jose.base64urlUInt`). -/
def runBase64urlUIntTests (c : Counters) : IO Unit := do
  IO.println "Base64urlUInt (RFC 7518 §2, §6.3.1.2)"
  let b64u (b : ByteArray) := Rfc4648.encodeString .base64urlUnpadded b
  let nMin : ByteArray := ⟨(Crypto.BigEndian.toBytes 256 (2 ^ 2047 + 1)).toArray⟩
  -- The same modulus with the sign octet a two's-complement writer adds, and
  -- an exponent written in four octets.
  let nPadded : ByteArray := ⟨#[0]⟩ ++ nMin
  let ePadded : ByteArray := ⟨#[0, 1, 0, 1]⟩
  match Crypto.Rs256.PublicKey.ofBytes nPadded ePadded with
  | .error d => check c s!"control: the padded 2048-bit key is a key ({d})" false
  | .ok key =>
    let pub : PublicJwk := { kid := "padded", key := .rs256 key }
    let ms := pub.members
    checkEq c "a key built from padded octets publishes n in 256 octets, not 257"
      (ms.lookup "n") (some (b64u nMin))
    checkEq c "…and e = 65537, built from four octets, as AQAB" (ms.lookup "e") (some "AQAB")
    check c "the published n does not start with the sign octet (\"AA\")"
      (!((ms.lookup "n").getD "").startsWith "AA")
    let set : PublishedJwks := { keys := [pub] }
    match parseJwks (servedJwks set) with
    | .ok back =>
      check c "our reader reads the published key back as exactly the key we verify with"
        (back.keys.map (fun k => (k.kid, k.key.rsa?.map (·.n.toList), k.key.rsa?.map (·.e.toList))) ==
         set.toJwkSet.keys.map (fun k => (k.kid, k.key.rsa?.map (·.n.toList), k.key.rsa?.map (·.e.toList))))
    | .error e => check c s!"the published set parses ({e})" false
  -- Reading: a non-minimal n is a producer's violation we read for its value.
  let doc (n e : ByteArray) :=
    s!"\{\"keys\":[\{\"kty\":\"RSA\",\"kid\":\"k\",\"n\":\"{b64u n}\",\"e\":\"{b64u e}\"}]}"
  check c "a JWK whose n carries a leading zero octet is read (declared: not refused)"
    (match parseJwks (doc nPadded ⟨#[1, 0, 1]⟩) with | .ok s => s.keys.length == 1 | _ => false)
  check c "zero is AA" (base64urlUInt ⟨#[]⟩ == "AA" && base64urlUInt ⟨#[0, 0, 0]⟩ == "AA")

/-- `x` is the refusal `e`. -/
def isErr {ε α : Type} [DecidableEq ε] (x : Except ε α) (e : ε) : Bool :=
  match x with
  | .error e' => decide (e' = e)
  | .ok _ => false

infix:50 " ≡ₑ " => isErr

/-! ## JWK thumbprints (RFC 7638) and the header's own key (RFC 7515 §4.1.3)

Ground truth from the standards: RFC 7638 §3.1's RSA key and its thumbprint,
and RFC 9449's example P-256 key (§4.2, Figure 4) with the `jkt` §6.1
(Figure 9) gives it; RFC 9449 Figure 2's proof, whose ES256 signature
verifies under the key it carries (checked with OpenSSL's CLI when vendored,
2026-11-12, and here through `verifyWithHeaderJwk`). -/

/-- RFC 7638 §3.1's modulus. -/
def rfc7638N : String :=
  "0vx7agoebGcQSuuPiLJXZptN9nndrQmbXEps2aiAFbWhM78LhWx4cbbfAAtVT86zwu1RK7aPFFxuhDR1L6tSoc_BJECPebWKRXjBZCiFV4n3oknjhMstn64tZ_2W-5JsGY4Hc5n9yBXArwl93lqt7_RN5w6Cf0h4QyQ5v-65YGjQR0_FDW2QvzqY368QQMicAtaSqzs8KJZgnYb9c7d0zgdAZHzu6qMQvRL5hajrn1n91CbOpbISD08qNLyrdkt-bFTWhAI4vMQFh6WeZu0fM4lFd2NcRwr3XPksINHaQ-G_xBniIqbw0Ls1jF44-csFCur-kEgU8awapJzKnqDKgw"

/-- RFC 9449's example key's coordinates (Figure 4). -/
def dpopX : String := "l8tFrhx-34tV3hRICRDY9zCkDlpBhF42UQUfWVAWBFs"
def dpopY : String := "9VE4jf_Ok_o64zbTTlcuNJajHmt6v9TDVrU0CdvGRDA"

/-- RFC 9449 Figure 2: a DPoP proof for `POST https://server.example.com/token`. -/
def dpopFigure2 : String :=
  "eyJ0eXAiOiJkcG9wK2p3dCIsImFsZyI6IkVTMjU2IiwiandrIjp7Imt0eSI6IkVDIiwieCI6Imw4dEZyaHgtMzR0VjNoUklDUkRZOXpDa0RscEJoRjQyVVFVZldWQVdCRnMiLCJ5IjoiOVZFNGpmX09rX282NHpiVFRsY3VOSmFqSG10NnY5VERWclUwQ2R2R1JEQSIsImNydiI6IlAtMjU2In19.eyJqdGkiOiItQndDM0VTYzZhY2MybFRjIiwiaHRtIjoiUE9TVCIsImh0dSI6Imh0dHBzOi8vc2VydmVyLmV4YW1wbGUuY29tL3Rva2VuIiwiaWF0IjoxNTYyMjYyNjE2fQ.2-GxA6T8lP4vfrg8v-FdWP0A0zdrj8igiMLvqRMUvwnQg4PtFLbdLXiOSsX0x7NVY-FNyJK70nfbV37xRZT3Lg" -- gitleaks:allow: RFC 9449 Figure 2's published example proof, not a credential

/-- The usable key of a one-key JWK document, if any. -/
def keyOf (jwk : String) : Option VerificationKey :=
  match Json.parse jwk with
  | some v => (parseJwk v).usable?.map (·.key)
  | none => none

/-- A header whose raw JSON is `raw`. -/
def headerWith (raw : String) : JoseHeader :=
  { alg := "ES256", kid := none, typ := some "dpop+jwt", raw := (Json.parse raw).getD .null }

def runThumbprintTests (c : Counters) : IO Unit := do
  IO.println "JWK thumbprints (RFC 7638) and the header's own key (RFC 7515 §4.1.3)"
  -- RFC 7638 §3.1: the RSA example, its hash input and its thumbprint.
  let rsaJwk := s!"\{\"kty\":\"RSA\",\"n\":\"{rfc7638N}\",\"e\":\"AQAB\",\"alg\":\"RS256\",\"kid\":\"2011-04-29\"}"
  match keyOf rsaJwk with
  | some k =>
    checkEq c "RFC 7638 §3.1: the hash input is the RFC's intermediate JSON object" k.thumbprintInput
      s!"\{\"e\":\"AQAB\",\"kty\":\"RSA\",\"n\":\"{rfc7638N}\"}"
    checkEq c "RFC 7638 §3.1: the JWK SHA-256 Thumbprint is the RFC's" k.thumbprint.wire
      "NzbLsXh8uDCcd-6MNwXF4W_7noWXFZAfHkxZsRGC9Xs"
    checkEq c "the hash input is canonicalJson of the key's required members (the theorem, run)"
      (canonicalJson k.requiredNames k.thumbprintMembers).toOption (some k.thumbprintInput)
    -- §7: e written AAEAAQ ([0, 1, 0, 1]) is the same key, and the same thumbprint.
    match keyOf s!"\{\"kty\":\"RSA\",\"n\":\"{rfc7638N}\",\"e\":\"AAEAAQ\"}" with
    | some k' =>
      checkEq c "RFC 7638 §7: e written AAEAAQ has the thumbprint of AQAB" k'.thumbprint.wire
        "NzbLsXh8uDCcd-6MNwXF4W_7noWXFZAfHkxZsRGC9Xs"
    | none => check c "the AAEAAQ key is read" false
  | none => check c "RFC 7638 §3.1's key is read as an RS256 key" false
  -- RFC 9449's example key: Figure 4's member order, and others, all one jkt.
  let jkt := "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I"
  for (label, doc) in
      [ ("Figure 4's order (kty, x, y, crv)",
          s!"\{\"kty\":\"EC\",\"x\":\"{dpopX}\",\"y\":\"{dpopY}\",\"crv\":\"P-256\"}")
      , ("sorted order", s!"\{\"crv\":\"P-256\",\"kty\":\"EC\",\"x\":\"{dpopX}\",\"y\":\"{dpopY}\"}")
      , ("with optional members kid, use, alg",
          s!"\{\"use\":\"sig\",\"kid\":\"k1\",\"alg\":\"ES256\",\"y\":\"{dpopY}\",\"x\":\"{dpopX}\",\"crv\":\"P-256\",\"kty\":\"EC\"}") ] do
    match keyOf doc with
    | some k => checkEq c s!"RFC 9449 §6.1: the example key's jkt, written in {label}" k.thumbprint.wire jkt
    | none => check c s!"the example key is read, written in {label}" false
  -- The canonical form's refusals (§3, §3.3, RFC 7517 §4).
  let req := ["crv", "kty", "x", "y"]
  let ok := [("crv", "P-256"), ("kty", "EC"), ("x", "X"), ("y", "Y")]
  checkEq c "canonicalJson: the required members in code-point order"
    (canonicalJson req ok.reverse).toOption (some "{\"crv\":\"P-256\",\"kty\":\"EC\",\"x\":\"X\",\"y\":\"Y\"}")
  check c "canonicalJson refuses a repeated member"
    (canonicalJson req (ok ++ [("x", "X")]) ≡ₑ (.duplicateMember "x"))
  check c "canonicalJson refuses a member that is not required"
    (canonicalJson req (ok ++ [("kid", "k")]) ≡ₑ (.extraMember "kid"))
  check c "canonicalJson refuses a missing required member"
    (canonicalJson req (ok.take 3) ≡ₑ (.missingMember "y"))
  check c "canonicalJson refuses a value JSON would escape (RFC 7638 §3.3)"
    (canonicalJson req [("crv", "P-256"), ("kty", "EC"), ("x", "a\"b"), ("y", "Y")] ≡ₑ (.needsEscape "x"))
  check c "canonicalJson refuses a control character"
    (canonicalJson req [("crv", "P-256"), ("kty", "EC"), ("x", "a\nb"), ("y", "Y")] ≡ₑ (.needsEscape "x"))
  checkEq c "a jkt reads back" ((JwkThumbprint.ofWire? jkt).map (·.wire)) (some jkt)
  check c "a jkt that is not 32 octets is refused" (JwkThumbprint.ofWire? "AQAB").isNone
  check c "a padded jkt is refused" (JwkThumbprint.ofWire? (jkt ++ "=")).isNone
  -- The header's own key.
  let ecJwk := s!"\{\"kty\":\"EC\",\"x\":\"{dpopX}\",\"y\":\"{dpopY}\",\"crv\":\"P-256\"}"
  check c "readHeaderJwk reads RFC 9449's example jwk"
    (readHeaderJwk (headerWith s!"\{\"jwk\":{ecJwk}}")).toBool
  check c "a jwk carrying d is refused as private (RFC 9449 §4.2)"
    (readHeaderJwk (headerWith s!"\{\"jwk\":\{\"kty\":\"EC\",\"x\":\"{dpopX}\",\"y\":\"{dpopY}\",\"crv\":\"P-256\",\"d\":\"AA\"}}")
      ≡ₑ .privateKey)
  check c "a symmetric jwk (kty oct, k) is refused as private"
    (readHeaderJwk (headerWith "{\"jwk\":{\"kty\":\"oct\",\"k\":\"c2VjcmV0\"}}") ≡ₑ .privateKey)
  check c "no jwk is refused" (readHeaderJwk (headerWith "{}") ≡ₑ .absent)
  check c "a jwk that is not an object is refused" (readHeaderJwk (headerWith "{\"jwk\":\"x\"}") ≡ₑ .notObject)
  check c "a jwk for encryption is not a signature key"
    (readHeaderJwk (headerWith s!"\{\"jwk\":\{\"kty\":\"EC\",\"use\":\"enc\",\"x\":\"{dpopX}\",\"y\":\"{dpopY}\",\"crv\":\"P-256\"}}")
      ≡ₑ .unsupportedKey)
  check c "a jwk off the curve is refused as defective"
    (readHeaderJwk (headerWith s!"\{\"jwk\":\{\"kty\":\"EC\",\"x\":\"{dpopY}\",\"y\":\"{dpopX}\",\"crv\":\"P-256\"}}")
      ≡ₑ (.refused .notOnCurve))
  match parseJwt dpopFigure2 with
  | .ok jwt =>
    match verifyWithHeaderJwk [.es256] jwt with
    | .ok k => checkEq c "RFC 9449 Figure 2 verifies under its own jwk, and has the example jkt" k.thumbprint.wire jkt
    | .error e => check c s!"RFC 9449 Figure 2 verifies under its own jwk ({e})" false
    check c "…but not where only RS256 is allowed"
      (verifyWithHeaderJwk [.rs256] jwt ≡ₑ (.algorithmNotAllowed .es256))
    check c "…and not with its alg relabelled RS256 (the jwk is bound to ES256)"
      (verifyWithHeaderJwk [.rs256, .es256] { jwt with header := { jwt.header with alg := "RS256" } }
        ≡ₑ (.keyAlgorithmMismatch .rs256))
    check c "…and not with another signing input"
      (verifyWithHeaderJwk [.es256] { jwt with signingInput := "x".toUTF8 } ≡ₑ .badSignature)
    check c "alg none is refused before the key is read"
      (verifyWithHeaderJwk [.es256] { jwt with header := { jwt.header with alg := "none" } }
        ≡ₑ (.unsupportedAlgorithm "none"))
    check c "HS256 is refused before the key is read"
      (verifyWithHeaderJwk [.es256] { jwt with header := { jwt.header with alg := "HS256" } }
        ≡ₑ (.unsupportedAlgorithm "HS256"))
  | .error e => check c s!"RFC 9449 Figure 2 parses ({e})" false

/-- **The suite**, under the signers the composition root chose. -/
def runSuite (keys : TestSigners) : IO UInt32 := do
  let c ← IO.mkRef (0, 0)
  runGoogleJwksTest c
  runJsonTests c
  runJwksTests c
  runPrivateMemberTests c
  runBase64urlUIntTests c
  runKeySizeTests c
  runEs256Wycheproof c
  runEs256EndToEnd c
  runDuplicateAndCritTests c
  runTimeTests c
  runSignTests c keys
  runThumbprintTests c
  let (passed, failed) ← c.get
  Check.reportCounts "formality-jose" passed failed
