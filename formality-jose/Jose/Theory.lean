-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Theory.Read
public import Spec
public import Crypto.HmacSha256
-- `PublishedJwks.served_reads_back`: the printed document reads back
-- (formality-rfc8259's round trip, `JsonValue.round_trip`; Lean-free).
import Rfc8259.ValueRoundTrip
import KernelDecide
public import Jose.Rfc.Rfc7517
public import Jose.Rfc.Rfc7515.Core
public import Crypto.RsaKey
public import Jose.Rfc.Rfc7518
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Jose.Json
import all Jose.Rfc.Rfc7519
import all Jose.Rfc.Rfc7518
import all Jose.Rfc.Rfc7517
import all Jose.Rfc.Rfc7515.Core

public section

/-!
# `Jose.Theory` — what is proved about JWS verification and key selection

The JOSE half of what was `Oauth.Theory` until 2026-10-15: §3
(the algorithm never comes from the token) and §7 (key selection) of that file,
moved with the code they are about. The ID-token half is `Oidc.Theory`, the
OAuth half stays in `Oauth.Theory`.

The §3 theorems were stated over `Oauth.verify (jwt : UnverifiedJwt) jwks`,
which returned the claims. That function is now `checkSignature`, returning
`Unit` — the *decision* — while the claims-carrying `verify` takes the token
string (see `Jose.Rfc7515` for why). The statements are the same statements
about the same code; `VerifiedJwt.sound` below is what connects them to every
value of the certificate type.

No `sorry`; the `#print axioms` block at the bottom is the audit.
-/

/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

The Props the Specs are about (`ActsOnLexicallyLast`, `RefusesCrit`,
`AdmitsOnlyStringOrUri`, `AdmitsOnlyFitKeys`, `PublishesNoPrivate`,
`AdmitsOnlyCurvePoints`, `KeyBound`, `PublishesMinimalUInts`,
`PublishesFullCoordinates`, `AdmitsConsistentUseKeyOps`,
`AdmitsOnlyStringKids`): a Prop's body is its meaning. Every counter,
witness and Spec value is hidden; this module's proofs see the package's
bodies by `import all` (in-package only). -/

namespace Jose.Theory

open Jose

/-! ### The `Spec`s: the header reader before 2026-11-10 is the counter

Until 2026-11-10 `parseJwt` read the header as below: first-wins, `crit`
unread. Both properties are stated over header readers and both name it as the
mistake. -/

/-- A JOSE header reader, observed at the header it yields. -/
abbrev HeaderReader := JsonValue → Option JoseHeader

/-- **The property RFC 7515 §4 states**: the `alg` a reader acts on is the one
ECMAScript's lexically-last reading sees. Both of the RFC's branches satisfy
it — rejecting duplicates (`readHeader`) and reading last-wins
(`lastWinsReadHeader_acts_on_lexically_last`); first-wins does not. -/
@[expose] def ActsOnLexicallyLast (r : HeaderReader) : Prop :=
  ∀ v h, r v = some h → v.lookupLast "alg" = some (.str h.alg)

/-- **The property RFC 7515 §4.1.11 states, for a recipient implementing no
extension**: it accepts no header carrying `crit`. -/
@[expose] def RefusesCrit (r : HeaderReader) : Prop :=
  ∀ v h, r v = some h → "crit" ∉ v.names

/-- The real one: `readHeader`, the reader `parseJwt` runs (`parseJwt_ok`). -/
def joseReadHeader : HeaderReader := fun v => (readHeader v).toOption

/-- The plausible wrong one: `parseJwt`'s header reading until 2026-11-10,
verbatim — `alg` required, first-wins, nothing else checked. -/
def firstWinsReadHeader : HeaderReader := fun v => do
  let alg ← v.lookup "alg" >>= JsonValue.asString?
  pure { alg, kid := v.lookup "kid" >>= JsonValue.asString?
       , typ := v.lookup "typ" >>= JsonValue.asString?, raw := v }

/-- The RFC's other branch, for comparison: read every parameter last-wins. -/
def lastWinsReadHeader : HeaderReader := fun v => do
  let alg ← v.lookupLast "alg" >>= JsonValue.asString?
  pure { alg, kid := v.lookupLast "kid" >>= JsonValue.asString?
       , typ := v.lookupLast "typ" >>= JsonValue.asString?, raw := v }

/-- The second branch satisfies the property too: it is RFC 7515 §4's
disjunction, not this package's preference. -/
theorem lastWinsReadHeader_acts_on_lexically_last : ActsOnLexicallyLast lastWinsReadHeader := by
  intro v h hr
  simp only [lastWinsReadHeader, bind, Option.bind, pure] at hr
  cases ha : v.lookupLast "alg" with
  | none => simp [ha] at hr
  | some av =>
    cases av <;> simp [ha, JsonValue.asString?] at hr
    rename_i a
    rw [← hr]

/-- `{"alg":"RS256","alg":"none"}`: RS256 to a first-wins reader, `none` to
an ECMAScript one. -/
def dupAlgHeader : JsonValue := .obj [("alg", .str "RS256"), ("alg", .str "none")]

/-- `{"alg":"RS256","crit":["exp"],"exp":1}`: RFC 7515 §4.1.11's own example
shape, an extension the recipient must understand. -/
def critHeader : JsonValue :=
  .obj [("alg", .str "RS256"), ("crit", .arr [.str "exp"]), ("exp", .num 1)]

theorem firstWinsReadHeader_dupAlg :
    firstWinsReadHeader dupAlgHeader =
      some { alg := "RS256", kid := none, typ := none, raw := dupAlgHeader } := by
  simp [firstWinsReadHeader, dupAlgHeader, JsonValue.lookup, JsonValue.lookup.go,
    JsonValue.asString?, bind, Option.bind, pure]

theorem lookupLast_dupAlg : dupAlgHeader.lookupLast "alg" = some (.str "none") := by
  simp [dupAlgHeader, JsonValue.lookupLast, JsonValue.lookupLast.go]

theorem firstWinsReadHeader_crit :
    firstWinsReadHeader critHeader =
      some { alg := "RS256", kid := none, typ := none, raw := critHeader } := by
  simp [firstWinsReadHeader, critHeader, JsonValue.lookup, JsonValue.lookup.go,
    JsonValue.asString?, bind, Option.bind, pure]

/-- **T1's Spec** (RFC 7515 §4, §10.12). `readHeader` acts on the lexically
last `alg`; the first-wins reader acts on `RS256` in a header whose last `alg`
is `none`. -/
def lexicallyLastSpec : Formality.Spec HeaderReader where
  prop := ActsOnLexicallyLast
  impl := joseReadHeader
  satisfies := by
    intro v h hr
    simp only [joseReadHeader] at hr
    cases e : readHeader v with
    | error _ => simp [e, Except.toOption] at hr
    | ok h' =>
      simp only [e, Except.toOption, Option.some.injEq] at hr
      subst hr
      obtain ⟨hn, -, -, ha, -⟩ := readHeader_ok e
      rw [← lookup_eq_lookupLast hn.names_nodup]; exact ha
  counter := firstWinsReadHeader
  rejects := by
    intro h
    have := h _ _ firstWinsReadHeader_dupAlg
    rw [lookupLast_dupAlg] at this
    simp at this

/-- **T2's Spec** (RFC 7515 §4.1.11). `readHeader` accepts no header carrying
`crit`; the reader before 2026-11-10 accepts `critHeader`. -/
def critSpec : Formality.Spec HeaderReader where
  prop := RefusesCrit
  impl := joseReadHeader
  satisfies := by
    intro v h hr
    simp only [joseReadHeader] at hr
    cases e : readHeader v with
    | error _ => simp [e, Except.toOption] at hr
    | ok h' => exact (readHeader_ok e).2.1
  counter := firstWinsReadHeader
  rejects := by
    intro h
    exact h _ _ firstWinsReadHeader_crit (by simp [critHeader, Rfc8259.JsonValue.names_obj])

/-! ### RFC 7515 §4.1.4: `kid` is a string (J-N2, 2026-11-19)

The differential farm found the shape: a header whose `kid` is `null`, a number,
an array or an object was read as "no kid", so **every key of the set was
tried** and a malformed header was accepted with its malformation dropped.
RFC 7515 §4.1.4: "Its value MUST be a case-sensitive string." The counter is
`readHeader` as it was, which differs from the real reader **only** in this
rule (the deep duplicate check and `crit` are the same), so what the Spec
refutes is one rule and not a history. -/

/-- **The property (RFC 7515 §4.1.4)**: a header reader admits no `kid` that is
present and not a string. -/
@[expose] def RefusesNonStringKid (r : HeaderReader) : Prop :=
  ∀ v h, r v = some h → ∀ k, v.lookup "kid" = some k → ∃ s, k = .str s

/-- The plausible wrong one: `kid` read by a selector — `lookup "kid" >>=
asString?`, which turns a non-string into "absent" — the reader until
2026-11-19, all its other rules unchanged. -/
def laxKidReadHeader : HeaderReader := fun v =>
  if v.DeepDistinct ∧ "crit" ∉ v.names then
    (v.lookup "alg" >>= JsonValue.asString?).map fun alg =>
      { alg, kid := v.lookup "kid" >>= JsonValue.asString?
      , typ := v.lookup "typ" >>= JsonValue.asString?, raw := v }
  else none

/-- The witness: `kid` a JSON `null` beside a well-formed `alg`. -/
def nullKidHeader : JsonValue := .obj [("alg", .str "RS256"), ("kid", .null)]

theorem laxKidReadHeader_nullKid :
    laxKidReadHeader nullKidHeader =
      some { alg := "RS256", kid := none, typ := none, raw := nullKidHeader } := by
  simp [laxKidReadHeader, nullKidHeader, JsonValue.lookup, JsonValue.lookup.go,
    JsonValue.asString?, JsonValue.DeepDistinct, JsonValue.deepDistinctMembers,
    Rfc8259.JsonValue.names_obj]

/-- **J-N2's Spec** (RFC 7515 §4.1.4). `readHeader` refuses a non-string `kid`
(`JwtParseError.kidNotString`); the selector-based reader accepts
`{"alg":"RS256","kid":null}` as a header with no `kid`. -/
def kidStringSpec : Formality.Spec HeaderReader where
  prop := RefusesNonStringKid
  impl := joseReadHeader
  satisfies := by
    intro v h hr k hk
    simp only [joseReadHeader] at hr
    cases e : readHeader v with
    | error _ => simp [e, Except.toOption] at hr
    | ok h' =>
      simp only [e, Except.toOption, Option.some.injEq] at hr
      subst hr
      exact readHeader_ok_kid_string e hk
  counter := laxKidReadHeader
  rejects := by
    intro h
    obtain ⟨s, hs⟩ := h _ _ laxKidReadHeader_nullKid .null
      (by simp [nullKidHeader, JsonValue.lookup, JsonValue.lookup.go])
    cases hs

/-! ### I-JSON at every depth: duplicates nested in a claim (J-N1, 2026-11-19)

The differential farm found the shape: `{"cnf":{"jkt":"a","jkt":"b"}}` was
accepted, because the duplicate rule was about the claims set's own members.
RFC 7519 §4 requires exactly that much; **I-JSON (RFC 7493 §2.3) makes every
object's names unique**, and the attack the top-level rule closes — two readers,
two values — is open one level down, where the claims that decide something
live (`cnf`/`jkt` for DPoP). A declared strengthening, accepted by Kasper
2026-11-19. The counter is `readClaims` as it was: the
top-level check only. -/

/-- A claims-set reader, observed at the value it admits. -/
abbrev ClaimsReader := JsonValue → Option JsonValue

/-- **The property (RFC 7519 §4, and RFC 7493 §2.3 at every depth)**: every
object in an admitted claims set names each member once. -/
@[expose] def AdmitsOnlyDeepDistinct (r : ClaimsReader) : Prop :=
  ∀ v c, r v = some c → c.DeepDistinct

/-- The real one: `readClaims`. -/
def deepClaimsReader : ClaimsReader := fun v => (readClaims v).toOption

/-- The plausible wrong one: `readClaims` until 2026-11-19 — the claims set's
own names checked (`duplicateName?`), the objects inside it not. -/
def topLevelClaimsReader : ClaimsReader := fun v =>
  if v.duplicateName? = none then some v else none

/-- The witness, the finding's own payload: a `cnf` claim (DPoP, RFC 9449)
whose `jkt` is named twice — `a` to a first-wins reader, `b` to an
ECMAScript one. -/
def nestedDupClaims : JsonValue :=
  .obj [("cnf", .obj [("jkt", .str "a"), ("jkt", .str "b")])]

theorem topLevelClaimsReader_nestedDup :
    topLevelClaimsReader nestedDupClaims = some nestedDupClaims := by
  unfold topLevelClaimsReader nestedDupClaims
  simp [Rfc8259.JsonValue.duplicateName?_eq, Rfc8259.JsonValue.names_obj,
    Parse.firstRepeated_cons]

/-- …and it is not `DeepDistinct`: the object inside `cnf` names `jkt` twice. -/
theorem nestedDupClaims_not_deep : ¬ nestedDupClaims.DeepDistinct := by
  decide

/-- **J-N1's Spec** (RFC 7519 §4 + I-JSON RFC 7493 §2.3, a declared
strengthening). `readClaims` admits only deeply distinct claims sets; the
top-level reader accepts `{"cnf":{"jkt":"a","jkt":"b"}}`. -/
def deepDistinctSpec : Formality.Spec ClaimsReader where
  prop := AdmitsOnlyDeepDistinct
  impl := deepClaimsReader
  satisfies := by
    intro v c h
    simp only [deepClaimsReader, Except.toOption] at h
    cases hr : readClaims v with
    | error _ => simp [hr] at h
    | ok c' =>
      simp only [hr, Option.some.injEq] at h
      subst h
      rw [(readClaims_ok hr).1]
      exact (readClaims_ok hr).2
  counter := topLevelClaimsReader
  rejects := by
    intro h
    exact nestedDupClaims_not_deep (h _ _ topLevelClaimsReader_nestedDup)

/-- RFC 7515 §2: a StringOrURI "containing a ":" character MUST be a URI". No
algorithm name this package reads or writes contains one, so every `alg` here
is the arbitrary-string case. -/
theorem Alg.wire_no_colon (a : Alg) : ':' ∉ a.wire.toList := by
  cases a <;> decide

/-! ### RFC 7519 §2: StringOrURI, with teeth

The property is about whatever turns a configured string into a claim value
(`iss`, `sub`, `aud`): everything it admits is the string it was given and,
if that contains `:`, a URI. The counter is the stack before 2026-11-11 —
the claim *is* the configured `String` — refuted by a value with a colon
that is no URI. (Many colon strings are URIs: `tenant:42` is one, scheme
`tenant`, path `42`; the space is what makes the witness fail.) -/

/-- What turns a configured string into a StringOrURI claim value; `none` is
a refusal. -/
abbrev StringOrUriReader := String → Option String

/-- §2: every value admitted is the string given, and a URI if it has a `:`. -/
@[expose] def AdmitsOnlyStringOrUri (r : StringOrUriReader) : Prop :=
  ∀ s v, r s = some v → v = s ∧ (':' ∈ v.toList → Rfc3986.Grammar.URI.Lang v.toList)

/-- `StringOrUri.ofString?`, as a reader. -/
def stringOrUriReader : StringOrUriReader := fun s => (StringOrUri.ofString? s).map (·.value)

/-- The counter: the claim is the configured string, whatever it holds. -/
def anyStringReader : StringOrUriReader := some

/-- The witness: a colon, and a space no URI may contain. -/
def colonNotUri : String := "tenant:42 west"

/-- …is not in the language of RFC 3986's `URI`: a space is not a URI
character (formality-rfc3986's `Grammar.URI_no_space`), and its language is
the rule's. -/
theorem colonNotUri_not_uri : ¬ Rfc3986.Grammar.URI.Lang colonNotUri.toList :=
  fun h => Rfc3986.Grammar.URI_no_space h (by decide)

/-- **RFC 7519 §2's Spec.** `StringOrUri.ofString?` admits only StringOrURI
values; the configured-`String` reader admits `tenant:42 west`. -/
def stringOrUriSpec : Formality.Spec StringOrUriReader where
  prop := AdmitsOnlyStringOrUri
  impl := stringOrUriReader
  satisfies := by
    intro s v h
    simp only [stringOrUriReader, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨StringOrUri.ofString?_value hw, w.uri_of_colon⟩
  counter := anyStringReader
  rejects := fun h =>
    colonNotUri_not_uri ((h colonNotUri colonNotUri rfl).2 (by decide))

/-!
## Signature verification: the algorithm is the key's, never the token's

The `alg: none` and algorithm-confusion defences, as theorems. The header's
`alg` must name an algorithm the package verifies (`Alg.ofWire?`), and must be
the algorithm of the key that verifies (RFC 8725 §3.1).
-/

/-- **A header naming no algorithm we verify is rejected** before any key is
    consulted — at every key set, for every token. -/
theorem unsupported_alg_rejected (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : Alg.ofWire? jwt.header.alg = none) :
    checkSignature jwt jwks = .error (.unsupportedAlgorithm jwt.header.alg) := by
  unfold checkSignature
  simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **`alg: none` is always rejected.** RFC 7518 §3.6's Unsecured JWS never
    verifies, at any key set.

    Not a special case in the code — there is no `if alg == "none"` anywhere.
    It falls out of `Jose.Alg` having no constructor for it. -/
theorem alg_none_always_rejected (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : jwt.header.alg = "none") :
    checkSignature jwt jwks = .error (.unsupportedAlgorithm "none") := by
  rw [← h]; exact unsupported_alg_rejected jwt jwks (by rw [h]; rfl)

/-- **HS256 is always rejected** — the attack with a name. There is no HMAC
    verifier reachable from this package, so an RSA public key cannot be used
    as a MAC secret by relabelling the header. -/
theorem hs256_always_rejected (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : jwt.header.alg = "HS256") :
    checkSignature jwt jwks = .error (.unsupportedAlgorithm "HS256") := by
  rw [← h]; exact unsupported_alg_rejected jwt jwks (by rw [h]; rfl)

/-- **Acceptance means a key bound to the header's algorithm verified, with
    that algorithm.** `verifyWithKeys` returns `ok` only if some candidate key
    whose algorithm is the one the header names returned `true` from
    `VerificationKey.verify` — which dispatches on the key, not the header. -/
theorem verifyWithKeys_key_bound (jwt : UnverifiedJwt) (keys : List Jwk)
    (h : verifyWithKeys jwt keys = .ok ()) :
    ∃ k ∈ keys, k.alg.wire = jwt.header.alg
      ∧ k.key.verify jwt.signingInput jwt.signature = true := by
  unfold verifyWithKeys at h
  cases ha : Alg.ofWire? jwt.header.alg with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at h
  | some a =>
    simp only [ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hk : keys.isEmpty
    · simp [hk] at h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb : (keysFor a keys).isEmpty
      · simp [hb] at h
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hv : (keysFor a keys).any fun k => k.key.verify jwt.signingInput jwt.signature
        · obtain ⟨k, hk1, hk2⟩ := List.any_eq_true.mp hv
          obtain ⟨hmem, heq⟩ := List.mem_filter.mp hk1
          have hka : k.alg = a := by simpa using heq
          exact ⟨k, hmem, by rw [hka]; exact Alg.ofWire?_eq_some.mp ha, hk2⟩
        · simp [hv] at h

/-- The decision's signature check, in the shape the old theorem had:
    acceptance implies the key's own algorithm said yes. -/
theorem verifyWithKeys_accept_implies_signature
    (jwt : UnverifiedJwt) (keys : List Jwk)
    (h : verifyWithKeys jwt keys = .ok ()) :
    ∃ k ∈ keys, k.key.verify jwt.signingInput jwt.signature = true := by
  obtain ⟨k, hk, -, hv⟩ := verifyWithKeys_key_bound jwt keys h
  exact ⟨k, hk, hv⟩

/-- **The decision does not read the header beyond its algorithm.** Two tokens
    with the same signing input and signature, naming the same algorithm, get
    the same verdict from the same keys — whatever else their headers say. -/
theorem verifyWithKeys_ignores_header (j₁ j₂ : UnverifiedJwt) (keys : List Jwk)
    (hi : j₁.signingInput = j₂.signingInput) (hs : j₁.signature = j₂.signature)
    (ha : j₁.header.alg = j₂.header.alg) :
    verifyWithKeys j₁ keys = verifyWithKeys j₂ keys := by
  unfold verifyWithKeys
  simp [hi, hs, ha]

/-- `checkSignature` reads the header's `alg` and `kid`, the signing input and
the signature — nothing else. -/
theorem checkSignature_reads_alg_kid (j₁ j₂ : UnverifiedJwt) (jwks : JwkSet)
    (ha : j₁.header.alg = j₂.header.alg) (hk : j₁.header.kid = j₂.header.kid)
    (hi : j₁.signingInput = j₂.signingInput) (hs : j₁.signature = j₂.signature) :
    checkSignature j₁ jwks = checkSignature j₂ jwks := by
  have hv : verifyWithKeys j₁ = verifyWithKeys j₂ :=
    funext fun keys => verifyWithKeys_ignores_header j₁ j₂ keys hi hs ha
  unfold checkSignature
  rw [hv, ha, hk]

/-- `checkSignature` accepts only a header naming an algorithm we verify. -/
theorem checkSignature_accept_supported (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : checkSignature jwt jwks = .ok ()) : ∃ a : Alg, a.wire = jwt.header.alg := by
  cases ha : Alg.ofWire? jwt.header.alg with
  | none => rw [unsupported_alg_rejected jwt jwks ha] at h; cases h
  | some a => exact ⟨a, Alg.ofWire?_eq_some.mp ha⟩

/-- **`checkSignature` accepts only under a key its `kid` selects, bound to
    the header's algorithm, verifying with that algorithm.** RFC 8725 §3.1's
    "Each key MUST be used with exactly one algorithm, and this MUST be
    checked when the cryptographic operation is performed", as a theorem about
    the decision. -/
theorem checkSignature_key_bound (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : checkSignature jwt jwks = .ok ()) :
    ∃ k ∈ selectKeys jwks jwt.header.kid, k.alg.wire = jwt.header.alg
      ∧ k.key.verify jwt.signingInput jwt.signature = true := by
  unfold checkSignature at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact verifyWithKeys_key_bound jwt _ h

/-- **ES256 for an RS256 key is refused.** A token whose header says `ES256`
    is never accepted when every key its `kid` selects is an RSA key — the
    header cannot move a key to another algorithm. -/
theorem es256_header_rsa_keys_rejected (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : jwt.header.alg = "ES256")
    (hk : ∀ k ∈ selectKeys jwks jwt.header.kid, k.alg = .rs256) :
    checkSignature jwt jwks ≠ .ok () := by
  intro hc
  obtain ⟨k, hm, hw, -⟩ := checkSignature_key_bound jwt jwks hc
  rw [hk k hm, h] at hw
  exact absurd hw (by decide)

/-- **RS256 for an ES256 key is refused**, symmetrically. -/
theorem rs256_header_ec_keys_rejected (jwt : UnverifiedJwt) (jwks : JwkSet)
    (h : jwt.header.alg = "RS256")
    (hk : ∀ k ∈ selectKeys jwks jwt.header.kid, k.alg = .es256) :
    checkSignature jwt jwks ≠ .ok () := by
  intro hc
  obtain ⟨k, hm, hw, -⟩ := checkSignature_key_bound jwt jwks hc
  rw [hk k hm, h] at hw
  exact absurd hw (by decide)

/-- **The refusal is the named one.** A supported algorithm with no selected
    key bound to it is `keyAlgorithmMismatch` — not `badSignature`, so an
    operator reading the log sees "wrong algorithm for this key", not "bad
    signature". -/
theorem checkSignature_mismatch (jwt : UnverifiedJwt) (jwks : JwkSet) {a : Alg}
    (ha : Alg.ofWire? jwt.header.alg = some a)
    (hne : selectKeys jwks jwt.header.kid ≠ [])
    (hk : ∀ k ∈ selectKeys jwks jwt.header.kid, k.alg ≠ a) :
    checkSignature jwt jwks = .error (.keyAlgorithmMismatch a) := by
  have hf : keysFor a (selectKeys jwks jwt.header.kid) = [] :=
    List.filter_eq_nil_iff.mpr fun k hm => by simpa using hk k hm
  have he : (selectKeys jwks jwt.header.kid).isEmpty = false := by
    cases hs : selectKeys jwks jwt.header.kid with
    | nil => exact absurd hs hne
    | cons _ _ => rfl
  unfold checkSignature verifyWithKeys
  simp [ha, he, hf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **Every `VerifiedJwt` came from a token that parsed, and whose signature
    verified under a key of `jwks` that its `kid` selects, with that key's
    algorithm — the one its header names.** Its header and claims are the
    parsed ones. For every value of the type, from the proof field alone. -/
theorem VerifiedJwt.sound {jwks : JwkSet} (v : VerifiedJwt jwks) :
    ∃ jwt, parseJwt v.token = .ok jwt ∧ jwt.header = v.header ∧ jwt.payloadJson = v.claims
      ∧ ∃ k ∈ selectKeys jwks jwt.header.kid, k.alg.wire = jwt.header.alg
          ∧ k.key.verify jwt.signingInput jwt.signature = true := by
  have hc := v.signed
  unfold verifyCompact at hc
  cases hp : parseJwt v.token with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at hc
  | ok jwt =>
    simp only [hp, Except.mapError, bind, Except.bind] at hc
    cases hs : checkSignature jwt jwks with
    | error e => simp [hs] at hc
    | ok u =>
      simp only [hs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
      exact ⟨jwt, rfl, hc.1, hc.2, checkSignature_key_bound jwt jwks hs⟩

/-- A verified JWT's header names one of the algorithms the package verifies. -/
theorem VerifiedJwt.alg_supported {jwks : JwkSet} (v : VerifiedJwt jwks) :
    ∃ a : Alg, a.wire = v.header.alg := by
  obtain ⟨jwt, -, hh, -, k, -, hw, -⟩ := VerifiedJwt.sound v
  exact ⟨k.alg, hh ▸ hw⟩

/-- **A verified JWT's claims are what every reader of them sees** (RFC 7519
§4): its claims set names each claim once, so first-wins and ECMAScript's
lexically-last reading agree on every claim. Every validator above JOSE —
`Oidc.checkIdToken`, `Oauth.AccessToken.validate` — reads `claims` of a
`VerifiedJwt`, so this holds of every claim any of them reads. -/
theorem VerifiedJwt.claims_lexically_last {jwks : JwkSet} (v : VerifiedJwt jwks) (key : String) :
    v.claims.lookup key = v.claims.lookupLast key := by
  obtain ⟨jwt, hp, -, hc, -⟩ := VerifiedJwt.sound v
  rw [← hc]; exact parseJwt_claims_lexically_last hp key

/-- **No verified JWT's header carries `crit`** (RFC 7515 §4.1.11). -/
theorem VerifiedJwt.no_crit {jwks : JwkSet} (v : VerifiedJwt jwks) : "crit" ∉ v.header.raw.names := by
  obtain ⟨jwt, hp, hh, -⟩ := VerifiedJwt.sound v
  rw [← hh]; exact parseJwt_no_crit hp

/-!
## Key selection
-/

/-- Selecting by a `kid` returns only keys carrying that `kid`. So a token
    naming a key cannot be verified against a different one. -/
theorem selectKeys_respects_kid (set : JwkSet) (k : String) :
    ∀ key ∈ selectKeys set (some k), key.kid = some k := by
  intro key hk
  unfold selectKeys at hk
  simp only at hk
  have := (List.mem_filter.mp hk).2
  simpa [beq_iff_eq] using this

/-- With no `kid`, every key in the set is a candidate. -/
theorem selectKeys_no_kid (set : JwkSet) :
    selectKeys set none = set.keys := (rfl)

/-!
## The EC key, and the floor on the RSA key: every verification key is fit, by type

**Made unrepresentable.** A `Jwk`'s key is a `VerificationKey`: `.rs256` holds
a `Crypto.Rs256.PublicKey`, whose `fit` field is RFC 7518 §3.3's floor and RFC
8017 §3.1's exponent rule; `.es256` holds a `Crypto.Es256.PublicKey`, whose
`onCurve` field is the P-256 curve equation (an invalid-curve key has no
inhabitant). The theorems below are what that buys, stated where a reverted
type would stop the build. `jwkFloorSpec` and `ecPointSpec` are the
parser-level statements with their counters — the RSA parser as it was before
2026-11-09, and an EC reader that skips the point check.
-/

/-- RFC 7518 §3.3 for every RSA key a JWK Set can hold: `n ≥ 2²⁰⁴⁷`. -/
theorem Jwk.modulus_floor {k : Jwk} {pk : Crypto.Rs256.PublicKey} (_ : k.key = .rs256 pk) :
    2 ^ 2047 ≤ Crypto.BigEndian.ofBytes pk.n.data.toList := by
  have h := pk.fit.modulusBits
  rwa [show Crypto.Rs256.minModulusBits - 1 = 2047 from rfl] at h

/-- Every EC key a JWK Set can hold is a point of P-256. -/
theorem Jwk.onCurve {k : Jwk} {pk : Crypto.Es256.PublicKey} (_ : k.key = .es256 pk) :
    Crypto.P256.OnCurve pk.x.val pk.y.val :=
  pk.onCurve

/-- **The regression theorem.** Every `VerifiedJwt` was verified under a fit
key — an RSA key of at least 2048 bits with an odd exponent `e ≥ 3`, or a
point of P-256 — bound to the algorithm its header names. So an issuer
publishing a 1024-bit key (or `e = 1`, under which anyone can produce a
signature OpenSSL accepts), or an EC "key" off the curve, gets no token
accepted, at any relying party built on `VerifiedJwt`. -/
theorem VerifiedJwt.key_fit {jwks : JwkSet} (v : VerifiedJwt jwks) :
    ∃ jwt, parseJwt v.token = .ok jwt ∧ ∃ k ∈ selectKeys jwks jwt.header.kid,
      k.key.Fit ∧ k.alg.wire = jwt.header.alg
      ∧ k.key.verify jwt.signingInput jwt.signature = true := by
  obtain ⟨jwt, hp, -, -, k, hk, ha, hv⟩ := VerifiedJwt.sound v
  exact ⟨jwt, hp, k, hk, k.key.fit, ha, hv⟩

/-! ### The JWK reader's rules (RFC 7517 §4.2, §4.4; RFC 7518 §6.2.1, §6.3.1) -/

/-- **What the EC reader accepted, it read**: `x` and `y` present as strings,
canonical base64url, **exactly 32 octets each** (RFC 7518 §6.2.1.2/§6.2.1.3),
and those octets are the key's coordinates. -/
theorem readEcPoint_ok {v : JsonValue} {k : Crypto.Es256.PublicKey}
    (h : readEcPoint v = .ok k) :
    ∃ xs ys xb yb, v.strMember "x" = some xs ∧ v.strMember "y" = some ys
      ∧ Rfc4648.decode .base64urlUnpadded xs = some xb
      ∧ Rfc4648.decode .base64urlUnpadded ys = some yb
      ∧ xb.size = 32 ∧ yb.size = 32 ∧ k.x.1 = xb.data.toList ∧ k.y.1 = yb.data.toList := by
  unfold readEcPoint at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  split at h <;> try cases h
  rename_i xs hxs
  split at h <;> try cases h
  rename_i ys hys
  split at h <;> try cases h
  rename_i xb hxb
  split at h <;> try cases h
  rename_i yb hyb
  split at h <;> try cases h
  rename_i x hx
  split at h <;> try cases h
  rename_i y hy
  split at h
  · cases h
  rename_i key hk
  cases h
  obtain ⟨hkx, hky⟩ := Crypto.Es256.PublicKey.ofPoint?_coords hk
  refine ⟨xs, ys, xb, yb, hxs, hys, hxb, hyb, p256Coord?_length hx, p256Coord?_length hy, ?_, ?_⟩
  · rw [hkx]; unfold p256Coord? at hx; exact Crypto.P256.Coord.ofBytes?_eq_some_iff_toList.mp hx
  · rw [hky]; unfold p256Coord? at hy; exact Crypto.P256.Coord.ofBytes?_eq_some_iff_toList.mp hy

/-- A usable key came from an object with distinct names, through the member
rules. -/
theorem parseJwk_usable_members {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    readJwkMembers v = .usable k := by
  unfold parseJwk at h
  split at h
  · cases h
  · exact h

/-- **RFC 7517 §4.2, on the reader's first gate**: a usable key whose `use` is
a string or absent passes `requireUseString` unchanged. -/
theorem requireUseString_usable {v : JsonValue} {k : Jwk}
    (h : ∀ u, v.lookup "use" = some u → ∃ s, u = .str s) :
    JwkReading.requireUseString v (.usable k) = .usable k := by
  cases hu : v.lookup "use" with
  | none => simp [JwkReading.requireUseString, hu]
  | some u =>
    obtain ⟨s, hs⟩ := h u hu
    simp [JwkReading.requireUseString, hu, JsonValue.asString?_eq_some_iff.mpr hs]

/-- **RFC 7517 §4.5, on the reader's second gate**: a usable key whose `kid` is
a string or absent passes `requireKidString` unchanged. -/
theorem requireKidString_usable {v : JsonValue} {k : Jwk}
    (h : ∀ j, v.lookup "kid" = some j → ∃ s, j = .str s) :
    JwkReading.requireKidString v (.usable k) = .usable k := by
  cases hk : v.lookup "kid" with
  | none => simp [JwkReading.requireKidString, hk]
  | some kid =>
    obtain ⟨s, hs⟩ := h kid hk
    simp [JwkReading.requireKidString, hk, JsonValue.asString?_eq_some_iff.mpr hs]

/-- **A reading passes §4.2's gate only by being that usable key** — the gate
either returns its argument or refuses, so a usable output names a usable
input (and the same key). -/
theorem requireUseString_eq_usable {v : JsonValue} {r : JwkReading} {k : Jwk}
    (h : JwkReading.requireUseString v r = .usable k) : r = .usable k := by
  cases r with
  | usable k' =>
    cases hu : v.lookup "use" with
    | none => simpa [JwkReading.requireUseString, hu] using h
    | some u =>
      cases hs : u.asString? with
      | none => simp [JwkReading.requireUseString, hu, hs] at h
      | some s => simpa [JwkReading.requireUseString, hu, hs] using h
  | ignored => simp [JwkReading.requireUseString] at h
  | refused r => simp [JwkReading.requireUseString] at h

/-- …and §4.5's gate likewise. -/
theorem requireKidString_eq_usable {v : JsonValue} {r : JwkReading} {k : Jwk}
    (h : JwkReading.requireKidString v r = .usable k) : r = .usable k := by
  cases r with
  | usable k' =>
    cases hk : v.lookup "kid" with
    | none => simpa [JwkReading.requireKidString, hk] using h
    | some kid =>
      cases hs : kid.asString? with
      | none => simp [JwkReading.requireKidString, hk, hs] at h
      | some s => simpa [JwkReading.requireKidString, hk, hs] using h
  | ignored => simp [JwkReading.requireKidString] at h
  | refused r => simp [JwkReading.requireKidString] at h

/-- …and §4.3's `key_ops` gate, which says in addition that the key's `key_ops`
is duplicate-free and permits verifying (its only refusals). -/
theorem requireKeyOps_eq_usable {v : JsonValue} {r : JwkReading} {k : Jwk}
    (h : JwkReading.requireKeyOps v r = .usable k) :
    r = .usable k ∧ v.keyOpsAllowVerify = true ∧ v.keyOpsDuplicate? = none := by
  cases r with
  | usable k' =>
    unfold JwkReading.requireKeyOps JwkReading.requireDistinctKeyOps
      JwkReading.requireVerifyOp at h
    cases hd : v.keyOpsDuplicate? with
    | some op => simp [hd] at h
    | none =>
      cases hko : v.keyOpsAllowVerify
      · simp [hd, hko] at h
      · exact ⟨by simpa [hd, hko] using h, rfl, rfl⟩
  | ignored =>
    simp [JwkReading.requireKeyOps, JwkReading.requireDistinctKeyOps,
      JwkReading.requireVerifyOp] at h
  | refused r =>
    simp [JwkReading.requireKeyOps, JwkReading.requireDistinctKeyOps,
      JwkReading.requireVerifyOp] at h

/-- **A usable reading survives the `key_ops` gate exactly when both of
§4.3's rules pass**: `key_ops` repeats no value ("Duplicate key operation
values MUST NOT be present in the array") and permits verifying. The key is
the one that went in — the gate can only refuse. -/
theorem requireKeyOps_usable {v : JsonValue} {k' k : Jwk}
    (h : JwkReading.requireKeyOps v (.usable k') = .usable k) :
    v.keyOpsAllowVerify = true ∧ v.keyOpsDuplicate? = none ∧ k = k' := by
  unfold JwkReading.requireKeyOps JwkReading.requireDistinctKeyOps
    JwkReading.requireVerifyOp at h
  cases hd : v.keyOpsDuplicate? with
  | some op => simp [hd] at h
  | none =>
    cases hko : v.keyOpsAllowVerify with
    | false => simp [hd, hko] at h
    | true =>
      simp only [hd, hko] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- **RFC 7517 §4.2, on the gate's output**: a key that got past §4.2's gate
states `use` as a string when it states one at all. -/
theorem requireUseString_use_string {v : JsonValue} {r : JwkReading} {k : Jwk}
    (h : JwkReading.requireUseString v r = .usable k) :
    ∀ u, v.lookup "use" = some u → ∃ s, u = .str s := by
  cases r with
  | usable k' =>
    cases hu : v.lookup "use" with
    | none => intro u h'; cases h'
    | some u =>
      cases hs : u.asString? with
      | none => simp [JwkReading.requireUseString, hu, hs] at h
      | some s =>
        intro u' h'
        cases h'
        exact ⟨s, JsonValue.asString?_eq_some_iff.mp hs⟩
  | ignored => simp [JwkReading.requireUseString] at h
  | refused r => simp [JwkReading.requireUseString] at h

/-- …and §4.5's gate likewise. -/
theorem requireKidString_use_string {v : JsonValue} {r : JwkReading} {k : Jwk}
    (h : JwkReading.requireKidString v r = .usable k) :
    ∀ j, v.lookup "kid" = some j → ∃ s, j = .str s := by
  cases r with
  | usable k' =>
    cases hk : v.lookup "kid" with
    | none => intro j h'; cases h'
    | some kid =>
      cases hs : kid.asString? with
      | none => simp [JwkReading.requireKidString, hk, hs] at h
      | some s =>
        intro j h'
        cases h'
        exact ⟨s, JsonValue.asString?_eq_some_iff.mp hs⟩
  | ignored => simp [JwkReading.requireKidString] at h
  | refused r => simp [JwkReading.requireKidString] at h

/-- **A usable key passed the candidate rules and the `key_ops` gate**: the
rules that decide which key is ours (`use`, `kty`, `alg`, `crv`, §4.3's
consistency) accepted it, and its `key_ops` names each value once and permits
verifying (§4.3). §4.2's `use`-type and §4.5's `kid` gates sit between them;
their laws are `parseJwk_usable_use_string` and `parseJwk_usable_kid_string`.
So the rules are independent, and a key that states `key_ops: ["sign"]` — or
`["verify","verify"]` — is never a key of a set this package verifies with. -/
theorem readJwkMembers_usable {v : JsonValue} {k : Jwk}
    (h : readJwkMembers v = .usable k) :
    readJwkCandidate v = .usable k ∧
      (v.keyOpsAllowVerify = true ∧ v.keyOpsDuplicate? = none) := by
  unfold readJwkMembers at h
  obtain ⟨h1, hko, hdup⟩ := requireKeyOps_eq_usable h
  exact ⟨requireUseString_eq_usable (requireKidString_eq_usable h1), hko, hdup⟩

/-- **RFC 7517 §4.5: a key in a set this package parses states `kid` as a
string when it states one at all** — never read as an unnamed key. -/
theorem parseJwk_usable_kid_string {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    ∀ j, v.lookup "kid" = some j → ∃ s, j = .str s := by
  have hm := parseJwk_usable_members h
  unfold readJwkMembers at hm
  exact requireKidString_use_string (requireKeyOps_eq_usable hm).1

/-- **RFC 7517 §4.2: a key in a set this package parses states `use` as a
string when it states one at all** — never read as no restriction, so a key
whose `use` says nothing is not pressed into service verifying. -/
theorem parseJwk_usable_use_string {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    ∀ u, v.lookup "use" = some u → ∃ s, u = .str s := by
  have hm := parseJwk_usable_members h
  unfold readJwkMembers at hm
  exact requireUseString_use_string (requireKidString_eq_usable (requireKeyOps_eq_usable hm).1)

/-- **RFC 7517 §4.3: a key in a set this package parses states `key_ops`
only with `verify`, and with each value once.** -/
theorem parseJwk_usable_keyOps {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    v.keyOpsAllowVerify = true :=
  (readJwkMembers_usable (parseJwk_usable_members h)).2.1

/-- **RFC 7517 §4.3: a key in a set this package parses names no operation
value twice in `key_ops`** — "Duplicate key operation values MUST NOT be
present in the array". At the set: `jwksOfKeys_keys_keyOpsDistinct`. -/
theorem parseJwk_usable_keyOpsDistinct {v : JsonValue} {k : Jwk}
    (h : parseJwk v = .usable k) : v.keyOpsDuplicate? = none :=
  (readJwkMembers_usable (parseJwk_usable_members h)).2.2

/-- **RFC 7517 §4.3: a key in a set this package parses has no contradiction
between `use` and `key_ops`** — the candidate rules refuse the key before it
is returned, so acceptance *is* the relation's holding. -/
theorem parseJwk_usable_useKeyOps {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    v.useKeyOpsMismatch = none := by
  have hc := (readJwkMembers_usable (parseJwk_usable_members h)).1
  unfold readJwkCandidate at hc
  cases hm : v.useKeyOpsMismatch with
  | none => rfl
  | some p =>
    obtain ⟨u, op⟩ := p
    rw [hm] at hc
    cases hc

/-- **RFC 7517 §4: every key `parseJwk` uses names each member once.** -/
theorem parseJwk_usable_distinct {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    v.names.Nodup := by
  unfold parseJwk at h
  cases hd : v.duplicateName? with
  | some n => simp [hd] at h
  | none => exact (duplicateName?_eq_none_iff v).mp hd

/-- …and a key whose names repeat is dropped **and reported**, naming the
repeated member: RFC 7517 §4's "reject", per key (§5), loud. -/
theorem parseJwk_duplicate {v : JsonValue} {n : String} (h : v.duplicateName? = some n) :
    ∃ kid, parseJwk v = .refused { kid, reason := .duplicateMember n } := by
  unfold parseJwk
  rw [h]
  exact ⟨_, rfl⟩

/-- **A usable key's `use` and `alg` members, if present, are `sig` and the
key's own algorithm** (RFC 7517 §4.2, §4.4). So a JWK's `alg` can only narrow:
no member moves a key to an algorithm its type is not bound to. -/
theorem parseJwk_usable_offers {v : JsonValue} {k : Jwk} (h : parseJwk v = .usable k) :
    (v.strMember "use").all (· == "sig") = true ∧ (v.strMember "alg").all (· == k.alg.wire) = true := by
  replace h := (readJwkMembers_usable (parseJwk_usable_members h)).1
  unfold readJwkCandidate at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hu
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
        split at h
        · split at h
          · cases h
          · rename_i ha
            simp only [Bool.not_eq_true', Bool.not_eq_false] at ha
            split at h
            · cases h; exact ⟨hu, ha⟩
            · cases h
        · split at h
          · split at h
            · cases h
            · rename_i ha
              simp only [Bool.not_eq_true', Bool.not_eq_false] at ha
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h; exact ⟨hu, ha⟩
                  · cases h
          · cases h

/-- **A usable ES256 key came from `kty: EC`, `crv: P-256`, and the EC
reader** (RFC 7518 §6.2.1: "The following members MUST be present for all
Elliptic Curve public keys"). With `readEcPoint_ok`: every member read, every
coordinate the full 32 octets. -/
theorem parseJwk_usable_es256 {v : JsonValue} {k : Jwk} {pk : Crypto.Es256.PublicKey}
    (h : parseJwk v = .usable k) (hk : k.key = .es256 pk) :
    v.strMember "kty" = some "EC" ∧ v.strMember "crv" = some "P-256" ∧ readEcPoint v = .ok pk := by
  replace h := (readJwkMembers_usable (parseJwk_usable_members h)).1
  unfold readJwkCandidate at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i kty hkty
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h; cases hk
            · cases h
        · rename_i hrsa
          split at h
          · rename_i hec
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i crv hcrv
                split at h
                · cases h
                · rename_i hp
                  split at h
                  · rename_i key hr
                    cases h
                    cases hk
                    have hkty' : kty = "EC" := by simpa using hec
                    have hcrv' : crv = "P-256" := by simpa using hp
                    subst hkty' hcrv'
                    exact ⟨hkty, hcrv, hr⟩
                  · cases h
          · cases h

/-- **A usable RS256 key came from `kty: RSA` and the RSA reader** (RFC 7518
§6.3.1: `n` and `e` "MUST be present for RSA public keys"). -/
theorem parseJwk_usable_rs256 {v : JsonValue} {k : Jwk} {pk : Crypto.Rs256.PublicKey}
    (h : parseJwk v = .usable k) (hk : k.key = .rs256 pk) :
    v.strMember "kty" = some "RSA" ∧ readRsaKey v = .ok pk := by
  replace h := (readJwkMembers_usable (parseJwk_usable_members h)).1
  unfold readJwkCandidate at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i kty hkty
      split at h
      · cases h
      · split at h
        · rename_i hrsa
          split at h
          · cases h
          · split at h
            · rename_i key hr
              cases h
              cases hk
              have : kty = "RSA" := by simpa using hrsa
              subst this
              exact ⟨hkty, hr⟩
            · cases h
        · split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h; cases hk
                  · cases h
          · cases h

/-! ### The set: a defective key is dropped and reported, the rest stands -/

/-- Every usable key of the array is in the accepted set. -/
theorem jwksOfKeys_keeps_usable {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {v : JsonValue} {k : Jwk}
    (hv : v ∈ items) (hk : parseJwk v = .usable k) : k ∈ s.keys := by
  unfold jwksOfKeys at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      exact List.mem_filterMap.mpr ⟨parseJwk v, List.mem_map_of_mem hv, by simp [hk, JwkReading.usable?]⟩

/-- The converse: every key of an accepted set came from an item of the array
— so whatever `parseJwk` required of that item holds of the key. -/
theorem jwksOfKeys_keeps_from {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {k : Jwk} (hk : k ∈ s.keys) :
    ∃ v ∈ items, parseJwk v = .usable k := by
  unfold jwksOfKeys at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      obtain ⟨r, hr, hrk⟩ := List.mem_filterMap.mp hk
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      cases hp : parseJwk v with
      | usable k' => exact ⟨v, hv, by simpa [hp, JwkReading.usable?] using hrk⟩
      | ignored => simp [hp, JwkReading.usable?] at hrk
      | refused q => simp [hp, JwkReading.usable?] at hrk

/-- **RFC 7517 §4.3, at the set**: every key of a JWK Set `parseJwks` accepts
came from an item whose `key_ops` permits verifying — so a set whose only
keys say `key_ops: ["sign"]` verifies nothing. -/
theorem jwksOfKeys_keys_keyOps {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {k : Jwk} (hk : k ∈ s.keys) :
    ∃ v ∈ items, parseJwk v = .usable k ∧ v.keyOpsAllowVerify = true := by
  obtain ⟨v, hv, hp⟩ := jwksOfKeys_keeps_from h hk
  exact ⟨v, hv, hp, parseJwk_usable_keyOps hp⟩

/-- **RFC 7517 §4.3, at the set**: every key of a JWK Set `parseJwks` accepts
came from an item whose `key_ops` names each value once — "Duplicate key
operation values MUST NOT be present in the array". So no key of a set this
package verifies with states a repeated operation value, and its `key_ops` can
be read as a set. -/
theorem jwksOfKeys_keys_keyOpsDistinct {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {k : Jwk} (hk : k ∈ s.keys) :
    ∃ v ∈ items, parseJwk v = .usable k ∧ v.keyOpsDuplicate? = none := by
  obtain ⟨v, hv, hp⟩ := jwksOfKeys_keeps_from h hk
  exact ⟨v, hv, hp, parseJwk_usable_keyOpsDistinct hp⟩

/-- **RFC 7517 §4.3, at the set**: every key of a JWK Set `parseJwks` accepts
came from an item whose `use` and `key_ops` do not contradict each other. -/
theorem jwksOfKeys_keys_useKeyOps {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {k : Jwk} (hk : k ∈ s.keys) :
    ∃ v ∈ items, parseJwk v = .usable k ∧ v.useKeyOpsMismatch = none := by
  obtain ⟨v, hv, hp⟩ := jwksOfKeys_keeps_from h hk
  exact ⟨v, hv, hp, parseJwk_usable_useKeyOps hp⟩

/-- **RFC 7517 §4.5, at the set**: every key of a JWK Set `parseJwks` accepts
came from an item whose `kid`, when it states one, is a string — never a
number, `null`, an array or an object read as "no `kid`". -/
theorem jwksOfKeys_keys_kid_string {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {k : Jwk} (hk : k ∈ s.keys) :
    ∃ v ∈ items, parseJwk v = .usable k ∧
      ∀ j, v.lookup "kid" = some j → ∃ str, j = .str str := by
  obtain ⟨v, hv, hp⟩ := jwksOfKeys_keeps_from h hk
  exact ⟨v, hv, hp, parseJwk_usable_kid_string hp⟩

/-- **RFC 7517 §4.2, at the set**: every key of a JWK Set `parseJwks` accepts
came from an item whose `use`, when it states one, is a string — never read as
no restriction, so no key a publisher may have meant for `enc` is used to
verify. -/
theorem jwksOfKeys_keys_use_string {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {k : Jwk} (hk : k ∈ s.keys) :
    ∃ v ∈ items, parseJwk v = .usable k ∧
      ∀ u, v.lookup "use" = some u → ∃ str, u = .str str := by
  obtain ⟨v, hv, hp⟩ := jwksOfKeys_keeps_from h hk
  exact ⟨v, hv, hp, parseJwk_usable_use_string hp⟩

/-- Every refused candidate is **reported** in the accepted set — the
"ignore must not mean silent" half of the decision. -/
theorem jwksOfKeys_reports_refused {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) {v : JsonValue} {r : RefusedJwk}
    (hv : v ∈ items) (hr : parseJwk v = .refused r) : r ∈ s.refused := by
  unfold jwksOfKeys at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      exact List.mem_filterMap.mpr ⟨parseJwk v, List.mem_map_of_mem hv, by simp [hr, JwkReading.refused?]⟩

/-- **A refused key does not sink the set.** If the array carries no private
material and *some* key is usable, the set is accepted — whatever else, short
keys included, sits beside it. With `jwksOfKeys_keeps_usable` and
`jwksOfKeys_reports_refused`: RFC 7517 §5's per-key "SHOULD ignore", loud. -/
theorem jwksOfKeys_ok_of_usable {items : List JsonValue}
    (hp : ∀ v ∈ items, v.hasPrivateMember = false) {v : JsonValue} {k : Jwk}
    (hv : v ∈ items) (hk : parseJwk v = .usable k) : ∃ s, jwksOfKeys items = .ok s := by
  unfold jwksOfKeys
  have hf : items.find? JsonValue.hasPrivateMember = none :=
    List.find?_eq_none.mpr fun x hx => by simp [hp x hx]
  have hne : (items.map parseJwk).filterMap JwkReading.usable? ≠ [] :=
    List.ne_nil_of_mem (a := k) (List.mem_filterMap.mpr ⟨parseJwk v, List.mem_map_of_mem hv, by simp [hk, JwkReading.usable?]⟩)
  simp only [hf]
  split
  · rename_i he; exact absurd (List.isEmpty_iff.mp he) hne
  · exact ⟨_, rfl⟩

/-! ### The `Spec`: the parser's property has a counter — the old parser

`Jwk.modulus_floor` holds of every key because the type says so, which is
exactly the kind of statement that can be true and say nothing. The `Spec`
names the mistake: the parser as it was until 2026-11-07, which checked only
that `n` and `e` were non-empty. -/

/-- A JWK reader, observed at the `(n, e)` of each key it accepts. -/
abbrev JwkReader := JsonValue → Option (ByteArray × ByteArray)

/-- **The property: a reader accepts only RS256-fit keys** (RFC 7518 §3.3,
RFC 8017 §3.1). -/
@[expose] def AdmitsOnlyFitKeys (read : JwkReader) : Prop :=
  ∀ v n e, read v = some (n, e) → Crypto.Rs256.Fit n e

/-- The real one: `parseJwk`, at its usable RSA keys. -/
def readJwk : JwkReader := fun v =>
  ((parseJwk v).usable?.bind fun k => k.key.rsa?).map fun pk => (pk.n, pk.e)

/-- The plausible wrong one: `parseJwk` before 2026-11-07, verbatim but for the
shape of its result — every filter the same, and the only key check
"non-empty". -/
def sizeBlindReadJwk : JwkReader := fun v => do
  let kty ← v.lookup "kty" >>= JsonValue.asString?
  if kty != "RSA" then none else
  match v.lookup "use" >>= JsonValue.asString? with
  | some u => if u != "sig" then none else pure ()
  | none => pure ()
  match v.lookup "alg" >>= JsonValue.asString? with
  | some a => if a != "RS256" then none else pure ()
  | none => pure ()
  let nStr ← v.lookup "n" >>= JsonValue.asString?
  let eStr ← v.lookup "e" >>= JsonValue.asString?
  let n ← Rfc4648.decode .base64urlUnpadded nStr
  let e ← Rfc4648.decode .base64urlUnpadded eStr
  if n.isEmpty || e.isEmpty then none else
  pure (n, e)

/-- A 17-bit RSA JWK (`n = e = 65537`): the witness. The old suite used exactly
this key as its "usable" fixture. Real 1024- and 2047-bit keys, generated by
OpenSSL, are the test suite's. -/
def shortJwk : JsonValue :=
  .obj [("kty", .str "RSA"), ("n", .str (Rfc4648.encodeString .base64urlUnpadded ⟨#[1, 0, 1]⟩)),
    ("e", .str (Rfc4648.encodeString .base64urlUnpadded ⟨#[1, 0, 1]⟩))]

/-- The size-blind parser accepts it: `n = e = 65537`. -/
theorem sizeBlindReadJwk_shortJwk :
    sizeBlindReadJwk shortJwk = some (⟨#[1, 0, 1]⟩, ⟨#[1, 0, 1]⟩) := by
  simp [sizeBlindReadJwk, shortJwk, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?,
    Rfc4648.decode_encodeString, bind, Option.bind, pure]
  rfl

/-- **The key-floor Spec.** `readJwk` admits only fit keys; the size-blind
parser admits `shortJwk`, whose modulus is 65537 — far below `2²⁰⁴⁷`. -/
def jwkFloorSpec : Formality.Spec JwkReader where
  prop := AdmitsOnlyFitKeys
  impl := readJwk
  satisfies := by
    intro v n e h
    simp only [readJwk, Option.map_eq_some_iff] at h
    obtain ⟨pk, -, hk⟩ := h
    cases hk
    exact pk.fit
  counter := sizeBlindReadJwk
  rejects := by
    intro h
    have hf := (h shortJwk _ _ sizeBlindReadJwk_shortJwk).modulusBits
    have h17 : Crypto.BigEndian.ofBytes [1, 0, 1] = 65537 := by
      simp [Crypto.BigEndian.ofBytes_cons]
    rw [h17] at hf
    have hle : (2 : Nat) ^ 17 ≤ 2 ^ (Crypto.Rs256.minModulusBits - 1) :=
      Nat.pow_le_pow_right (by decide) (by decide)
    exact absurd (Nat.lt_of_lt_of_le (by decide : (65537 : Nat) < 2 ^ 17) hle) (Nat.not_lt.mpr hf)

/-!
## A published JWK Set carries no private key material

Two halves, as in `Jose.Rfc7517`: what we **publish** (made unrepresentable,
then pinned), and what we **accept** (a received set with private members is
refused whole).
-/

/-- The names we publish and the names RFC 7518 §7.5 registers as Private are
disjoint — for **every** `kty`, not only `RSA`, so a future `PublicJwk` for
another key type inherits nothing it would have to re-prove. -/
theorem publicMemberNames_not_private (a : Alg) (kty : String) :
    ∀ n ∈ publicMemberNames a, n ∉ privateMemberNames kty := by
  unfold privateMemberNames
  cases a <;> split <;> decide

/-- A published key's member names are its algorithm's constant list,
whatever the key. -/
theorem PublicJwk.member_names (k : PublicJwk) :
    k.members.map Prod.fst = publicMemberNames k.key.alg := by
  obtain ⟨_, key⟩ := k
  cases key <;> rfl

/-- **No member of a published key is named twice** (RFC 7517 §4: "The member
names within a JWK MUST be unique") — for either key type: strict in what we
produce, so our own reader's duplicate check never fires on our keys. -/
theorem publicMemberNames_nodup (a : Alg) : (publicMemberNames a).Nodup := by
  cases a <;> decide

/-- One published key carries no private member, for any `kty`. -/
theorem PublicJwk.no_private_member (k : PublicJwk) (kty : String) :
    ∀ m ∈ k.members, m.1 ∉ privateMemberNames kty := by
  intro m hm
  have : m.1 ∈ publicMemberNames k.key.alg := by
    rw [← PublicJwk.member_names k]; exact List.mem_map_of_mem hm
  exact publicMemberNames_not_private _ kty _ this

/-- **No published JWK Set carries a private member**, for any set and any
`kty`. Quantified over the whole type, so it is the statement "the type cannot
hold one" made checkable: a `PublishedJwks` field or a `members` entry added
later that emits `d` stops the build here. -/
theorem PublishedJwks.no_private_member (s : PublishedJwks) (kty : String) :
    ∀ ms ∈ s.wire, ∀ m ∈ ms, m.1 ∉ privateMemberNames kty := by
  intro ms hms m hm
  simp only [PublishedJwks.wire, List.mem_map] at hms
  obtain ⟨k, _, rfl⟩ := hms
  exact PublicJwk.no_private_member k kty m hm

private theorem filter_kid_length_le_one {α : Type} (f : α → String) (a : String) :
    ∀ l : List α, (l.map f).Nodup → (l.filter fun x => f x == a).length ≤ 1
  | [], _ => by simp
  | x :: rest, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    by_cases hx : f x = a
    · have hnil : (rest.filter fun y => f y == a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have := h.1 y hy
        simp only [beq_iff_eq]
        exact fun e => this (e.trans hx.symm)
      simp [hx, hnil]
    · have : (f x == a) = false := by simpa using hx
      simp only [List.filter_cons, this]
      exact filter_kid_length_le_one f a rest h.2

/-- **RFC 7517 §4.5, by type: in a set we publish, a `kid` selects at most one
key.** So a verifier of our tokens never has two candidates for one `kid` —
the ambiguity the SHOULD exists to prevent. -/
theorem PublishedJwks.selectKeys_at_most_one (s : PublishedJwks) (kid : String) :
    (selectKeys s.toJwkSet (some kid)).length ≤ 1 := by
  simp only [selectKeys, PublishedJwks.toJwkSet, List.filter_map, List.length_map]
  have h := filter_kid_length_le_one PublicJwk.kid kid s.keys s.kids_distinct
  have e : ((fun key : Jwk => key.kid == some kid) ∘ PublicJwk.toVerifierKey)
      = fun k : PublicJwk => k.kid == kid := by
    funext k; simp [PublicJwk.toVerifierKey]
  rw [e]; exact h

/-- **What we publish passes our own parser's rule.** Producer and consumer
agree: the receiving check (`JsonValue.hasPrivateMember`) and the publishing
type are two statements of one rule, and here they are shown not to disagree. -/
theorem PublicJwk.passes_own_parser (k : PublicJwk) :
    k.toJsonValue.hasPrivateMember = false := by
  obtain ⟨_, key⟩ := k
  cases key <;>
  simp [PublicJwk.toJsonValue, VerificationKey.kty, VerificationKey.publicMembers, PublicJwk.members, JsonValue.hasPrivateMember,
    privateMemberNames, JsonValue.asString?]

/-! ### Receiving: a set with private members is refused -/

/-- A key set `jwksOfKeys` accepts has **no** key with a private member — the
regression the parser had until 2026-10-16, when it read `n`/`e` and ignored
`d`. -/
theorem jwksOfKeys_ok_no_private {items : List JsonValue} {s : JwkSet}
    (h : jwksOfKeys items = .ok s) : ∀ v ∈ items, v.hasPrivateMember = false := by
  intro v hv
  unfold jwksOfKeys at h
  cases hf : items.find? JsonValue.hasPrivateMember with
  | some bad => simp [hf] at h
  | none =>
    have := List.find?_eq_none.mp hf v hv
    simpa using this

/-- And dually: one private member anywhere in the array refuses the set, with
`privateKeyMaterial` rather than a quieter error. -/
theorem jwksOfKeys_rejects_private {items : List JsonValue} {v : JsonValue}
    (hv : v ∈ items) (hp : v.hasPrivateMember = true) :
    ∃ kid, jwksOfKeys items = .error (.privateKeyMaterial kid) := by
  unfold jwksOfKeys
  cases hf : items.find? JsonValue.hasPrivateMember with
  | none => exact absurd hp (by simpa using List.find?_eq_none.mp hf v hv)
  | some bad => exact ⟨bad.lookup "kid" >>= JsonValue.asString?, rfl⟩

/-! ### The set object (RFC 7517 §5): distinct names, `keys`, nothing else read -/

/-- What `jwksOfJson` accepted: distinct names, a `keys` array, and that array
through `jwksOfKeys`. -/
theorem jwksOfJson_ok {v : JsonValue} {s : JwkSet} (h : jwksOfJson v = .ok s) :
    v.names.Nodup ∧ ∃ items, v.lookup "keys" = some (.arr items) ∧ jwksOfKeys items = .ok s := by
  unfold jwksOfJson at h
  cases hd : v.duplicateName? with
  | some n => simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | none =>
    refine ⟨(duplicateName?_eq_none_iff v).mp hd, ?_⟩
    simp only [hd, bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i items hk
      exact ⟨items, hk, h⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **RFC 7517 §5: a JWK Set object naming a member twice is refused**, with
the name. -/
theorem jwksOfJson_duplicate {v : JsonValue} {n : String} (h : v.duplicateName? = some n) :
    jwksOfJson v = .error (.duplicateMember n) := by
  unfold jwksOfJson
  simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- **RFC 7517 §5: members of a JWK Set other than `keys` are ignored.** Two
set objects with distinct names and the same `keys` are read alike, whatever
else either carries. -/
theorem jwksOfJson_congr {v w : JsonValue} (hv : v.names.Nodup) (hw : w.names.Nodup)
    (hk : v.lookup "keys" = w.lookup "keys") : jwksOfJson v = jwksOfJson w := by
  have hdv := (duplicateName?_eq_none_iff v).mpr hv
  have hdw := (duplicateName?_eq_none_iff w).mpr hw
  unfold jwksOfJson
  simp only [hdv, hdw, hk]

/-- `parseJwks` is the JSON reader, then `jwksOfJson` on the object. -/
theorem parseJwks_ok {doc : String} {s : JwkSet} (h : parseJwks doc = .ok s) :
    ∃ json, (Json.parse doc = some json ∧ ∃ f, json = .obj f) ∧ jwksOfJson json = .ok s := by
  unfold parseJwks at h
  split at h
  · rename_i f hf
    simp only [bind, Except.bind] at h
    exact ⟨_, ⟨hf, f, rfl⟩, h⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- **Every JWK Set `parseJwks` accepts names each of its members once**
(RFC 7517 §5). -/
theorem parseJwks_distinct {doc : String} {s : JwkSet} (h : parseJwks doc = .ok s) :
    ∃ json, Json.parse doc = some json ∧ json.names.Nodup := by
  obtain ⟨json, ⟨hp, -⟩, hj⟩ := parseJwks_ok h
  exact ⟨json, hp, (jwksOfJson_ok hj).1⟩

/-- **RFC 7517 §4: members of a JWK this package does not read are ignored.**
Two JWKs with distinct names that agree on `readJwkMemberNames` are read
alike — usable as the same key, ignored, or refused for the same reason. -/
theorem parseJwk_congr {v w : JsonValue} (hv : v.names.Nodup) (hw : w.names.Nodup)
    (h : ∀ n ∈ readJwkMemberNames, v.lookup n = w.lookup n) : parseJwk v = parseJwk w := by
  have hdv := (duplicateName?_eq_none_iff v).mpr hv
  have hdw := (duplicateName?_eq_none_iff w).mpr hw
  have e : ∀ n ∈ readJwkMemberNames, v.strMember n = w.strMember n := fun n hn => by
    simp only [JsonValue.strMember, h n hn]
  have hkty := e "kty" (by decide)
  have huse := e "use" (by decide)
  have halg := e "alg" (by decide)
  have hkid := e "kid" (by decide)
  have hn := e "n" (by decide)
  have he := e "e" (by decide)
  have hcrv := e "crv" (by decide)
  have hx := e "x" (by decide)
  have hy := e "y" (by decide)
  have hko : v.lookup "key_ops" = w.lookup "key_ops" := h "key_ops" (by decide)
  have hrawkid : v.lookup "kid" = w.lookup "kid" := h "kid" (by decide)
  have hrawuse : v.lookup "use" = w.lookup "use" := h "use" (by decide)
  unfold parseJwk readJwkMembers readJwkCandidate JwkReading.requireUseString
    JwkReading.requireKidString
    JwkReading.requireKeyOps JwkReading.requireDistinctKeyOps JwkReading.requireVerifyOp
    JsonValue.keyOpsAllowVerify JsonValue.keyOpsDuplicate? JsonValue.useKeyOpsMismatch
    readRsaKey readEcPoint
  simp only [hdv, hdw, hkty, huse, halg, hkid, hrawkid, hrawuse, hn, he, hcrv, hx, hy, hko]

/-- **RFC 7517 §5's "SHOULD ignore", as the set sees it**: a key `parseJwk`
does not use — another `kty`, a missing or out-of-range member, a repeated
name — and that carries no private member never costs the set anything.
Wherever it sits in the array, a set accepted without it is accepted with it,
with the same usable keys. -/
theorem jwksOfKeys_skip {l₁ l₂ : List JsonValue} {v : JsonValue} {s : JwkSet}
    (hu : (parseJwk v).usable? = none) (hp : v.hasPrivateMember = false)
    (h : jwksOfKeys (l₁ ++ l₂) = .ok s) :
    ∃ s', jwksOfKeys (l₁ ++ v :: l₂) = .ok s' ∧ s'.keys = s.keys := by
  have hnp := jwksOfKeys_ok_no_private h
  unfold jwksOfKeys at h ⊢
  have hf : (l₁ ++ l₂).find? JsonValue.hasPrivateMember = none :=
    List.find?_eq_none.mpr fun x hx => by simp [hnp x hx]
  have hf' : (l₁ ++ v :: l₂).find? JsonValue.hasPrivateMember = none := by
    apply List.find?_eq_none.mpr
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · simp [hnp x (List.mem_append_left _ hx)]
    · simp [hp]
    · simp [hnp x (List.mem_append_right _ hx)]
  have hk : ((l₁ ++ v :: l₂).map parseJwk).filterMap JwkReading.usable?
      = ((l₁ ++ l₂).map parseJwk).filterMap JwkReading.usable? := by
    simp [List.filterMap_append, hu]
  simp only [hf] at h
  simp only [hf', hk]
  split at h
  · cases h
  · rename_i hne
    simp only [hne]
    cases h
    exact ⟨_, rfl, rfl⟩

/-- The same over the document: whatever `parseJwks` accepts had a `keys`
array free of private members. -/
theorem parseJwks_ok_no_private {doc : String} {s : JwkSet}
    (h : parseJwks doc = .ok s) :
    ∃ items, (∃ f, Json.parse doc = some (.obj f) ∧ (JsonValue.obj f).lookup "keys" = some (.arr items))
      ∧ ∀ v ∈ items, v.hasPrivateMember = false := by
  obtain ⟨json, hp, hj⟩ := parseJwks_ok h
  obtain ⟨f, rfl⟩ := hp.2
  obtain ⟨-, items, hk, hs⟩ := jwksOfJson_ok hj
  exact ⟨items, ⟨f, hp.1, hk⟩, jwksOfKeys_ok_no_private hs⟩

/-! ### The `Spec`: the property has a counter it rejects

`PublishedJwks.no_private_member` is true of every published set, which is
exactly the kind of statement that can be true and say nothing. The `Spec`
below makes it name the mistake it rules out.

**The model of a key pair.** In the running stack the private half is
`Crypto.SigningKey`, opaque PEM that no Lean code decomposes — so there is no
Lean value holding `d` to serialize by mistake, and nothing to state a
property over. The mistake is real nonetheless: a key loaded from a private JWK
(RFC 7517 Appendix A.2's shape, and how many servers configure their keys) is
an object holding both halves, and "serialize the key object" publishes both —
the `toJSON(true)` / `export(private=True)` slip that JOSE libraries in other
languages make one flag away. `RsaJwkPair` is that object: the public half as
the type we publish, the private half (RFC 7518 §6.3.2) as a type with **no
serializer in this package**. It is a model for the property, not a type the
stack builds. -/

/-- RFC 7518 §6.3.2's private members of an RSA key (`oth` omitted: two-prime
keys only). No `ToJson`, no `members`, no `toJsonValue`. -/
structure RsaPrivateMembers where
  d : ByteArray
  p : ByteArray
  q : ByteArray
  dp : ByteArray
  dq : ByteArray
  qi : ByteArray

/-- An RSA key pair in JWK vocabulary: two halves, two types. -/
structure RsaJwkPair where
  publicHalf : PublicJwk
  privateHalf : RsaPrivateMembers

/-- An implementation of "publish these key pairs as a JWK Set", observed at
its wire members. -/
abbrev JwksPublisher := List RsaJwkPair → List (List (String × String))

/-- **The property: nothing published carries an RSA private member.** -/
@[expose] def PublishesNoPrivate (publish : JwksPublisher) : Prop :=
  ∀ pairs, ∀ ms ∈ publish pairs, ∀ m ∈ ms, m.1 ∉ privateMemberNames "RSA"

/-- The real one: render each pair's public half — the members
`PublishedJwks.wire` renders for every key of a published set, and so what
`PublishedJwks.toJson` serves. (Not built through a `PublishedJwks`: since
2026-11-10 that type also requires distinct `kid`s, and this property is about
each key's members, whatever the `kid`s.) -/
def publishPublicHalves : JwksPublisher := fun pairs =>
  pairs.map (·.publicHalf.members)

/-- The plausible wrong one: serialize the whole key pair. -/
def publishWholePair : JwksPublisher := fun pairs =>
  pairs.map fun kp => kp.publicHalf.members ++
    [ ("d", Rfc4648.encodeString .base64urlUnpadded kp.privateHalf.d), ("p", Rfc4648.encodeString .base64urlUnpadded kp.privateHalf.p)
    , ("q", Rfc4648.encodeString .base64urlUnpadded kp.privateHalf.q), ("dp", Rfc4648.encodeString .base64urlUnpadded kp.privateHalf.dp)
    , ("dq", Rfc4648.encodeString .base64urlUnpadded kp.privateHalf.dq), ("qi", Rfc4648.encodeString .base64urlUnpadded kp.privateHalf.qi) ]

set_option exponentiation.threshold 2048 in
/-- `n = 2²⁰⁴⁷ + 1` in 256 octets, `e = 65537`: fit, by `BigEndian`'s laws
rather than by evaluating `toBytes`. (The threshold lets the elaborator fold
`256 ^ 256` as one GMP power.) -/
theorem witnessKey_fit :
    Crypto.Rs256.Fit ⟨(Crypto.BigEndian.toBytes 256 (2 ^ 2047 + 1)).toArray⟩ ⟨#[1, 0, 1]⟩ := by -- gitleaks:allow: 2^2047+1 is a public test modulus, not a key
  have hv : Crypto.BigEndian.ofBytes (Crypto.BigEndian.toBytes 256 (2 ^ 2047 + 1)) = 2 ^ 2047 + 1 :=
    (Crypto.BigEndian.ofBytes_toBytes _ _).trans (Nat.mod_eq_of_lt (by decide))
  have hlen := Crypto.BigEndian.length_toBytes 256 (2 ^ 2047 + 1)
  -- Opaque from here on: nothing below may evaluate 256 octets of `toBytes`.
  generalize Crypto.BigEndian.toBytes 256 (2 ^ 2047 + 1) = l at hv hlen ⊢
  have he : Crypto.BigEndian.ofBytes [1, 0, 1] = 65537 := by simp [Crypto.BigEndian.ofBytes_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 ^ (Crypto.Rs256.minModulusBits - 1) ≤ Crypto.BigEndian.ofBytes l.toArray.toList
    rw [show Crypto.Rs256.minModulusBits - 1 = 2047 from rfl, List.toList_toArray, hv]
    exact Nat.le_add_right _ _
  · show Crypto.BigEndian.ofBytes l.toArray.toList % 2 = 1
    rw [List.toList_toArray, hv, Nat.add_mod, Nat.pow_mod]
  · show l.toArray.size ≤ 2048
    rw [List.size_toArray, hlen]; decide
  · show (3 : Nat) ≤ 8; decide
  · show Crypto.BigEndian.ofBytes [1, 0, 1] % 2 = 1; rw [he]
  · show 3 ≤ Crypto.BigEndian.ofBytes [1, 0, 1]; rw [he]; decide

/-- The witness pair's public half: an RS256-fit key (`witnessKey_fit`). -/
def witnessKey : Crypto.Rs256.PublicKey :=
  ⟨⟨(Crypto.BigEndian.toBytes 256 (2 ^ 2047 + 1)).toArray⟩, ⟨#[1, 0, 1]⟩, witnessKey_fit⟩

/-- A key pair with empty private members: the witness the counter leaks `d` on. -/
def witnessPair : RsaJwkPair :=
  { publicHalf := { kid := "w", key := .rs256 witnessKey }
  , privateHalf := { d := .empty, p := .empty, q := .empty, dp := .empty, dq := .empty, qi := .empty } }

/-- **The no-private-members Spec.** `publishPublicHalves` satisfies `PublishesNoPrivate`;
`publishWholePair` does not, witnessed by `witnessPair`, whose published
members contain `"d"`. -/
def publishedJwksSpec : Formality.Spec JwksPublisher where
  prop := PublishesNoPrivate
  impl := publishPublicHalves
  satisfies := fun pairs ms hms m hm => by
    simp only [publishPublicHalves, List.mem_map] at hms
    obtain ⟨kp, -, rfl⟩ := hms
    exact PublicJwk.no_private_member kp.publicHalf "RSA" m hm
  counter := publishWholePair
  rejects := by
    intro h
    have hd : ("d", Rfc4648.encodeString .base64urlUnpadded ByteArray.empty) ∈
        witnessPair.publicHalf.members ++
          [ ("d", Rfc4648.encodeString .base64urlUnpadded witnessPair.privateHalf.d)
          , ("p", Rfc4648.encodeString .base64urlUnpadded witnessPair.privateHalf.p)
          , ("q", Rfc4648.encodeString .base64urlUnpadded witnessPair.privateHalf.q)
          , ("dp", Rfc4648.encodeString .base64urlUnpadded witnessPair.privateHalf.dp)
          , ("dq", Rfc4648.encodeString .base64urlUnpadded witnessPair.privateHalf.dq)
          , ("qi", Rfc4648.encodeString .base64urlUnpadded witnessPair.privateHalf.qi) ] := by
      simp [witnessPair]
    exact h [witnessPair] _ (List.mem_singleton_self _) _ hd (by decide)

/-! ### The `Spec`: an EC reader that skips the point check

`Jwk.onCurve` holds of every key because the type says so. The `Spec` names
the mistake the type rules out: a reader that checks `crv`, decodes `x` and
`y`, checks their length — everything RFC 7518 §6.2.1 spells out — and never
asks whether `(x, y)` is on the curve. Verifying under such a "key" is the
invalid-curve attack's precondition; JOSE libraries have shipped exactly this
reader. -/

/-- An EC JWK reader, observed at the coordinates of each key it accepts. -/
abbrev EcJwkReader := JsonValue → Option (Nat × Nat)

/-- **The property: a reader accepts only points of P-256.** -/
@[expose] def AdmitsOnlyCurvePoints (read : EcJwkReader) : Prop :=
  ∀ v x y, read v = some (x, y) → Crypto.P256.OnCurve x y

/-- The real one: `parseJwk`, at its usable EC keys. -/
def readEcJwk : EcJwkReader := fun v =>
  ((parseJwk v).usable?.bind fun k => k.key.ec?).map fun pk => (pk.x.val, pk.y.val)

/-- The plausible wrong one: every RFC 7518 §6.2.1 member rule, no point check. -/
def pointBlindReadEcJwk : EcJwkReader := fun v => do
  let kty ← v.lookup "kty" >>= JsonValue.asString?
  if kty != "EC" then none else
  let crv ← v.lookup "crv" >>= JsonValue.asString?
  if crv != "P-256" then none else
  let xStr ← v.lookup "x" >>= JsonValue.asString?
  let yStr ← v.lookup "y" >>= JsonValue.asString?
  let x ← Rfc4648.decode .base64urlUnpadded xStr >>= p256Coord?
  let y ← Rfc4648.decode .base64urlUnpadded yStr >>= p256Coord?
  pure (x.val, y.val)

/-- The 32-octet zero coordinate. -/
def zeroCoordBytes : ByteArray := ⟨Array.replicate 32 0⟩

/-- `(0, 0)` as a P-256 JWK: well-formed in every member, and not a point
(`Crypto.P256.not_onCurve_zero`). -/
def offCurveJwk : JsonValue :=
  .obj [("kty", .str "EC"), ("crv", .str "P-256"),
    ("x", .str (Rfc4648.encodeString .base64urlUnpadded zeroCoordBytes)),
    ("y", .str (Rfc4648.encodeString .base64urlUnpadded zeroCoordBytes))]

theorem p256Coord?_zero :
    p256Coord? zeroCoordBytes = some ⟨List.replicate 32 0, List.length_replicate⟩ := by
  unfold p256Coord?
  rw [Crypto.P256.Coord.ofBytes?_eq_some_iff_toList]
  simp [zeroCoordBytes]

/-- The point-blind reader accepts it, at `(0, 0)`. -/
theorem pointBlindReadEcJwk_offCurve : pointBlindReadEcJwk offCurveJwk = some (0, 0) := by
  simp [pointBlindReadEcJwk, offCurveJwk, JsonValue.lookup, JsonValue.lookup.go,
    JsonValue.asString?, Rfc4648.decode_encodeString, bind, Option.bind, pure, p256Coord?_zero,
    Crypto.P256.Coord.val_eq, Crypto.BigEndian.ofBytes_cons]

/-- **The EC key's Spec.** `readEcJwk` admits only points of P-256; the
point-blind reader admits `(0, 0)`, which is not one. -/
def ecPointSpec : Formality.Spec EcJwkReader where
  prop := AdmitsOnlyCurvePoints
  impl := readEcJwk
  satisfies := by
    intro v x y h
    simp only [readEcJwk, Option.map_eq_some_iff] at h
    obtain ⟨pk, -, hk⟩ := h
    cases hk
    exact pk.onCurve
  counter := pointBlindReadEcJwk
  rejects := fun h => Crypto.P256.not_onCurve_zero (h _ _ _ pointBlindReadEcJwk_offCurve)

/-! ## The algorithm binding's `Spec`: the counter trusts the header

`checkSignature_key_bound` says every acceptance was by a key bound to the
header's algorithm. The `Spec` makes that property name the verifier it rules
out: one that reads the header's `alg` and hands **the key's public octets** to
whichever primitive it names — HS256 included. That is the shape of
CVE-2015-9235 (node-jsonwebtoken) and its siblings in other languages, and it
is refuted by the attack itself: the attacker MACs the signing input with the
public key, which is public, and the header-trusting verifier accepts. -/

/-- A JWS verifier, observed at its verdict. -/
abbrev JwsDecider := UnverifiedJwt → List Jwk → Bool

/-- **The property (RFC 8725 §3.1): every acceptance is by a key bound to the
header's algorithm, verifying with that algorithm.** -/
@[expose] def KeyBound (d : JwsDecider) : Prop :=
  ∀ jwt keys, d jwt keys = true →
    ∃ k ∈ keys, k.alg.wire = jwt.header.alg ∧ k.key.verify jwt.signingInput jwt.signature = true

/-- The real one. -/
noncomputable def boundDecider : JwsDecider := fun jwt keys => (verifyWithKeys jwt keys).toBool

/-- What a header-trusting library calls "the key": its public octets — the
RSA modulus, or the uncompressed EC point `04 ‖ x ‖ y`. -/
def publicOctets : VerificationKey → ByteArray
  | .rs256 k => k.n
  | .es256 k => ⟨(4 :: k.x.1 ++ k.y.1).toArray⟩

/-- The plausible wrong one: **dispatch on the header**. Each branch is what a
library with a verifier per algorithm does with "the key" it was given. -/
noncomputable def headerTrustingDecider : JwsDecider := fun jwt keys => keys.any fun k =>
  if jwt.header.alg = "HS256" then
    Crypto.Prim.hmacSha256Spec (publicOctets k.key) jwt.signingInput == jwt.signature
  else if jwt.header.alg = "RS256" then
    match k.key with
    | .rs256 pk => Crypto.Rs256.verifySpec pk jwt.signingInput jwt.signature
    | .es256 _ => false
  else if jwt.header.alg = "ES256" then
    match k.key with
    | .es256 _ => k.key.verify jwt.signingInput jwt.signature
    | .rs256 _ => false
  else false

/-- An RS256 key, fit (`witnessKey_fit`), in a key set. -/
def witnessRsaJwk : Jwk := { kid := none, key := .rs256 witnessKey }

/-- **The forgery**: header `HS256`, signature the HMAC of the signing input
under the RSA key's public modulus. Anyone can compute it. -/
def hs256Forgery : UnverifiedJwt :=
  { header := { alg := "HS256", kid := none, typ := none, raw := .obj [] }
  , payloadJson := .obj []
  , signingInput := .empty
  , signature := Crypto.Prim.hmacSha256Spec witnessKey.n .empty }

theorem byteArray_beq_self (a : ByteArray) : (a == a) = true := by
  show ByteArray.beq a a = true; unfold ByteArray.beq; simp

/-- The header-trusting verifier accepts the forgery. -/
theorem headerTrustingDecider_accepts_forgery :
    headerTrustingDecider hs256Forgery [witnessRsaJwk] = true := by
  simp only [headerTrustingDecider, List.any_cons, List.any_nil, Bool.or_false, hs256Forgery,
    witnessRsaJwk, publicOctets, ite_true]
  exact byteArray_beq_self _

/-- **RFC 8725 §3.1's Spec.** `boundDecider` is `KeyBound`
(`verifyWithKeys_key_bound`); the header-trusting verifier is not — it
accepts `hs256Forgery` under an RSA key, and no key in the set is bound to
`HS256`. -/
noncomputable def algBindingSpec : Formality.Spec JwsDecider where
  prop := KeyBound
  impl := boundDecider
  satisfies := by
    intro jwt keys h
    apply verifyWithKeys_key_bound
    unfold boundDecider at h
    cases hv : verifyWithKeys jwt keys with
    | error e => rw [hv] at h; cases h
    | ok u => rfl
  counter := headerTrustingDecider
  rejects := by
    intro h
    obtain ⟨k, hk, hw, -⟩ := h _ _ headerTrustingDecider_accepts_forgery
    simp only [List.mem_singleton] at hk
    subst hk
    exact absurd hw (by decide)

/-- **What we publish is what we verify with.** A published key's `alg`
member is the algorithm the verifier binds the same key to. -/
theorem PublicJwk.toVerifierKey_alg (k : PublicJwk) :
    k.members.lookup "alg" = some k.toVerifierKey.alg.wire := by
  obtain ⟨_, key⟩ := k
  cases key <;> rfl

/-! ## RFC 7518 §2 and §6.3.1.2: the integers we publish are minimal

`PublicJwk.members` writes `n` and `e` as `base64urlUInt` of the key's octets,
which is the base64url of the *minimal* octets of the value. So what is
published is minimal for every key — whatever octets the key was built from,
and without relying on OpenSSL's `BN_bn2bin` having produced minimal ones.

The plausible wrong version is the classic one: a writer that serialises the
integer in two's complement (Java's `BigInteger.toByteArray`, an ASN.1 DER
`INTEGER`) and so keeps a zero sign octet before every value whose top bit is
set — which is every RSA modulus written in whole octets of its bit length.
`base64urlUIntSpec` refutes it on a 2048-bit key. -/

/-- The octets a published member decodes to, read as Base64urlUInt. -/
def uintMember (ms : List (String × String)) (name : String) : Option (List UInt8) :=
  (ms.lookup name >>= Rfc4648.decode .base64urlUnpadded).map (·.data.toList)

/-- **RFC 7518 §2, of a JWK writer**: for every RSA key, its `n` and `e`
members decode to the key's modulus and exponent in the minimum number of
octets. -/
@[expose] def PublishesMinimalUInts (render : PublicJwk → List (String × String)) : Prop :=
  ∀ (kid : String) (r : Crypto.Rs256.PublicKey),
    (∃ l, uintMember (render ⟨kid, .rs256 r⟩) "n" = some l ∧ Crypto.BigEndian.IsMinimal l ∧
      Crypto.BigEndian.ofBytes l = Crypto.BigEndian.ofBytes r.n.data.toList) ∧
    (∃ l, uintMember (render ⟨kid, .rs256 r⟩) "e" = some l ∧ Crypto.BigEndian.IsMinimal l ∧
      Crypto.BigEndian.ofBytes l = Crypto.BigEndian.ofBytes r.e.data.toList)

/-- **What we publish is minimal** (RFC 7518 §2, §6.3.1.1, §6.3.1.2), for every
RSA key. -/
theorem PublicJwk.uint_members_minimal : PublishesMinimalUInts PublicJwk.members := by
  intro kid r
  refine ⟨⟨Crypto.BigEndian.minimize r.n.data.toList, ?_, Crypto.BigEndian.minimize_isMinimal _,
      Crypto.BigEndian.ofBytes_minimize _⟩,
    ⟨Crypto.BigEndian.minimize r.e.data.toList, ?_, Crypto.BigEndian.minimize_isMinimal _,
      Crypto.BigEndian.ofBytes_minimize _⟩⟩ <;>
  simp [uintMember, PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty,
    List.lookup, decode_base64urlUInt]

/-- **RFC 7518 §6.3.1.2: an exponent of 65537 is published as `AQAB`** — for
every key with that exponent, however its octets were written. The example
`base64urlUInt_65537` is this theorem's one instance; the exponents a key can
have at all are odd and at least 3 (`Crypto.Rs256.Fit.exponentMin`, the floor
of 2026-11-07), so `e = 1` is not publishable. -/
theorem PublicJwk.e_aqab (kid : String) (r : Crypto.Rs256.PublicKey)
    (h : Crypto.BigEndian.ofBytes r.e.data.toList = 65537) :
    (PublicJwk.mk kid (.rs256 r)).members.lookup "e" = some "AQAB" := by
  have he : base64urlUInt r.e = "AQAB" := by
    rw [base64urlUInt_congr (b := ⟨#[1, 0, 1]⟩) (by rw [h]; simp [Crypto.BigEndian.ofBytes_cons])]
    exact base64urlUInt_65537
  simp [PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty, List.lookup, he]

/-- **What we publish, our reader reads back as exactly the key we verify
with**: the canonical key, octet for octet (`PublicJwk.toVerifierKey`). -/
theorem PublicJwk.reads_back (kid : String) (r : Crypto.Rs256.PublicKey) :
    readRsaKey (PublicJwk.mk kid (.rs256 r)).toJsonValue = .ok r.canonical := by
  simp [readRsaKey, PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
    VerificationKey.kty, JsonValue.strMember,
    JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?, decode_base64urlUInt]
  rw [← Crypto.Rs256.PublicKey.canonical_n, ← Crypto.Rs256.PublicKey.canonical_e,
    Crypto.Rs256.PublicKey.ofBytes_self]
  rfl

/-- **RFC 7518 §6.2.1, read back**: what we publish for a P-256 key, our EC
reader (`readEcPoint`: 32-octet coordinates, on the curve) returns as exactly
that key. -/
theorem PublicJwk.reads_back_ec (kid : String) (p : Crypto.Es256.PublicKey) :
    readEcPoint (PublicJwk.mk kid (.es256 p)).toJsonValue = .ok p := by
  simp [readEcPoint, PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
    VerificationKey.kty, JsonValue.strMember, JsonValue.lookup, JsonValue.lookup.go,
    JsonValue.asString?, decode_base64urlCoord, p256Coord?_bytes,
    Crypto.Es256.PublicKey.ofPoint?_self, bind, pure, Except.pure]

/-- **…and as the verifier key itself**: our own JWK reader, given the
published key, yields exactly `toVerifierKey` — the same `kid`, the same
algorithm binding, the same octets — for RSA and P-256 keys alike. So the
document served and the key set trusted (`PublishedJwks.toJwkSet`) are one
fact, not two that agree by value. -/
theorem PublicJwk.reads_back_verifier (k : PublicJwk) :
    readJwkMembers k.toJsonValue = .usable k.toVerifierKey := by
  obtain ⟨kid, key⟩ := k
  cases key with
  | rs256 r =>
    have h := PublicJwk.reads_back kid r
    simp only [PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
      VerificationKey.kty, VerificationKey.alg, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, Alg.wire] at h
    simp [readJwkMembers, readJwkCandidate, JwkReading.requireUseString,
      JwkReading.requireKidString,
      JwkReading.requireKeyOps, JwkReading.requireDistinctKeyOps, JwkReading.requireVerifyOp,
      JsonValue.keyOpsAllowVerify, JsonValue.keyOpsDuplicate?, JsonValue.useKeyOpsMismatch,
      PublicJwk.toJsonValue, PublicJwk.members, PublicJwk.toVerifierKey,
      VerificationKey.publicMembers, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.canonical,
      JsonValue.strMember, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?, Alg.wire]
    rw [h]
  | es256 p =>
    have h := PublicJwk.reads_back_ec kid p
    simp only [PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
      VerificationKey.kty, VerificationKey.alg, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, Alg.wire] at h
    simp [readJwkMembers, readJwkCandidate, JwkReading.requireUseString,
      JwkReading.requireKidString,
      JwkReading.requireKeyOps, JwkReading.requireDistinctKeyOps, JwkReading.requireVerifyOp,
      JsonValue.keyOpsAllowVerify, JsonValue.keyOpsDuplicate?, JsonValue.useKeyOpsMismatch,
      PublicJwk.toJsonValue, PublicJwk.members, PublicJwk.toVerifierKey,
      VerificationKey.publicMembers, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.canonical,
      JsonValue.strMember, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?, Alg.wire]
    rw [h]

/-- The names of a published key's JSON value are its algorithm's list. -/
theorem PublicJwk.names_toJsonValue (k : PublicJwk) :
    k.toJsonValue.names = publicMemberNames k.key.alg := by
  rw [← PublicJwk.member_names k]
  simp [PublicJwk.toJsonValue, Rfc8259.JsonValue.names_obj, Function.comp_def]

/-- **The whole JWK reader** — duplicate check (RFC 7517 §4) included — reads
every key we publish back as the verifier key: `parseJwk`, not only its
member rules. -/
theorem PublicJwk.parseJwk_reads_back (k : PublicJwk) :
    parseJwk k.toJsonValue = .usable k.toVerifierKey := by
  have hd : k.toJsonValue.duplicateName? = none := by
    rw [duplicateName?_eq_none_iff, PublicJwk.names_toJsonValue]
    exact publicMemberNames_nodup _
  simp only [parseJwk, hd]
  exact PublicJwk.reads_back_verifier k

/-- **The whole published set reads back as the set we verify with**: our
JWK Set rule (`jwksOfKeys` — private-member refusal, per-key reading,
reporting) over the keys we publish returns exactly `toJwkSet`, nothing
refused — for any mix of RS256 and ES256 keys. -/
theorem PublishedJwks.jwksOfKeys_reads_back (s : PublishedJwks) (h : s.keys ≠ []) :
    jwksOfKeys (s.keys.map PublicJwk.toJsonValue) = .ok s.toJwkSet := by
  have hp : (s.keys.map PublicJwk.toJsonValue).find? JsonValue.hasPrivateMember = none := by
    rw [List.find?_eq_none]
    intro v hv
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
    simp [PublicJwk.passes_own_parser]
  have hr : (s.keys.map PublicJwk.toJsonValue).map parseJwk
      = s.keys.map fun k => JwkReading.usable k.toVerifierKey := by
    simp [Function.comp_def, PublicJwk.parseJwk_reads_back]
  have hne : (s.keys.map PublicJwk.toVerifierKey).isEmpty = false := by
    cases hk : s.keys with
    | nil => exact absurd hk h
    | cons _ _ => rfl
  unfold jwksOfKeys
  rw [hp]
  simp [hr, List.filterMap_map, Function.comp_def, JwkReading.usable?, JwkReading.refused?,
    PublishedJwks.toJwkSet, hne]

/-! ### The document we serve, printed and read back

`jwksOfKeys_reads_back` is about the keys as values. What a client fetches is
text: `PublishedJwks.toJson`, printed. Since 2026-11-11 the document is the
stack's one JSON value, so formality-rfc8259's round trip
(`Rfc8259.JsonValue.round_trip`: within the depth bound a value prints,
and its text parses back to it) carries the value-level statement to the
bytes, with no run-time check left: **the text we serve is read by our own
`parseJwks` as exactly the key set we verify with.** Until then the document
was a `Lean.Json`, and this held only as josetest's run-time comparison. -/

open Rfc8259.JsonValue (depth depthItems depthMembers) in
private theorem depthMembers_strs :
    ∀ ms : List (String × String),
      depthMembers (ms.map fun (p : String × String) => (p.1, (JsonValue.str p.2 : JsonValue))) ≤ 1
  | [] => Nat.zero_le _
  | _ :: ms => by
    simp only [List.map_cons, depthMembers, depth]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, depthMembers_strs ms⟩

open Rfc8259.JsonValue (depth depthItems depthMembers) in
private theorem depthItems_keys :
    ∀ ks : List PublicJwk, depthItems (ks.map PublicJwk.toJsonValue) ≤ 2
  | [] => Nat.zero_le _
  | k :: ks => by
    simp only [List.map_cons, depthItems]
    refine Nat.max_le.mpr ⟨?_, depthItems_keys ks⟩
    simp only [PublicJwk.toJsonValue, depth]
    have := depthMembers_strs k.members
    omega

/-- The JWK Set document nests four deep (object, array, object, string), far
inside the printer's and the parser's bound (512). -/
theorem PublishedJwks.depth_toJson (s : PublishedJwks) :
    Rfc8259.JsonValue.depth s.toJson ≤ 4 := by
  simp only [PublishedJwks.toJson, Rfc8259.JsonValue.depth,
    Rfc8259.JsonValue.depthMembers]
  have := depthItems_keys s.keys
  omega

/-- **The JWK Set text we serve is read back by our own reader as exactly the
key set we verify with** (RFC 7517 §5): for every non-empty published set,
the document prints, and `parseJwks` of the printed text is `toJwkSet`. What
is published and what is trusted are one fact at the level of bytes, not only
of values (`jwksOfKeys_reads_back`). -/
theorem PublishedJwks.served_reads_back (s : PublishedJwks) (h : s.keys ≠ []) :
    ∃ text, Rfc8259.JsonValue.print s.toJson = some text ∧
      parseJwks text = .ok s.toJwkSet := by
  obtain ⟨text, hp, hr⟩ := Rfc8259.JsonValue.round_trip
    (Nat.le_trans (PublishedJwks.depth_toJson s) (by decide))
  refine ⟨text, hp, ?_⟩
  have hj : Json.parse text = some s.toJson := by rw [Json.parse_eq, hr]; rfl
  have hk := PublishedJwks.jwksOfKeys_reads_back s h
  simp only [parseJwks, hj, PublishedJwks.toJson, jwksOfJson,
    Rfc8259.JsonValue.duplicateName?_eq, Rfc8259.JsonValue.names_obj, List.map_cons, List.map_nil,
    Parse.firstRepeated_cons, Parse.firstRepeated_nil, List.contains_nil, Bool.false_eq_true,
    ite_false, pure_bind]
  exact hk

/-! ### The counter: a two's-complement writer -/

/-- **The classic wrong encoder**: the integer's two's-complement big-endian
octets — the minimal unsigned octets, with a zero *sign* octet prepended when
the top bit is set, as Java's `BigInteger.toByteArray` and an ASN.1 DER
`INTEGER` write it. Right for DER; wrong for Base64urlUInt, which is
unsigned. -/
def twosComplementBytes (b : ByteArray) : ByteArray :=
  match Crypto.BigEndian.minimize b.data.toList with
  | h :: t => if 0x80 ≤ h then ⟨(0 :: h :: t).toArray⟩ else ⟨(h :: t).toArray⟩
  | [] => ⟨#[]⟩

/-- `PublicJwk.members` with an RSA key's `n` and `e` written by
`twosComplementBytes` (a P-256 key as `members` writes it). -/
def twosComplementMembers (k : PublicJwk) : List (String × String) :=
  match k.key with
  | .rs256 r =>
    [ ("kty", "RSA"), ("use", "sig"), ("alg", Alg.rs256.wire)
    , ("kid", k.kid)
    , ("n", Rfc4648.encodeString .base64urlUnpadded (twosComplementBytes r.n))
    , ("e", Rfc4648.encodeString .base64urlUnpadded (twosComplementBytes r.e)) ]
  | .es256 _ => k.members

/-- What the two's-complement writer's `n` decodes to. -/
theorem uintMember_twosComplement_n (kid : String) (r : Crypto.Rs256.PublicKey) :
    uintMember (twosComplementMembers ⟨kid, .rs256 r⟩) "n" = some (twosComplementBytes r.n).data.toList := by
  simp [uintMember, twosComplementMembers, List.lookup, Rfc4648.decode_encodeString]

/-- The witness: `witnessKey` (`2²⁰⁴⁷ + 1`, the smallest odd 2048-bit modulus,
with `e = 65537`) as a published key. Its modulus's first octet is `0x80`, so
a two's-complement writer emits 257 octets for it. -/
def witnessPublicJwk : PublicJwk := { kid := "w", key := .rs256 witnessKey }

/-- The two's-complement writer's `n` for the witness is not minimal: a sign
octet, then `0x80`. -/
theorem twosComplement_witness_not_minimal :
    ¬ Crypto.BigEndian.IsMinimal (twosComplementBytes witnessKey.n).data.toList := by
  -- `2²⁰⁴⁷ + 1`'s 256 octets begin `0x80`: already minimal, so `minimize`
  -- keeps them (`minimize_eq_iff`, cited — its body is formality-crypto's).
  have hm : Crypto.BigEndian.minimize witnessKey.n.data.toList = witnessKey.n.data.toList :=
    Crypto.BigEndian.minimize_eq_iff.mpr ⟨by kernel_decide, rfl⟩
  unfold twosComplementBytes
  rw [hm]
  kernel_decide

/-- …so whatever the writer's `n` member decodes to is not minimal. -/
theorem twosComplement_witness_rejected (l : List UInt8)
    (hl : uintMember (twosComplementMembers witnessPublicJwk) "n" = some l) :
    ¬ Crypto.BigEndian.IsMinimal l := by
  rw [witnessPublicJwk, uintMember_twosComplement_n, Option.some.injEq] at hl
  rw [← hl]
  exact twosComplement_witness_not_minimal

/-! ## RFC 7517 §4.3: a key that states `key_ops` without `verify` (J-N3, 2026-11-19)

The differential farm found the shape: a JWK with `key_ops: ["sign"]` still
verified. RFC 7517 §4.3: `key_ops` "identifies the operation(s) for which the
key is intended to be used"; RFC 9053 §2.1 says it outright for COSE — "If the
"key_ops" field is present, it MUST include "verify" when verifying an ECDSA
signature" — and formality-cose already takes that as a refusal
(`Cose.UseError.keyOpsWithoutVerify`). A key the publisher marked for signing
is a key for some other operation: it is dropped from the set and reported
(`JwkRefusal.keyOpsWithoutVerify`), never pressed into service verifying.

The counter is `parseJwk` with §4.3 unread — the reader until 2026-11-19 — and
the witness is a *published* key of ours with a `key_ops` member naming only
`sign`: it is a candidate by every other rule (fit RSA, `use: sig`,
`alg: RS256`), so only the new rule keeps it out. -/

/-- A JWK reader, observed at the key it accepts. -/
abbrev JwkKeyReader := JsonValue → Option Jwk

/-- **The property (RFC 7517 §4.3)**: every key a reader accepts states
`key_ops` only with `verify` (or not at all). -/
@[expose] def AdmitsOnlyKeyOpsKeys (r : JwkKeyReader) : Prop :=
  ∀ v k, r v = some k → v.keyOpsAllowVerify = true

/-- The real one: `parseJwk`. -/
def parsedJwk : JwkKeyReader := fun v => (parseJwk v).usable?

/-- The plausible wrong one: `parseJwk` with RFC 7517 §4.3 unread — its
candidate rules alone, as it was until 2026-11-19. -/
def keyOpsBlindParseJwk (v : JsonValue) : JwkReading :=
  match v.duplicateName? with
  | some n =>
    .refused { kid := if n == "kid" then none else v.strMember "kid", reason := .duplicateMember n }
  | none => readJwkCandidate v

/-- **The witness: our own published key with `key_ops: ["sign"]`** — a key
that is a candidate by `kty`, `use` and `alg`, and whose own publisher said it
is for signing. -/
def keyOpsSignJwk (k : PublicJwk) : JsonValue :=
  .obj (("key_ops", .arr [.str "sign"]) ::
    k.members.map fun p => (p.1, JsonValue.str p.2))

/-- **A `key_ops` member that agrees with the key's `use` changes nothing about
the candidate rules** (RFC 7517 §4.3: a consistent pair, or one of the two
members absent, says what `use` already said). The two mismatch hypotheses are
`useKeyOpsMismatch` being `none` on each side — on the left the prepended
member is what states it, on the right `fields` is a JWK read before this
member existed. -/
theorem readJwkCandidate_cons_keyOps {fields : List (String × JsonValue)} {ops : JsonValue}
    (hfields : (JsonValue.obj fields).useKeyOpsMismatch = none)
    (h : (JsonValue.obj (("key_ops", ops) :: fields)).useKeyOpsMismatch = none) :
    readJwkCandidate (.obj (("key_ops", ops) :: fields)) = readJwkCandidate (.obj fields) := by
  simp [readJwkCandidate, hfields, h, readRsaKey, readEcPoint, JsonValue.strMember,
    JsonValue.lookup, JsonValue.lookup.go]

/-- **The `key_ops` gate keeps a key exactly when both of RFC 7517 §4.3's
rules pass** — the converse of `requireKeyOps_usable`, and the equation a
reader built from the gates is computed with. -/
theorem requireKeyOps_usable_of {v : JsonValue} {k : Jwk}
    (hd : v.keyOpsDuplicate? = none) (h : v.keyOpsAllowVerify = true) :
    JwkReading.requireKeyOps v (.usable k) = .usable k := by
  simp [JwkReading.requireKeyOps, JwkReading.requireDistinctKeyOps,
    JwkReading.requireVerifyOp, hd, h]

/-- **The two halves of the JWK reader agree when neither adds a rule**: a key
whose `key_ops` names each value once and permits verifying, whose `use` is a
string or absent and whose `kid` is a string or absent, is `readJwkCandidate`'s
answer unchanged — §4.2's, §4.5's and §4.3's gates leave it be. -/
theorem readJwkCandidate_eq_readJwkMembers {v : JsonValue}
    (h : v.keyOpsAllowVerify = true)
    (hdup : v.keyOpsDuplicate? = none)
    (hk : ∀ j, v.lookup "kid" = some j → ∃ s, j = .str s)
    (hu : ∀ u, v.lookup "use" = some u → ∃ s, u = .str s) :
    readJwkCandidate v = readJwkMembers v := by
  unfold readJwkMembers
  cases hc : readJwkCandidate v with
  | usable k =>
    rw [requireUseString_usable hu, requireKidString_usable hk, requireKeyOps_usable_of hdup h]
  | ignored => rfl
  | refused r => rfl

/-- A key we publish carries no `key_ops` member (RFC 7517 §4.3's use is
OPTIONAL, and `use: sig` is the statement we make), so §4.3's rule permits it
to verify. -/
theorem PublicJwk.keyOpsAllowVerify_toJsonValue (k : PublicJwk) :
    k.toJsonValue.keyOpsAllowVerify = true := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [JsonValue.keyOpsAllowVerify, JsonValue.lookup, JsonValue.lookup.go,
      PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
      VerificationKey.kty, VerificationKey.alg, Alg.wire]

/-- A published key carries no `key_ops` member, so no operation value appears
twice: what we serve passes RFC 7517 §4.3's duplicate rule too. -/
theorem PublicJwk.keyOpsDuplicate_toJsonValue (k : PublicJwk) :
    k.toJsonValue.keyOpsDuplicate? = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [JsonValue.keyOpsDuplicate?, JsonValue.lookup, JsonValue.lookup.go,
      PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.publicMembers,
      VerificationKey.kty, VerificationKey.alg, Alg.wire]

/-- A key we publish carries no `key_ops` member either, so §4.3's consistency
relation has nothing to contradict: `use: sig` is the only statement of purpose
we make. -/
theorem PublicJwk.useKeyOpsMismatch_toJsonValue (k : PublicJwk) :
    k.toJsonValue.useKeyOpsMismatch = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [JsonValue.useKeyOpsMismatch, JsonValue.strMember, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, PublicJwk.toJsonValue, PublicJwk.members,
      VerificationKey.publicMembers, VerificationKey.kty, VerificationKey.alg, Alg.wire]

/-- **The `kid` we publish is a string** (RFC 7517 §4.5): `PublicJwk.kid` is a
`String`, so what we serve passes the rule our reader enforces. -/
theorem PublicJwk.kid_toJsonValue (k : PublicJwk) :
    ∀ j, k.toJsonValue.lookup "kid" = some j → ∃ s, j = .str s := by
  obtain ⟨kid, key⟩ := k
  intro j hj
  exact ⟨kid, by
    cases key <;>
      simpa [PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.kty, VerificationKey.alg,
        Alg.wire, JsonValue.lookup, JsonValue.lookup.go] using hj.symm⟩

/-- **The `use` we publish is a string** (RFC 7517 §4.2): `PublicJwk.members`
writes `use: sig` for every key, so what we serve passes the rule our reader
enforces. -/
theorem PublicJwk.use_toJsonValue (k : PublicJwk) :
    ∀ u, k.toJsonValue.lookup "use" = some u → ∃ s, u = .str s := by
  obtain ⟨kid, key⟩ := k
  intro u hu
  exact ⟨"sig", by
    cases key <;>
      simpa [PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.kty, VerificationKey.alg,
        Alg.wire, JsonValue.lookup, JsonValue.lookup.go] using hu.symm⟩

/-- The witness's own names: `key_ops` once, then the published members' — so
RFC 7517 §4's distinctness rule holds of it (the witness is a key a set could
legitimately carry). -/
theorem keyOpsSignJwk_duplicateName (k : PublicJwk) :
    (keyOpsSignJwk k).duplicateName? = none := by
  rw [Rfc8259.JsonValue.duplicateName?_eq]
  have hnames : (keyOpsSignJwk k).names = "key_ops" :: publicMemberNames k.key.alg := by
    have hm : k.members.map Prod.fst = publicMemberNames k.key.alg := PublicJwk.member_names k
    simp only [keyOpsSignJwk, Rfc8259.JsonValue.names_obj, List.map_cons, List.map_map,
      Function.comp_def, hm]
  rw [hnames]
  cases h : k.key.alg <;>
    simp [publicMemberNames, Parse.firstRepeated_cons]

/-- `key_ops: ["sign"]` against our published `use: sig` **agrees** (RFC 7517
§4.3: both name the signature use), so it is not the consistency rule that
refuses this key — it is `keyOpsAllowVerify`. -/
theorem keyOpsSignJwk_mismatch (k : PublicJwk) : (keyOpsSignJwk k).useKeyOpsMismatch = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [keyOpsSignJwk, JsonValue.useKeyOpsMismatch, JsonValue.strMember, JsonValue.lookup,
      JsonValue.lookup.go, JsonValue.asString?, JsonValue.asStringArray?, keyOpUse,
      PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty,
      VerificationKey.alg, Alg.wire]

/-- **The reader that does not read `key_ops` accepts the signing-only key**:
it is a candidate (the extra member at the front changes nothing) and it is
what we publish. -/
theorem keyOpsBlindParseJwk_sign (k : PublicJwk) :
    keyOpsBlindParseJwk (keyOpsSignJwk k) = .usable k.toVerifierKey := by
  unfold keyOpsBlindParseJwk
  rw [keyOpsSignJwk_duplicateName]
  dsimp only
  simp only [keyOpsSignJwk]
  rw [readJwkCandidate_cons_keyOps (PublicJwk.useKeyOpsMismatch_toJsonValue k)
    (keyOpsSignJwk_mismatch k)]
  rw [show JsonValue.obj (k.members.map fun p => (p.1, JsonValue.str p.2)) = k.toJsonValue
    from rfl]
  rw [readJwkCandidate_eq_readJwkMembers (PublicJwk.keyOpsAllowVerify_toJsonValue k)
    (PublicJwk.keyOpsDuplicate_toJsonValue k) (PublicJwk.kid_toJsonValue k)
    (PublicJwk.use_toJsonValue k)]
  exact PublicJwk.reads_back_verifier k

/-- **J-N3's Spec** (RFC 7517 §4.3; RFC 9053 §2.1 for COSE). `parseJwk` accepts
only keys whose `key_ops` permits verifying; the reader that does not read
`key_ops` accepts a key stating `["sign"]`. -/
def keyOpsSpec : Formality.Spec JwkKeyReader where
  prop := AdmitsOnlyKeyOpsKeys
  impl := parsedJwk
  satisfies := by
    intro v k h
    simp only [parsedJwk] at h
    cases hp : parseJwk v with
    | usable k' =>
      simp only [hp, JwkReading.usable?, Option.some.injEq] at h
      cases h
      exact parseJwk_usable_keyOps hp
    | ignored => simp [hp, JwkReading.usable?] at h
    | refused r => simp [hp, JwkReading.usable?] at h
  counter := fun v => (keyOpsBlindParseJwk v).usable?
  rejects := by
    intro h
    have hacc : (fun v => (keyOpsBlindParseJwk v).usable?) (keyOpsSignJwk witnessPublicJwk)
        = some witnessPublicJwk.toVerifierKey := by
      dsimp only
      rw [keyOpsBlindParseJwk_sign]
      rfl
    have := h _ _ hacc
    simp [keyOpsSignJwk, JsonValue.keyOpsAllowVerify, keyOpVerify, JsonValue.asStringArray?,
      JsonValue.lookup, JsonValue.lookup.go] at this

/-! ## RFC 7517 §4.3's other half: `use` and `key_ops` must agree (2026-11-22)

J-N3 made the reader honour `key_ops` when *it* states what the key may do.
RFC 7517 §4.3 has a second sentence about the pair: "The "use" and "key_ops"
JWK members SHOULD NOT be used together; however, if both are used, the
information they convey MUST be consistent." A key stating `use: sig` beside
`key_ops: ["verify","encrypt"]` was accepted before 2026-11-22 — it names
`verify`, so J-N3's rule let it through, and the contradiction was dropped.
It is now refused (`JwkRefusal.useKeyOpsInconsistent`), whatever the key
claims to be: the two members are the key's own statement of purpose, and when
they disagree there is no saying which purpose it serves.

The relation is `keyOpUse` (which `use` each operation belongs to) plus
`JsonValue.useKeyOpsMismatch` (the first operation that contradicts the
stated `use`); the reader branches on the second, so acceptance *is*
consistency here, not a theorem about a parallel check.

The counter is that reader with this one comparison removed — every other
rule as it now stands (§4.5's `kid`, §4.3's `verify`, duplicates) — and the
witness is **a key we publish ourselves** with `key_ops: ["verify","encrypt"]`
prepended: it is a candidate by every other rule, and its own `use: sig`
contradicts the `encrypt`. -/

/-- **The property (RFC 7517 §4.3)**: every key a reader accepts states no
`use`/`key_ops` contradiction. -/
@[expose] def AdmitsConsistentUseKeyOps (r : JwkKeyReader) : Prop :=
  ∀ v k, r v = some k → v.useKeyOpsMismatch = none

/-- The candidate rules of `readJwkCandidate` **without §4.3's consistency
comparison** — the reader until 2026-11-22. -/
def readJwkCandidateNoUseOps (v : JsonValue) : JwkReading :=
  let kid := v.strMember "kid"
  let refuse (r : JwkRefusal) : JwkReading := .refused { kid, reason := r }
  let offers (name want : String) : Bool := (v.strMember name).all (· == want)
  match v.strMember "kty" with
  | none => .ignored
  | some kty =>
    if !offers "use" "sig" then .ignored
    else if kty == "RSA" then
      if !offers "alg" Alg.rs256.wire then .ignored
      else match readRsaKey v with
        | .ok key => .usable { kid, key := .rs256 key }
        | .error r => refuse r
    else if kty == "EC" then
      if !offers "alg" Alg.es256.wire then .ignored
      else match v.strMember "crv" with
        | none => refuse (.missingMember "crv")
        | some crv =>
          if crv != "P-256" then .ignored
          else match readEcPoint v with
            | .ok key => .usable { kid, key := .es256 key }
            | .error r => refuse r
    else .ignored

/-- The plausible wrong one: the whole reader with §4.3's consistency
comparison unread — its other rules as they are now. -/
def useKeyOpsBlindParseJwk (v : JsonValue) : JwkReading :=
  match v.duplicateName? with
  | some n =>
    .refused { kid := if n == "kid" then none else v.strMember "kid", reason := .duplicateMember n }
  | none => (((readJwkCandidateNoUseOps v).requireUseString v).requireKidString v).requireKeyOps v

/-- The old candidate rules are today's when the pair agrees (there is nothing
to refuse). -/
theorem readJwkCandidateNoUseOps_eq {v : JsonValue} (h : v.useKeyOpsMismatch = none) :
    readJwkCandidateNoUseOps v = readJwkCandidate v := by
  unfold readJwkCandidateNoUseOps readJwkCandidate
  rw [h]
  rfl

/-- The old candidate rules do not read `key_ops` at all, so a `key_ops` member
at the front changes nothing (RFC 7517 §4: a member not understood is
ignored). -/
theorem readJwkCandidateNoUseOps_cons_keyOps (fields : List (String × JsonValue))
    (ops : JsonValue) :
    readJwkCandidateNoUseOps (.obj (("key_ops", ops) :: fields))
      = readJwkCandidateNoUseOps (.obj fields) := by
  simp [readJwkCandidateNoUseOps, readRsaKey, readEcPoint, JsonValue.strMember,
    JsonValue.lookup, JsonValue.lookup.go]

/-- **The witness: a key we publish with `key_ops: ["verify","encrypt"]`** —
`use: sig` says signature, `encrypt` says encryption (RFC 7517 §4.2/§4.3):
the pair contradicts itself, and `verify` is present, so J-N3's rule alone
would accept it. -/
def useKeyOpsMixedJwk (k : PublicJwk) : JsonValue :=
  .obj (("key_ops", .arr [.str keyOpVerify, .str "encrypt"]) ::
    k.members.map fun p => (p.1, JsonValue.str p.2))

/-- The witness's pair: `sig` beside `encrypt`, the first contradicting
operation found. -/
theorem useKeyOpsMixedJwk_mismatch (k : PublicJwk) :
    (useKeyOpsMixedJwk k).useKeyOpsMismatch = some ("sig", "encrypt") := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [useKeyOpsMixedJwk, JsonValue.useKeyOpsMismatch, JsonValue.strMember, JsonValue.lookup,
      JsonValue.lookup.go, JsonValue.asString?, JsonValue.asStringArray?, keyOpUse, keyOpVerify,
      PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty,
      VerificationKey.alg, Alg.wire]

/-- The witness's own names: `key_ops` once, then the published members' —
RFC 7517 §4's distinctness rule holds of it. -/
theorem useKeyOpsMixedJwk_duplicateName (k : PublicJwk) :
    (useKeyOpsMixedJwk k).duplicateName? = none := by
  rw [Rfc8259.JsonValue.duplicateName?_eq]
  have hnames : (useKeyOpsMixedJwk k).names = "key_ops" :: publicMemberNames k.key.alg := by
    have hm : k.members.map Prod.fst = publicMemberNames k.key.alg := PublicJwk.member_names k
    simp only [useKeyOpsMixedJwk, Rfc8259.JsonValue.names_obj, List.map_cons, List.map_map,
      Function.comp_def, hm]
  rw [hnames]
  cases h : k.key.alg <;>
    simp [publicMemberNames, Parse.firstRepeated_cons]

/-- `key_ops: ["verify","encrypt"]` permits verifying, so the counter's second
gate lets the witness through. -/
theorem useKeyOpsMixedJwk_allowVerify (k : PublicJwk) :
    (useKeyOpsMixedJwk k).keyOpsAllowVerify = true := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [useKeyOpsMixedJwk, JsonValue.keyOpsAllowVerify, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, JsonValue.asStringArray?, keyOpVerify, PublicJwk.members,
      VerificationKey.publicMembers, VerificationKey.kty, VerificationKey.alg, Alg.wire]

/-- The old candidate rules on the §4.3 witness are their answer on the key
we publish, which is the same key without the `key_ops` member. -/
theorem readJwkCandidateNoUseOps_useKeyOpsMixed (k : PublicJwk) :
    readJwkCandidateNoUseOps (useKeyOpsMixedJwk k) = readJwkCandidateNoUseOps k.toJsonValue := by
  unfold useKeyOpsMixedJwk
  rw [readJwkCandidateNoUseOps_cons_keyOps (k.members.map fun p => (p.1, JsonValue.str p.2))
    (.arr [.str keyOpVerify, .str "encrypt"])]
  rfl

/-- The witness's `kid` is the published key's, a string (§4.5). -/
theorem useKeyOpsMixedJwk_kid_string (k : PublicJwk) :
    ∀ j, (useKeyOpsMixedJwk k).lookup "kid" = some j → ∃ s, j = .str s := by
  obtain ⟨kid, key⟩ := k
  intro j hj
  exact ⟨kid, by
    cases key <;>
      simpa [useKeyOpsMixedJwk, JsonValue.lookup, JsonValue.lookup.go, PublicJwk.members,
        VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers,
        Alg.wire] using hj.symm⟩

/-- The witness's `use` is the published `sig`, a string (§4.2). -/
theorem useKeyOpsMixedJwk_use_string (k : PublicJwk) :
    ∀ u, (useKeyOpsMixedJwk k).lookup "use" = some u → ∃ s, u = .str s := by
  obtain ⟨kid, key⟩ := k
  intro u hu
  exact ⟨"sig", by
    cases key <;>
      simpa [useKeyOpsMixedJwk, JsonValue.lookup, JsonValue.lookup.go, PublicJwk.members,
        VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers,
        Alg.wire] using hu.symm⟩

/-- The witness names each operation value once (`verify`, `encrypt`), so
§4.3's duplicate rule leaves it alone. -/
theorem useKeyOpsMixedJwk_keyOpsDuplicate (k : PublicJwk) :
    (useKeyOpsMixedJwk k).keyOpsDuplicate? = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [useKeyOpsMixedJwk, JsonValue.keyOpsDuplicate?, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, JsonValue.asStringArray?, keyOpVerify, Parse.firstRepeated_cons,
      PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty,
      VerificationKey.alg, Alg.wire]

/-- **The counter accepts the witness**: with §4.3's comparison removed, the
key is a candidate (the extra member at the front changes nothing) and it is
what we publish. -/
theorem useKeyOpsBlindParseJwk_mixed (k : PublicJwk) :
    useKeyOpsBlindParseJwk (useKeyOpsMixedJwk k) = .usable k.toVerifierKey := by
  unfold useKeyOpsBlindParseJwk
  rw [useKeyOpsMixedJwk_duplicateName]
  dsimp only
  rw [readJwkCandidateNoUseOps_useKeyOpsMixed]
  rw [readJwkCandidateNoUseOps_eq (PublicJwk.useKeyOpsMismatch_toJsonValue k)]
  rw [readJwkCandidate_eq_readJwkMembers (PublicJwk.keyOpsAllowVerify_toJsonValue k)
    (PublicJwk.keyOpsDuplicate_toJsonValue k) (PublicJwk.kid_toJsonValue k)
    (PublicJwk.use_toJsonValue k)]
  rw [PublicJwk.reads_back_verifier k]
  simp only [requireUseString_usable (useKeyOpsMixedJwk_use_string k),
    requireKidString_usable (useKeyOpsMixedJwk_kid_string k),
    requireKeyOps_usable_of (useKeyOpsMixedJwk_keyOpsDuplicate k)
      (useKeyOpsMixedJwk_allowVerify k)]

/-- **The §4.3 consistency Spec.** `parseJwk` accepts only keys whose `use` and
`key_ops` agree; the reader with the comparison removed accepts a key we
publish ourselves carrying `key_ops: ["verify","encrypt"]`. -/
def useKeyOpsSpec : Formality.Spec JwkKeyReader where
  prop := AdmitsConsistentUseKeyOps
  impl := parsedJwk
  satisfies := by
    intro v k h
    simp only [parsedJwk] at h
    cases hp : parseJwk v with
    | usable k' =>
      simp only [hp, JwkReading.usable?, Option.some.injEq] at h
      cases h
      exact parseJwk_usable_useKeyOps hp
    | ignored => simp [hp, JwkReading.usable?] at h
    | refused r => simp [hp, JwkReading.usable?] at h
  counter := fun v => (useKeyOpsBlindParseJwk v).usable?
  rejects := by
    intro h
    have hacc : (fun v => (useKeyOpsBlindParseJwk v).usable?) (useKeyOpsMixedJwk witnessPublicJwk)
        = some witnessPublicJwk.toVerifierKey := by
      dsimp only
      rw [useKeyOpsBlindParseJwk_mixed]
      rfl
    have := h _ _ hacc
    rw [useKeyOpsMixedJwk_mismatch] at this
    cases this

/-! ### RFC 7517 §4.5: a JWK's `kid` is a string (2026-11-22)

The same rule J-N2 applied to a JWS header, at the key: §4.5 says "The "kid"
value is a case-sensitive string", and until 2026-11-22 a `kid` that was a
number, `null`, an array or an object was read as *no* `kid`. The real defect
that shape has is selection: a key the publisher named could never be selected
by the name it gave, and was tried only for tokens that name none — a
malformation dropped in the permissive direction.

Scope, stated: a key this package would use. A key for another purpose
(`use: enc`, another curve) is `ignored` before its `kid` is read for
selection, so a malformed one there is not reported (§5's "SHOULD ignore").
`use`'s own type (§4.2) has its own gate on the same scope, from 2026-11-23
(the next section): `requireKidString` reads a key that `requireUseString`
has already found ours under a stated `use`.

The counter is the reader with §4.5's gate removed — every other rule as it
is now — and the witness is a key we publish with its `kid` a JSON number:
the counter accepts it with `kid := none`, exactly the dropped malformation. -/

/-- **The property (RFC 7517 §4.5)**: every key a reader accepts states its
`kid` as a string when it states one. -/
@[expose] def AdmitsOnlyStringKids (r : JwkKeyReader) : Prop :=
  ∀ v k, r v = some k → ∀ j, v.lookup "kid" = some j → ∃ s, j = .str s

/-- The plausible wrong one: `parseJwk` with §4.5's `kid` gate removed — its
other rules as they are now, `kid` read by the selector
(`strMember`, which turns a non-string into "absent"). -/
def kidBlindParseJwk (v : JsonValue) : JwkReading :=
  match v.duplicateName? with
  | some n =>
    .refused { kid := if n == "kid" then none else v.strMember "kid", reason := .duplicateMember n }
  | none => (((readJwkCandidate v).requireUseString v)).requireKeyOps v

/-- **The witness: a key we publish with `kid` a JSON number** (`42`) — the
published members, which every other rule accepts, with the `kid` member's
value replaced. -/
def numKidJwk (k : PublicJwk) : JsonValue :=
  .obj ([("kty", .str k.key.kty), ("use", .str "sig"), ("alg", .str k.key.alg.wire),
      ("kid", .num ⟨42, 0⟩)] ++
    k.key.publicMembers.map fun p => (p.1, JsonValue.str p.2))

/-- The witness's names are the algorithm's published names: `kid` exactly
once, and no repeat. -/
theorem numKidJwk_names (k : PublicJwk) :
    (numKidJwk k).names = publicMemberNames k.key.alg := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numKidJwk, Rfc8259.JsonValue.names_obj, publicMemberNames, VerificationKey.kty,
      VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

theorem numKidJwk_duplicateName (k : PublicJwk) : (numKidJwk k).duplicateName? = none := by
  rw [Rfc8259.JsonValue.duplicateName?_eq, numKidJwk_names, firstRepeated_eq_none_iff]
  exact publicMemberNames_nodup _

/-- The witness's `kid` is the number. -/
theorem numKidJwk_lookup_kid (k : PublicJwk) :
    (numKidJwk k).lookup "kid" = some (.num ⟨42, 0⟩) := by
  obtain ⟨kid₀, key⟩ := k
  cases key <;>
    simp [numKidJwk, JsonValue.lookup, JsonValue.lookup.go, VerificationKey.kty,
      VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness's pair agrees (no `key_ops` member), so §4.3's rule leaves it
alone and only §4.5 refuses it. -/
theorem numKidJwk_mismatch (k : PublicJwk) : (numKidJwk k).useKeyOpsMismatch = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numKidJwk, JsonValue.useKeyOpsMismatch, JsonValue.strMember, JsonValue.lookup,
      JsonValue.lookup.go, JsonValue.asString?, VerificationKey.kty,
      VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness states no `key_ops`, so §4.3's `verify` rule permits it. -/
theorem numKidJwk_allowVerify (k : PublicJwk) :
    (numKidJwk k).keyOpsAllowVerify = true := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numKidJwk, JsonValue.keyOpsAllowVerify, JsonValue.lookup, JsonValue.lookup.go,
      VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness states no `key_ops`, so §4.3's duplicate rule permits it too. -/
theorem numKidJwk_keyOpsDuplicate (k : PublicJwk) :
    (numKidJwk k).keyOpsDuplicate? = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numKidJwk, JsonValue.keyOpsDuplicate?, JsonValue.lookup, JsonValue.lookup.go,
      VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness's `use` is the published `sig`, a string (§4.2). -/
theorem numKidJwk_use_string (k : PublicJwk) :
    ∀ u, (numKidJwk k).lookup "use" = some u → ∃ s, u = .str s := by
  obtain ⟨kid, key⟩ := k
  intro u hu
  exact ⟨"sig", by
    cases key <;>
      simpa [numKidJwk, JsonValue.lookup, JsonValue.lookup.go, VerificationKey.kty,
        VerificationKey.alg, VerificationKey.publicMembers, Alg.wire] using hu.symm⟩

/-- The witness's key members are the published key's, so the RSA reader reads
them as they were (`kid` is not a member it reads). -/
theorem numKidJwk_readRsaKey (kid : String) (r : Crypto.Rs256.PublicKey) :
    readRsaKey (numKidJwk ⟨kid, .rs256 r⟩) = .ok r.canonical := by
  have h := PublicJwk.reads_back kid r
  simpa [numKidJwk, PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.kty,
    VerificationKey.alg, Alg.wire, VerificationKey.publicMembers, readRsaKey, JsonValue.strMember,
    JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?] using h

/-- …and the P-256 reader likewise. -/
theorem numKidJwk_readEcPoint (kid : String) (p : Crypto.Es256.PublicKey) :
    readEcPoint (numKidJwk ⟨kid, .es256 p⟩) = .ok p := by
  have h := PublicJwk.reads_back_ec kid p
  simpa [numKidJwk, PublicJwk.toJsonValue, PublicJwk.members, VerificationKey.kty,
    VerificationKey.alg, Alg.wire, VerificationKey.publicMembers, readEcPoint, JsonValue.strMember,
    JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?] using h

/-- **The candidate rules accept the witness**, unnamed: its `kid` is not a
string, so `strMember` reads it as absent — the shape §4.5 forbids. -/
theorem numKidJwk_candidate (k : PublicJwk) :
    readJwkCandidate (numKidJwk k) = .usable { kid := none, key := k.key.canonical } := by
  obtain ⟨kid, key⟩ := k
  cases key with
  | rs256 r =>
    simp [readJwkCandidate, numKidJwk, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.publicMembers, Alg.wire, VerificationKey.canonical, JsonValue.strMember,
      JsonValue.useKeyOpsMismatch, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?,
      readRsaKey, decode_base64urlUInt]
    rw [← Crypto.Rs256.PublicKey.canonical_n, ← Crypto.Rs256.PublicKey.canonical_e,
      Crypto.Rs256.PublicKey.ofBytes_self]
    rfl
  | es256 p =>
    simp [readJwkCandidate, numKidJwk, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.publicMembers, Alg.wire, VerificationKey.canonical, JsonValue.strMember,
      JsonValue.useKeyOpsMismatch, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?,
      readEcPoint, decode_base64urlCoord, p256Coord?_bytes,
      Crypto.Es256.PublicKey.ofPoint?_self, bind, pure, Except.pure]

/-- **The counter accepts the witness**, reading its `kid` as absent — the
dropped malformation, with the key otherwise accepted as the one we publish. -/
theorem kidBlindParseJwk_numKid (k : PublicJwk) :
    kidBlindParseJwk (numKidJwk k) = .usable { kid := none, key := k.key.canonical } := by
  unfold kidBlindParseJwk
  rw [numKidJwk_duplicateName]
  dsimp only
  rw [numKidJwk_candidate]
  rw [requireUseString_usable (numKidJwk_use_string k),
    requireKeyOps_usable_of (numKidJwk_keyOpsDuplicate k) (numKidJwk_allowVerify k)]

/-- **The §4.5 Spec.** `parseJwk` accepts only keys whose `kid`, when stated,
is a string; the reader with the gate removed accepts a key we publish with
`kid: 42` and reports it as a key with no `kid`. -/
def jwkKidSpec : Formality.Spec JwkKeyReader where
  prop := AdmitsOnlyStringKids
  impl := parsedJwk
  satisfies := by
    intro v k h
    simp only [parsedJwk] at h
    cases hp : parseJwk v with
    | usable k' =>
      simp only [hp, JwkReading.usable?, Option.some.injEq] at h
      cases h
      exact parseJwk_usable_kid_string hp
    | ignored => simp [hp, JwkReading.usable?] at h
    | refused r => simp [hp, JwkReading.usable?] at h
  counter := fun v => (kidBlindParseJwk v).usable?
  rejects := by
    intro h
    have hacc : (fun v => (kidBlindParseJwk v).usable?) (numKidJwk witnessPublicJwk)
        = some { kid := none, key := witnessPublicJwk.key.canonical } := by
      dsimp only
      rw [kidBlindParseJwk_numKid]
      rfl
    obtain ⟨s, hs⟩ := h _ _ hacc (.num ⟨42, 0⟩) (numKidJwk_lookup_kid witnessPublicJwk)
    cases hs

/-! ### RFC 7517 §4.2: a JWK's `use` is a string (2026-11-23)

The same shape as §4.5's `kid`, one section earlier in the RFC and one gate
earlier in the reader. §4.2: "The "use" value is a case-sensitive string." The
candidate rules read `use` with `strMember` (`lookup >>= asString?`), so a
`use` that was a number, `null`, an array or an object was read as *no* `use` —
and an absent `use` is the widest statement of purpose a key can make
(`offers "use" "sig"` is true). A key whose publisher may have written `enc`
was therefore pressed into service **verifying signatures**.

Scope, stated, and it is the `kid` rule's: a key this package would use. A key
for another purpose (`kty: oct`, another curve, `alg: PS256`) is `.ignored` by
the candidate rules before this gate, so a malformed `use` on it is not
reported (§5's "SHOULD ignore") — and nothing is used to verify, so there is no
attack in the ignored case. A *string* `use` is never the defect: `enc` makes
the key not ours, and any other value is §4.2's "Other values MAY be used".

The counter is the reader with §4.2's gate not applied — every other rule as it
is now — and the witness is a key we publish with its `use` a JSON number: the
counter accepts it as a key with no `use`, exactly the dropped malformation,
while `parseJwk` refuses it (`JwkRefusal.useNotString`). -/

/-- **The property (RFC 7517 §4.2)**: every key a reader accepts states its
`use` as a string when it states one. -/
@[expose] def AdmitsOnlyStringUses (r : JwkKeyReader) : Prop :=
  ∀ v k, r v = some k → ∀ u, v.lookup "use" = some u → ∃ s, u = .str s

/-- The plausible wrong one: `parseJwk` with §4.2's `use` gate not applied —
its other rules as they are now, `use` read by the selector (`strMember`,
which turns a non-string into "absent"). -/
def useBlindParseJwk (v : JsonValue) : JwkReading :=
  match v.duplicateName? with
  | some n =>
    .refused { kid := if n == "kid" then none else v.strMember "kid", reason := .duplicateMember n }
  | none => ((readJwkCandidate v).requireKidString v).requireKeyOps v

/-- **The witness: a key we publish with `use` a JSON number** (`42`) — the
published members, which every other rule accepts, with the `use` member's
value replaced. -/
def numUseJwk (k : PublicJwk) : JsonValue :=
  .obj ([("kty", .str k.key.kty), ("use", .num ⟨42, 0⟩), ("alg", .str k.key.alg.wire),
      ("kid", .str k.kid)] ++
    k.key.publicMembers.map fun p => (p.1, JsonValue.str p.2))

/-- The witness's names are the algorithm's published names: `use` exactly
once, and no repeat. -/
theorem numUseJwk_names (k : PublicJwk) :
    (numUseJwk k).names = publicMemberNames k.key.alg := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numUseJwk, Rfc8259.JsonValue.names_obj, publicMemberNames, VerificationKey.kty,
      VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

theorem numUseJwk_duplicateName (k : PublicJwk) : (numUseJwk k).duplicateName? = none := by
  rw [Rfc8259.JsonValue.duplicateName?_eq, numUseJwk_names, firstRepeated_eq_none_iff]
  exact publicMemberNames_nodup _

/-- The witness's `use` is the number. -/
theorem numUseJwk_lookup_use (k : PublicJwk) :
    (numUseJwk k).lookup "use" = some (.num ⟨42, 0⟩) := by
  obtain ⟨kid₀, key⟩ := k
  cases key <;>
    simp [numUseJwk, JsonValue.lookup, JsonValue.lookup.go, VerificationKey.kty,
      VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness's pair says nothing to compare (no `key_ops` member), so
§4.3's consistency rule leaves it alone and only §4.2 refuses it. -/
theorem numUseJwk_mismatch (k : PublicJwk) : (numUseJwk k).useKeyOpsMismatch = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numUseJwk, JsonValue.useKeyOpsMismatch, JsonValue.strMember, JsonValue.lookup,
      JsonValue.lookup.go, JsonValue.asString?, VerificationKey.kty,
      VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness states no `key_ops`, so §4.3's rules permit it. -/
theorem numUseJwk_allowVerify (k : PublicJwk) :
    (numUseJwk k).keyOpsAllowVerify = true := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numUseJwk, JsonValue.keyOpsAllowVerify, JsonValue.lookup, JsonValue.lookup.go,
      VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness states no `key_ops`, so §4.3's duplicate rule permits it too. -/
theorem numUseJwk_keyOpsDuplicate (k : PublicJwk) :
    (numUseJwk k).keyOpsDuplicate? = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numUseJwk, JsonValue.keyOpsDuplicate?, JsonValue.lookup, JsonValue.lookup.go,
      VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers, Alg.wire]

/-- The witness's `kid` is the published key's, a string (§4.5). -/
theorem numUseJwk_kid_string (k : PublicJwk) :
    ∀ j, (numUseJwk k).lookup "kid" = some j → ∃ s, j = .str s := by
  obtain ⟨kid, key⟩ := k
  intro j hj
  exact ⟨kid, by
    cases key <;>
      simpa [numUseJwk, JsonValue.lookup, JsonValue.lookup.go, VerificationKey.kty,
        VerificationKey.alg, VerificationKey.publicMembers, Alg.wire] using hj.symm⟩

/-- The witness's `kid` member, as the reader reads it (a string, so the
refusal can name the key). -/
theorem numUseJwk_strMember_kid (k : PublicJwk) :
    (numUseJwk k).strMember "kid" = some k.kid := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [numUseJwk, JsonValue.strMember, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.publicMembers, Alg.wire]

/-- **The candidate rules accept the witness**, reading its `use` as absent:
its `use` is not a string, so `strMember` drops it — the shape §4.2 forbids. -/
theorem numUseJwk_candidate (k : PublicJwk) :
    readJwkCandidate (numUseJwk k) = .usable { kid := some k.kid, key := k.key.canonical } := by
  obtain ⟨kid, key⟩ := k
  cases key with
  | rs256 r =>
    simp [readJwkCandidate, numUseJwk, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.publicMembers, Alg.wire, VerificationKey.canonical, JsonValue.strMember,
      JsonValue.useKeyOpsMismatch, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?,
      readRsaKey, decode_base64urlUInt]
    rw [← Crypto.Rs256.PublicKey.canonical_n, ← Crypto.Rs256.PublicKey.canonical_e,
      Crypto.Rs256.PublicKey.ofBytes_self]
    rfl
  | es256 p =>
    simp [readJwkCandidate, numUseJwk, VerificationKey.kty, VerificationKey.alg,
      VerificationKey.publicMembers, Alg.wire, VerificationKey.canonical, JsonValue.strMember,
      JsonValue.useKeyOpsMismatch, JsonValue.lookup, JsonValue.lookup.go, JsonValue.asString?,
      readEcPoint, decode_base64urlCoord, p256Coord?_bytes,
      Crypto.Es256.PublicKey.ofPoint?_self, bind, pure, Except.pure]

/-- **The counter accepts the witness**, reading its `use` as absent — the
dropped malformation, with the key otherwise accepted as the one we publish. -/
theorem useBlindParseJwk_numUse (k : PublicJwk) :
    useBlindParseJwk (numUseJwk k) = .usable { kid := some k.kid, key := k.key.canonical } := by
  unfold useBlindParseJwk
  rw [numUseJwk_duplicateName]
  dsimp only
  rw [numUseJwk_candidate]
  rw [requireKidString_usable (numUseJwk_kid_string k),
    requireKeyOps_usable_of (numUseJwk_keyOpsDuplicate k) (numUseJwk_allowVerify k)]

/-- …and the real reader **refuses** it, naming the key and the rule (RFC 7517
§4.2) rather than reading the malformed `use` as no restriction. -/
theorem parseJwk_numUse (k : PublicJwk) :
    parseJwk (numUseJwk k) = .refused { kid := some k.kid, reason := .useNotString } := by
  unfold parseJwk readJwkMembers
  rw [numUseJwk_duplicateName]
  simp only
  rw [numUseJwk_candidate]
  simp [JwkReading.requireUseString, JwkReading.requireKidString, JwkReading.requireKeyOps,
    JwkReading.requireDistinctKeyOps, JwkReading.requireVerifyOp,
    numUseJwk_lookup_use, numUseJwk_strMember_kid, JsonValue.asString?]

/-- **The §4.2 Spec.** `parseJwk` accepts only keys whose `use`, when stated, is
a string; the reader with the gate not applied accepts a key we publish with
`use: 42` and treats it as a key with no `use` at all. -/
def useStringSpec : Formality.Spec JwkKeyReader where
  prop := AdmitsOnlyStringUses
  impl := parsedJwk
  satisfies := by
    intro v k h
    simp only [parsedJwk] at h
    cases hp : parseJwk v with
    | usable k' =>
      simp only [hp, JwkReading.usable?, Option.some.injEq] at h
      cases h
      exact parseJwk_usable_use_string hp
    | ignored => simp [hp, JwkReading.usable?] at h
    | refused r => simp [hp, JwkReading.usable?] at h
  counter := fun v => (useBlindParseJwk v).usable?
  rejects := by
    intro h
    have hacc : (fun v => (useBlindParseJwk v).usable?) (numUseJwk witnessPublicJwk)
        = some { kid := some witnessPublicJwk.kid, key := witnessPublicJwk.key.canonical } := by
      dsimp only
      rw [useBlindParseJwk_numUse]
      rfl
    obtain ⟨s, hs⟩ := h _ _ hacc (.num ⟨42, 0⟩) (numUseJwk_lookup_use witnessPublicJwk)
    cases hs

/-! ## RFC 7517 §4.3: a repeated `key_ops` value is refused (2026-11-23)

§4.3 has a third sentence about the member, beside "must include `verify`"
(J-N3) and "`use` and `key_ops` must be consistent": "Duplicate key operation
values MUST NOT be present in the array." A key stating
`key_ops: ["verify","verify"]` was **accepted** until 2026-11-23 — it names
`verify`, so J-N3's rule stopped there, and the duplication §4.3 forbids was
dropped.

**What the rule buys, since a repeated `verify` changes nothing the reader
decides on** (the question the previous branch left open): §4.3's MUST NOT is a
conformance statement about the member, and a reader that accepts a malformed
`key_ops` accepts a document §4.3 forbids — the same correctness class as the
consistency rule, refused the same way: the key is dropped and reported, so the
rest of the set stands and the operator sees the publisher's defect (RFC 7517
§5's per-key "SHOULD ignore", the decision at `jwksOfKeys`). It costs no
interoperability — no conforming publisher writes a duplicate, and jwcrypto
refuses it ("Duplicate values in \"key_ops\""), so the rule moves us *toward*
the reference. And it makes the accepted member a set:
`parseJwk_usable_keyOpsDistinct` gives every key of an accepted set a `Nodup`
`key_ops`, which is the shape §4.3's further "Multiple unrelated key operations
SHOULD NOT be specified for a key" would be stated over.

**Scope, stated.** A duplicated `key_ops` does not make the key's purpose
undecidable — `use`, `kty` and `alg` still say what it is — so the rule sits in
the `key_ops` gate, after the candidate rules have decided the key is ours: a
duplicated list on a key for another purpose is `ignored`, not reported (§5).
That is where it differs from the repeated-member and consistency rules, which
are reported whatever the key claims. It is applied before the `verify` rule, so
a `["sign","sign"]` key is reported as the malformed member rather than as a
key marked for signing.

The counter is the reader before 2026-11-23 — `requireVerifyOp` alone, which is
`readJwkMembers` with the duplicate gate removed — and the witness is **a key we
publish ourselves** with `key_ops: ["verify","verify"]` prepended: a candidate
by every other rule, whose key_ops permits verifying, and whose publisher named
`verify` twice. -/

/-- **The property (RFC 7517 §4.3)**: every key a reader accepts states
`key_ops` with each value once. -/
@[expose] def AdmitsOnlyDistinctKeyOps (r : JwkKeyReader) : Prop :=
  ∀ v k, r v = some k → v.keyOpsDuplicate? = none

/-- The plausible wrong one: `parseJwk` with the duplicate rule unread — the
reader until 2026-11-23, every other rule as it is now. -/
def keyOpsDupBlindParseJwk (v : JsonValue) : JwkReading :=
  match v.duplicateName? with
  | some n =>
    .refused { kid := if n == "kid" then none else v.strMember "kid", reason := .duplicateMember n }
  | none => (((readJwkCandidate v).requireUseString v).requireKidString v).requireVerifyOp v

/-- **The witness: a key we publish with `key_ops: ["verify","verify"]`** — a
candidate by every rule, whose `key_ops` permits verifying, twice. -/
def keyOpsRepeatJwk (k : PublicJwk) : JsonValue :=
  .obj (("key_ops", .arr [.str keyOpVerify, .str keyOpVerify]) ::
    k.members.map fun p => (p.1, JsonValue.str p.2))

/-- The witness's own names: `key_ops` once, then the published members' — so
RFC 7517 §4's distinctness rule holds of it (the witness is a key a set could
legitimately carry). -/
theorem keyOpsRepeatJwk_duplicateName (k : PublicJwk) :
    (keyOpsRepeatJwk k).duplicateName? = none := by
  rw [Rfc8259.JsonValue.duplicateName?_eq]
  have hnames : (keyOpsRepeatJwk k).names = "key_ops" :: publicMemberNames k.key.alg := by
    have hm : k.members.map Prod.fst = publicMemberNames k.key.alg := PublicJwk.member_names k
    simp only [keyOpsRepeatJwk, Rfc8259.JsonValue.names_obj, List.map_cons, List.map_map,
      Function.comp_def, hm]
  rw [hnames]
  cases h : k.key.alg <;>
    simp [publicMemberNames, Parse.firstRepeated_cons]

/-- The witness's `use: sig` beside two `verify` values **agrees** (§4.3: both
name the signature use), so it is not the consistency rule that refuses it. -/
theorem keyOpsRepeatJwk_mismatch (k : PublicJwk) :
    (keyOpsRepeatJwk k).useKeyOpsMismatch = none := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [keyOpsRepeatJwk, JsonValue.useKeyOpsMismatch, JsonValue.strMember, JsonValue.lookup,
      JsonValue.lookup.go, JsonValue.asString?, JsonValue.asStringArray?, keyOpUse, keyOpVerify,
      PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty,
      VerificationKey.alg, Alg.wire]

/-- …and its `key_ops` permits verifying, so J-N3's rule lets it through. -/
theorem keyOpsRepeatJwk_allowVerify (k : PublicJwk) :
    (keyOpsRepeatJwk k).keyOpsAllowVerify = true := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [keyOpsRepeatJwk, JsonValue.keyOpsAllowVerify, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, JsonValue.asStringArray?, keyOpVerify, PublicJwk.members,
      VerificationKey.publicMembers, VerificationKey.kty, VerificationKey.alg, Alg.wire]

/-- …and it names `verify` twice — the fact §4.3's MUST NOT is about. -/
theorem keyOpsRepeatJwk_duplicateOp (k : PublicJwk) :
    (keyOpsRepeatJwk k).keyOpsDuplicate? = some keyOpVerify := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [keyOpsRepeatJwk, JsonValue.keyOpsDuplicate?, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, JsonValue.asStringArray?, keyOpVerify, Parse.firstRepeated_cons]

/-- The witness's `kid` is the published key's, a string (§4.5). -/
theorem keyOpsRepeatJwk_kid_string (k : PublicJwk) :
    ∀ j, (keyOpsRepeatJwk k).lookup "kid" = some j → ∃ s, j = .str s := by
  obtain ⟨kid, key⟩ := k
  intro j hj
  exact ⟨kid, by
    cases key <;>
      simpa [keyOpsRepeatJwk, JsonValue.lookup, JsonValue.lookup.go, PublicJwk.members,
        VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers,
        Alg.wire] using hj.symm⟩

/-- The witness's `use` is the published `sig`, a string (§4.2). -/
theorem keyOpsRepeatJwk_use_string (k : PublicJwk) :
    ∀ u, (keyOpsRepeatJwk k).lookup "use" = some u → ∃ s, u = .str s := by
  obtain ⟨kid, key⟩ := k
  intro u hu
  exact ⟨"sig", by
    cases key <;>
      simpa [keyOpsRepeatJwk, JsonValue.lookup, JsonValue.lookup.go, PublicJwk.members,
        VerificationKey.kty, VerificationKey.alg, VerificationKey.publicMembers,
        Alg.wire] using hu.symm⟩

/-- …and the reader's own reading of it (`strMember`) is that string — what a
refusal reports. -/
theorem keyOpsRepeatJwk_strMember_kid (k : PublicJwk) :
    (keyOpsRepeatJwk k).strMember "kid" = some k.kid := by
  obtain ⟨kid, key⟩ := k
  cases key <;>
    simp [keyOpsRepeatJwk, JsonValue.strMember, JsonValue.lookup, JsonValue.lookup.go,
      JsonValue.asString?, PublicJwk.members, VerificationKey.publicMembers,
      VerificationKey.kty, VerificationKey.alg, Alg.wire]

/-- **The candidate rules accept the witness**: the extra `key_ops` member
changes nothing about which key is ours (it agrees with `use: sig`), so
`readJwkCandidate` reads it as the key we publish. -/
theorem keyOpsRepeatJwk_candidate (k : PublicJwk) :
    readJwkCandidate (keyOpsRepeatJwk k) = .usable k.toVerifierKey := by
  simp only [keyOpsRepeatJwk]
  rw [readJwkCandidate_cons_keyOps (PublicJwk.useKeyOpsMismatch_toJsonValue k)
    (keyOpsRepeatJwk_mismatch k)]
  rw [show JsonValue.obj (k.members.map fun p => (p.1, JsonValue.str p.2)) = k.toJsonValue
    from rfl]
  exact (readJwkCandidate_eq_readJwkMembers (PublicJwk.keyOpsAllowVerify_toJsonValue k)
    (PublicJwk.keyOpsDuplicate_toJsonValue k) (PublicJwk.kid_toJsonValue k)
    (PublicJwk.use_toJsonValue k)).trans
    (PublicJwk.reads_back_verifier k)

/-- **The counter accepts the witness**: with the duplicate rule unread, the key
is a candidate by every other rule and its `key_ops` permits verifying, so it
is read as the key we publish. -/
theorem keyOpsDupBlindParseJwk_repeat (k : PublicJwk) :
    keyOpsDupBlindParseJwk (keyOpsRepeatJwk k) = .usable k.toVerifierKey := by
  unfold keyOpsDupBlindParseJwk
  rw [keyOpsRepeatJwk_duplicateName]
  dsimp only
  rw [keyOpsRepeatJwk_candidate]
  simp only [requireUseString_usable (keyOpsRepeatJwk_use_string k),
    requireKidString_usable (keyOpsRepeatJwk_kid_string k)]
  simp [JwkReading.requireVerifyOp, keyOpsRepeatJwk_allowVerify k]

/-- **RFC 7517 §4.3: a key this package would use, whose `key_ops` repeats a
value, is dropped and reported**, naming the value — never used, and never
merely ignored. -/
theorem readJwkMembers_keyOpsDuplicate {v : JsonValue} {k : Jwk} {op : String}
    (hc : readJwkCandidate v = .usable k)
    (hu : ∀ u, v.lookup "use" = some u → ∃ s, u = .str s)
    (hk : ∀ j, v.lookup "kid" = some j → ∃ s, j = .str s)
    (hd : v.keyOpsDuplicate? = some op) :
    readJwkMembers v =
      .refused { kid := v.strMember "kid", reason := .keyOpsDuplicate op } := by
  unfold readJwkMembers
  rw [hc, requireUseString_usable hu, requireKidString_usable hk]
  simp [JwkReading.requireKeyOps, JwkReading.requireDistinctKeyOps,
    JwkReading.requireVerifyOp, hd]

/-- **The real reader refuses the witness**: `parseJwk` on our own published key
carrying `key_ops: ["verify","verify"]` reports the repeated value, with the
key's `kid` — it does not read the key as usable. -/
theorem parseJwk_keyOpsRepeatJwk (k : PublicJwk) :
    parseJwk (keyOpsRepeatJwk k) =
      .refused { kid := some k.kid, reason := .keyOpsDuplicate keyOpVerify } := by
  have hname : (keyOpsRepeatJwk k).duplicateName? = none := keyOpsRepeatJwk_duplicateName k
  have hc : readJwkCandidate (keyOpsRepeatJwk k) = .usable k.toVerifierKey :=
    keyOpsRepeatJwk_candidate k
  unfold parseJwk
  rw [hname]
  dsimp only
  rw [readJwkMembers_keyOpsDuplicate hc (keyOpsRepeatJwk_use_string k)
    (keyOpsRepeatJwk_kid_string k) (keyOpsRepeatJwk_duplicateOp k),
    keyOpsRepeatJwk_strMember_kid]

/-- **J-N5's Spec** (RFC 7517 §4.3: "Duplicate key operation values MUST NOT be
present in the array"). `parseJwk` accepts only keys whose `key_ops` names each
value once; the reader before 2026-11-23 accepts a key we publish ourselves
carrying `key_ops: ["verify","verify"]`. -/
def keyOpsDistinctSpec : Formality.Spec JwkKeyReader where
  prop := AdmitsOnlyDistinctKeyOps
  impl := parsedJwk
  satisfies := by
    intro v k h
    simp only [parsedJwk] at h
    cases hp : parseJwk v with
    | usable k' =>
      simp only [hp, JwkReading.usable?, Option.some.injEq] at h
      cases h
      exact parseJwk_usable_keyOpsDistinct hp
    | ignored => simp [hp, JwkReading.usable?] at h
    | refused r => simp [hp, JwkReading.usable?] at h
  counter := fun v => (keyOpsDupBlindParseJwk v).usable?
  rejects := by
    intro h
    have hacc : (fun v => (keyOpsDupBlindParseJwk v).usable?) (keyOpsRepeatJwk witnessPublicJwk)
        = some witnessPublicJwk.toVerifierKey := by
      dsimp only
      rw [keyOpsDupBlindParseJwk_repeat]
      rfl
    have := h _ _ hacc
    rw [keyOpsRepeatJwk_duplicateOp] at this
    cases this

/-- **RFC 7517 §2's Spec.** `PublicJwk.members` publishes minimal `n` and `e`
for every key; the two's-complement writer publishes the witness key's modulus
with a leading zero octet. -/
def base64urlUIntSpec : Formality.Spec (PublicJwk → List (String × String)) where
  prop := PublishesMinimalUInts
  impl := PublicJwk.members
  satisfies := PublicJwk.uint_members_minimal
  counter := twosComplementMembers
  rejects := by
    intro h
    obtain ⟨⟨l, hl, hmin, -⟩, -⟩ := h "w" witnessKey
    exact twosComplement_witness_rejected l hl hmin

/-! ## RFC 7518 §6.2.1.2/§6.2.1.3: the coordinates we publish are full-size

The opposite rule to §2's: an EC key's `x` and `y` are **not** Base64urlUInt.
"The length of this octet string MUST be the full size of a coordinate for the
curve specified in the "crv" parameter. For example, if the value of "crv" is
"P-521", the octet string must be 66 octets long." For P-256, 32 octets,
leading zeros kept.

What makes a wrong length unrepresentable is the type: a coordinate is a
`Crypto.P256.Coord`, exactly 32 octets, and `PublicJwk` holds a
`Crypto.Es256.PublicKey` made of two of them (and a proof they are a point).
What is left to get wrong is the *encoder*, and the plausible wrong one is in
the same file: `base64urlUInt`, reused for `x` and `y` because they are big
integers like `n` and `e`. It is right for 255 keys in 256 and drops the
leading zero octet of the rest — and our own reader (§6.2.1.2, the same rule
from the receiving side) then refuses that key as `coordinateLength "x" 31`,
as every conforming verifier should. `coordinateSpec` refutes it on a real
point of P-256 whose `x` begins with a zero octet. -/

/-- The octets a published member decodes to. -/
def memberOctets (ms : List (String × String)) (name : String) : Option (List UInt8) :=
  (ms.lookup name >>= Rfc4648.decode .base64urlUnpadded).map (·.data.toList)

/-- **RFC 7518 §6.2.1.2/§6.2.1.3, of a JWK writer**: for every P-256 key, its
`x` and `y` members decode to the coordinates' full 32 octets, exactly. -/
@[expose] def PublishesFullCoordinates (render : PublicJwk → List (String × String)) : Prop :=
  ∀ (kid : String) (p : Crypto.Es256.PublicKey),
    memberOctets (render ⟨kid, .es256 p⟩) "x" = some p.x.1 ∧
    memberOctets (render ⟨kid, .es256 p⟩) "y" = some p.y.1

/-- **What we publish is full-size**, for every P-256 key. -/
theorem PublicJwk.coord_members_full : PublishesFullCoordinates PublicJwk.members := by
  intro kid p
  constructor <;>
  simp [memberOctets, PublicJwk.members, VerificationKey.publicMembers, VerificationKey.kty,
    List.lookup, decode_base64urlCoord, Crypto.P256.Coord.bytes_toList]

/-- …so every published coordinate is 32 octets, the length our reader (and
§6.2.1.2) requires. -/
theorem PublicJwk.coord_members_length (kid : String) (p : Crypto.Es256.PublicKey) :
    (memberOctets (PublicJwk.mk kid (.es256 p)).members "x").map List.length = some 32 ∧
    (memberOctets (PublicJwk.mk kid (.es256 p)).members "y").map List.length = some 32 := by
  obtain ⟨hx, hy⟩ := PublicJwk.coord_members_full kid p
  rw [hx, hy]
  exact ⟨congrArg some p.x.2, congrArg some p.y.2⟩

/-! ### The counter: Base64urlUInt for the coordinates -/

/-- **The plausible wrong encoder**: `PublicJwk.members` with a P-256 key's
`x` and `y` written as Base64urlUInt — minimal, leading zero octets dropped. -/
def minimalCoordMembers (k : PublicJwk) : List (String × String) :=
  match k.key with
  | .es256 p =>
    [ ("kty", "EC"), ("use", "sig"), ("alg", Alg.es256.wire), ("kid", k.kid)
    , ("crv", "P-256"), ("x", base64urlUInt p.x.bytes), ("y", base64urlUInt p.y.bytes) ]
  | .rs256 _ => k.members

/-! `witnessEcX`, `witnessEcY`, `witnessEc_onCurve` and `witnessEcKey` are in
`Jose.Theory.Read` since 2026-11-14 (names unchanged), so the producer's
mutation table can name a P-256 key other than the signer's (J21). -/

/-- Base64urlUInt of the witness's `x` decodes to 31 octets, not 32. -/
theorem minimal_witnessEcX_ne :
    Crypto.BigEndian.minimize witnessEcX.bytes.data.toList ≠ witnessEcX.1 := by
  -- `minimize`'s output is minimal (`minimize_eq_iff`); `x`'s 32 octets begin
  -- with a zero, so they are not.
  intro h
  exact (by decide : ¬ Crypto.BigEndian.IsMinimal witnessEcX.1) (Crypto.BigEndian.minimize_eq_iff.mp h).1

/-- **RFC 7518 §6.2.1.2's Spec.** `PublicJwk.members` publishes every P-256
key's coordinates at their full 32 octets; the Base64urlUInt writer
publishes the witness key's `x` in 31, which our reader — and §6.2.1.2 —
refuses. -/
def coordinateSpec : Formality.Spec (PublicJwk → List (String × String)) where
  prop := PublishesFullCoordinates
  impl := PublicJwk.members
  satisfies := PublicJwk.coord_members_full
  counter := minimalCoordMembers
  rejects := by
    intro h
    obtain ⟨hx, -⟩ := h "w" witnessEcKey
    simp only [memberOctets, minimalCoordMembers, witnessEcKey, List.lookup] at hx
    simp [decode_base64urlUInt] at hx
    exact minimal_witnessEcX_ne hx

/-! ## RFC 7518 §3.6: nothing we publish signals `none`

"applications MUST NOT signal acceptance of Unsecured JWSs at a global level."
The verifier accepts no Unsecured JWS under any configuration
(`alg_none_always_rejected`: there is nothing to configure, `Alg` has no
constructor for it). What a publisher of this package emits that names an
algorithm is a JWK's `alg` member, rendered from `Alg` — so it is never
`none`. Algorithm *lists* in metadata are the issuers', and both are rendered
from `Alg` values: an authorization server's AS metadata from `Alg.all`
(`asMetadata_signing_algs`), and the OpenID Connect layer's `OpMetadata` holds
`idTokenSigningAlgValuesSupported : List Jose.Alg` since 2026-11-10
(`Oidc.OpMetadata.publish_never_none`; a `List String` until then). Both
inherit `Alg.none_not_mem_wires`. -/

/-- **A published key never advertises `none`.** -/
theorem PublicJwk.alg_not_none (k : PublicJwk) : k.members.lookup "alg" ≠ some "none" := by
  rw [PublicJwk.toVerifierKey_alg]
  intro h
  exact Alg.wire_ne_none _ (Option.some.inj h)

/-- **No published JWK Set advertises `none`**, in any key. -/
theorem PublishedJwks.alg_not_none (s : PublishedJwks) :
    ∀ ms ∈ s.wire, ms.lookup "alg" ≠ some "none" := by
  intro ms hms
  simp only [PublishedJwks.wire, List.mem_map] at hms
  obtain ⟨k, _, rfl⟩ := hms
  exact PublicJwk.alg_not_none k

/-! ## Axiom audit -/

#print axioms lookup_first_wins
#print axioms unsupported_alg_rejected
#print axioms alg_none_always_rejected
#print axioms hs256_always_rejected
#print axioms verifyWithKeys_key_bound
#print axioms verifyWithKeys_accept_implies_signature
#print axioms verifyWithKeys_ignores_header
#print axioms checkSignature_accept_supported
#print axioms checkSignature_key_bound
#print axioms es256_header_rsa_keys_rejected
#print axioms rs256_header_ec_keys_rejected
#print axioms checkSignature_mismatch
#print axioms VerifiedJwt.sound
#print axioms VerifiedJwt.alg_supported
#print axioms selectKeys_respects_kid
#print axioms selectKeys_no_kid
#print axioms publicMemberNames_not_private
#print axioms PublicJwk.member_names
#print axioms PublishedJwks.no_private_member
#print axioms PublicJwk.passes_own_parser
#print axioms PublicJwk.toVerifierKey_alg
#print axioms PublicJwk.uint_members_minimal
#print axioms PublicJwk.e_aqab
#print axioms PublicJwk.reads_back
#print axioms PublicJwk.reads_back_verifier
#print axioms PublicJwk.reads_back_ec
#print axioms PublicJwk.parseJwk_reads_back
#print axioms PublishedJwks.jwksOfKeys_reads_back
#print axioms PublishedJwks.served_reads_back
#print axioms PublicJwk.coord_members_full
#print axioms PublicJwk.coord_members_length
#print axioms witnessEc_onCurve
#print axioms coordinateSpec
#print axioms base64urlUIntSpec
#print axioms PublicJwk.alg_not_none
#print axioms PublishedJwks.alg_not_none
#print axioms jwksOfKeys_ok_no_private
#print axioms jwksOfKeys_rejects_private
#print axioms parseJwks_ok_no_private
#print axioms publishedJwksSpec
#print axioms Jwk.modulus_floor
#print axioms Jwk.onCurve
#print axioms VerifiedJwt.key_fit
#print axioms readEcPoint_ok
#print axioms parseJwk_usable_offers
#print axioms parseJwk_usable_es256
#print axioms parseJwk_usable_rs256
#print axioms readKid_ok
#print axioms readKid_ok_str
#print axioms readHeader_ok_kid_string
#print axioms parseJwt_kid_string
#print axioms kidStringSpec
#print axioms parseJwt_header_deep_distinct
#print axioms parseJwt_claims_deep_distinct
#print axioms deepDistinctSpec
#print axioms readJwkMembers_usable
#print axioms parseJwk_usable_keyOps
#print axioms requireKidString_usable
#print axioms requireUseString_usable
#print axioms requireUseString_eq_usable
#print axioms requireKidString_eq_usable
#print axioms requireKeyOps_eq_usable
#print axioms requireUseString_use_string
#print axioms requireKidString_use_string
#print axioms parseJwk_usable_kid_string
#print axioms parseJwk_usable_use_string
#print axioms parseJwk_usable_useKeyOps
#print axioms jwksOfKeys_keeps_from
#print axioms jwksOfKeys_keys_keyOps
#print axioms jwksOfKeys_keys_useKeyOps
#print axioms jwksOfKeys_keys_kid_string
#print axioms jwksOfKeys_keys_use_string
#print axioms PublicJwk.use_toJsonValue
#print axioms keyOpsBlindParseJwk_sign
#print axioms keyOpsSignJwk_mismatch
#print axioms keyOpsSpec
#print axioms readJwkCandidate_cons_keyOps
#print axioms readJwkCandidate_eq_readJwkMembers
#print axioms PublicJwk.useKeyOpsMismatch_toJsonValue
#print axioms PublicJwk.kid_toJsonValue
#print axioms readJwkCandidateNoUseOps_eq
#print axioms readJwkCandidateNoUseOps_cons_keyOps
#print axioms useKeyOpsMixedJwk_mismatch
#print axioms useKeyOpsMixedJwk_duplicateName
#print axioms useKeyOpsMixedJwk_allowVerify
#print axioms useKeyOpsMixedJwk_kid_string
#print axioms useKeyOpsBlindParseJwk_mixed
#print axioms useKeyOpsSpec
#print axioms numKidJwk_names
#print axioms numKidJwk_duplicateName
#print axioms numKidJwk_lookup_kid
#print axioms numKidJwk_mismatch
#print axioms numKidJwk_allowVerify
#print axioms numKidJwk_readRsaKey
#print axioms numKidJwk_readEcPoint
#print axioms numKidJwk_candidate
#print axioms kidBlindParseJwk_numKid
#print axioms jwkKidSpec
#print axioms useKeyOpsMixedJwk_use_string
#print axioms useKeyOpsMixedJwk_keyOpsDuplicate
#print axioms numKidJwk_keyOpsDuplicate
#print axioms numKidJwk_use_string
#print axioms keyOpsRepeatJwk_use_string
#print axioms numUseJwk_duplicateName
#print axioms numUseJwk_lookup_use
#print axioms numUseJwk_mismatch
#print axioms numUseJwk_allowVerify
#print axioms numUseJwk_keyOpsDuplicate
#print axioms numUseJwk_kid_string
#print axioms numUseJwk_candidate
#print axioms useBlindParseJwk_numUse
#print axioms parseJwk_numUse
#print axioms useStringSpec
#print axioms requireKeyOps_usable
#print axioms requireKeyOps_usable_of
#print axioms parseJwk_usable_keyOpsDistinct
#print axioms jwksOfKeys_keys_keyOpsDistinct
#print axioms PublicJwk.keyOpsDuplicate_toJsonValue
#print axioms readJwkMembers_keyOpsDuplicate
#print axioms keyOpsRepeatJwk_candidate
#print axioms parseJwk_keyOpsRepeatJwk
#print axioms keyOpsDupBlindParseJwk_repeat
#print axioms keyOpsDistinctSpec
#print axioms jwksOfKeys_keeps_usable
#print axioms jwksOfKeys_reports_refused
#print axioms jwksOfKeys_ok_of_usable
#print axioms jwkFloorSpec
#print axioms ecPointSpec
#print axioms algBindingSpec
#print axioms firstRepeated_eq_none_iff
#print axioms duplicateName?_eq_none_iff
#print axioms lookup_eq_lookupLast
#print axioms readHeader_ok
#print axioms readClaims_ok
#print axioms parseJwt_ok
#print axioms parseJwt_header_distinct
#print axioms parseJwt_claims_distinct
#print axioms parseJwt_header_lexically_last
#print axioms parseJwt_claims_lexically_last
#print axioms parseJwt_no_crit
#print axioms readHeader_congr
#print axioms checkSignature_reads_alg_kid
#print axioms lastWinsReadHeader_acts_on_lexically_last
#print axioms firstWinsReadHeader_dupAlg
#print axioms lookupLast_dupAlg
#print axioms firstWinsReadHeader_crit
#print axioms lexicallyLastSpec
#print axioms critSpec
#print axioms Alg.wire_no_colon
#print axioms VerifiedJwt.claims_lexically_last
#print axioms VerifiedJwt.no_crit
#print axioms parseJwk_usable_members
#print axioms parseJwk_usable_distinct
#print axioms parseJwk_duplicate
#print axioms parseJwk_congr
#print axioms jwksOfJson_ok
#print axioms jwksOfJson_duplicate
#print axioms jwksOfJson_congr
#print axioms parseJwks_ok
#print axioms parseJwks_distinct
#print axioms jwksOfKeys_skip
#print axioms PublicJwk.no_private_member
#print axioms PublishedJwks.selectKeys_at_most_one

end Jose.Theory
