-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7519
public import Jose.Rfc.Rfc7517

public section

/-!
# JWS signature verification (RFC 7515 §5.2): the certificate and its mint

**Split on 2026-11-12.** This module holds the specification
(`verifyCompact`), the certificate (`VerifiedJwt`) and its one mint
(`verifyBy`), which takes the signature primitive's evaluator as an argument.
OpenSSL's evaluator and the native `Jose.verify` are
`Jose.Rfc.Rfc7515.Openssl`; `Jose.Rfc.Rfc7515` gathers both, every name
unchanged. A consumer that needs only the certificate *type* — a protocol
layer, an authorization model, a Worker — imports this module.

This module is where the two classic JWT vulnerabilities are refused.

## 1. `alg: none`

RFC 7518 §3.6 defines `"none"` — the "Unsecured JWS", a token with an empty
signature. A verifier that reads `alg` from the token and dispatches on it will
happily "verify" a token that says `{"alg":"none"}`, because there is nothing to
check. That is a complete authentication bypass, and it shipped in many real
libraries.

## 2. Algorithm confusion (HS256 for RS256, and its relatives)

The subtler one. If the verifier dispatches on the token's `alg`, an attacker
takes a token, rewrites the header to `{"alg":"HS256"}`, and signs it with
**the RSA public key bytes as the HMAC secret**. The public key is public. The
verifier, seeing `HS256`, calls HMAC with "the key" — and the key it has is that
public key. The MAC matches (CVE-2015-9235, and many siblings since). The same
shape between two *asymmetric* algorithms — an EC key's bytes read as RSA, or a
key used under an algorithm its owner never signs with — is why RFC 8725 §3.1
requires that "each key MUST be used with exactly one algorithm, and this MUST
be checked when the cryptographic operation is performed".

## The fix, and why it is structural rather than a check

Both attacks share one root cause: **the token was allowed to choose the
verification algorithm.** So this module does not let it.

The algorithm belongs to the **key**. A `Jose.Jwk` holds a
`Jose.VerificationKey`, whose constructor *is* its algorithm (`.rs256`,
`.es256`; `Jose.Rfc7518`), and verification calls `VerificationKey.verify`,
which dispatches on that constructor. The token's `alg` is used for exactly
two things, both narrowing:

1. it must name an algorithm this package verifies at all (`Alg.ofWire?`) —
   `none`, `HS256`, `PS256` are refused before any key is looked at, because
   there is no constructor for them and so no verifier to reach;
2. it must **equal the algorithm of the key** that verifies. A token whose
   header says `RS256` is never checked under an EC key, and a token saying
   `ES256` never under an RSA key; if the selected keys are all bound to
   another algorithm, the answer is `keyAlgorithmMismatch`.

Read that ordering again, because it is the point: **the algorithm a signature
is checked with is the key's, and the header is only ever an equality check
against it.** `Jose.Theory` states it as `checkSignature_key_bound` (acceptance
means some selected key, bound to the header's algorithm, verified) and as
`algBindingSpec`, a `Formality.Spec` whose counter is the verifier that trusts
the header — refuted by the HS256-with-the-RSA-key forgery, which that verifier
accepts and this one cannot.

There is no package-wide algorithm constant any more: until 2026-11-09 this
module had `expectedAlg = "RS256"` and verified RS256 only. Binding to the key
generalizes that rule rather than relaxing it: a relying party whose issuer
publishes only RSA keys (Google, every OP and AS on this stack) still accepts
RS256 only, because only RS256 keys are in the set it verifies against.

OIDC Core 1.0 §3.1.3.7 clause 6: "The Client MUST validate the signature of all
other ID Tokens according to JWS using the algorithm specified in the JWT alg
Header Parameter. The Client MUST use the keys provided by the Issuer." Both
halves hold: the header's algorithm is the one used — because it is required
to equal the key's, not because it is obeyed — and the keys are the issuer's.
-/

/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

`CompactVerdict` (a Prop: what a verifier's answer means) and the derived
decidable equalities. Everything else is hidden: the verifiers
(`keysFor`, `verifyWithKeys`, `checkSignature`, `verifyCompact`, `boundKeys`,
`settleSignature`, `anyVerifiesBy`, `verifyCompactBy`) and the one mint
`verifyBy`, which applies the private constructor; their laws are below and in
`Jose.Theory` (`verifyBy_eq_bind`, `checkSignature_key_bound`, …). -/

namespace Jose

/-- Why a signature check failed. Deliberately carries no token bytes. -/
inductive JwsError where
  /-- The header's `alg` names no algorithm this package verifies. This is the
      case that catches BOTH `alg: none` and an HS256 algorithm-confusion
      attempt — they are not special-cased, they simply have no constructor in
      `Jose.Alg`. `found` is safe to log: it is the header's short string, not
      key material. -/
  | unsupportedAlgorithm (found : String)
  /-- The token named a `kid` that is not in the key set. Usually key rotation:
      refetch the JWKS. Not an attack signal on its own. -/
  | unknownKeyId
  /-- The key set had no candidate key at all. -/
  | noKeys
  /-- The header names an algorithm we verify, but **no selected key is bound
      to it** — an `RS256` header naming an EC key, or `ES256` against an RSA
      key set. RFC 8725 §3.1: the key's algorithm is checked "when the
      cryptographic operation is performed"; this is that check failing. -/
  | keyAlgorithmMismatch (header : Alg)
  /-- The signature did not verify under any candidate key. -/
  | badSignature
  deriving Repr, @[expose] DecidableEq, Inhabited

def JwsError.toString : JwsError → String
  | .unsupportedAlgorithm found => s!"unsupported JWS alg {found} (RS256 and ES256 are verified)"
  | .unknownKeyId => "no key in the JWKS matches the token's kid"
  | .noKeys => "no candidate signing keys"
  | .keyAlgorithmMismatch a => s!"JWS alg {a} is not the algorithm of any key it may be verified under"
  | .badSignature => "JWS signature verification failed"

instance : ToString JwsError := ⟨JwsError.toString⟩

/-- The candidates bound to `alg`: the only keys a token saying `alg` is ever
checked under. -/
def keysFor (alg : Alg) (keys : List Jwk) : List Jwk := keys.filter (·.alg == alg)

/--
Check `jwt`'s signature against candidate `keys`.

`keys` are the candidates from `Jose.selectKeys`. Of those, only the ones bound
to the header's algorithm are tried (`keysFor`), and each is tried **with its
own algorithm** (`VerificationKey.verify`). The token is accepted if any
verifies — which is correct, since a signature verifying under a published
issuer key is exactly the property wanted, and it is what makes key rotation
work.

Returns `Unit`: this is the *decision*. The value that carries claims is
`VerifiedJwt`, built by `verify` below from the token string itself.

A **specification** since 2026-11-13 (`noncomputable`, as
`VerificationKey.verify` is): what a host evaluates is `verifyBy` with its
`SigCheck`, which asks exactly these questions (`checkSignature_eq_boundKeys`,
`anyVerifiesBy`).
-/
noncomputable def verifyWithKeys (jwt : UnverifiedJwt) (keys : List Jwk) : Except JwsError Unit := do
  -- Checked FIRST, so a token claiming `none` or `HS256` is rejected before any
  -- key material is touched. A lookup in a closed list, not a dispatch: the
  -- `Alg` it yields only filters keys below.
  let some alg := Alg.ofWire? jwt.header.alg
    | throw (.unsupportedAlgorithm jwt.header.alg)
  if keys.isEmpty then throw .noKeys
  let bound := keysFor alg keys
  if bound.isEmpty then throw (.keyAlgorithmMismatch alg)
  -- Each key verifies with ITS algorithm: `verify` matches on the key, and
  -- every key here is fit by type (`VerificationKey.fit`). Total; no entry
  -- can throw.
  let ok := bound.any fun k => k.key.verify jwt.signingInput jwt.signature
  if !ok then throw .badSignature
  return ()

/--
Check `jwt`'s signature against a whole key set, selecting candidates by the
header's `kid`. (Before 2026-10-15 this was `Oauth.verify`, and returned the
claims.)

A `kid` naming a key absent from the set yields `unknownKeyId` rather than
falling back to trying every key — see `Jose.selectKeys` for why that fallback
would be wrong. A specification, like `verifyWithKeys`.
-/
noncomputable def checkSignature (jwt : UnverifiedJwt) (jwks : JwkSet) : Except JwsError Unit := do
  -- The alg check is repeated here rather than deferred so that an `alg: none`
  -- token is rejected as `unsupportedAlgorithm` even when the kid is also
  -- unknown. Reporting the algorithm problem is more useful, and the ordering
  -- means no key lookup happens for a token we were never going to accept.
  if (Alg.ofWire? jwt.header.alg).isNone then
    throw (.unsupportedAlgorithm jwt.header.alg)
  let candidates := selectKeys jwks jwt.header.kid
  if candidates.isEmpty then
    throw (if jwt.header.kid.isSome then .unknownKeyId else .noKeys)
  verifyWithKeys jwt candidates

/-- Why a compact token did not verify: it did not parse, or its signature
did not check. The two stages' own errors, unchanged, so a caller that mapped
them separately before (`Oidc.IdTokenError.parse` / `.signature`) still can. -/
inductive JwtError where
  | parse (e : JwtParseError)
  | signature (e : JwsError)
  deriving Repr, @[expose] DecidableEq, Inhabited

instance : ToString JwtError :=
  ⟨fun | .parse e => toString e | .signature e => toString e⟩

/--
**Parse and signature-check a compact token**, returning the header and claims
the signature covers.

Takes the token *string*, not an `UnverifiedJwt`: `UnverifiedJwt` is a public
structure, so a certificate stated over one would hold for a hand-assembled
value pairing a genuine `(signingInput, signature)` with a payload of the
caller's choosing. Stated over the string, the claims are the ones `parseJwt`
decoded from the very bytes the signature covers.

A specification (`noncomputable`): `verifyBy` evaluates it with a host's
`SigCheck` and returns the proof that its answer is this one.
-/
noncomputable def verifyCompact (jwks : JwkSet) (token : String) : Except JwtError (JoseHeader × JsonValue) := do
  let jwt ← (parseJwt token).mapError .parse
  (checkSignature jwt jwks).mapError .signature
  return (jwt.header, jwt.payloadJson)

/--
**A JWT whose signature has been verified under a key from `jwks`.**

This type is the package's central safety device: the only one carrying
readable claims. Holding a `VerifiedJwt jwks` is evidence that `token` parsed
and its signature verified under a key of `jwks`, **with that key's algorithm,
which its header named** (RS256 or ES256), and that `header` and
`claims` are what it said — for every value of the type, however obtained,
because that is the field `certified`.

**The `Principal` pattern** (`Auth.Principal`, `Oauth.AccessToken.VerifiedAccess`):

* the key set is an **index**, so the type says *whose* signature: a
  `VerifiedJwt googleJwks` is not a `VerifiedJwt attackerJwks`;
* `certified` is a proposition only the real check discharges —
  `verifyCompact` bottoms out in `Crypto.Rs256.verifySpec` or
  `Crypto.Es256.verifySpec`, the standards' functions as uninterpreted
  constants the kernel cannot evaluate, so for a real token no proof term
  exists except the one `verifyBy` assembles from the primitive's
  proof-carrying answers (`SigVerdict`): natively OpenSSL's answer with the
  axiom that OpenSSL is the standard (`rs256Verify_standard`,
  `es256Verify_standard`), on a Worker the crypto effect's verdict
  (`Jose.primCheck`);
* the constructor is `private` (term notation outside this module is refused)
  and there is **no `Inhabited`** (until 2026-10-15 the type derived one, so
  `default` was a verified JWT with empty claims). `#mints Jose.VerifiedJwt` in
  `Jose.All` pins `Jose.verifyBy` as the only mint (`Jose.verify`, OpenSSL's
  path, is a caller of it), and `fl-audit`'s
  private-constructor check refuses the `constructor`/`extends` routes.

Note carefully what it does **not** mean. A verified signature says the token
was minted by the holder of the key. It says nothing about *issuer*,
*audience*, *expiry* or *nonce* — those are `Oidc.checkIdToken`'s job (and
`Oauth.AccessToken.validate`'s, for access tokens), and a `VerifiedJwt` must
not be treated as an authenticated user. The type that means "safe to log a
user in" is `Oidc.ValidatedIdToken`.
-/
structure VerifiedJwt (jwks : JwkSet) where
  private mk ::
  /-- The compact serialization that was checked. -/
  token : String
  /-- The JOSE header, covered by the signature. -/
  header : JoseHeader
  /-- The claims, now safe to read. -/
  claims : JsonValue
  /-- …and the proof that checking `token` under `jwks` says exactly that. -/
  certified : verifyCompact jwks token = .ok (header, claims)

namespace VerifiedJwt

variable {jwks : JwkSet}

/-- **Every verified JWT's header and claims are what its token's signature
covers** — the field, under the name a reader looks for. -/
theorem signed (v : VerifiedJwt jwks) : verifyCompact jwks v.token = .ok (v.header, v.claims) :=
  v.certified

/-- A verified JWT is determined by its token: the header and claims are not
separate facts that could disagree with it. -/
theorem ext_token {v w : VerifiedJwt jwks} (h : v.token = w.token) : v = w := by
  obtain ⟨t, hd, c, hc⟩ := v
  obtain ⟨t', hd', c', hc'⟩ := w
  simp only at h
  subst h
  have := hc.symm.trans hc'
  cases this
  rfl

end VerifiedJwt

/-! ## The mint: one function, whichever host answers the primitive

A `VerifiedJwt` is minted by **`verifyBy`** and by nothing else (`#mints` in
`Jose.All`). It is the RFC 7515 §5.2 check — parse, the algorithm, the
candidates by `kid`, the binding, the signature — with exactly one thing left
open: **who evaluates the signature primitive**. That is the `SigCheck`
argument, and its answers are proof-carrying: a `SigVerdict k m s` is a `Bool`
*together with* the proof that it is `k.verify m s`. So whatever answers it,
the certificate's `certified` field is discharged by the same proof — the one
`verifyCompactBy` builds — and no path to a `VerifiedJwt` skips the check.

Two hosts answer it:

* **natively, OpenSSL** — `Jose.Rfc.Rfc7515.Openssl`'s `opensslCheck`, and
  `Jose.verify := verifyBy opensslCheck` (in `Id`), the function every caller
  has used since 2026-10;
* **on a Worker, the crypto effect** — `Jose.primCheck` (`Jose.Rfc.Rfc7515.Prim`): a `SigCheck M` for any monad that can ask a crypto
  host for formality-crypto's verification operations, whose response type is
  the verdict itself (`Crypto.Prim.Verdict`). It needs no constructor and no
  change here.

Why this is not a widening of the mint set: a `SigCheck` cannot lie. To
answer `true` for a signature that does not verify it would need a proof of
`true = k.verify m s`, and `VerificationKey.verify` bottoms out in
uninterpreted specification constants the kernel cannot evaluate — so for a
real signature no proof term exists except one from a named axiom about the
host that ran the primitive (natively `rs256Verify_standard` /
`es256Verify_standard`, on a Worker the WebCrypto driver's). The trust lives
in `SigVerdict`'s second component, exactly where it lived before in
`certified`, and `#print axioms` now names it.

Since 2026-11-13 this module's run-time closure reaches no OpenSSL:
`VerificationKey.verify` names formality-crypto's specification constants,
declared beside the key types in modules that link nothing
(`Crypto.RsaKey`, `Crypto.Es256Key`). Pinned positive in `Jose.All`.
-/

/-- **A signature verdict that carries its own law**: the answer to "does
`signature` verify over `signingInput` under `key`, with the key's
algorithm", together with the proof that it is `VerificationKey.verify`'s
answer. Any host may produce one; none can produce a wrong one. -/
abbrev SigVerdict (key : VerificationKey) (signingInput signature : ByteArray) : Type :=
  { ok : Bool // ok = key.verify signingInput signature }

/-- **How a minting path evaluates the signature primitive**, in its monad
`m`: OpenSSL natively (`m := Id`), the crypto effect on a Worker. Universe
polymorphic in `m`'s result, because a program of the web framework's signature lives in
`Type 1` (its operations carry transactions whose result type is a parameter). -/
abbrev SigCheck.{u} (m : Type → Type u) : Type u :=
  (key : VerificationKey) → (signingInput signature : ByteArray) → m (SigVerdict key signingInput signature)

/-- **What `checkSignature` decides before any key is used**: the algorithm,
the candidates by `kid`, the binding of each to the header's algorithm. Pure;
no primitive is evaluated. `checkSignature_eq_boundKeys` proves the check is
this followed by the signature. -/
def boundKeys (jwt : UnverifiedJwt) (jwks : JwkSet) : Except JwsError (List Jwk) := do
  if (Alg.ofWire? jwt.header.alg).isNone then
    throw (.unsupportedAlgorithm jwt.header.alg)
  let candidates := selectKeys jwks jwt.header.kid
  if candidates.isEmpty then
    throw (if jwt.header.kid.isSome then .unknownKeyId else .noKeys)
  let some alg := Alg.ofWire? jwt.header.alg
    | throw (.unsupportedAlgorithm jwt.header.alg)
  let bound := keysFor alg candidates
  if bound.isEmpty then throw (.keyAlgorithmMismatch alg)
  return bound

/-- The signature step: some bound key verified, or `badSignature`. -/
def settleSignature (ok : Bool) : Except JwsError Unit :=
  if ok then .ok () else .error .badSignature

/-- **`checkSignature` is `boundKeys`, then the signature under the bound keys**
— the factoring `verifyBy` evaluates, stated over the specification so the two
cannot drift apart. -/
theorem checkSignature_eq_boundKeys (jwt : UnverifiedJwt) (jwks : JwkSet) :
    checkSignature jwt jwks =
      (boundKeys jwt jwks).bind fun bound =>
        settleSignature (bound.any fun k => k.key.verify jwt.signingInput jwt.signature) := by
  unfold checkSignature boundKeys verifyWithKeys settleSignature
  cases ha : Alg.ofWire? jwt.header.alg with
  | none => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | some a =>
    by_cases hc : (selectKeys jwks jwt.header.kid).isEmpty
    · simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · by_cases hb : (keysFor a (selectKeys jwks jwt.header.kid)).isEmpty
      · simp [hc, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      · cases hany : (keysFor a (selectKeys jwks jwt.header.kid)).any
            (fun k => k.key.verify jwt.signingInput jwt.signature) <;>
          simp [hc, hb, hany, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
            Except.pure]

section Mint

universe u

variable {m : Type → Type u} [Monad m]

/-- **The bound keys' `any`, one verdict at a time**: asked in list order,
stopping at the first key that verifies — `List.any`'s order and short
circuit, so a host is asked exactly the questions the specification asks. -/
def anyVerifiesBy (check : SigCheck m) (signingInput signature : ByteArray) :
    (keys : List Jwk) → m { b : Bool // b = keys.any fun k => k.key.verify signingInput signature }
  | [] => pure ⟨false, rfl⟩
  | k :: ks => do
    let v ← check k.key signingInput signature
    if h : v.val = true then
      pure ⟨true, by rw [List.any_cons, ← v.property, h]; rfl⟩
    else
      let r ← anyVerifiesBy check signingInput signature ks
      pure ⟨r.val, by rw [List.any_cons, ← v.property, Bool.eq_false_iff.mpr h, r.property]; rfl⟩

/-- **`verifyCompact`, with the primitive evaluated by `check`** — and the
proof that the answer is `verifyCompact`'s, carried with it. -/
def verifyCompactBy (check : SigCheck m) (jwks : JwkSet) (token : String) :
    m { r : Except JwtError (JoseHeader × JsonValue) // r = verifyCompact jwks token } :=
  match hp : parseJwt token with
  | .error e => pure ⟨.error (.parse e), by
      simp [verifyCompact, hp, Except.mapError, bind, Except.bind]⟩
  | .ok jwt =>
    match hb : boundKeys jwt jwks with
    | .error e => pure ⟨.error (.signature e), by
        simp [verifyCompact, hp, checkSignature_eq_boundKeys, hb, Except.mapError, bind,
          Except.bind]⟩
    | .ok bound => do
      let v ← anyVerifiesBy check jwt.signingInput jwt.signature bound
      pure ⟨if v.val then .ok (jwt.header, jwt.payloadJson) else .error (.signature .badSignature), by
        rw [v.property]
        cases hany : bound.any (fun k => k.key.verify jwt.signingInput jwt.signature) <;>
          simp [verifyCompact, hp, checkSignature_eq_boundKeys, hb, hany, settleSignature,
            Except.mapError, bind, Except.bind, pure, Except.pure]⟩

/--
**The mint of `VerifiedJwt`** — RFC 7515 §5.2's check of a compact token
under `jwks`, the signature primitive evaluated by `check`. The only
declaration that applies the constructor (`#mints Jose.VerifiedJwt` in
`Jose.All`); its callers are pinned by `#uses Jose.verifyBy` there, so a new
minting path is a reviewed change. Hidden (the package's default; it was
`@[no_expose]` inside a blanket section until 2026-11-18): the body applies
the private constructor.
-/
def verifyBy (check : SigCheck m) (jwks : JwkSet) (token : String) :
    m (Except JwtError (VerifiedJwt jwks)) := do
  let r ← verifyCompactBy check jwks token
  match r with
  | ⟨.ok (hd, c), h⟩ => pure (.ok ⟨token, hd, c, h.symm⟩)
  | ⟨.error e, _⟩ => pure (.error e)

/-! ### What `verifyBy` returns, in every monad

The theorems below characterise the mint **without exposing its body**: the
equation a caller needs is exported, the constructor stays private, and
`#mints`/`#uses` are unchanged.

The point they make is structural. `verifyCompactBy`'s result type,
`{ r // r = verifyCompact jwks token }`, has exactly one inhabitant — every
verdict a `SigCheck` answers carries its law, and the laws compose — so
whatever `m` is and whatever `check` does, `verifyBy` cannot return anything
but the one value RFC 7515 §5.2 decides for `token`. The monad chooses the
**effects** (`verifyCompactBy check`'s: which keys are asked, in which order,
what else the host does); it never chooses the **outcome**. Not even the
monad laws are needed for the `bind` form: it is a fact about the
continuation, which is constant. -/

/-- **`r` is the outcome RFC 7515 §5.2 decides for `token` under `jwks`**:
its header and claims are `verifyCompact`'s verdict, and a certificate is one
for `token` itself. A specification of a *value*, not of a function — so it
can be stated of what a program returns under any interpretation. At most one
`r` satisfies it (`CompactVerdict.unique`); `Jose.verify`'s result does
(`Jose.verify_verdict`), and so does `verifyBy` at any `Id` check
(`verifyBy_verdict_id`). -/
@[expose] def CompactVerdict (jwks : JwkSet) (token : String) (r : Except JwtError (VerifiedJwt jwks)) : Prop :=
  r.map (fun v => (v.header, v.claims)) = verifyCompact jwks token ∧
    ∀ v, r = .ok v → v.token = token

/-- **The outcome is unique.** A refusal is `verifyCompact`'s error; a
certificate is determined by its token (`VerifiedJwt.ext_token`). -/
theorem CompactVerdict.unique {jwks : JwkSet} {token : String}
    {r r' : Except JwtError (VerifiedJwt jwks)}
    (h : CompactVerdict jwks token r) (h' : CompactVerdict jwks token r') : r = r' := by
  obtain ⟨hm, ht⟩ := h
  obtain ⟨hm', ht'⟩ := h'
  rcases r with e | v <;> rcases r' with e' | v'
  · have := hm.trans hm'.symm
    simp only [Except.map, Except.error.injEq] at this
    rw [this]
  · have := hm.trans hm'.symm; simp [Except.map] at this
  · have := hm.trans hm'.symm; simp [Except.map] at this
  · exact congrArg Except.ok (VerifiedJwt.ext_token ((ht v rfl).trans (ht' v' rfl).symm))

/-- The continuation of `verifyBy`: whatever proof-carrying verdict it is
handed, it returns the outcome. (`verifyBy`'s match, at the type of its
argument; private to this proof, which is why it is stated here.) -/
private theorem verifyBy_settle {jwks : JwkSet} {token : String}
    {r : Except JwtError (VerifiedJwt jwks)} (hr : CompactVerdict jwks token r)
    (s : { r : Except JwtError (JoseHeader × JsonValue) // r = verifyCompact jwks token }) :
    (match s with
      | ⟨.ok (hd, c), h⟩ => (.ok ⟨token, hd, c, h.symm⟩ : Except JwtError (VerifiedJwt jwks))
      | ⟨.error e, _⟩ => .error e) = r := by
  obtain ⟨s, hs⟩ := s
  rcases s with e | ⟨hd, c⟩
  · exact CompactVerdict.unique ⟨by simp [Except.map, hs], fun _ h => by cases h⟩ hr
  · exact CompactVerdict.unique ⟨by simp [Except.map, hs], fun _ h => by cases h; rfl⟩ hr

/-- **The characterisation of the mint, in every monad, for every check.**
`verifyBy check jwks token` performs exactly `verifyCompactBy check`'s
effects and then returns the outcome `r` — whichever `r` satisfies
`CompactVerdict`, since there is only one. Needs no monad law: the
continuation is constant.

So two hosts — OpenSSL in `Id`, WebCrypto in a program, a test double —
may differ in what they do but never in what they decide, and a theorem about
`Jose.verify`'s result is a theorem about every host's. -/
theorem verifyBy_eq_bind (check : SigCheck m) {jwks : JwkSet} {token : String}
    {r : Except JwtError (VerifiedJwt jwks)} (hr : CompactVerdict jwks token r) :
    verifyBy check jwks token = (verifyCompactBy check jwks token >>= fun _ => pure r) := by
  unfold verifyBy
  congr 1
  funext s
  obtain ⟨s, hs⟩ := s
  rcases s with e | ⟨hd, c⟩
  · show pure _ = pure r
    rw [← verifyBy_settle hr ⟨.error e, hs⟩]
  · show pure _ = pure r
    rw [← verifyBy_settle hr ⟨.ok (hd, c), hs⟩]

/-- **…as a map, in a lawful monad**: `verifyBy check` is the effects of
`verifyCompactBy check` with the outcome in place of their result. -/
theorem verifyBy_eq_map [LawfulMonad m] (check : SigCheck m) {jwks : JwkSet} {token : String}
    {r : Except JwtError (VerifiedJwt jwks)} (hr : CompactVerdict jwks token r) :
    verifyBy check jwks token = (fun _ => r) <$> verifyCompactBy check jwks token := by
  rw [verifyBy_eq_bind check hr, map_eq_pure_bind]

/-- **The header and claims, in every lawful monad: `verifyCompact`'s.** The
`Id`-free form of `verifyBy_claims`, needing no outcome in hand. -/
theorem verifyBy_map_claims [LawfulMonad m] (check : SigCheck m) (jwks : JwkSet) (token : String) :
    (fun r => r.map fun v => (v.header, v.claims)) <$> verifyBy check jwks token =
      (fun _ => verifyCompact jwks token) <$> verifyCompactBy check jwks token := by
  unfold verifyBy
  rw [map_bind, map_eq_pure_bind]
  congr 1
  funext s
  obtain ⟨s, hs⟩ := s
  rcases s with e | ⟨hd, c⟩ <;> simp [Except.map, hs]

end Mint

/-- **Evaluated in `Id`, whatever answers the primitive: the same verdict as
`verifyCompact`, on every input.** `Jose.verify_claims` is this at OpenSSL's
check. -/
theorem verifyBy_claims (check : SigCheck Id) (jwks : JwkSet) (token : String) :
    (Id.run (verifyBy check jwks token)).map (fun v => (v.header, v.claims)) =
      verifyCompact jwks token := by
  unfold verifyBy
  generalize hr : Id.run (verifyCompactBy check jwks token) = r
  obtain ⟨r, hr'⟩ := r
  simp only [Id.run] at hr
  simp only [bind, Id.run, hr]
  rcases r with e | ⟨hd, c⟩ <;> simp [Except.map, ← hr', pure]

/-- **…and the certificate is the token asked about.** -/
theorem verifyBy_token {check : SigCheck Id} {jwks : JwkSet} {token : String} {v : VerifiedJwt jwks}
    (h : Id.run (verifyBy check jwks token) = .ok v) : v.token = token := by
  unfold verifyBy at h
  generalize hr : Id.run (verifyCompactBy check jwks token) = r at h
  obtain ⟨r, hr'⟩ := r
  simp only [Id.run] at hr
  simp only [bind, Id.run, hr, pure] at h
  rcases r with e | ⟨hd, c⟩
  · cases h
  · cases h; rfl

/-- **Every certificate is what an `Id` check mints from its own token** —
whichever path minted it. The bridge from a certificate made anywhere (an
effect program, say) to statements made about the native `Jose.verify`. -/
theorem VerifiedJwt.verifyBy_self (check : SigCheck Id) {jwks : JwkSet} (v : VerifiedJwt jwks) :
    Id.run (verifyBy check jwks v.token) = .ok v := by
  have hc := verifyBy_claims check jwks v.token
  rw [v.signed] at hc
  cases hv : Id.run (verifyBy check jwks v.token) with
  | error e => rw [hv] at hc; cases hc
  | ok w =>
    rw [hv] at hc
    have ht := verifyBy_token hv
    exact congrArg Except.ok (VerifiedJwt.ext_token ht)

/-- **What any `Id` check returns is the outcome** — `verifyBy_claims` and
`verifyBy_token`, as one `CompactVerdict`. With `verifyBy_eq_map` this is the
bridge from a native result to every other host's: they return the same
value. -/
theorem verifyBy_verdict_id (check : SigCheck Id) (jwks : JwkSet) (token : String) :
    CompactVerdict jwks token (Id.run (verifyBy check jwks token)) :=
  ⟨verifyBy_claims check jwks token, fun _ h => verifyBy_token h⟩

end Jose
