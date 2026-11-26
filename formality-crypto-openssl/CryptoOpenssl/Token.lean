-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.MacKey
public import CryptoOpenssl.Hmac
public import Std.Time.DateTime.Timestamp
public import Rfc4648
public import Crypto.TokenPayload
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Hmac

public section

/-!
# Signed tokens for cookie-backed sessions

A token is

```
  base64url(payload) "." base64url(HMAC-SHA256(key, base64url(payload)))
```

where `payload` is `expiryUnixSeconds ":" userPayload`.

Design notes a reviewer should check:

* **The expiry is INSIDE the MAC.** Both halves of the payload are covered by
  one signature, so an attacker cannot extend a session by editing the expiry —
  that is the whole point of putting it there rather than in a second cookie
  field.
* **The MAC covers the ENCODED payload**, not the raw bytes. This removes any
  question of canonicalisation: verification recomputes the MAC over exactly
  the bytes it received before decoding anything, so a decoder quirk cannot
  create two payloads with the same MAC input. (`Rfc4648.decode .base64urlUnpadded` is canonical
  anyway, but relying on that would be a second thing to get right.)
* **`.` is not in the base64url alphabet**, so splitting on the last `.` is
  unambiguous and there is no delimiter-injection: a payload cannot contain a
  `.` once encoded.
* Verification uses `constantTimeEq`, never `==`.
* **The key is a `MacKey p`**, never bytes: it has a purpose, and a token is
  signed and verified under keys of the same purpose or the program does not
  compile. Until 2026-10-20 this took `ByteArray`, and one key signed two kinds
  of cookie; see `Crypto/MacKey.lean`.
-/

namespace Crypto

/-- Why a token failed to verify. Callers should treat every case the same way
    (reject, no session) and must NOT report which one to the client — the
    distinction is for logs only. -/
inductive TokenError
  /-- No `.` separator, or more/fewer parts than expected. -/
  | malformed
  /-- A half was not valid, canonical, unpadded base64url. -/
  | badEncoding
  /-- The signature did not match. Either the key is wrong or the token was tampered with. -/
  | badSignature
  /-- Signature was valid, but the payload's own structure was not `expiry:payload`. -/
  | badPayload
  /-- Signature was valid, but the token has expired. -/
  | expired (expiredAt : Nat)
  deriving Repr, @[expose] DecidableEq, Inhabited

def TokenError.toString : TokenError → String
  | .malformed    => "malformed token"
  | .badEncoding  => "invalid base64url"
  | .badSignature => "signature mismatch"
  | .badPayload   => "malformed signed payload"
  | .expired t    => s!"token expired at {t}"

instance : ToString TokenError := ⟨TokenError.toString⟩

/-! A verified token's contents, `TokenPayload`, are `Crypto.TokenPayload`'s
(shared with the sealed format). -/

/--
Sign `payload`, valid until `expiresAt` (Unix seconds), producing
`base64url(expiry ":" payload) "." base64url(tag)`.

`payload` may contain any characters, `:` and `.` included — only the FIRST `:`
of the inner payload is structural, and the whole thing is base64url-encoded
before it ever meets the `.` separator.
-/
def signToken {p : Purpose} (key : MacKey p) (payload : String) (expiresAt : Nat) : String :=
  let inner := s!"{expiresAt}:{payload}"
  let encoded := Rfc4648.encodeString .base64urlUnpadded inner.toUTF8
  let tag := hmacSha256 key.bytes encoded.toUTF8
  s!"{encoded}.{Rfc4648.encodeString .base64urlUnpadded tag}"

/-- Current wall-clock Unix time in seconds. Clamped at 0: `Std.Time` yields a
    signed offset, and a pre-1970 clock should read as "the epoch", never wrap. -/
def unixNow : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  let secs := ts.toSecondsSinceUnixEpoch.val
  return if secs < 0 then 0 else secs.toNat

/--
Sign `payload` so that it expires `ttlSeconds` from now. Reads the wall clock,
hence `IO`.

Note the security dependence on the clock: if the server's clock jumps
BACKWARDS, previously-issued tokens stay valid longer than intended. If it
jumps forwards, live sessions are cut short. Neither is exploitable by a
client, but a fleet with badly-skewed clocks will behave inconsistently — run
NTP.
-/
def signTokenFor {p : Purpose} (key : MacKey p) (payload : String) (ttlSeconds : Nat) : IO String := do
  let now ← unixNow
  return signToken key payload (now + ttlSeconds)

/--
**The signature half of verification**, over raw key bytes: split `token` at
its one `.`, decode the tag, and compare it in constant time against the HMAC
of the encoded half. Returns the encoded payload — still undecoded — only if
the tag matched.

Separate from `verifyTokenAt` so that `verifyTokenAt_checked_under` can say
what was compared, and private because a raw-bytes entry point is the defect
`MacKey` removes.
-/
private def checkSignature (key : ByteArray) (token : String) : Except TokenError String := do
  -- Split on '.'; base64url contains no '.', so there should be exactly one.
  let (encoded, sigStr) ← match token.splitOn "." with
    | [a, b] => pure (a, b)
    | _ => throw .malformed
  if encoded.isEmpty || sigStr.isEmpty then throw .malformed
  let expected := hmacSha256 key encoded.toUTF8
  let actual ← match Rfc4648.decode .base64urlUnpadded sigStr with
    | some s => pure s
    | none => throw .badEncoding
  -- Constant-time: this is the comparison an attacker would time.
  if !constantTimeEq expected actual then throw .badSignature
  return encoded

/-- **The payload half**, run only on an encoded payload whose signature
`checkSignature` accepted. -/
private def openPayload (encoded : String) (now : Nat) : Except TokenError TokenPayload := do
  let raw ← match Rfc4648.decode .base64urlUnpadded encoded with
    | some r => pure r
    | none => throw .badEncoding
  let inner ← match String.fromUTF8? raw with
    | some s => pure s
    | none => throw .badPayload
  -- Split off the expiry at the FIRST ':'; the rest is the payload verbatim
  -- (including any further ':' it contains, hence the re-join below).
  let (expStr, payload) ← match inner.splitOn ":" with
    | [] => throw .badPayload
    | [_] => throw .badPayload          -- no ':' at all
    | e :: rest => pure (e, ":".intercalate rest)
  -- Cap the digit count: a signed token can only come from us, but bounding
  -- this keeps a corrupted-key scenario from turning into a huge Nat allocation.
  if expStr.isEmpty || expStr.length > 20 || !expStr.all Char.isDigit then throw .badPayload
  let expiresAt := expStr.toNat!
  if now >= expiresAt then throw (.expired expiresAt)
  return { payload, expiresAt }

/--
Verify `token` against `key` and check expiry against `now`.

Returns the payload and its expiry, or a `TokenError`. The signature is checked
BEFORE the expiry, so an expired-but-unsigned token reports `badSignature`, not
`expired` — never reveal payload contents that were not authenticated.

`key : MacKey p`: a token is accepted only under a key of the purpose it is
read for. `verifyTokenAt_checked_under` says what that means for the bytes.
-/
def verifyTokenAt {p : Purpose} (key : MacKey p) (token : String) (now : Nat) :
    Except TokenError TokenPayload := do
  let encoded ← checkSignature key.bytes token
  -- Only now is the payload trustworthy enough to decode.
  openPayload encoded now

/-- **What an accepted token was checked against.** If `verifyTokenAt` accepts
`token` under `key : MacKey p`, then the token is `encoded.sig`, `sig` decodes
to a tag, and OpenSSL's `CRYPTO_memcmp` judged that tag equal to
`HMAC-SHA256(K, encoded)` where **`K` is HKDF-Expand of some root under `p`'s
info** — for every `MacKey p`, however obtained (`MacKey.derived`).

This is the regression theorem for the defect that let one key sign two kinds
of cookie, as far down as it goes without an axiom. A token minted under
purpose `q ≠ p` carries an HMAC under a key expanded with a different `info`
(`MacKey.info_ne`); for the `p`-verifier to accept it, those two HMACs must
agree on the same message. That they do not is HMAC-SHA256's PRF property —
computational, so stated in prose (`Crypto/MacKey.lean`) and not as a Lean
axiom, which would be false.

Its teeth: a verifier that used any other key — the root's PRK, a key for a
fixed purpose, the old shared session key — does not satisfy this statement,
because the HMAC key in it is pinned to `p`. Checked by mutation. -/
theorem verifyTokenAt_checked_under {p : Purpose} (key : MacKey p) (token : String)
    (now : Nat) (v : TokenPayload) (h : verifyTokenAt key token now = .ok v) :
    ∃ (r : RootKey) (encoded sig : String) (tag : ByteArray),
      token.splitOn "." = [encoded, sig] ∧ Rfc4648.decode .base64urlUnpadded sig = some tag ∧
      constantTimeEq (hmacSha256 (Hkdf.expandSpec r.prk (p.info .mac) 32) encoded.toUTF8) tag = true := by
  obtain ⟨r, hr⟩ := key.derived
  refine ⟨r, ?_⟩
  unfold verifyTokenAt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i encoded' hsig
  unfold checkSignature at hsig
  simp only [bind, Except.bind, pure, Except.pure] at hsig
  split at hsig
  · rename_i a b hsplit
    split at hsig
    · cases hsig
    split at hsig
    · rename_i tag hdec
      split at hsig
      · cases hsig
      · rename_i hct
        refine ⟨a, b, tag, hsplit, hdec, ?_⟩
        rw [← hr]
        simpa using hct
    · cases hsig
  · cases hsig

/-- Verify `token`, checking expiry against the current wall clock. -/
def verifyToken {p : Purpose} (key : MacKey p) (token : String) : IO (Except TokenError TokenPayload) := do
  let now ← unixNow
  return verifyTokenAt key token now

/--
Verify `token`'s SIGNATURE only, ignoring expiry entirely. For the rare caller
that wants to read an expired session (e.g. to show "your session ended, log in
again as <name>"). Do NOT use this to grant access.
-/
def verifyTokenIgnoringExpiry {p : Purpose} (key : MacKey p) (token : String) : Except TokenError TokenPayload :=
  verifyTokenAt key token 0

end Crypto
