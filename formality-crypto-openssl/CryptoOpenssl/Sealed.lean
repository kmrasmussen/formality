-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Sealed.Core
public import CryptoOpenssl.Token
public import CryptoOpenssl.Aead
public import Crypto.MacKey
public import Crypto.SealKey
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Token
import all CryptoOpenssl.Aead

public section

/-!
# Sealed tokens — encrypted and authenticated, under a purpose-bound AEAD key

`Crypto.signToken`'s counterpart for a token whose contents are nobody's
business but the issuer's. **The format, the opener over any AEAD and their
theorems are `Crypto.Sealed.Core`** (which links no OpenSSL, so a Worker reads
cookies with it); this module adds what needs this package's native half:

* `openOver_refuses_signToken` — every token of the previous, HMAC-only
  format (`Crypto.Token`) is `malformed`;
* **`SealKey p alg`**'s `seal`/`openAt`, which are `sealOver`/`openOver` at
  OpenSSL's AEAD. The key type and its derivation (HKDF over the host's HMAC
  backend, `RootKey.deriveSeal`) are `Crypto.SealKey`'s, which links no
  OpenSSL.
-/

namespace Crypto

open Aead

namespace Sealed

/-- Every `Crypto.signToken` token contains its `.` separator. -/
theorem dot_mem_signToken {q : Purpose} (k : MacKey q) (payload : String) (e : Nat) :
    '.' ∈ (signToken k payload e).toList := by
  simp only [signToken, String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- **The previous format is refused.** Every token `Crypto.signToken` can
produce — under any MAC key, of any purpose, for any payload and expiry — is
`malformed` to the sealed opener, for every scheme, key and purpose. So a
deployment that moves a cookie from signed to sealed signs every holder of an
old cookie out; none is read, and none is accepted unverified. -/
theorem openOver_refuses_signToken (sch : Raw.Scheme) (alg : Alg) (key : ByteArray) (p : Purpose)
    {q : Purpose} (k : MacKey q) (payload : String) (e now : Nat) :
    openOver sch alg key p (signToken k payload e) now = .error .malformed :=
  openOver_refuses_dotted sch alg key p now (dot_mem_signToken k payload e)

end Sealed

/-! ## Purpose-bound AEAD keys

`SealKey p alg`, its derivation `RootKey.deriveSeal` and its provenance are
`Crypto.SealKey`'s (a module that links no OpenSSL: the key's
meaning is the specification's HKDF). Here: sealing and opening with it, at
OpenSSL's AEAD. Every name is where it was. -/

namespace SealKey

variable {p : Purpose} {alg : Aead.Alg}

/-! `seal` and `openAt` are `@[expose]`d: each names
`Sealed.sealOver`/`openOver` at OpenSSL's scheme, and the sign-in layer's
`Theory` cites the `Sealed` laws through them. -/

/-- **Seal** `payload` until `expiresAt`, under the fresh nonce `n`. Pure: the
caller draws `n` with `Aead.Nonce.fresh` at its `IO` edge, once per sealing.
An input over `Aead.maxInputBytes` yields a token that never opens. -/
@[expose] def «seal» (k : SealKey p alg) (n : Nonce) (payload : String) (expiresAt : Nat) : String :=
  Sealed.sealOver (Raw.openssl alg) alg k.key.bytes p n payload expiresAt

/-- **Open** a token at `now`: the payload and expiry iff it is authentic under
`k`, sealed for `p`, and unexpired. -/
@[expose] def openAt (k : SealKey p alg) (token : String) (now : Nat) :
    Except Sealed.SealError TokenPayload :=
  Sealed.openOver (Raw.openssl alg) alg k.key.bytes p token now

/-- Round trip, relative to `Aead.Raw.opensslLawful`. -/
theorem openAt_seal (k : SealKey p alg) (n : Nonce) (payload : String) {e now : Nat}
    (hf : Sealed.Fits p payload e) (hn : now < e) :
    k.openAt (k.seal n payload e) now = .ok ⟨payload, e⟩ :=
  Sealed.openOver_sealOver (Raw.opensslLawful alg) k.key.size_eq alg n p payload hf hn

/-- Expiry, relative to `Aead.Raw.opensslLawful`. -/
theorem openAt_seal_expired (k : SealKey p alg) (n : Nonce) (payload : String) {e now : Nat}
    (hf : Sealed.Fits p payload e) (he : e ≤ now) :
    k.openAt (k.seal n payload e) now = .error (.expired e) :=
  Sealed.openOver_sealOver_expired (Raw.opensslLawful alg) k.key.size_eq alg n p payload hf he

/-- **A key of one purpose never opens another purpose's token, even if the
two keys were the same bytes** — relative to `Aead.Raw.opensslLawful` only.
(When the bytes differ, as `deriveSeal` makes them, the token does not open at
all: the computational half.) -/
theorem openAt_other_purpose {q : Purpose} (k : SealKey p alg) (k' : SealKey q alg)
    (hb : k'.key.bytes = k.key.bytes) (hpq : p ≠ q) (n : Nonce) (payload : String)
    {e : Nat} (now : Nat) (hf : Sealed.Fits p payload e) :
    k'.openAt (k.seal n payload e) now = .error .wrongPurpose := by
  unfold openAt «seal»
  rw [hb]
  exact Sealed.openOver_refuses_other_purpose (Raw.opensslLawful alg) k.key.size_eq alg n hpq
    payload now hf

/-- **Only `k`'s sealings are accepted**, relative to `Aead.Raw.opensslLawful`. -/
theorem openAt_accepts_only_seals (k : SealKey p alg) {tok : String} {now : Nat}
    {v : TokenPayload} (h : k.openAt tok now = .ok v) :
    ∃ nb, now < v.expiresAt ∧
      tok = Rfc4648.encodeString .base64urlUnpadded
        (Sealed.frame alg ⟨nb, (Raw.openssl alg).encrypt k.key.bytes nb (Sealed.aad alg)
          (Sealed.encodePlain v.expiresAt p.label.toUTF8 v.payload.toUTF8)⟩) :=
  Sealed.openOver_accepts_only_seals (Raw.opensslLawful alg) alg _ h

/-- **No `signToken` token opens**, under any key — no axiom at all. -/
theorem openAt_signToken (k : SealKey p alg) {q : Purpose} (m : MacKey q) (payload : String)
    (e now : Nat) : k.openAt (signToken m payload e) now = .error .malformed :=
  Sealed.openOver_refuses_signToken _ _ _ _ m payload e now

/-- **No token of another algorithm's format opens** — under any key of any
purpose, no axiom at all. A cookie sealed by the ChaCha20-Poly1305 release is
`malformed` to an AES-256-GCM reader: its holder signs in again. -/
theorem openAt_other_alg {q : Purpose} {alg' : Aead.Alg} (k : SealKey p alg) (k' : SealKey q alg')
    (h : alg' ≠ alg) (n : Nonce) (payload : String) (e now : Nat) :
    k.openAt (k'.seal n payload e) now = .error .malformed :=
  Sealed.openOver_refuses_other_alg h _ _ _ _ _ _ n payload e now

end SealKey

end Crypto
