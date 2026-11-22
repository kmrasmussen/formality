-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Sealed.Core
public import Crypto.Prim.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Sealed.Core
import all Crypto.Prim.Core

public section

/-!
# Opening a sealed token through the crypto effect

A guard that reads a session cookie must open an AES-256-GCM box. Natively
that is `SealKey.openAt` (OpenSSL in process); on a Cloudflare Worker it is an
operation the host answers (`Crypto.Prim.Op.aeadOpen`, WebCrypto's `decrypt`
under the non-extractable key derived for the purpose). **`openBy` is the
reader written once over any host** — everything `Sealed.openOver` does, with
the one AEAD call asked of the host — and links no OpenSSL.

What is proved, so that a guard built on it (the session layer's session guard
as a program, slice 2) inherits the format's theorems on every host:

* `openBy_correct` — at every host whose answers are correct
  (`Prim.Answers std keyOf`, in `Id`), `openBy` IS `openOver std.aesGcm
  .aes256Gcm (keyOf p)`: the specification's reader. So `openOver_sealOver`,
  `openOver_refuses_other_purpose`, `openOver_accepts_only_seals`,
  `openOver_refuses_other_alg` and `openOver_unissued_forgery` hold of the
  token a Worker read.
* `openBy_refuses_before_asking` — a token that is not this format's (bad
  base64url, another version byte, too short) is refused **without asking the
  host anything**: in every monad, the answer is `pure (.error .malformed)`.
  The host is never handed attacker bytes that are not a box.

Natively `openBy` at OpenSSL's answer is `SealKey.openAt`
(`Crypto.Prim.Openssl.openBy_native`): the regression pin that a guard moved
onto the effect reads exactly the cookies it read before.
-/

namespace Crypto
namespace Sealed

open Aead

/-- **What `openOver` does after the AEAD answered**: layout, purpose, expiry,
UTF-8 — a pure function of the purpose, the instant and the AEAD's answer. -/
def afterOpen (p : Purpose) (now : Nat) : Option ByteArray → Except SealError TokenPayload
  | none => .error .unauthentic
  | some pt =>
    match decodePlain pt with
    | none => .error .badLayout
    | some (e, l, s) =>
      if l ≠ p.label.toUTF8 then .error .wrongPurpose
      else if e ≤ now then .error (.expired e)
      else match String.fromUTF8? s with
        | none => .error .badLayout
        | some st => .ok { payload := st, expiresAt := e }

/-- **`openOver` is the frame check, the AEAD, then `afterOpen`.** -/
theorem openOver_eq_afterOpen (sch : Raw.Scheme) (alg : Alg) (key : ByteArray) (p : Purpose)
    (token : String) (now : Nat) :
    openOver sch alg key p token now =
      match Rfc4648.decode .base64urlUnpadded token with
      | none => .error .malformed
      | some raw =>
        match unframe alg raw with
        | none => .error .malformed
        | some box => afterOpen p now (sch.openBox key (aad alg) box) := by
  unfold openOver
  cases Rfc4648.decode .base64urlUnpadded token with
  | none => rfl
  | some raw =>
    simp only
    cases unframe alg raw with
    | none => rfl
    | some box =>
      simp only
      cases sch.openBox key (aad alg) box <;> rfl

variable {M : Type → Type} [Monad M]

/-- **Open a sealed token of the portable format (AES-256-GCM), the AEAD asked
of a crypto host.** The checks `openOver` makes, in its order: base64url, the
version byte and length (no host asked), then ONE `aeadOpen` under the
purpose's key, then `afterOpen`. -/
def openBy (ask : (o : Prim.Op) → o.draws = false → M o.Ret) (p : Purpose) (token : String)
    (now : Nat) : M (Except SealError TokenPayload) :=
  match Rfc4648.decode .base64urlUnpadded token with
  | none => pure (.error .malformed)
  | some raw =>
    match unframe .aes256Gcm raw with
    | none => pure (.error .malformed)
    | some box => afterOpen p now <$> ask (.aeadOpen p (aad .aes256Gcm) box) rfl

/-- **A token that is not a box of this format is refused without asking the
host** — in every monad, for every host. -/
theorem openBy_refuses_before_asking (ask : (o : Prim.Op) → o.draws = false → M o.Ret)
    (p : Purpose) (token : String) (now : Nat)
    (h : ∀ raw, Rfc4648.decode .base64urlUnpadded token = some raw → unframe .aes256Gcm raw = none) :
    openBy ask p token now = pure (.error .malformed) := by
  unfold openBy
  cases hd : Rfc4648.decode .base64urlUnpadded token with
  | none => rfl
  | some raw => simp only [h raw hd]

/-- **At every correct host, `openBy` is the specification's reader**: when
every answer is `Prim.Answers std keyOf`'s, opening through the host is
`openOver std.aesGcm .aes256Gcm (keyOf p)`. -/
theorem openBy_correct {std : Prim.Impl} {keyOf : Purpose → ByteArray}
    (ask : (o : Prim.Op) → o.draws = false → Id o.Ret)
    (hc : ∀ o h, Prim.Answers std keyOf o (ask o h)) (p : Purpose) (token : String) (now : Nat) :
    Id.run (openBy ask p token now) = openOver std.aesGcm .aes256Gcm (keyOf p) p token now := by
  rw [openOver_eq_afterOpen]
  unfold openBy
  cases Rfc4648.decode .base64urlUnpadded token with
  | none => rfl
  | some raw =>
    simp only
    cases unframe .aes256Gcm raw with
    | none => rfl
    | some box =>
      have ha : ask (.aeadOpen p (aad .aes256Gcm) box) rfl =
          std.aesGcm.openBox (keyOf p) (aad .aes256Gcm) box :=
        hc (.aeadOpen p (aad .aes256Gcm) box) rfl
      show afterOpen p now (ask (.aeadOpen p (aad .aes256Gcm) box) rfl) = _
      rw [ha]

end Sealed
end Crypto
