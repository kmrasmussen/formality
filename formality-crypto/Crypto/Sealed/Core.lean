-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Aead.Core
public import Crypto.Purpose
public import Crypto.TokenPayload
public import Rfc4648
public import Spec
import all Init.Data.String.Defs
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Aead.Core
import all Crypto.Purpose
import all Crypto.TokenPayload

public section

/-!
# Sealed tokens — the format and its opener, over any AEAD

**This is the half of `Crypto.Sealed` that links no OpenSSL**: the format, `sealOver`/`openOver` over any `Aead.Raw.Scheme`, and
every theorem about them — what a Cloudflare Worker runs to read a cookie
(opening the box itself is the host's `aeadOpen`, `Crypto.Prim.Op`).
`Crypto.Sealed` adds the purpose-bound keys (`SealKey`, derived from a
`RootKey` with OpenSSL's HMAC) and the refusal of the signed format
(`openOver_refuses_signToken`, which needs `Crypto.Token`). Every name is
unchanged; `Crypto.Sealed` imports this.

Until this split `Crypto.Sealed` imported `Crypto.Token` and `Crypto.MacKey`
(whose C names `lean_hmac_sha256`), so a Worker could not link the opener at
all — the wall this package met at its first slice.

## What a sealed token is

`Crypto.signToken`'s counterpart for a token whose contents are nobody's
business but the issuer's: the payload and its expiry are **encrypted and
authenticated** (AEAD, `Crypto.Aead`), not merely MAC'd. Written for RFC 6265
§8.3 — *"Servers SHOULD encrypt and sign the contents of cookies (using
whatever format the server desires)"* — and general: any stateless token a
server hands out and later takes back.

## The format

```
token     = base64url-unpadded( version ‖ nonce ‖ AEAD(key, nonce, aad, plaintext) )
version   = 0x01 (ChaCha20-Poly1305) | 0x02 (AES-256-GCM)           (`Sealed.version`)
aad       = "formality-crypto/sealed-token/v1" | "…/v2"             (`Sealed.aad`)
plaintext = be64 expiresAt ‖ be64 |label| ‖ label ‖ payload       (label = purpose)
```

* **The first byte, in the clear, is the format number — one per AEAD**, and
  the associated data carries it again, so the tag binds it. Format `1` is
  the 2026-11-07 format (ChaCha20-Poly1305), byte for byte; format `2` is the
  same layout under AES-256-GCM, every cookie's since 2026-11-12.
  A token of any other format is refused as `malformed`
  *before* anything is opened — a theorem (`openOver_refuses_other_version`,
  `openOver_refuses_other_alg`, with `formatSpec`'s version-blind reader as
  the rejected counter), not a tag collision being infeasible. A future
  layout (a key epoch, say) takes a new number.
* **The nonce is in the clear**, as an AEAD nonce may be; the key is per
  purpose (`SealKey p alg`, HKDF with the purpose in `info`).
* **The purpose label is in the PLAINTEXT**, as an MCP server's
  `requestState` puts its binding there, and for the same reason: opening a
  token for purpose `p` as purpose `q ≠ p` is then refused by AEAD
  **correctness alone** — opening recovers exactly the label that was sealed,
  and the comparison refuses (`openOver_refuses_other_purpose`). That holds for
  *every* key, so it does not rest on the two purposes' keys being independent.
  Distinct keys (HKDF, `Purpose.info_inj`) are the second, computational,
  layer: under a different key the token does not open at all.
* **The expiry is in the plaintext**: authenticated, and unreadable.
* **base64url without padding**, so the token is a `cookie-octet` string
  (RFC 6265 §4.1.1) and contains no `.` — which is how a token of the old
  `signToken` format (`payload.tag`) is told apart: every one of them is
  refused (`openOver_refuses_signToken`).

The `plaintext` layout is an MCP server's `StateCodec` with the purpose as
the binding; it is duplicated here rather than imported (this package is below
an MCP server). Moving `requestState` onto this module is a follow-up.

## What is proved, for every lawful AEAD

Stated over `Aead.Raw.Scheme.Lawful` (the two functional AEAD laws), so they
hold of OpenSSL's ChaCha20-Poly1305 and AES-256-GCM through exactly one named
axiom, `Crypto.Aead.Raw.opensslLawful`, and of the identity model
`Aead.Raw.transparent` with no axiom at all:

* `openOver_sealOver` — round trip: a token opens, before its expiry, to the
  payload and expiry sealed into it;
* `openOver_sealOver_expired` — at or after its expiry it is refused;
* `openOver_refuses_other_purpose` — sealed for `p`, refused as `q ≠ p`;
* `openOver_accepts_only_seals` — anything accepted IS, character for
  character, the encoding of a sealing under this key of this purpose, this
  payload and an expiry after `now`;
* `openOver_refuses_signToken` (in `Crypto.Sealed`, which imports the signed
  format) — the previous (HMAC-only) format is refused;
* `openOver_refuses_other_alg` — another AEAD's format is refused, for every
  scheme and key on both sides (no lawfulness needed);
* `openOver_unissued_forgery` — an accepted token the issuer did not issue is
  an INT-CTXT win (`Aead.Raw.Scheme.Forgery`) against the AEAD under the key:
  authenticity, stated as a reduction;
* `freshNonceSpec`, `purposeSpec`, `formatSpec` — `Formality.Spec`s whose
  counters are the fixed nonce, the opener that skips the purpose check, and
  the opener that skips the version byte.

## What is assumed, and not stated as an axiom

**Confidentiality (IND-CPA) and integrity of ciphertexts (INT-CTXT) of the
AEAD**: that, without the key, a token reveals nothing about its plaintext but
its length, and that nobody can produce a new token `open` accepts. Both are
computational — statements about a bounded adversary's advantage — and
Lean's logic has no adversary; stated as functional axioms they would be false
(tag collisions exist; they are infeasible to find). `Aead.lean` records the
same refusal. So the security reading of the theorems above is:

> *Assumption (AEAD security).* ChaCha20-Poly1305 / AES-256-GCM, as OpenSSL
> implements them, are IND-CPA and INT-CTXT secure for at most 2³² sealings
> under one key with uniformly random 96-bit nonces (RFC 8439 §4, NIST
> SP 800-38D §8.3); and HMAC-SHA256 is a PRF, so HKDF keys under distinct
> `info` are independent (RFC 5869, Krawczyk 2010).

Under it, `openOver_accepts_only_seals` reads as "only the key holder made
this token", and a token reveals its length — which is `1 + 12 + 16 + 16 +
|label| + |payload|` bytes before base64url, a function of the payload's
length and nothing else.

**What the length does reveal**, stated so nobody mistakes "encrypted" for
"says nothing": the payload's byte length, to the byte. A session for a long
display name is a longer cookie. Padding to a bucket would hide it; it is not
done.

The nonce budget is the module docstring of `Crypto.Aead`: rotate a key before
2³² sealings. This module does not count them.
-/

namespace Crypto

open Aead

namespace Sealed

/-! ## The plaintext layout (an MCP server's `StateCodec`, with both round trips)

**What is exposed here, and why** (spelling is interface, readers are hidden
behind their laws). The *writer* of the token —
`be64`, `encodePlain`, `version`, `versionByte`, `aad`, `frame`, `plaintext`,
`encodeBox`, `sealOver` — is exposed: its exact output is the format, which a
native server and a Worker (framing its own `aeadSeal` answer with
`encodeBox`) must spell byte for byte alike, and a cookie sealed by one deploy
is read by the next. The *readers* — `unBe64`, `decodePlain`, `unframe`,
`openOver`, `tokenNonce` — are hidden, reached through the round trips
(`unBe64_be64`, `decodePlain_encodePlain`, `unframe_frame`,
`openOver_sealOver`) and the refusal theorems. -/

/-- 64-bit big-endian. Values ≥ 2⁶⁴ wrap; every theorem assumes `< 2⁶⁴`.
`@[expose]`: spelling (the token's bytes). -/
@[expose] def be64 (n : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat (n / 2^56), UInt8.ofNat (n / 2^48), UInt8.ofNat (n / 2^40),
     UInt8.ofNat (n / 2^32), UInt8.ofNat (n / 2^24), UInt8.ofNat (n / 2^16),
     UInt8.ofNat (n / 2^8), UInt8.ofNat n]⟩

/-- Read exactly eight bytes, big-endian. -/
def unBe64 (b : ByteArray) : Option Nat :=
  match b.data.toList with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    some (b0.toNat * 2^56 + b1.toNat * 2^48 + b2.toNat * 2^40 + b3.toNat * 2^32 +
      b4.toNat * 2^24 + b5.toNat * 2^16 + b6.toNat * 2^8 + b7.toNat)
  | _ => none

theorem size_be64 (n : Nat) : (be64 n).size = 8 := (rfl)

theorem unBe64_be64 {n : Nat} (h : n < 2^64) : unBe64 (be64 n) = some n := by
  simp only [unBe64, be64, UInt8.toNat_ofNat', Option.some.injEq]
  omega

theorem be64_of_unBe64 {b : ByteArray} {n : Nat} (h : unBe64 b = some n) : be64 n = b := by
  unfold unBe64 at h
  split at h
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 hl
    simp only [Option.some.injEq] at h
    subst h
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [hl]
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
    have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
    simp only [be64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)
  · cases h

/-- `be64 expiresAt ‖ be64 |label| ‖ label ‖ payload`. `@[expose]`: spelling. -/
@[expose] def encodePlain (expiresAt : Nat) (label payload : ByteArray) : ByteArray :=
  be64 expiresAt ++ (be64 label.size ++ (label ++ payload))

def decodePlain (pt : ByteArray) : Option (Nat × ByteArray × ByteArray) := do
  let e ← unBe64 (pt.extract 0 8)
  let l ← unBe64 (pt.extract 8 16)
  if 16 + l ≤ pt.size then some (e, pt.extract 16 (16 + l), pt.extract (16 + l) pt.size)
  else none

theorem size_encodePlain (e : Nat) (l s : ByteArray) :
    (encodePlain e l s).size = 16 + l.size + s.size := by
  simp only [encodePlain, ByteArray.size_append, size_be64]; omega

theorem decodePlain_encodePlain {e : Nat} {b s : ByteArray} (he : e < 2^64)
    (hb : b.size < 2^64) : decodePlain (encodePlain e b s) = some (e, b, s) := by
  have hsz := size_encodePlain e b s
  have h1 : (encodePlain e b s).extract 0 8 = be64 e :=
    ByteArray.extract_append_eq_left (size_be64 e).symm
  have h2 : (encodePlain e b s).extract 8 16 = be64 b.size := by
    unfold encodePlain
    rw [ByteArray.extract_append_size_add' (i := 0) (j := 8) (size_be64 e).symm]
    exact ByteArray.extract_append_eq_left (size_be64 _).symm
  have h3 : (encodePlain e b s).extract 16 (16 + b.size) = b := by
    unfold encodePlain
    rw [show (16 : Nat) = 8 + 8 from rfl, Nat.add_assoc,
      ByteArray.extract_append_size_add' (i := 8) (j := 8 + b.size) (size_be64 e).symm,
      ByteArray.extract_append_size_add' (i := 0) (j := b.size) (size_be64 _).symm]
    exact ByteArray.extract_append_eq_left rfl
  have h4 : (encodePlain e b s).extract (16 + b.size) (encodePlain e b s).size = s := by
    rw [hsz]
    unfold encodePlain
    rw [show (16 : Nat) = 8 + 8 from rfl, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
      ByteArray.extract_append_size_add' (size_be64 e).symm,
      ByteArray.extract_append_size_add' (size_be64 _).symm]
    exact ByteArray.extract_append_eq_right rfl rfl
  have hle : 16 + b.size ≤ (encodePlain e b s).size := by omega
  simp only [decodePlain, h1, h2, unBe64_be64 he, unBe64_be64 hb, h3, h4, hle,
    bind, Option.bind, ite_true]

theorem encodePlain_of_decodePlain {pt : ByteArray} {e : Nat} {b s : ByteArray}
    (h : decodePlain pt = some (e, b, s)) : encodePlain e b s = pt := by
  unfold decodePlain at h
  cases he : unBe64 (pt.extract 0 8) with
  | none => simp [he, bind, Option.bind] at h
  | some e' =>
  cases hl : unBe64 (pt.extract 8 16) with
  | none => simp [he, hl, bind, Option.bind] at h
  | some l =>
  simp only [he, hl, bind, Option.bind] at h
  by_cases hle : 16 + l ≤ pt.size
  · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have he8 := be64_of_unBe64 he
    have hl8 := be64_of_unBe64 hl
    have hbs : (pt.extract 16 (16 + l)).size = l := by
      simp [ByteArray.size_extract]; omega
    unfold encodePlain
    rw [he8, hbs, hl8]
    rw [← ByteArray.extract_eq_extract_append_extract (16 + l) (by omega) (by omega),
      ← ByteArray.extract_eq_extract_append_extract 16 (by omega) (by omega),
      ← ByteArray.extract_eq_extract_append_extract 8 (by omega) (by omega),
      ByteArray.extract_zero_size]
  · simp [hle] at h

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

theorem toUTF8_of_fromUTF8? {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    s.toUTF8 = b := by
  unfold String.fromUTF8? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

/-! ## The frame: a version byte, then the box -/

/-- **The format number: one per AEAD.** The token's first byte, in the
clear. `1` is the format of 2026-11-07 (ChaCha20-Poly1305), byte for byte;
`2` is the same layout under AES-256-GCM (2026-11-12). A reader
for one algorithm refuses the other's tokens on this byte, before any key or
AEAD is consulted (`openOver_refuses_other_alg`): an old cookie is *another
format*, never a candidate ciphertext. A future layout (a key epoch, say)
takes a new number. `@[expose]`: spelling (the clear first byte). -/
@[expose] def version : Alg → UInt8
  | .chacha20Poly1305 => 1
  | .aes256Gcm => 2

theorem version_inj {a b : Alg} (h : version a = version b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [version] at h)

/-- The format version, the token's first byte. `@[expose]`: spelling. -/
@[expose] def versionByte (alg : Alg) : ByteArray := ⟨#[version alg]⟩

/-- The associated data a token of `alg`'s format is authenticated with: the
format number again, so the clear first byte is also bound by the tag. For
ChaCha20-Poly1305 it is the 2026-11-07 string, unchanged. A layout change
takes a new `version`, which changes both.

**Defense in depth, and only that.** No theorem here rests on the two
formats having different associated data: the version byte is checked before
the AEAD is consulted, and the two formats' keys differ (`KeyUse`). The
mutation "one AAD for both formats" builds (checked 2026-11-12); that is
stated rather than pinned by a theorem nothing needs. `@[expose]`: spelling
(what both hosts authenticate). -/
@[expose] def aad : Alg → ByteArray
  | .chacha20Poly1305 => "formality-crypto/sealed-token/v1".toUTF8
  | .aes256Gcm => "formality-crypto/sealed-token/v2".toUTF8

theorem aad_size (alg : Alg) : (aad alg).size ≤ maxInputBytes := by
  cases alg <;> (simp [aad, maxInputBytes, String.size_toByteArray]; decide)

/-- `version ‖ nonce ‖ ciphertext ‖ tag`. `@[expose]`: spelling. -/
@[expose] def frame (alg : Alg) (b : Box) : ByteArray := versionByte alg ++ b.toBytes

/-- The box inside a frame of `alg`'s version; `none` for any other first byte. -/
def unframe (alg : Alg) (raw : ByteArray) : Option Box :=
  if raw.extract 0 1 = versionByte alg then Box.ofBytes? (raw.extract 1 raw.size) else none

theorem frame_extract_version (alg : Alg) (b : Box) :
    (frame alg b).extract 0 1 = versionByte alg :=
  ByteArray.extract_append_eq_left rfl

theorem unframe_frame {alg : Alg} {b : Box} (hn : b.nonce.size = nonceBytes) :
    unframe alg (frame alg b) = some b := by
  have h1 : (frame alg b).extract 1 (frame alg b).size = b.toBytes :=
    ByteArray.extract_append_eq_right rfl (by simp [frame, ByteArray.size_append])
  simp only [unframe, frame_extract_version, h1, ite_true, Box.ofBytes?_toBytes hn]

theorem frame_of_unframe {alg : Alg} {raw : ByteArray} {b : Box} (h : unframe alg raw = some b) :
    frame alg b = raw := by
  unfold unframe at h
  split at h
  · rename_i hv
    have hsz : 1 ≤ raw.size := by
      have := congrArg ByteArray.size hv
      simp only [ByteArray.size_extract] at this
      have : (versionByte alg).size = 1 := rfl
      omega
    unfold frame
    rw [Box.toBytes_of_ofBytes? h, ← hv,
      ← ByteArray.extract_eq_extract_append_extract 1 (by omega) (by omega),
      ByteArray.extract_zero_size]
  · cases h

/-- **A frame of one format never unframes as another's** — whatever the box. -/
theorem unframe_frame_other {a b : Alg} (hab : a ≠ b) (bx : Box) :
    unframe b (frame a bx) = none := by
  have hv : versionByte a ≠ versionByte b := fun h =>
    hab (version_inj (by simpa [versionByte] using congrArg (·.data.toList) h))
  simp [unframe, frame_extract_version, hv]

/-- What `sealBox` makes always unframes back: its nonce is a `Nonce`. -/
theorem unframe_sealBox (alg : Alg) (sch : Raw.Scheme) (key : ByteArray) (n : Nonce)
    (a pt : ByteArray) :
    unframe alg (frame alg (sch.sealBox key n a pt)) = some (sch.sealBox key n a pt) :=
  unframe_frame n.size_eq

/-- The nonce a framed box carries sits at bytes 1–12. -/
theorem frame_extract_nonce {alg : Alg} {b : Box} (hn : b.nonce.size = nonceBytes) :
    (frame alg b).extract 1 (1 + nonceBytes) = b.nonce := by
  have := ByteArray.extract_append_size_add' (a := versionByte alg) (b := b.toBytes)
    (i := 0) (j := nonceBytes) (k := 1) rfl
  simp only [Nat.add_zero] at this
  rw [frame, this]
  exact ByteArray.extract_append_eq_left hn.symm

/-! ## Sealing and opening, over any AEAD scheme -/

/-- Why a sealed token was refused. Callers treat every case the same way
(reject) and must not tell the client which one it was. -/
inductive SealError where
  /-- Not unpadded base64url, not this format's version byte, or too short to
  hold a nonce. Every token of `Crypto.signToken`'s format lands here. -/
  | malformed
  /-- The AEAD refused it: wrong key, wrong AAD, or tampered with. -/
  | unauthentic
  /-- It opened, but the plaintext is not this layout (or the payload is not
  UTF-8). Only a key holder can produce one. -/
  | badLayout
  /-- It opened, to a token sealed for another purpose. -/
  | wrongPurpose
  /-- Authentic, for this purpose, and expired at this instant. -/
  | expired (expiredAt : Nat)
  deriving Repr, @[expose] DecidableEq, Inhabited

def SealError.toString : SealError → String
  | .malformed => "malformed sealed token"
  | .unauthentic => "sealed token failed authentication"
  | .badLayout => "malformed sealed plaintext"
  | .wrongPurpose => "sealed token is for another purpose"
  | .expired t => s!"sealed token expired at {t}"

instance : ToString SealError := ⟨SealError.toString⟩

/-- What is sealed: `be64 expiresAt ‖ be64 |label| ‖ label ‖ payload`.
`@[expose]`: spelling. -/
@[expose] def plaintext (p : Purpose) (payload : String) (expiresAt : Nat) : ByteArray :=
  encodePlain expiresAt p.label.toUTF8 payload.toUTF8

/-- A sealed box, as a token of `alg`'s format. Separate from `sealOver` so
that a host which seals with a nonce it draws itself (a Worker's
`crypto.subtle.encrypt`, `Crypto.Prim.Op.aeadSeal`) frames its answer with
the same function: `sealOver_eq_encodeBox`. `@[expose]`: spelling — the
two hosts' tokens are one function's output. -/
@[expose] def encodeBox (alg : Alg) (b : Box) : String :=
  Rfc4648.encodeString .base64urlUnpadded (frame alg b)

/-- **Seal** `payload`, valid until `expiresAt`, for purpose `p`, under raw
`key` with scheme `sch` (which implements `alg`) and the FRESH nonce `n`. Production code calls
`SealKey.seal`; this is the construction the theorems are stated over.
`@[expose]`: spelling (the whole writer, so a test vector built from the
standard's parts is the token by `rfl`). -/
@[expose] def sealOver (sch : Raw.Scheme) (alg : Alg) (key : ByteArray) (p : Purpose) (n : Nonce)
    (payload : String) (expiresAt : Nat) : String :=
  encodeBox alg (sch.sealBox key n (aad alg) (plaintext p payload expiresAt))

/-- **Open** a token as purpose `p` at `now`. Checks, in order: base64url,
version and length, **authentication** (before anything inside is parsed),
layout, purpose, expiry, UTF-8. -/
def openOver (sch : Raw.Scheme) (alg : Alg) (key : ByteArray) (p : Purpose) (token : String)
    (now : Nat) : Except SealError TokenPayload :=
  match Rfc4648.decode .base64urlUnpadded token with
  | none => .error .malformed
  | some raw =>
  match unframe alg raw with
  | none => .error .malformed
  | some box =>
  match sch.openBox key (aad alg) box with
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

/-- What a sealing must fit: a 64-bit expiry and label length, and a
plaintext within the AEAD's 1 GiB input bound. -/
@[expose] def Fits (p : Purpose) (payload : String) (e : Nat) : Prop :=
  e < 2^64 ∧ p.label.toUTF8.size < 2^64 ∧
    (encodePlain e p.label.toUTF8 payload.toUTF8).size ≤ maxInputBytes

/-! ## The theorems, for every lawful scheme -/

section Lawful

variable {sch : Raw.Scheme} (hs : sch.Lawful) {key : ByteArray} (hk : key.size = keyBytes)
  (alg : Alg)
include hs hk

/-- **Round trip**: before its expiry, a token opens to what was sealed. -/
theorem openOver_sealOver (n : Nonce) (p : Purpose) (payload : String) {e now : Nat}
    (hf : Fits p payload e) (hn : now < e) :
    openOver sch alg key p (sealOver sch alg key p n payload e) now = .ok ⟨payload, e⟩ := by
  simp only [openOver, sealOver, encodeBox, plaintext, Rfc4648.decode_encodeString, unframe_sealBox,
    hs.openBox_sealBox hk n (aad_size alg) hf.2.2, decodePlain_encodePlain hf.1 hf.2.1,
    fromUTF8?_toUTF8, ne_eq, not_true_eq_false, ite_false, Nat.not_le.mpr hn]

/-- **Expiry**: at or after its expiry, an authentic token is refused. -/
theorem openOver_sealOver_expired (n : Nonce) (p : Purpose) (payload : String) {e now : Nat}
    (hf : Fits p payload e) (he : e ≤ now) :
    openOver sch alg key p (sealOver sch alg key p n payload e) now = .error (.expired e) := by
  simp only [openOver, sealOver, encodeBox, plaintext, Rfc4648.decode_encodeString, unframe_sealBox,
    hs.openBox_sealBox hk n (aad_size alg) hf.2.2, decodePlain_encodePlain hf.1 hf.2.1,
    ne_eq, not_true_eq_false, ite_false, he, ite_true]

/-- **Purpose binding**: a token sealed for `p` is refused as `q ≠ p` — under
the SAME key. From AEAD correctness alone: opening recovers the label that was
sealed, and it is not `q`'s. (Under a different key it does not open at all;
that half is the computational assumption.) -/
theorem openOver_refuses_other_purpose (n : Nonce) {p q : Purpose} (hpq : p ≠ q)
    (payload : String) {e : Nat} (now : Nat) (hf : Fits p payload e) :
    openOver sch alg key q (sealOver sch alg key p n payload e) now = .error .wrongPurpose := by
  have hl : p.label.toUTF8 ≠ q.label.toUTF8 := by
    intro h
    apply hpq
    cases p; cases q
    simp only [Purpose.mk.injEq]
    exact String.toByteArray_inj.mp h
  simp only [openOver, sealOver, encodeBox, plaintext, Rfc4648.decode_encodeString, unframe_sealBox,
    hs.openBox_sealBox hk n (aad_size alg) hf.2.2, decodePlain_encodePlain hf.1 hf.2.1,
    ne_eq, hl, not_false_eq_true, ite_true]

end Lawful

/-- **Only seals are accepted.** Whatever `openOver` accepts as `p` at `now`
is, character for character, the encoding of a sealing — under this key and
`aad` — of the layout carrying exactly `p`'s label, the payload returned and
an expiry after `now`. Not a token for another purpose, not an expired one,
not a second spelling of a good one. Needs only the second AEAD law. -/
theorem openOver_accepts_only_seals {sch : Raw.Scheme} (hs : sch.Lawful) (alg : Alg)
    (key : ByteArray) {p : Purpose} {now : Nat} {tok : String} {v : TokenPayload}
    (h : openOver sch alg key p tok now = .ok v) :
    ∃ nb, now < v.expiresAt ∧
      tok = Rfc4648.encodeString .base64urlUnpadded
        (frame alg ⟨nb, sch.encrypt key nb (aad alg)
          (encodePlain v.expiresAt p.label.toUTF8 v.payload.toUTF8)⟩) := by
  simp only [openOver] at h
  cases hd : Rfc4648.decode .base64urlUnpadded tok with
  | none => simp [hd] at h
  | some raw =>
  cases hbx : unframe alg raw with
  | none => simp [hd, hbx] at h
  | some box =>
  cases ho : sch.openBox key (aad alg) box with
  | none => simp [hd, hbx, ho] at h
  | some pt =>
  cases hp : decodePlain pt with
  | none => simp [hd, hbx, ho, hp] at h
  | some trip =>
  obtain ⟨e, lb, sb⟩ := trip
  simp only [hd, hbx, ho, hp] at h
  by_cases hlb : lb = p.label.toUTF8
  · by_cases hexp : e ≤ now
    · simp [hlb, hexp] at h
    · cases hu : String.fromUTF8? sb with
      | none => simp [hlb, hexp, hu] at h
      | some st =>
        simp only [hlb, hexp, hu, ne_eq, not_true_eq_false, ite_false, Except.ok.injEq] at h
        subst h
        subst hlb
        have hsb := toUTF8_of_fromUTF8? hu
        refine ⟨box.nonce, Nat.lt_of_not_le hexp, ?_⟩
        have hbox := hs.eq_of_openBox ho
        rw [← encodePlain_of_decodePlain hp, ← hsb] at hbox
        simp only
        rw [← hbox, frame_of_unframe hbx, Rfc4648.encodeString_of_decode hd]
  · rw [String.toUTF8_eq_toByteArray] at hlb
    simp [hlb] at h

/-! ## Other formats are refused, as a theorem -/

/-- **A token that is not this version is refused** before the AEAD is
consulted — for every scheme and key. -/
theorem openOver_refuses_other_version (sch : Raw.Scheme) (alg : Alg) (key : ByteArray)
    (p : Purpose) {tok : String} {raw : ByteArray} (now : Nat)
    (hd : Rfc4648.decode .base64urlUnpadded tok = some raw)
    (hv : raw.extract 0 1 ≠ versionByte alg) :
    openOver sch alg key p tok now = .error .malformed := by
  simp [openOver, hd, unframe, hv]

/-- **A token containing `.` is refused** — for every scheme, key and
purpose: `.` is no base64url character (`Rfc4648.base64urlUnpadded_no_dot`). -/
theorem openOver_refuses_dotted (sch : Raw.Scheme) (alg : Alg) (key : ByteArray) (p : Purpose)
    {tok : String} (now : Nat) (hdot : '.' ∈ tok.toList) :
    openOver sch alg key p tok now = .error .malformed := by
  cases hd : Rfc4648.decode .base64urlUnpadded tok with
  | none => simp [openOver, hd]
  | some raw => exact absurd hdot (Rfc4648.base64urlUnpadded_no_dot hd)

/-! ## Another algorithm's format is refused, as a theorem

The 2026-11-12 format change (ChaCha20-Poly1305 → AES-256-GCM) signs every
holder of an old token out. That it does so *cleanly* — the old token is
refused as `malformed` on its first byte, never handed to the AEAD as a
candidate ciphertext and never read as anything — is the next theorem, for
every scheme and key on both sides, with no axiom. -/

/-- The bytes after a frame's version byte are its box. -/
theorem frame_extract_rest (alg : Alg) (b : Box) :
    (frame alg b).extract 1 (frame alg b).size = b.toBytes :=
  ByteArray.extract_append_eq_right rfl (by simp [frame, ByteArray.size_append])

/-- `sealOver` is `encodeBox` of the sealed box — by definition, so a host
that draws the nonce itself and answers with the box makes the same token. -/
theorem sealOver_eq_encodeBox (sch : Raw.Scheme) (alg : Alg) (key : ByteArray) (p : Purpose)
    (n : Nonce) (payload : String) (e : Nat) :
    sealOver sch alg key p n payload e =
      encodeBox alg (sch.sealBox key n (aad alg) (plaintext p payload e)) := (rfl)

/-- **A token of one algorithm's format is `malformed` to a reader of
another's** — whatever scheme and key sealed it, whatever scheme and key
read it, for every purpose, payload, expiry and instant. -/
theorem openOver_refuses_other_alg {a b : Alg} (hab : a ≠ b) (sch sch' : Raw.Scheme)
    (key key' : ByteArray) (p p' : Purpose) (n : Nonce) (payload : String) (e now : Nat) :
    openOver sch' b key' p' (sealOver sch a key p n payload e) now = .error .malformed := by
  simp only [openOver, sealOver, encodeBox, Rfc4648.decode_encodeString, unframe_frame_other hab]

/-- An opening construction, as the theorems see it. -/
abbrev Opener :=
  Raw.Scheme → Alg → ByteArray → Purpose → String → Nat → Except SealError TokenPayload

/-- The property: an opener for `b` refuses every token sealed in another
algorithm's format as `malformed`, for every scheme and key on both sides. -/
@[expose] def RefusesOtherFormats (O : Opener) : Prop :=
  ∀ (a b : Alg), a ≠ b → ∀ (sch sch' : Raw.Scheme) (key key' : ByteArray) (p p' : Purpose)
    (n : Nonce) (payload : String) (e now : Nat),
    O sch' b key' p' (sealOver sch a key p n payload e) now = .error .malformed

/-- **The plausible wrong reader**: skip the version byte without reading it,
because "the AEAD refuses an old token anyway — it is under another key".
True of keys `deriveSeal` makes for distinct algorithms (the `KeyUse` octet
differs), so it would pass every test against real keys. It hands the old
token to the AEAD as a candidate, so its refusal rests on the computational
assumption, and under any key that opens it the legacy cookie is READ. -/
def versionBlindOpenOver : Opener := fun sch alg key p token now =>
  match Rfc4648.decode .base64urlUnpadded token with
  | none => .error .malformed
  | some raw =>
  match Box.ofBytes? (raw.extract 1 raw.size) with
  | none => .error .malformed
  | some box =>
  match sch.openBox key (aad alg) box with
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

theorem openOver_refusesOtherFormats : RefusesOtherFormats openOver :=
  fun _ _ hab sch sch' key key' p p' n payload e now =>
    openOver_refuses_other_alg hab sch sch' key key' p p' n payload e now

theorem versionBlind_violates : ¬ RefusesOtherFormats versionBlindOpenOver := by
  intro h
  obtain ⟨n, _⟩ := Nonce.exists_ne ByteArray.empty
  have hf : Fits ⟨"a"⟩ "" 1 := by
    refine ⟨by decide, by decide, ?_⟩
    rw [size_encodePlain]
    decide
  have hb : ∀ s, Box.ofBytes? (Box.toBytes ⟨n.bytes, s⟩) = some ⟨n.bytes, s⟩ :=
    fun _ => Box.ofBytes?_toBytes n.size_eq
  have := h .chacha20Poly1305 .aes256Gcm (by decide) Raw.transparent Raw.transparent
    ByteArray.empty ByteArray.empty ⟨"a"⟩ ⟨"a"⟩ n "" 1 0
  simp only [versionBlindOpenOver, sealOver, encodeBox, plaintext, Rfc4648.decode_encodeString,
    frame_extract_rest, Raw.Scheme.openBox, Raw.Scheme.sealBox, hb,
    Raw.transparent, decodePlain_encodePlain hf.1 hf.2.1, fromUTF8?_toUTF8] at this
  simp at this

/-- **The format check has teeth**: the real reader refuses another
algorithm's token on its first byte; the version-blind one reads it. -/
def formatSpec : Formality.Spec Opener :=
  { prop := RefusesOtherFormats
    impl := openOver
    satisfies := openOver_refusesOtherFormats
    counter := versionBlindOpenOver
    rejects := versionBlind_violates }

/-! ## Authenticity as a reduction: an accepted token nobody issued is an INT-CTXT win

`Aead.Raw.Scheme.Forgery` is the INT-CTXT game's winning condition. The next
theorem is the token construction's security, stated as what it can be in
this logic: **every token `openOver` accepts that the issuer did not issue is
a forgery against the AEAD under the issuer's key** — its box opens, and the
encryption oracle never returned it. No lawfulness is needed: the token's
encoding is one-to-one (`Rfc4648.encodeString_of_decode`, `frame_of_unframe`),
so a token is issued exactly when its box is. Under INT-CTXT (assumed, prose,
`Crypto.Aead.Core`) such a box is found with negligible probability. -/

/-- **Breaking a sealed token is winning INT-CTXT.** `issued` is the AEAD
oracle's transcript under `key`. If `openOver` accepts `tok`, and no issued
box with this format's associated data encodes to `tok`, then `tok` decodes
to the frame of a box that is an INT-CTXT forgery. -/
theorem openOver_unissued_forgery {sch : Raw.Scheme} (alg : Alg) (key : ByteArray)
    (issued : List (ByteArray × Box)) {p : Purpose} {now : Nat} {tok : String} {v : TokenPayload}
    (h : openOver sch alg key p tok now = .ok v)
    (hnew : ∀ x ∈ issued, x.1 = aad alg → tok ≠ encodeBox alg x.2) :
    ∃ b, Rfc4648.decode .base64urlUnpadded tok = some (frame alg b) ∧
      sch.Forgery key issued (aad alg) b := by
  simp only [openOver] at h
  cases hd : Rfc4648.decode .base64urlUnpadded tok with
  | none => simp [hd] at h
  | some raw =>
  cases hbx : unframe alg raw with
  | none => simp [hd, hbx] at h
  | some box =>
  cases ho : sch.openBox key (aad alg) box with
  | none => simp [hd, hbx, ho] at h
  | some pt =>
  refine ⟨box, by rw [frame_of_unframe hbx], by simp [ho], fun hmem => ?_⟩
  apply hnew _ hmem rfl
  simp only [encodeBox]
  rw [frame_of_unframe hbx, Rfc4648.encodeString_of_decode hd]

/-! ## Teeth: the nonce, and the purpose check -/

/-- A sealing construction, as the theorems see it. -/
abbrev Sealer := Raw.Scheme → Alg → ByteArray → Purpose → Nonce → String → Nat → String

/-- The nonce a token carries on the wire. -/
def tokenNonce (tok : String) : Option ByteArray :=
  (Rfc4648.decode .base64urlUnpadded tok).map (·.extract 1 (1 + nonceBytes))

/-- The property: the token carries the fresh nonce the sealer was handed.
With `Nonce` having no source but the CSPRNG and one draw per sealing at the
`IO` edge, this is what makes every sealing's nonce fresh. -/
@[expose] def UsesFreshNonce (C : Sealer) : Prop :=
  ∀ sch alg k p (n : Nonce) payload e, tokenNonce (C sch alg k p n payload e) = some n.bytes

def zeroNonceBytes : ByteArray := ⟨Array.replicate 12 0⟩

/-- **The plausible wrong design**: a constant nonce ("the key is secret, so
the nonce need not be"). Two cookies under one key and one nonce leak their
XOR, and — under AES-GCM — the GHASH subkey, so forgery under that key. It
must go around the typed API — `Nonce` cannot be built by hand — so it calls
the raw scheme. -/
def fixedNonceSealOver : Sealer := fun sch alg k p _ payload e =>
  encodeBox alg ⟨zeroNonceBytes, sch.encrypt k zeroNonceBytes (aad alg) (plaintext p payload e)⟩

theorem sealOver_uses_fresh_nonce : UsesFreshNonce sealOver := by
  intro sch alg k p n payload e
  simp only [tokenNonce, sealOver, encodeBox, Rfc4648.decode_encodeString, Option.map_some]
  rw [frame_extract_nonce n.size_eq]
  rfl

theorem fixedNonce_violates : ¬ UsesFreshNonce fixedNonceSealOver := by
  intro h
  obtain ⟨n, hn⟩ := Nonce.exists_ne zeroNonceBytes
  have := h Raw.transparent .aes256Gcm ByteArray.empty ⟨""⟩ n "" 1
  simp only [tokenNonce, fixedNonceSealOver, encodeBox, Rfc4648.decode_encodeString,
    Option.map_some, Option.some.injEq] at this
  rw [frame_extract_nonce (b := ⟨zeroNonceBytes, _⟩) rfl] at this
  exact hn this.symm

/-- **The nonce discipline has teeth**: the real construction puts the fresh
nonce on the wire; the fixed-nonce construction does not. -/
def freshNonceSpec : Formality.Spec Sealer :=
  { prop := UsesFreshNonce
    impl := sealOver
    satisfies := sealOver_uses_fresh_nonce
    counter := fixedNonceSealOver
    rejects := fixedNonce_violates }

/-- The property: under the same key, an opener for `q` accepts no token
sealed for any other purpose `p` — for every lawful scheme. -/
@[expose] def BindsPurpose (O : Opener) : Prop :=
  ∀ sch, sch.Lawful → ∀ alg k, k.size = keyBytes → ∀ (n : Nonce) (p q : Purpose) payload e now,
    p ≠ q → Fits p payload e → ∀ v, O sch alg k q (sealOver sch alg k p n payload e) now ≠ .ok v

/-- **The plausible wrong design**: skip the purpose check, because "the key
is already per purpose". True of `SealKey`s derived by `RootKey.deriveSeal` —
and then the separation rests on the two keys being independent, a
computational fact, where the check makes it a theorem for every key. -/
def labelBlindOpenOver : Opener := fun sch alg key _ token now =>
  match Rfc4648.decode .base64urlUnpadded token with
  | none => .error .malformed
  | some raw =>
  match unframe alg raw with
  | none => .error .malformed
  | some box =>
  match sch.openBox key (aad alg) box with
  | none => .error .unauthentic
  | some pt =>
  match decodePlain pt with
  | none => .error .badLayout
  | some (e, _, s) =>
    if e ≤ now then .error (.expired e)
    else match String.fromUTF8? s with
      | none => .error .badLayout
      | some st => .ok { payload := st, expiresAt := e }

theorem openOver_binds_purpose : BindsPurpose openOver := by
  intro sch hs alg k hk n p q payload e now hpq hf v h
  rw [openOver_refuses_other_purpose hs hk alg n hpq payload now hf] at h
  cases h

def zeroKey : ByteArray := ⟨Array.replicate 32 0⟩

theorem zeroKey_size : zeroKey.size = keyBytes := (rfl)

theorem labelBlind_violates : ¬ BindsPurpose labelBlindOpenOver := by
  intro h
  obtain ⟨n, _⟩ := Nonce.exists_ne ByteArray.empty
  have hf : Fits ⟨"a"⟩ "" 1 := by
    refine ⟨by decide, by decide, ?_⟩
    rw [size_encodePlain]
    decide
  apply h Raw.transparent Raw.transparent_lawful .aes256Gcm zeroKey zeroKey_size n ⟨"a"⟩ ⟨"b"⟩
    "" 1 0 (by decide) hf ⟨"", 1⟩
  simp only [labelBlindOpenOver, sealOver, encodeBox, plaintext, Rfc4648.decode_encodeString,
    unframe_sealBox, Raw.transparent_lawful.openBox_sealBox zeroKey_size n (aad_size _) hf.2.2,
    decodePlain_encodePlain hf.1 hf.2.1, fromUTF8?_toUTF8]
  simp

/-- **The purpose check has teeth**: the real opener refuses a token sealed for
another purpose under the same key; the label-blind one accepts it. -/
def purposeSpec : Formality.Spec Opener :=
  { prop := BindsPurpose
    impl := openOver
    satisfies := openOver_binds_purpose
    counter := labelBlindOpenOver
    rejects := labelBlind_violates }

end Sealed

end Crypto
