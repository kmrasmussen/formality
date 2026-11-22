-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Random
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Random

public section

/-!
# `Crypto.Aead.Core` — the AEAD discipline, with no cipher in it

Everything of `Crypto.Aead` that is not OpenSSL: the algorithms and sizes, the
raw interface `Raw.Scheme` and its two functional laws (`Raw.Scheme.Lawful`),
the identity model `Raw.transparent`, keys, **nonces** (private constructor;
`Nonce.fresh` is the only source), boxes, and `sealBox`/`openBox` over any
scheme. `Crypto.Aead.Openssl` adds the OpenSSL scheme (`Raw.openssl`), the one
axiom about it (`Raw.opensslLawful`) and the typed `seal`/`open`; read
`Crypto.Aead`'s module docstring for the design (nonce reuse, the birthday
bound, the default).

**Why the split (2026-11-12).** This module's compiled C
references no foreign symbol, so a program whose run-time closure stops here
links where OpenSSL does not exist — a wasm module on a Worker
(the Worker host, `-sERROR_ON_UNDEFINED_SYMBOLS=1`). an MCP server's
dispatcher names `Nonce` in its type and states its seal over any lawful
scheme; before the split, naming the type linked `lean_aead_seal`. Nothing
moved changed meaning: every name keeps its namespace, and `Crypto.Aead`
re-exports both halves.
-/

namespace Crypto
namespace Aead

/-! ## Algorithms and sizes -/

/-- The AEAD algorithms bound here. Closed on purpose: `c/crypto.c` does not
know this list, it receives OpenSSL's name for the chosen member. -/
inductive Alg where
  /-- RFC 8439 §2.8. Native only: WebCrypto has no ChaCha20 (`Portable`). -/
  | chacha20Poly1305
  /-- NIST SP 800-38D with AES-256, 96-bit IV, 128-bit tag. The default since
  2026-11-12, and the only `Portable` algorithm. -/
  | aes256Gcm
  deriving @[expose] DecidableEq, Repr

/-! The algorithm tables and constants of this file are `@[expose]`d
(2026-11-14): standards' parameters and a closed table are data;
the session layer decides facts about `Alg.default`/`portable?`, and the web framework
about `nonceBytes`. -/

/-- **The default algorithm: AES-256-GCM** (Kasper, 2026-11-12;
ChaCha20-Poly1305 until then). The one algorithm both hosts serve —
`Portable`, below — so a value sealed by the default opens on either host.
The reasons, and what the change costs, are `Crypto.Aead`'s module
docstring. -/
@[expose] def Alg.default : Alg := .aes256Gcm

/-! ## What both hosts serve

A program's crypto runs on two hosts: natively over OpenSSL
(`Crypto.Aead.Openssl`), and on a Cloudflare Worker over WebCrypto
(`crypto.subtle`), whose AEAD is AES-GCM only — the Web Cryptography API has
no ChaCha20-Poly1305 (W3C WebCrypto Level 2, §27–§30: AES-CTR, AES-CBC,
AES-GCM, AES-KW). `Portable` is the algorithm type that admits exactly what
both serve, so a construction typed over it cannot pick an algorithm one host
lacks: there is no `Portable` ChaCha20 to pick. -/

/-- **An AEAD algorithm both hosts serve.** One member: AES-256-GCM. -/
inductive Portable where
  /-- AES-256-GCM: OpenSSL's `"AES-256-GCM"`, WebCrypto's `"AES-GCM"` with a
  256-bit key, a 96-bit `iv` and a 128-bit `tagLength`. -/
  | aes256Gcm
  deriving @[expose] DecidableEq, Repr

/-- The algorithm a portable one is. -/
@[expose] def Portable.alg : Portable → Alg
  | .aes256Gcm => .aes256Gcm

/-- WebCrypto's name for it (`AesGcmParams.name`). The only place the string
is written; a Worker driver checks its table against this. -/
@[expose] def Portable.webCryptoName : Portable → String
  | .aes256Gcm => "AES-GCM"

/-- The portable algorithm an `Alg` is, if it is one. -/
@[expose] def Alg.portable? : Alg → Option Portable
  | .aes256Gcm => some .aes256Gcm
  | .chacha20Poly1305 => none

theorem Alg.portable?_alg (p : Portable) : p.alg.portable? = some p := by cases p; rfl

theorem Portable.alg_of_portable? {a : Alg} {p : Portable} (h : a.portable? = some p) :
    p.alg = a := by
  cases a <;> cases p <;> simp_all [Alg.portable?, Portable.alg]

/-- **ChaCha20-Poly1305 is not portable**: no `Portable` value is it. -/
theorem Portable.alg_ne_chacha (p : Portable) : p.alg ≠ .chacha20Poly1305 := by
  cases p; decide

/-- The default is portable. -/
theorem Alg.default_portable : Alg.default.portable? = some .aes256Gcm := (rfl)
/-- Both algorithms take a 256-bit key. -/
@[expose] def keyBytes : Nat := 32
/-- Both algorithms take a 96-bit nonce (RFC 8439 §2.8; SP 800-38D's
recommended IV length, the only one GCM processes without GHASHing the IV). -/
@[expose] def nonceBytes : Nat := 12
/-- Both algorithms produce a 128-bit tag, appended to the ciphertext. -/
@[expose] def tagBytes : Nat := 16
/-- Largest plaintext or AAD accepted: 1 GiB. The EVP API counts in `int`; the
C refuses above `INT_MAX − 16`, and this bound sits well inside it. -/
@[expose] def maxInputBytes : Nat := 2 ^ 30

/-! ## The raw layer: an AEAD as two functions -/

namespace Raw

/-- An AEAD as two functions over raw bytes. **The nonce here is a plain
`ByteArray`**: this layer is public because the laws, and the theorems that
consumers prove from them, are stated over it — not so that callers can pick
nonces. Production code seals through `Key`/`Nonce`/`Box` below; a grep for
`Aead.Raw` lists every caller that does not. -/
structure Scheme where
  /-- `ciphertext ‖ tag`. (RFC 5116's names; `seal` is a Lean keyword.) -/
  encrypt : (key nonce aad plaintext : ByteArray) → ByteArray
  /-- `some plaintext` iff the tag verifies. -/
  decrypt : (key nonce aad sealed : ByteArray) → Option ByteArray

/-- The two functional laws of an AEAD. Deliberately NOT unforgeability — see
the module docstring for why that is not statable as a law. -/
structure Scheme.Lawful (s : Scheme) : Prop where
  /-- Correctness: what was sealed opens, to what was sealed. -/
  decrypt_encrypt : ∀ k n a p, k.size = keyBytes → n.size = nonceBytes →
    a.size ≤ maxInputBytes → p.size ≤ maxInputBytes →
    s.decrypt k n a (s.encrypt k n a p) = some p
  /-- Anything that opens is the sealing of what it opened to. -/
  encrypt_of_decrypt : ∀ k n a c p, s.decrypt k n a c = some p → s.encrypt k n a p = c

/-- The identity "AEAD": seals by doing nothing, opens everything. Lawful —
which is exactly the point of exhibiting it: the laws are functional facts, and
this scheme satisfies them while providing no security at all. It is the model
that makes `Crypto.Aead.Raw.opensslLawful` consistent, and it is what consumers use as a
kernel-computable lawful scheme when a `Formality.Spec` needs to refute a
construction for *some* lawful AEAD. Never use it to protect anything. -/
def transparent : Scheme where
  encrypt _ _ _ p := p
  decrypt _ _ _ c := some c

theorem transparent_lawful : transparent.Lawful where
  decrypt_encrypt _ _ _ _ _ _ _ _ := rfl
  encrypt_of_decrypt _ _ _ c p h := by
    simp only [transparent, Option.some.injEq] at h
    exact h.symm

end Raw

/-! ## Keys and nonces -/

/-- A 256-bit key for `alg`. Indexed by the algorithm, so a ChaCha20-Poly1305
key cannot be handed to AES-256-GCM. No `Repr`, no `ToString`: it cannot reach
a log through `s!"{key}"`. Its bytes live in an ordinary `ByteArray`, which Lean
does not zeroise when freed — the same honest wall as `SigningKey`. -/
structure Key (alg : Alg) where
  private mk ::
  bytes : ByteArray
  size_eq : bytes.size = keyBytes

/-- A key from existing bytes (a config file, an environment variable).
`none` unless exactly 32 bytes. -/
def Key.ofBytes? (alg : Alg) (b : ByteArray) : Option (Key alg) :=
  if h : b.size = keyBytes then some ⟨b, h⟩ else none

/-- A key `ofBytes?` accepted holds exactly the bytes it was given — so a key
derived as `ofBytes? alg (f x)` can state its provenance (`Crypto.SealKey`). -/
theorem Key.bytes_of_ofBytes? {alg : Alg} {b : ByteArray} {k : Key alg}
    (h : Key.ofBytes? alg b = some k) : k.bytes = b := by
  unfold Key.ofBytes? at h
  split at h
  · cases h; rfl
  · cases h

/-- A fresh key from the CSPRNG. -/
def Key.generate (alg : Alg) : IO (Key alg) := do
  let b ← randomBytes keyBytes
  match Key.ofBytes? alg b with
  | some k => return k
  | none => throw <| IO.userError "Crypto.Aead.Key.generate: CSPRNG returned the wrong length"

/-- A **fresh** 96-bit nonce. The constructor is private: the only way to get
one is `Nonce.fresh`. A nonce read from a ciphertext is a `ByteArray`, never a
`Nonce` — see the module docstring for why that split is the point. -/
structure Nonce where
  private mk ::
  bytes : ByteArray
  size_eq : bytes.size = nonceBytes

/-- 96 bits from the CSPRNG (`getrandom(2)`). The birthday bound for these is in
the module docstring: rotate a key before 2³² sealings. -/
def Nonce.fresh : IO Nonce := do
  let b ← randomBytes nonceBytes
  if h : b.size = nonceBytes then return ⟨b, h⟩
  else throw <| IO.userError "Crypto.Aead.Nonce.fresh: CSPRNG returned the wrong length"

/-- For every byte string there is a nonce that differs from it. A `Prop`, so it
yields no nonce a caller could use — it exists so a theorem can say "a sealer
that ignores its nonce and uses these bytes instead is wrong" and prove it. -/
theorem Nonce.exists_ne (b : ByteArray) : ∃ n : Nonce, n.bytes ≠ b := by
  by_cases h : b = ⟨#[0,0,0,0,0,0,0,0,0,0,0,0]⟩
  · exact ⟨⟨⟨#[1,0,0,0,0,0,0,0,0,0,0,0]⟩, rfl⟩, by subst h; decide⟩
  · exact ⟨⟨⟨#[0,0,0,0,0,0,0,0,0,0,0,0]⟩, rfl⟩, fun e => h e.symm⟩

/-! ## Boxes: what travels -/

/-- A sealed message as it travels: the nonce in the clear (it is not secret)
and `ciphertext ‖ tag`. The nonce field is a `ByteArray`, not a `Nonce`: a box
may have come from anywhere. -/
structure Box where
  nonce : ByteArray
  sealed : ByteArray
  deriving @[expose] DecidableEq

/-- `nonce ‖ ciphertext ‖ tag`, the usual single-blob encoding. -/
@[expose] def Box.toBytes (b : Box) : ByteArray := b.nonce ++ b.sealed

/-- Split a blob at the nonce. `none` if it cannot hold a nonce. A remainder
too short to hold a tag is left for `open` to refuse — the one place every
refusal happens, so a short box and a forged box are the same `none`. -/
def Box.ofBytes? (bs : ByteArray) : Option Box :=
  if nonceBytes ≤ bs.size then
    some ⟨bs.extract 0 nonceBytes, bs.extract nonceBytes bs.size⟩
  else none

/-- A blob that splits is the concatenation of its parts: one spelling. -/
theorem Box.toBytes_of_ofBytes? {bs : ByteArray} {b : Box} (h : Box.ofBytes? bs = some b) :
    b.toBytes = bs := by
  unfold Box.ofBytes? at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq] at h
    subst h
    simp only [Box.toBytes, ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hle, ByteArray.extract_zero_size]
  · cases h

/-- A box with a well-sized nonce splits back into itself. -/
theorem Box.ofBytes?_toBytes {b : Box} (hn : b.nonce.size = nonceBytes) :
    Box.ofBytes? b.toBytes = some b := by
  unfold Box.ofBytes? Box.toBytes
  have hle : nonceBytes ≤ (b.nonce ++ b.sealed).size := by
    simp [ByteArray.size_append]; omega
  rw [ite_eq_left hle, ByteArray.extract_append_eq_left hn.symm,
    ByteArray.extract_append_eq_right hn.symm (by simp [ByteArray.size_append])]

namespace Raw

/-! `Scheme.sealBox`/`openBox` and `Box.toBytes` are `@[expose]`d:
the box's wire layout (`nonce ‖ ciphertext ‖ tag`) and its assembly from a
scheme are the format, and an MCP server's `Theory` reasons through them. -/

/-- Seal under a FRESH nonce. Generic over the scheme so that consumers can
state constructions once and instantiate them with `openssl` (production) or a
model (theorems). -/
@[expose] def Scheme.sealBox (s : Scheme) (key : ByteArray) (n : Nonce) (aad pt : ByteArray) : Box :=
  ⟨n.bytes, s.encrypt key n.bytes aad pt⟩

/-- Open a box, whatever its origin. -/
@[expose] def Scheme.openBox (s : Scheme) (key aad : ByteArray) (b : Box) : Option ByteArray :=
  s.decrypt key b.nonce aad b.sealed

theorem Scheme.Lawful.openBox_sealBox {s : Scheme} (hs : s.Lawful) {key : ByteArray}
    (hk : key.size = keyBytes) (n : Nonce) {aad pt : ByteArray}
    (ha : aad.size ≤ maxInputBytes) (hp : pt.size ≤ maxInputBytes) :
    s.openBox key aad (s.sealBox key n aad pt) = some pt :=
  hs.decrypt_encrypt _ _ _ _ hk n.size_eq ha hp

/-- Anything that opens is a sealing — under the nonce it carries. -/
theorem Scheme.Lawful.eq_of_openBox {s : Scheme} (hs : s.Lawful) {key aad pt : ByteArray}
    {b : Box} (h : s.openBox key aad b = some pt) :
    b = ⟨b.nonce, s.encrypt key b.nonce aad pt⟩ := by
  have := hs.encrypt_of_decrypt _ _ _ _ _ h
  cases b
  simp_all

/-! ### Authenticity: INT-CTXT, stated as a game

The laws above are functional. **Integrity of ciphertexts** (INT-CTXT,
Bellare–Namprempre 2000) is the security notion that turns
`encrypt_of_decrypt` into "only the key holder made this": an adversary given
an encryption oracle under an unknown key wins by producing a box that opens
and that the oracle never returned. INT-CTXT security is that every efficient
adversary wins with negligible probability — for AES-256-GCM with 96-bit IVs
and 128-bit tags, NIST SP 800-38D Appendix B / McGrew–Viega 2004 bound the
advantage after `q` oracle queries of total length `ℓ` blocks by about
`q · ℓ / 2¹²⁸`, within the 2³² invocation limit (§8.3).

That probability statement is **not** statable here: Lean's logic has no
adversary, no probability and no running time, and as a functional axiom
("no box opens unless the oracle returned it") it is false — tag collisions
exist. What IS statable is the game's winning condition, exactly; and then a
construction's security can be stated as a **reduction**: every break of the
construction is a win in the game. `Crypto.Sealed.openOver_unissued_forgery`
is that statement for sealed tokens and cookies. So "assumed INT-CTXT" names
a definition below, not a hope. -/

/-- **An INT-CTXT win.** `issued` is the transcript of the encryption oracle
under `key`: every `(aad, box)` it returned. `b` opens under `key` and `aad`,
and the oracle never returned it with that `aad`. -/
def Scheme.Forgery (s : Scheme) (key : ByteArray) (issued : List (ByteArray × Box))
    (aad : ByteArray) (b : Box) : Prop :=
  (s.openBox key aad b).isSome ∧ (aad, b) ∉ issued

end Raw

end Aead
end Crypto
