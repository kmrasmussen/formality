#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-crypto's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation of one of the package's
# guarantees; each must BREAK the build of the `Crypto` library (every module
# under `Crypto.`, the kernel-decided vectors among them), where the theorems
# and vectors that rule it out are stated. Run under a memory cap. The driver,
# its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's.
#
# How to run it. The gate runs `tool/mutations.sh --check` (the preflight:
# every pattern applies, every killer is still declared; no build). The full
# run is `tool/mutations.sh` in a main checkout. In an agent worktree, where
# neither `lake build` nor a local `fbz` is allowed, use
# `tool/mutations.sh --service`: one build request per mutant through the
# workspace's build service, whose slot builds this worktree's exact content
# (the mutated file included) and streams the log back. It costs about a minute
# of slot time per entry, plus the pool's queue, and judges no `suite:` entry
# (this table has none).
#
# Scope: this package only. A native host, in a separate package, answers the
# interface with C and checks it by a suite against published vectors, so
# its mutations are C edits and a different table's business; the
# constant-time comparison lives there too (a property of the C, which no Lean
# theorem can state).
MUT_LIBS=(Crypto)
mutations() {
# --- HMAC (RFC 2104): the construction over the hash.
mutate "H1 the inner and outer pads are swapped" Crypto/HmacSha256.lean \
  "  h (opad ++ h (ipad ++ msg))" \
  "  h (ipad ++ h (opad ++ msg))" breaks
mutate "H2 the inner pad uses the outer pad's constant" Crypto/HmacSha256.lean \
  "  let ipad : ByteArray := ⟨k0.data.map (· ^^^ 0x36)⟩" \
  "  let ipad : ByteArray := ⟨k0.data.map (· ^^^ 0x5c)⟩" breaks
mutate "H3 a key of exactly one block is hashed (>= for >)" Crypto/HmacSha256.lean \
  "  let k := if key.size > blockBytes then h key else key" \
  "  let k := if key.size ≥ blockBytes then h key else key" breaks:blockKey_example
mutate "H4 a long key is never hashed (zero-padding then underflows)" Crypto/HmacSha256.lean \
  "  let k := if key.size > blockBytes then h key else key" \
  "  let k := if false then h key else key" breaks
mutate "H5 the block size is 32, the digest size" Crypto/HmacSha256.lean \
  "@[expose] def blockBytes : Nat := 64" \
  "@[expose] def blockBytes : Nat := 32" breaks

# --- SHA-256 (FIPS 180-4).
mutate "D1 Ch uses OR for its second term" Crypto/Fips180_4.lean \
  "(x &&& y) ^^^ (~~~x &&& z)" \
  "(x &&& y) ^^^ (~~~x ||| z)" breaks:Ch_bit
mutate "D2 Maj uses OR for its third term" Crypto/Fips180_4.lean \
  "(x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)" \
  "(x &&& y) ^^^ (x &&& z) ^^^ (y ||| z)" breaks:Maj_bit
mutate "D3 Sigma1 rotates by 7, not 6" Crypto/Fips180_4.lean \
  "ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x" \
  "ROTR 7 x ^^^ ROTR 11 x ^^^ ROTR 25 x" breaks
mutate "D4 the padding's zero run is one bit short of the byte count" Crypto/Fips180_4.lean \
  "  M ++ ⟨#[0x80]⟩ ++ ⟨Array.replicate ((k ℓ - 7) / 8) 0⟩" \
  "  M ++ ⟨#[0x80]⟩ ++ ⟨Array.replicate ((k ℓ - 8) / 8) 0⟩" breaks:pad_size

# --- HKDF (RFC 5869).
mutate "K1 Extract takes (IKM, salt): the salt is the message" Crypto/Hkdf/Core.lean \
  "  H salt ikm" \
  "  H ikm salt" breaks
mutate "K2 Expand's counter starts at 0" Crypto/Hkdf/Core.lean \
  "(blocksOver H prk info n .empty .empty 1).extract 0 len" \
  "(blocksOver H prk info n .empty .empty 0).extract 0 len" breaks:expandOver_one_block
mutate "K3 a block hashes info before the previous block (T(i-1) and info swapped)" Crypto/Hkdf/Core.lean \
  "  H prk (prev ++ info ++ ByteArray.mk #[i])" \
  "  H prk (info ++ prev ++ ByteArray.mk #[i])" breaks
mutate "K4 the block count rounds down" Crypto/Hkdf/Core.lean \
  "  let n := (len + hashLen - 1) / hashLen" \
  "  let n := len / hashLen" breaks:expandOver_one_block
mutate "K5 the output ceiling is 256 blocks (the counter is one octet and wraps)" Crypto/Hkdf/Core.lean \
  "@[expose] def maxOutput : Nat := 255 * hashLen" \
  "@[expose] def maxOutput : Nat := 256 * hashLen" breaks:maxOutput_counter_fits

# --- Purpose-bound keys.
mutate "P1 the key's use is left out of the HKDF info (a MAC key and an AEAD key coincide)" Crypto/Purpose.lean \
  "  ByteArray.mk #[u.tag] ++ p.label.toUTF8" \
  "  p.label.toUTF8" breaks:Purpose.info_inj
mutate "P2 AES-256-GCM and ChaCha20-Poly1305 share a use tag" Crypto/Purpose.lean \
  "  | .aead .aes256Gcm => 3" \
  "  | .aead .aes256Gcm => 2" breaks:KeyUse.tag_inj
mutate "P3 an AEAD key is derived under the MAC use's info" Crypto/MacKey.lean \
  "  Aead.Key.ofBytes? alg (Hkdf.expand r.prk (p.info (.aead alg)) 32)" \
  "  Aead.Key.ofBytes? alg (Hkdf.expand r.prk (p.info .mac) 32)" breaks
mutate "P4 a sealing key is derived under the MAC use's info" Crypto/SealKey.lean \
  "  match h : Aead.Key.ofBytes? alg (Hkdf.expand r.prk (p.info (.aead alg)) 32) with" \
  "  match h : Aead.Key.ofBytes? alg (Hkdf.expand r.prk (p.info .mac) 32) with" unrepresentable
mutate "P5 a root key's PRK is extracted with no salt" Crypto/MacKey.lean \
  "@[expose] def salt : ByteArray := \"formality-crypto/RootKey/v1\".toUTF8" \
  "@[expose] def salt : ByteArray := ByteArray.empty" breaks:salt_nonempty
mutate "P6 a root key shorter than 16 bytes is accepted" Crypto/MacKey.lean \
  "@[expose] def minBytes : Nat := 32" \
  "@[expose] def minBytes : Nat := 16" breaks:minBytes_eq_digestSize

# --- The sealed-token format.
mutate "T1 the two formats share a version byte" Crypto/Sealed/Core.lean \
  "  | .aes256Gcm => 2
" \
  "  | .aes256Gcm => 1
" breaks:version_inj
mutate "T2 a token of another version unframes (the version check is skipped)" Crypto/Sealed/Core.lean \
  "  if raw.extract 0 1 = versionByte alg then Box.ofBytes? (raw.extract 1 raw.size) else none" \
  "  if true then Box.ofBytes? (raw.extract 1 raw.size) else none" breaks:unframe_frame_other
mutate "T3 a box must be longer than a nonce (a bare nonce is refused: off by one)" Crypto/Aead/Core.lean \
  "  if nonceBytes ≤ bs.size then" \
  "  if nonceBytes < bs.size then" breaks
mutate "T4 the purpose label is not compared" Crypto/Sealed/Core.lean \
  "    if l ≠ p.label.toUTF8 then .error .wrongPurpose
    else if e ≤ now then .error (.expired e)
    else match String.fromUTF8? s with
      | none => .error .badLayout
      | some st => .ok { payload := st, expiresAt := e }

/-- What a sealing must fit" \
  "    if false then .error .wrongPurpose
    else if e ≤ now then .error (.expired e)
    else match String.fromUTF8? s with
      | none => .error .badLayout
      | some st => .ok { payload := st, expiresAt := e }

/-- What a sealing must fit" breaks:openOver_refuses_other_purpose
mutate "T5 a token expires one instant late (< for ≤)" Crypto/Sealed/Core.lean \
  "    else if e ≤ now then .error (.expired e)
    else match String.fromUTF8? s with
      | none => .error .badLayout
      | some st => .ok { payload := st, expiresAt := e }

/-- What a sealing must fit" \
  "    else if e < now then .error (.expired e)
    else match String.fromUTF8? s with
      | none => .error .badLayout
      | some st => .ok { payload := st, expiresAt := e }

/-- What a sealing must fit" breaks:openOver_sealOver_expired
mutate "T6 the plaintext's length check is off by one (an empty payload is refused)" Crypto/Sealed/Core.lean \
  "  if 16 + l ≤ pt.size then some (e, pt.extract 16 (16 + l), pt.extract (16 + l) pt.size)" \
  "  if 16 + l < pt.size then some (e, pt.extract 16 (16 + l), pt.extract (16 + l) pt.size)" breaks:decodePlain_encodePlain
mutate "T7 the expiry is written from the wrong byte (be64's top byte is n / 2^55)" Crypto/Sealed/Core.lean \
  "⟨#[UInt8.ofNat (n / 2^56)," \
  "⟨#[UInt8.ofNat (n / 2^55)," breaks:unBe64_be64
# --- Key types: a size the type carries.
mutate "A1 an AEAD key of at most 32 bytes is accepted (a short key)" Crypto/Aead/Core.lean \
  "  if h : b.size = keyBytes then some ⟨b, h⟩ else none" \
  "  if h : b.size ≤ keyBytes then some ⟨b, h⟩ else none" unrepresentable
mutate "R1 an RSA public key may have a 1024-bit modulus" Crypto/RsaKey.lean \
  "@[expose] def minModulusBits : Nat := 2048" \
  "@[expose] def minModulusBits : Nat := 1024" breaks
mutate "R2 an RSA public key with exponent 1 is accepted (every hash is its own signature)" Crypto/RsaKey.lean \
  "  if hm : 3 ≤ BigEndian.ofBytes e.data.toList then" \
  "  if hm : 1 ≤ BigEndian.ofBytes e.data.toList then" unrepresentable
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
