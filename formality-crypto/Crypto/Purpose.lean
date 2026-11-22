-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Aead.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Aead.Core

public section

/-!
# `Crypto.Purpose` — what a derived key is for

`Purpose`, `KeyUse` and the HKDF `info` encoding (`Purpose.info`, injective:
`Purpose.info_inj`), moved out of `Crypto.MacKey` on 2026-11-12
because they are **data**: the crypto primitive interface
(`Crypto.Prim.Core`) names an AEAD key by its purpose, and a module that names
one must not link OpenSSL (a Worker's module links none). This module's
closure is `Crypto.Aead.Core`'s, which references no foreign symbol. Every name
is unchanged and still in namespace `Crypto`; `Crypto.MacKey` imports this.
-/

namespace Crypto

/-- **What a derived key is for.** The `label` is HKDF's `info` (with the key's
use prefixed — see `Purpose.info`), so two purposes with different labels
derive independent keys from one root.

**Convention, not enforced: `"<package>/<use>/v<n>"`**, e.g.
`"my-app/session-cookie/v1"`. Two packages choosing the same label get
the same key, and Lean cannot see across packages to stop it; the package
prefix is what makes a collision a visible mistake. Bump the version to rotate
one purpose's key without rotating the root.

A `Purpose` is a type index of `MacKey`, so purposes are compared by the
elaborator: `MacKey ⟨"a"⟩` and `MacKey ⟨"b"⟩` are different types because the
literals differ. -/
structure Purpose where
  label : String
  deriving @[expose] DecidableEq, Repr

/-- What a derived key will be used as. Part of the HKDF `info`, so a MAC key
and an AEAD key derived for the same `Purpose` are different keys. -/
inductive KeyUse where
  | mac
  | aead (alg : Aead.Alg)
  deriving @[expose] DecidableEq, Repr

/-- One octet per use. Distinct, so `info` is injective (`Purpose.info_inj`). -/
def KeyUse.tag : KeyUse → UInt8
  | .mac => 1
  | .aead .chacha20Poly1305 => 2
  | .aead .aes256Gcm => 3

theorem KeyUse.tag_inj {u v : KeyUse} (h : u.tag = v.tag) : u = v := by
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;>
    first | rfl | (simp [KeyUse.tag] at h)

/-- HKDF `info` for a purpose and a use: the use's octet, then the label's
UTF-8. Fixed-width prefix, so the encoding is injective without escaping. -/
def Purpose.info (p : Purpose) (u : KeyUse) : ByteArray :=
  ByteArray.mk #[u.tag] ++ p.label.toUTF8

/-- **Distinct (purpose, use) pairs give distinct HKDF `info`.** The fact the
purpose separation rests on, as far as it is a fact rather than an assumption
(the rest is HMAC being a PRF — see `Crypto.MacKey`'s module docstring). -/
theorem Purpose.info_inj {p q : Purpose} {u v : KeyUse} (h : p.info u = q.info v) :
    p = q ∧ u = v := by
  unfold Purpose.info at h
  have hd := congrArg ByteArray.data h
  simp only [ByteArray.data_append] at hd
  obtain ⟨hl, hr⟩ := Array.append_inj hd rfl
  refine ⟨?_, ?_⟩
  · cases p; cases q
    have : _ = _ := ByteArray.ext hr
    simp only [String.toUTF8_eq_toByteArray, String.toByteArray_inj] at this
    rw [this]
  · apply KeyUse.tag_inj
    simpa using hl

end Crypto
