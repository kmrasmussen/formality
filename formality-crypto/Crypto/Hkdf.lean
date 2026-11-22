-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.HmacSha256.Secret
public import Crypto.Hkdf.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.HmacSha256.Secret
import all Crypto.Hkdf.Core

public section

/-!
# HKDF-SHA256 (RFC 5869), over the host's HMAC-SHA256 backend

HKDF is two equations over HMAC (RFC 5869 §2.2–§2.3):

```
PRK  = HMAC-Hash(salt, IKM)                          -- Extract
T(0) = ""
T(i) = HMAC-Hash(PRK, T(i-1) ‖ info ‖ i)             -- Expand, i = 1 … N
OKM  = first L octets of T(1) ‖ T(2) ‖ … ‖ T(N)
```

## Over the specification, computed by the host's backend

Until 2026-11-14 this module was HKDF at OpenSSL's `Crypto.hmacSha256`, so
every type whose provenance field names `expand` — `MacKey`, `SealKey`, and
through them the session layer's `SessionEnv` (fan-in 211 in `fl-fanout`'s
2026-11-14 baseline) — was bound to OpenSSL by its *meaning*, and could not be
named in a Worker's module. Now there are two layers:

* **The specification** (`extractSpec`, `expandSpec`, `hkdfSpec`): RFC 5869
  over RFC 2104 over FIPS 180-4, all definitions. What a key's provenance
  field states, and what a theorem says.
* **The computation** (`extract`, `expand`, `hkdf`): the same equations over
  the host's **secret** backend, `HmacSha256.SecretBackend` — OpenSSL
  natively; there is none on a Worker and none for the pure definition
  (`Crypto.HmacSha256.Secret`): HKDF's inputs are secrets (an
  IKM, a PRK), so computing it is a SECRET operation. `extract_eq`/
  `expand_eq`/`hkdf_eq` say they are the specification, whatever the backend,
  with no axiom of their own. Public data — RFC 5869's vectors — is checked
  against the specification itself (`extractSpec`, `hkdfSpec`), which is an
  ordinary definition.

## Why this is Lean over an HMAC, and not OpenSSL's `EVP_KDF`

CLAUDE.md's rule is to check OpenSSL before writing a primitive, and OpenSSL 3
does provide HKDF (`EVP_KDF_fetch(NULL, "HKDF", NULL)`). It was checked and
deliberately not bound, for three reasons:

1. **There is no primitive here to get wrong.** HKDF contains no arithmetic,
   no table, no secret-dependent branch: every byte of secret-dependent work is
   the HMAC, and the HMAC is the host's backend (OpenSSL's natively). What
   remains is concatenation and a one-byte counter. The rule exists because
   hand-rolled *primitives* fail in ways a test suite cannot see; a composition
   of an audited primitive by its RFC's two displayed equations is checked
   completely by the RFC's own vectors (`test/CryptoTest.lean`, RFC 5869
   Appendix A.1–A.3).
2. **The trust ratchet.** A binding for something expressible over a binding
   we already have is exactly what the FFI-surface audit (`FFI.md`) removes:
   *"an FFI thing that could be moved inside Lean and simply is not."* An
   `EVP_KDF` binding would add an `@[extern]` to the trusted base for no new
   capability.
3. **Provability.** Written here, `expand` is a Lean definition the kernel can
   unfold, so `Crypto.MacKey`'s provenance field can say *which HMAC input*
   derived a key — `bytes = expand prk (info p) 32` — and theorems can reason
   about distinct purposes reaching HMAC with distinct inputs. An opaque
   `EVP_KDF` call would hide exactly the structure the purpose separation rests
   on.

What this module does **not** claim: anything about HKDF's security. That is
RFC 5869's and Krawczyk's (2010) argument, and it is computational — it assumes
HMAC-SHA256 is a PRF. See `Crypto.MacKey` for where that assumption is stated.
-/

namespace Crypto
namespace Hkdf

/-! The construction itself is `Crypto.Hkdf.Core`'s, over any HMAC
(`extractOver`, `expandOver`). -/

/-! ## The specification -/

/-! `extractSpec`, `expandSpec` and `hkdfSpec` are `@[expose]`d:
each is RFC 5869's function at the HMAC specification — an alias, which
the Worker host' `HeldKey` reads by `rfl`. -/

/-- **HKDF-Extract, the specification**: RFC 5869 §2.2 over RFC 2104's
HMAC-SHA256 (`Prim.hmacSha256Spec`). -/
@[expose] def extractSpec (salt ikm : ByteArray) : ByteArray :=
  extractOver Prim.hmacSha256Spec salt ikm

/-- **HKDF-Expand, the specification**: RFC 5869 §2.3 over RFC 2104's
HMAC-SHA256. What a derived key's provenance field states. -/
@[expose] def expandSpec (prk info : ByteArray) (len : Nat) (h : len ≤ maxOutput := by decide) :
    ByteArray :=
  expandOver Prim.hmacSha256Spec prk info len h

/-- **HKDF, the specification**: Extract, then Expand. -/
@[expose] def hkdfSpec (salt ikm info : ByteArray) (len : Nat) (h : len ≤ maxOutput := by decide) :
    ByteArray :=
  expandSpec (extractSpec salt ikm) info len h

/-- A one-block output is literally `T(1) = HMAC(PRK, info ‖ 0x01)`, truncated.
Kernel-checked unfolding: what `MacKey`'s provenance field means, in one line. -/
theorem expandSpec_one_block (prk info : ByteArray) (len : Nat) (h₁ : 0 < len)
    (h₂ : len ≤ hashLen) :
    expandSpec prk info len (Nat.le_trans h₂ (by decide)) =
      (Prim.hmacSha256Spec prk (ByteArray.empty ++ info ++ ByteArray.mk #[1])).extract 0 len :=
  expandOver_one_block Prim.hmacSha256Spec prk info len h₁ h₂

/-! ## The computation, by the host's secret backend -/

variable [HmacSha256.SecretBackend]

/-- **HKDF-Extract** (RFC 5869 §2.2): `PRK = HMAC-SHA256(salt, IKM)`, by the
host's secret backend.

An absent salt is, per the RFC, `HashLen` zero bytes; passing `ByteArray.empty`
here gives the same PRK, because HMAC zero-pads every key shorter than the
block size (RFC 2104 §2), so the empty key and the 32-zero-byte key are the
same HMAC key. The RFC 5869 A.3 vector checks exactly that. -/
def extract (salt ikm : ByteArray) : ByteArray :=
  extractOver HmacSha256.mac salt ikm

/-- One block of Expand: `T(i) = HMAC(PRK, T(i-1) ‖ info ‖ i)`. -/
def block (prk prev info : ByteArray) (i : UInt8) : ByteArray :=
  blockOver HmacSha256.mac prk prev info i

/-- **HKDF-Expand** (RFC 5869 §2.3), by the host's secret backend.

`len ≤ 255 · HashLen` is an argument rather than a runtime check: the counter is
one octet, so a longer output does not exist, and asking for one is a type
error rather than a panic. Every caller in this tree asks for a literal
(`32`), discharged by `decide`. -/
def expand (prk info : ByteArray) (len : Nat) (h : len ≤ maxOutput := by decide) : ByteArray :=
  expandOver HmacSha256.mac prk info len h

/-- **HKDF** (RFC 5869 §2): Extract, then Expand. -/
def hkdf (salt ikm info : ByteArray) (len : Nat) (h : len ≤ maxOutput := by decide) : ByteArray :=
  expand (extract salt ikm) info len h

/-- **Extract is the specification**, whatever the backend. -/
@[simp] theorem extract_eq (salt ikm : ByteArray) : extract salt ikm = extractSpec salt ikm := by
  simp only [extract, extractSpec, HmacSha256.mac_funext]

/-- **Expand is the specification**, whatever the backend. -/
@[simp] theorem expand_eq (prk info : ByteArray) (len : Nat) (h : len ≤ maxOutput) :
    expand prk info len h = expandSpec prk info len h := by
  simp only [expand, expandSpec, HmacSha256.mac_funext]

/-- **HKDF is the specification**, whatever the backend. -/
@[simp] theorem hkdf_eq (salt ikm info : ByteArray) (len : Nat) (h : len ≤ maxOutput) :
    hkdf salt ikm info len h = hkdfSpec salt ikm info len h := by
  simp only [hkdf, hkdfSpec, expand_eq, extract_eq]

end Hkdf
end Crypto
