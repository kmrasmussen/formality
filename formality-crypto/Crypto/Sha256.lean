-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Fips180_4
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Fips180_4

public section

/-!
# `Crypto.Sha256` — "a SHA-256", one interface over several backends

**What protocol code depends on when it hashes.** Not OpenSSL, and not
WebCrypto: a `Sha256.Backend`, which is a function *together with the proof
that it is FIPS 180-4's SHA-256* (`Crypto.Fips180_4.sha256`, a definition).
The host chooses the backend; the protocol code, and every theorem about it,
is written once against the specification.

| backend | where | runs on | rests on |
|---|---|---|---|
| `Backend.pure` | here | anywhere — natively, and in a Worker's wasm module | nothing: it IS the definition (`rfl`) |
| `Backend.openssl` | `Crypto.Sha256.Openssl` | natively (OpenSSL's `EVP_Digest`) | `Crypto.Prim.Openssl.sha256_standard` |
| WebCrypto (`crypto.subtle.digest`) | the Worker host (`sha256Await`, `ticketSha256`) | a Worker, **asynchronously** — an effect operation answering a `Prim.Digest m` | the Worker host's WebCrypto platform instance |

The first two are synchronous and interchangeable; the third is the
asynchronous form of the same contract — its answer is a `Prim.Digest m`,
exactly what `Backend.digest` hands over — so effect-style code (`Op.sha256`,
`Crypto.Prim.Core`) is answered alike by all three (`Prim.Answers.backend`).

## Why a backend has no wrong inhabitant

`Backend.hash_eq : ∀ m, hash m = Prim.sha256Spec m` is a field. A backend that
skips the padding or truncates the digest cannot be built, because the proof
cannot be given: `backendSpec` and `notSha256_skipsPadding`
(`Crypto.Sha256.Vectors`) say so as theorems. For the same reason **any two
backends are equal** (`Backend.subsingleton`):
which backend a host chose is visible to the run time and invisible to the
logic, so a theorem proved with one holds with every other, unchanged.

## How protocol code uses it

```lean
-- the OAuth layer, RFC 7636 §4.6 (S256): the backend is an instance argument.
def s256Challenge [Sha256.Backend] (verifier : String) : String :=
  base64urlNoPad (Sha256.hash verifier.toUTF8)

-- a theorem about it mentions no backend's code, only the specification:
theorem s256Challenge_eq [Sha256.Backend] (v : String) :
    s256Challenge v = base64urlNoPad (Prim.sha256Spec v.toUTF8) := by
  simp [s256Challenge]

-- the native server's `Main` chooses OpenSSL, a Worker's module the pure one:
instance : Sha256.Backend := .openssl       -- native host
instance : Sha256.Backend := .pure          -- Worker host
```

There is deliberately **no global instance**: a library that hashes says so in
its signature, and a host that forgets to choose does not compile — it is
never silently given one.

## The specification's own evidence: in `Crypto.Sha256.Vectors`

`examplesSpec` — the standard's published examples, decided by the kernel for
the definition and refuted for the implementation that skips §5.1.1's
padding — and `notSha256_skipsPadding` live in `Crypto.Sha256.Vectors`
(names unchanged). Deciding them runs SHA-256 in the kernel, and this module
is on every hashing package's import path, so since 2026-11-16 they are
imported only by the package's audit root `CryptoAll`, which pins that no
library root reaches them.
-/

namespace Crypto

namespace Prim

/-- **FIPS 180-4's SHA-256** — the definition `Crypto.Fips180_4.sha256`. Until
2026-11-14 this was a `noncomputable opaque`: the standard's function,
uninterpreted, because writing it was held to be hand-rolled cryptography.
It is the specification, and SHA-256 has no key; `Crypto.Fips180_4` states the declared exception. -/
@[expose] def sha256Spec : ByteArray → ByteArray := Fips180_4.sha256

/-- **A SHA-256 digest that carries its law**: the 32 bytes a host answered for
`m`, together with the proof that they are FIPS 180-4's digest of `m`
(`sha256Spec`). What the effect operation `Op.sha256 m` answers
(`Crypto.Prim.Core`), and what every backend hands over (`Backend.digest`): a
digest that flows into a certificate — WebAuthn's `rpIdHash` (§7.2 step 15)
and the `SHA-256(clientDataJSON)` an assertion's signature covers (§7.2 step
20) — carries its proof there. -/
abbrev Digest (m : ByteArray) : Type := { d : ByteArray // d = sha256Spec m }

/-- A digest is 32 bytes (FIPS 180-4 §1). No axiom: the specification is a
definition. -/
theorem sha256Spec_size (m : ByteArray) : (sha256Spec m).size = 32 :=
  Fips180_4.sha256_size m

end Prim

namespace Sha256

/-! ## The interface -/

/-- **A SHA-256 backend**: a function, and the proof that it is FIPS 180-4's.
A host picks one (`Backend.pure`, `Backend.openssl`); protocol code takes it
as an instance argument and never names it. -/
class Backend where
  /-- The digest of a message, as this backend computes it. -/
  hash : ByteArray → ByteArray
  /-- It is FIPS 180-4's (`Prim.sha256Spec`). -/
  hash_eq : ∀ m, hash m = Prim.sha256Spec m

/-- **The pure backend: the specification itself**, compiled. Runs wherever
Lean does — natively and in a Worker's wasm module — and rests on no axiom. -/
@[instance_reducible] def Backend.pure : Backend := ⟨Prim.sha256Spec, fun _ => rfl⟩

/-- A backend's answer, as the digest that carries its law (`Prim.Digest`):
what the effect operation `Op.sha256 m` answers. -/
def Backend.digest (b : Backend) (m : ByteArray) : Prim.Digest m := ⟨b.hash m, b.hash_eq m⟩

/-- **Any two backends are the same backend.** Their functions are equal (each
is the specification), and the proofs are proofs. So which backend a host
chose cannot change the truth of any statement — only how fast it runs. -/
instance Backend.subsingleton : Subsingleton Backend where
  allEq a b := by
    cases a with | mk ha ea => cases b with | mk hb eb =>
    have : ha = hb := funext fun m => (ea m).trans (eb m).symm
    subst this; rfl

/-- Every backend is the pure one. -/
theorem Backend.eq_pure (b : Backend) : b = .pure := Subsingleton.elim _ _

/-- **SHA-256 of `m`, by the host's backend.** What protocol code calls. -/
def hash [b : Backend] (m : ByteArray) : ByteArray := b.hash m

/-- **What protocol code's theorems rewrite with**: whatever the backend,
`hash m` is FIPS 180-4's digest. -/
@[simp] theorem hash_eq [b : Backend] (m : ByteArray) : hash m = Prim.sha256Spec m :=
  b.hash_eq m

/-- `hash m` as a digest carrying its law. -/
def digest [b : Backend] (m : ByteArray) : Prim.Digest m := b.digest m

@[simp] theorem hash_size [Backend] (m : ByteArray) : (hash m).size = 32 := by
  rw [hash_eq]; exact Prim.sha256Spec_size m

/-! ## A wrong backend has no inhabitant

The refutation by the standard's digests is in `Crypto.Sha256.Vectors`. -/

/-- **`f` is SHA-256**: what a function must satisfy to be a `Backend`'s. -/
@[expose] def IsSha256 (f : ByteArray → ByteArray) : Prop := ∀ m, f m = Prim.sha256Spec m

/-- A function is a backend's exactly when it is SHA-256. -/
theorem isSha256_iff_backend (f : ByteArray → ByteArray) :
    IsSha256 f ↔ ∃ b : Backend, b.hash = f :=
  ⟨fun h => ⟨⟨f, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.hash_eq⟩

/-- **The truncating backend**: the first 16 bytes of the digest. Plausible:
a "short hash" for an identifier, or an adapter that copies a fixed-size
prefix out of a host's buffer. -/
def truncating (m : ByteArray) : ByteArray := (Prim.sha256Spec m).extract 0 16

/-- **No backend truncates.** Counter: `truncating`, refused by the length of
the digest of the empty message (16 bytes, not 32). -/
def backendSpec : Formality.Spec (ByteArray → ByteArray) where
  prop := IsSha256
  impl := Backend.pure.hash
  satisfies := Backend.pure.hash_eq
  counter := truncating
  rejects h := by
    -- Sizes alone, never a digest: `truncating m` has 16 bytes for every `m`
    -- (`ByteArray.size_extract`), and `h` says it has 32. Until 2026-11-16
    -- this ran SHA-256 of the empty message in the kernel.
    have := congrArg ByteArray.size (h .empty)
    simp [truncating, ByteArray.size_extract, Prim.sha256Spec_size] at this

end Sha256
end Crypto
