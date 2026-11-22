-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.HmacSha256
public import Spec
public import KernelDecide
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.HmacSha256

public section

/-!
# `Crypto.HmacSha256.Secret` — the SECRET side: an HMAC that may be handed a secret

Kasper, 2026-11-14, decision #154: *"security of prime
importance"*.

## The split

`HmacSha256.Backend` answers *is this function HMAC-SHA256?*, and every backend
is the pure one (`Backend.subsingleton`): no proposition about the function can
tell OpenSSL's `HMAC()` from the definition. What is dangerous was never the
function. It is **a secret flowing through a computation in our own memory**,
on a host that would otherwise hold it for us. So the operations are split by
what they may touch:

| side | operations | the class | its instances |
|---|---|---|---|
| **PUBLIC** | a hash or MAC of public data: test vectors, PKCE, thumbprints, differentials | `HmacSha256.Backend` | every backend, `Backend.pure` included |
| **SECRET** | whatever derives from a root secret, parses one or generates one: `RootKey.parse`/`generate`, `RootKey.derive`/`deriveAead`/`deriveSeal`, `Hkdf.extract`/`expand`/`hkdf` | `HmacSha256.SecretBackend` | host primitives only — `SecretBackend.openssl` natively; none on a Worker |

`SecretBackend` **extends** `Backend`: it carries the same law (`mac_eq`), so
every secret operation is still specified by the specification
(`Hkdf.extract_eq`/`expand_eq`, `MacKey.derive_bytes_spec`,
`RootKey.deriveSeal_bytes`) and a `[SecretBackend]` gives every public
operation too. What it adds is not a proposition (none could separate the two)
but a **mint**: its constructor is private to this module, and the one function
applying it, `SecretBackend.ofHost`, is private too. A host module reaches it
by `import all Crypto.HmacSha256.Secret`; which modules do is pinned
(`CryptoAll.lean`, `#uses`). There is no mint for the pure definition, so:

* **a Worker module cannot build a root, MAC or sealing key.** `RootKey.parse`
  wants a `SecretBackend`; the pure definition is not one; OpenSSL's does not
  link into wasm (`wasm-ld: undefined symbol: lean_hmac_sha256`, observed building the Worker host); WebCrypto is asynchronous and holds the key itself. A Worker's
  secret operations are host handles — it asks the crypto effect by purpose
  (`Crypto.Prim.Op.aeadSeal p …`) and the driver derives with
  `crypto.subtle.deriveKey` (the Worker host's held-key type). So "a Worker derives
  keys in its own memory" **does not type-check**, where until now it was a
  link check (`Crypto.RootKey.InProcess`, kept as defence in
  depth).
* **natively the pure definition is never chosen for a secret by accident**:
  a native host writes `instance : HmacSha256.SecretBackend :=
  HmacSha256.SecretBackend.openssl`, and there is nothing else to write.

## Why the pure definition has no mint — `secretSpec`

The property is over **placements**: an HMAC computation as our memory sees it
— the tag, and the values it leaves in our own heap beside it (Lean does not
zeroise; on a Worker that heap is wasm linear memory, visible to any bug in the
module). A secret placement computes HMAC-SHA256 and leaves nothing that
depends on the key. `impl` is a host primitive (OpenSSL's `HMAC()` works in
its own context and cleanses it; WebCrypto never exposes a non-extractable
key). `counter` is the pure backend run on a secret: it computes the **right**
tag and leaves `K' ⊕ ipad`, the inner digest and `K' ⊕ opad` in our heap —
`hmacSha256Spec_blocks` proves those are literally the subterms the definition
computes, so the residue is not invented. Rejected on the second half only,
which is the point: correctness of the answer was never the danger.

## The honest wall

* **The mint is the enforcement; `secretSpec` is the reason.** No theorem ties a
  mint to a placement: OpenSSL's residue is a claim about C code (its
  `HMAC_CTX` cleansing), stated here and not provable in Lean. What makes the
  pure definition unmintable is the private constructor and the pinned set of
  `ofHost`'s callers.
* **`import all Crypto.HmacSha256.Secret` in another package** reaches `ofHost`
  and could mint the pure definition. That is a deliberate circumvention,
  visible on the import line, but nothing tree-wide refuses it yet: `#uses`
  sees formality-crypto only, and fl-audit's `crossModule` looks for private
  *constructors* applied elsewhere, not private *functions* (proposed as an
  issue).
* **The specification is computable.** `Prim.hmacSha256Spec` and
  `Hkdf.extractSpec`/`expandSpec` are ordinary definitions, so a module holding a
  secret's *bytes* can hand-roll HKDF over them with no backend at all. What
  this class closes is the typed path — `RootKey`, `MacKey`, `SealKey` cannot
  be built without a `SecretBackend` — and the host-held declaration
  (the Worker host's host-held declaration) is what keeps a Worker from receiving the bytes.
-/

namespace Crypto
namespace HmacSha256

/-! ## The class -/

/-- **An HMAC-SHA256 that may be handed a secret**: a `Backend` (a function and
the proof it is `Prim.hmacSha256Spec`) that is a **host's primitive** — one that
computes with the secret in the host's own memory, not in ours.

The constructor is private, and its one application is `ofHost`, private as
well: only a module that writes `import all Crypto.HmacSha256.Secret` can mint
one, and those modules are pinned (`CryptoAll.lean`). Mints:
`SecretBackend.openssl` (`Crypto.HmacSha256.Openssl`). **There is none for
`Backend.pure`** (`secretSpec` says why), and none on a Worker.

Anything that derives from, parses or generates a secret takes
`[HmacSha256.SecretBackend]` — and never names which. -/
class SecretBackend extends Backend where
  private mk ::

/-- **The one mint**: `b`, declared a host primitive. Private, so the caller
must `import all` this module; each such caller is a host module, pinned by
`#uses` in `CryptoAll.lean`. Apply it only to a backend whose computation keeps
the key out of our memory (`Placement.host`, below). -/
@[instance_reducible] private def SecretBackend.ofHost (b : Backend) : SecretBackend :=
  { toBackend := b }

/-! ## RFC 2104's intermediate values, by name

What the pure computation of `hmacOver` holds between taking the key and
returning the tag. Named so that the counter below can state its residue as
the definition's own subterms (`hmacSha256Spec_blocks`), not as a list someone
wrote down. -/

/-- RFC 2104's `K'`: the key, hashed if longer than the block, zero-padded to
`B` bytes. -/
def keyBlock (key : ByteArray) : ByteArray :=
  let k := if key.size > Prim.blockBytes then Prim.sha256Spec key else key
  k ++ ⟨Array.replicate (Prim.blockBytes - k.size) 0⟩

/-- `K' ⊕ ipad`. -/
def ipadBlock (key : ByteArray) : ByteArray := ⟨(keyBlock key).data.map (· ^^^ 0x36)⟩

/-- `K' ⊕ opad`. -/
def opadBlock (key : ByteArray) : ByteArray := ⟨(keyBlock key).data.map (· ^^^ 0x5c)⟩

/-- The inner digest `H((K' ⊕ ipad) ‖ m)`. -/
def innerDigest (key msg : ByteArray) : ByteArray := Prim.sha256Spec (ipadBlock key ++ msg)

/-- **HMAC-SHA256 is computed through exactly these values** — by definition
(`rfl`): the pure computation holds `ipadBlock key`, `innerDigest key msg` and
`opadBlock key` on its way to the tag. -/
theorem hmacSha256Spec_blocks (key msg : ByteArray) :
    Prim.hmacSha256Spec key msg = Prim.sha256Spec (opadBlock key ++ innerDigest key msg) :=
  (rfl)

/-! ## The rule, as a `Formality.Spec` -/

/-- **An HMAC-SHA256 computation under a key, as our memory sees it**: the tag
it returns, and the values it leaves in our own heap besides the tag. -/
structure Placement where
  /-- The tag of `msg` under `key`. -/
  mac : ByteArray → ByteArray → ByteArray
  /-- What the computation of `mac key msg` leaves in our memory, apart from
  `key`, `msg` (the caller's) and the tag. Lean does not zeroise, so this is
  what a crash dump, a heap-reading bug or (on a Worker) the module itself can
  see after the call. -/
  residue : ByteArray → ByteArray → List ByteArray

/-- **A placement fit for a secret**: it computes RFC 2104's HMAC-SHA256, and
what it leaves in our memory does not depend on the key — noninterference of
the key with the residue. -/
@[expose] def KeepsSecret (pl : Placement) : Prop :=
  (∀ key msg, pl.mac key msg = Prim.hmacSha256Spec key msg) ∧
  ∀ key key' msg, pl.residue key msg = pl.residue key' msg

/-- **A host primitive**: the tag is the specification's (its backend's law),
and every intermediate value stays in the host's memory. OpenSSL's `HMAC()`
keeps them in its own context, which it clears as it frees it (OpenSSL's
claim, not checked here); WebCrypto never exposes a non-extractable key at
all. -/
def Placement.host : Placement where
  mac := Prim.hmacSha256Spec
  residue _ _ := []

/-- **The pure backend handed a secret**: the right tag, computed in our
memory, leaving `K' ⊕ ipad`, the inner digest and `K' ⊕ opad` behind
(`hmacSha256Spec_blocks`: they are the definition's own subterms). -/
def Placement.inLean : Placement where
  mac := Backend.pure.mac
  residue key msg := [ipadBlock key, innerDigest key msg, opadBlock key]

/-- The counter's answer is RIGHT: what makes it wrong is where the secret went. -/
theorem Placement.inLean_mac (key msg : ByteArray) :
    Placement.inLean.mac key msg = Prim.hmacSha256Spec key msg :=
  (rfl)

/-- **The SECRET side, as a property with a counterexample.** A host primitive
keeps the secret; the pure backend computing the same tag in our memory does
not — its residue for the one-byte keys `0x00` and `0x01` differs in the first
byte of `K' ⊕ ipad`. This is why `SecretBackend` has no mint for
`Backend.pure`. -/
def secretSpec : Formality.Spec Placement where
  prop := KeepsSecret
  impl := .host
  satisfies := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  counter := .inLean
  rejects := by
    intro ⟨_, hres⟩
    have h := (List.cons.inj (hres ⟨#[0]⟩ ⟨#[1]⟩ .empty)).1
    revert h
    kernel_decide

end HmacSha256
end Crypto
