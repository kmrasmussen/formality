-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Hkdf
public import Crypto.Purpose
public import Rfc4648
public import Crypto.Aead.Core
public import Spec
import Std.Data.DTreeMap.Internal.Operations
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.Hkdf
import all Crypto.Purpose
import all Crypto.Aead.Core

public section

/-!
# `RootKey` and `MacKey p` — keys with a strength floor and a purpose

## The defect this replaces

Until 2026-10-20 a signing key was a bare `ByteArray`. Two consequences, both
found by audit rather than by an incident:

* **No purpose.** the session layer signed the session cookie and the
  pending-login cookie with the *same* key in the *same* token envelope; the
  only thing keeping a pending-login cookie from being read as a session was
  that their payloads split into different numbers of fields — stated by no
  theorem. an application and an application each hand-rolled
  `HMAC(sessionKey, label)` to get a second key, and since both keys were
  `ByteArray`, `verifyTicket e.sessionKey` compiled and undid the separation.
* **No strength floor.** Operators' keys were taken as UTF-8 text of any
  length: `MB_SESSION_KEY=a` and `RL_SESSION_KEY=changeme` were valid HMAC
  keys, and so was `ByteArray.empty`. A guessable MAC key is a forgeable
  session for everyone.

## The two types

* **`RootKey`** — the deployment's secret, as an operator holds it, **in this
  process's memory**. Minted only by `RootKey.generate` (the CSPRNG) and
  `RootKey.parse` (operator text: see "The text format"), both in
  `Crypto.RootKey.InProcess` — a native host's module, never a Worker's: on a
  Worker the root is a platform-held key the module names only through its
  host (a secret is a host handle, never bytes in our memory). **It cannot sign anything**: no function in this package
  takes a `RootKey` and a message. It stores HKDF-Extract's PRK, never the
  operator's text.
* **`MacKey p`** — a key for exactly one `Purpose p`, minted only by
  `RootKey.derive r p`, which is HKDF-Expand (RFC 5869) with `p`'s label in the
  `info`. `Crypto.signToken` and `Crypto.verifyTokenAt` take a `MacKey p`, so
  a key derived for one purpose handed to a function expecting another is a
  **type error** — `MacKey pending` is not `MacKey session` — rather than a
  convention.

AEAD keys come from the same root (`RootKey.deriveAead`), with the algorithm
in the `info` as well, so a MAC key and an AEAD key for the same label are
different keys.

## Why the floor and the provenance are proof fields, not only `private mk`

`private mk ::` is not airtight in Lean 4.33 (the workspace's `#mints` implementation: a
`by constructor` or a structure extension builds one from any module). So the
two facts that matter are FIELDS, which hold of every value however it was
built:

* `RootKey.extracted` — the PRK is HKDF-Extract of **at least 32 bytes**. A
  `constructor` forgery must still exhibit 32 bytes; the floor is airtight.
* `MacKey.derived` — the bytes are HKDF-Expand of some root's PRK **under
  `p`'s info**. A `MacKey session` built any way at all is a session-derived
  key.

What the proof fields cannot carry is *entropy*: a forgery could pass 32 zero
bytes. That half rests on the mint set, pinned by `#mints`/`#uses` in
`Crypto.lean`, and the audit (`fl-audit`'s `Mints.crossModule`) flags any
cross-module `constructor` forgery.

## What is proved, and what is assumed (prose, not axiom)

Proved, no axioms beyond Lean's: distinct purposes reach HMAC with distinct
HKDF `info` (`MacKey.info_ne`), every accepted token was checked against the
HMAC under the verifier's own purpose-derived key
(`Crypto.verifyTokenAt_checked_under`), and the operator-text decoder enforces
the floor (`RootKey.floorSpec`, a `Formality.Spec` whose counter is the old
UTF-8 acceptance).

**Assumed, and deliberately not an `axiom`:** that HMAC-SHA256 is a PRF, so
that HKDF outputs under distinct `info` are independent keys and a tag under
one says nothing about a tag under another. That is a *computational*
statement — infeasible-to-find, not nonexistent: HMAC collisions exist by
counting. Stated as an axiom it would be false, and `Aead.lean` records the
same refusal for unforgeability. So "a pending-login token does not verify as a
session" is proved down to "…unless HMAC-SHA256 under two independently
derived keys collides on the same message", and stops there.
-/

namespace Crypto

/-! ## Purposes

`Purpose`, `KeyUse` and `Purpose.info` live in `Crypto.Purpose` since
2026-11-12: they are data, and the crypto primitive interface
(`Crypto.Prim.Core`) names a key by its purpose without linking OpenSSL. Every
name is where it was. -/

/-! ## The root key -/

namespace RootKey

/-- The floor: 32 bytes = 256 bits, SHA-256's output, the largest key that adds
strength to HMAC-SHA256. **Best practice, cited**: RFC 2104 §3 ("less than L
bytes is strongly discouraged"), NIST SP 800-107r1 §5.3.4 (the key should be at
least as long as the security strength wanted). `@[expose]`, with `maxBytes`: the
bounds an operator's key is decided against (`RootKey.ParseError`'s cases). -/
@[expose] def minBytes : Nat := 32

/-- The ceiling: 64 bytes, HMAC-SHA256's block size. Longer IKM adds nothing
HKDF-Extract can use, and an unbounded operator value is an unbounded
allocation at boot. -/
@[expose] def maxBytes : Nat := 64

/-- HKDF-Extract's salt for every root key: a fixed, public domain separator
(RFC 5869 §3.1 permits a non-secret constant). It makes the PRK specific to this
scheme, so the same operator secret reused by some other HKDF consumer would not
yield the same PRK. `@[expose]`: spelling, which `salt_nonempty` reads. -/
@[expose] def salt : ByteArray := "formality-crypto/RootKey/v1".toUTF8

/-- **The salt is not empty.** RFC 5869 §2.2 reads an absent salt as `HashLen`
zero bytes, and RFC 2104 §2 zero-pads a short key, so the empty salt is the
key every other HKDF consumer of the same operator secret would use: the
domain separator separates only while it is there. (That it also carries a
non-zero byte is true and not stated: `String.toUTF8` does not reduce for the
kernel across a module boundary, and the lemmas about it do not reach a
byte's value.)

TheoDD-comment-required: regression theorem added — `salt_nonempty`;
dropping the salt survived the whole package (mutation P5 of
`tool/mutations.sh`: no theorem constrained the constant, only that Extract is
applied to *some* salt, `parse_prk`) and now fails it. -/
theorem salt_nonempty : salt ≠ ByteArray.empty := by
  intro h
  have h0 : salt.size = 0 := by rw [h]; rfl
  simp [salt, String.size_toByteArray] at h0

end RootKey

/-- **The deployment's root secret.** Holds HKDF-Extract's PRK, never the
operator's text. Cannot sign: derive a `MacKey p` (`RootKey.derive`) or an AEAD
key (`RootKey.deriveAead`).

No `Repr`, no `ToString`, no `Inhabited`: a root key cannot reach a log through
`s!"{key}"`, and there is no `default` one. Its bytes live in an ordinary
`ByteArray`, which Lean does not zeroise — the same honest wall as `Aead.Key`. -/
structure RootKey where
  private mk ::
  /-- `HKDF-Extract(RootKey.salt, ikm)`. -/
  prk : ByteArray
  /-- The floor, as a field: the PRK was extracted from at least
  `RootKey.minBytes` bytes. Holds of every value, `constructor` forgeries
  included. -/
  extracted : ∃ ikm : ByteArray, RootKey.minBytes ≤ ikm.size ∧ prk = Hkdf.extractSpec RootKey.salt ikm

/-- Why operator text is not a root key. Carries lengths, never content: the
rejected text may itself be a secret, and this is logged. -/
inductive RootKeyError where
  /-- Nothing was supplied. -/
  | empty
  /-- It contains whitespace — usually a newline from a file or a paste. -/
  | whitespace
  /-- Not canonical, unpadded base64url (RFC 4648 §5): a character outside
  `A–Z a–z 0–9 - _`, `=` padding, a length no encoding produces, or non-zero
  trailing bits. Standard base64 (`+`, `/`, `=`) is refused, not translated:
  one spelling per key. -/
  | notBase64url
  /-- It decodes, to fewer than `RootKey.minBytes` bytes. -/
  | tooShort (bytes : Nat)
  /-- It decodes, to more than `RootKey.maxBytes` bytes. -/
  | tooLong (bytes : Nat)
  deriving @[expose] DecidableEq, Repr

namespace RootKey

/-- **How to make a valid key**, for every refusal message. A shell line, since
the operator is at a shell when they read it; `RootKey.generateEncoded` is the
Lean equivalent. -/
def howToGenerate : String :=
  "generate one with: head -c 32 /dev/urandom | basenc --base64url | tr -d '=\\n'"

end RootKey

/-- What is wrong, in an operator's words. Never the value. -/
def RootKeyError.describe : RootKeyError → String
  | .empty => "it is empty"
  | .whitespace => "it contains whitespace (a trailing newline from a file, or a paste?)"
  | .notBase64url => "it is not unpadded base64url (RFC 4648 §5: A-Z a-z 0-9 - _, no '=', no '+' or '/')"
  | .tooShort n => s!"it decodes to {n} bytes; a root key is at least {RootKey.minBytes} random bytes"
  | .tooLong n => s!"it decodes to {n} bytes; a root key is at most {RootKey.maxBytes} bytes"

instance : ToString RootKeyError := ⟨RootKeyError.describe⟩

namespace RootKey

/-- **Operator text → IKM bytes**, enforcing the text format. The whole rule,
in one function, which `parse` uses and `floorSpec` is stated over:

1. non-empty;
2. no whitespace (diagnosed separately: it is the common mistake);
3. canonical unpadded base64url — `Rfc4648.decode .base64urlUnpadded`'s strict rule;
4. decodes to `minBytes ≤ n ≤ maxBytes` bytes.

So a 32-byte key is exactly 43 characters. Typed passwords (`changeme`, `a`)
are refused by rule 4 whatever their spelling, since no human types 43
characters of base64url.

**What the rule cannot see:** whether the bytes are random. 43 `A`s decode to
32 zero bytes and pass. A format check cannot measure entropy; generating the
key (`generate`, `generateEncoded`, or the shell line in `howToGenerate`) is
what supplies it. -/
def decodeIkm (s : String) : Except RootKeyError ByteArray :=
  if s.isEmpty then .error .empty
  else if s.any Char.isWhitespace then .error .whitespace
  else match Rfc4648.decode .base64urlUnpadded s with
    | none => .error .notBase64url
    | some b =>
      if b.size < minBytes then .error (.tooShort b.size)
      else if maxBytes < b.size then .error (.tooLong b.size)
      else .ok b

/-- **The one place the constructor is applied**, and private: a `RootKey`
from IKM bytes. Its callers are `Crypto.RootKey.InProcess`'s `parse` and
`generate`, which reach it by `import all` (pinned by `#uses` in
`CryptoAll.lean`). Extract runs on the host's SECRET backend
(`HmacSha256.SecretBackend`), so a module with no host primitive
— a Worker's — cannot reach it even by linking; the field states the
specification (`Hkdf.extract_eq`).

**Nothing public in this module builds a root key**: this module
is the key *types*, which a Worker module may link — the session layer's session
types name `SealKey`, and an application's Worker reaches them — while a Worker must
never hold a root's bytes. Bringing a root into memory is
`Crypto.RootKey.InProcess`, which no Worker links (the Worker host's
closure checker refuses it). -/
private def ofIkm [HmacSha256.SecretBackend] (ikm : ByteArray) (h : minBytes ≤ ikm.size) : RootKey :=
  ⟨Hkdf.extract salt ikm, ikm, h, Hkdf.extract_eq salt ikm⟩


/-- **The text decoder enforces the floor** — a property over decoders, with
the old behaviour as the rejected counter.

`counter` is what three applications (one through the web framework's
`derivedBytes`) did until 2026-10-20: take any non-empty text as the key's UTF-8
bytes. It is rejected at `"changeme"`, whose 8 bytes are below the floor —
which is the whole finding, as a theorem.

The property also pins that accepted bytes ARE the base64url decoding of the
text, so an implementation that kept the floor but, say, hashed the text into
32 bytes (a passphrase KDF that accepts `changeme`) would be rejected too. -/
def floorSpec : Formality.Spec (String → Except RootKeyError ByteArray) where
  prop dec := ∀ s b, dec s = .ok b →
    minBytes ≤ b.size ∧ b.size ≤ maxBytes ∧ Rfc4648.decode .base64urlUnpadded s = some b
  impl := decodeIkm
  satisfies := by
    intro s b h
    unfold decodeIkm at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i b' hdec
    split at h
    · cases h
    split at h
    · cases h
    cases h
    refine ⟨by omega, by omega, hdec⟩
  counter s := if s.isEmpty then .error .empty else .ok s.toUTF8
  rejects := by
    intro h
    have := (h "changeme" "changeme".toUTF8 rfl).1
    revert this
    -- Not a bare `decide`: in a `module`, `String.toUTF8`'s body is not exposed,
    -- so `simp` rewrites its size to `utf8ByteSize` first, which `decide` reduces.
    simp +decide [minBytes]

/-- **The floor is SHA-256's output length**, the value `minBytes`' docstring
justifies (RFC 2104 §3: a key shorter than `L` is strongly discouraged), tied to
the hash itself rather than restated as a number. `floorSpec` is relative to
`minBytes`, so it holds of any floor; this pins which floor.

TheoDD-comment-required: regression theorem added — `minBytes_eq_digestSize`,
written after the mutation table's P6 (a 16-byte floor) built and survived every
other check; P6 now names it. -/
theorem minBytes_eq_digestSize (M : ByteArray) : minBytes = (Fips180_4.sha256 M).size := by
  rw [Fips180_4.sha256_size]; rfl

end RootKey

/-! ## Purpose-bound MAC keys -/

/-- **A MAC key for exactly one purpose.** `signToken`/`verifyTokenAt` take
one; a `MacKey p` passed where a `MacKey q` is expected is a type error.

Minted only by `RootKey.derive`. The provenance is a field (`derived`), so
every `MacKey p` — however built — is HKDF-Expand of some root under `p`'s
info. No `Repr`/`ToString`/`Inhabited`. -/
structure MacKey (p : Purpose) where
  private mk ::
  /-- The HMAC key: 32 bytes of HKDF-Expand output. -/
  bytes : ByteArray
  /-- …derived from some root, under THIS purpose's info. -/
  derived : ∃ r : RootKey, bytes = Hkdf.expandSpec r.prk (p.info .mac) 32

/-- **Derive the key for purpose `p`**: `HKDF-Expand(PRK, 0x01 ‖ label, 32)`.
Pure and cheap (one HMAC); derive once at startup and keep the `MacKey`. -/
def RootKey.derive [HmacSha256.SecretBackend] (r : RootKey) (p : Purpose) : MacKey p :=
  ⟨Hkdf.expand r.prk (p.info .mac) 32, r, Hkdf.expand_eq _ _ _ _⟩

/-- **Derive an AEAD key for purpose `p`**: `HKDF-Expand(PRK, tag(alg) ‖
label, 32)`. `none` only if OpenSSL's HMAC failed (allocation failure), which
yields a wrong-length output that `Aead.Key.ofBytes?` refuses — failing closed
(the pure backend cannot fail).

`Aead.Key` is indexed by algorithm, not by purpose; that this key is for `p` is
true by construction here and not carried by its type. -/
def RootKey.deriveAead [HmacSha256.SecretBackend] (r : RootKey) (p : Purpose) (alg : Aead.Alg) :
    Option (Aead.Key alg) :=
  Aead.Key.ofBytes? alg (Hkdf.expand r.prk (p.info (.aead alg)) 32)

/-- **What `deriveAead` returned is HKDF-Expand of THIS root under `p`'s info
for `alg`** — the use is the algorithm's, not the MAC's: an AEAD key and the
MAC key of one purpose are different keys. Whatever the backend (the AEAD key
type carries no provenance of its own, so this is where it is stated).

TheoDD-comment-required: regression theorem added — `RootKey.deriveAead_bytes`;
an AEAD key derived under the MAC use's info survived the whole package
(mutation P3 of `tool/mutations.sh`) and now fails it. -/
theorem RootKey.deriveAead_bytes [HmacSha256.SecretBackend] {r : RootKey} {p : Purpose}
    {alg : Aead.Alg} {k : Aead.Key alg} (h : r.deriveAead p alg = some k) :
    k.bytes = Hkdf.expandSpec r.prk (p.info (.aead alg)) 32 := by
  unfold RootKey.deriveAead at h
  exact (Aead.Key.bytes_of_ofBytes? h).trans (Hkdf.expand_eq _ _ _ _)

namespace MacKey

/-- **Keys for distinct purposes come from distinct HKDF inputs** — for every
pair of values, not only those `derive` made. Together with HMAC-SHA256 being a
PRF (assumed, in prose — see the module docstring) this is key independence. -/
theorem info_ne {p q : Purpose} (k₁ : MacKey p) (k₂ : MacKey q) (hpq : p ≠ q) :
    ∃ r₁ r₂ : RootKey,
      k₁.bytes = Hkdf.expandSpec r₁.prk (p.info .mac) 32 ∧
      k₂.bytes = Hkdf.expandSpec r₂.prk (q.info .mac) 32 ∧
      p.info .mac ≠ q.info .mac := by
  obtain ⟨r₁, h₁⟩ := k₁.derived
  obtain ⟨r₂, h₂⟩ := k₂.derived
  exact ⟨r₁, r₂, h₁, h₂, fun h => hpq (Purpose.info_inj h).1⟩

/-- `derive` is what the provenance field says, definitionally. -/
theorem derive_bytes [HmacSha256.SecretBackend] (r : RootKey) (p : Purpose) :
    (r.derive p).bytes = Hkdf.expand r.prk (p.info .mac) 32 := (rfl)

/-- …which is the specification, whatever the host's secret backend. -/
theorem derive_bytes_spec [HmacSha256.SecretBackend] (r : RootKey) (p : Purpose) :
    (r.derive p).bytes = Hkdf.expandSpec r.prk (p.info .mac) 32 := by
  rw [derive_bytes, Hkdf.expand_eq]

end MacKey

end Crypto
