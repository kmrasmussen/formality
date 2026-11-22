-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.MacKey
public import Crypto.Random
-- `RootKey`'s constructor and its one mint (`ofIkm`) are private to
-- `Crypto.MacKey`; this module is the only one that reaches them (`#uses`,
-- `CryptoAll.lean`).
import all Crypto.MacKey

/-!
# `Crypto.RootKey.InProcess` — a root key brought into this process's memory

Kasper, 2026-11-14: **a secret the platform holds must never be
pulled into our memory to compute with it.** On a Cloudflare Worker the
deployment's root key is a non-extractable WebCrypto key (`ROOT_KEY`,
host-held, the Worker host `HostHeld`): the wasm module names a key by its
purpose and the host derives it (`crypto.subtle.deriveKey`). Once HMAC had a
pure backend, a Worker module *could* parse the root's text and
derive with `HmacSha256.Backend.pure` — the right answer, with the secret in
wasm memory, where a bug, a crash dump or a log could expose it. Until this
module the rule was prose.

**This module is every way to build a `RootKey` from bytes**: from operator
text (`parse`, `parse?`) and from the CSPRNG (`generate`, and `generateEncoded`
for the text form). `Crypto.MacKey` keeps the types — `RootKey`, `MacKey p`,
`SealKey p alg` through `Crypto.SealKey` — and the derivations from a root
already held, and builds no root itself; its one mint `ofIkm` is private and
reached from here by `import all`.

**Who may link it: native hosts only.** A process that holds its root in its
own memory (a native server, its tests, `fdev`) imports this. A Worker module
must not, and cannot without the build refusing it:

* every Worker app's build (the Worker host's closure checker, over the closure its
  build script links) refuses a module closure containing this module,
  naming the path to it — automatically, for every app built as a Worker;
* each app's audit file pins it at elaboration (`#forbid_runtime_imports from
  <WorkerExports> : Crypto.RootKey.InProcess`: the Worker host's example,
  an application, both blueprints).

**Why a module boundary, not a type.** Every `HmacSha256.Backend` is the pure
one (`Backend.subsingleton`): the logic cannot tell OpenSSL from the pure
definition, so no type, class or proof obligation can admit one and refuse the
other — any predicate on backends transfers along `Backend.eq_pure`. Where a
secret lives is a fact about the *run-time link*, and the run-time link is
what is pinned. That is the honest level of the guarantee: it rests on the
import graph and on `RootKey`'s private constructor (`#mints`, `#uses`, and
fl-audit's cross-module mint check for a `by constructor` or an `import all`
forgery elsewhere).

Natively nothing changed: every name is where it was (`Crypto.RootKey.parse`,
…), each runs on the host's `HmacSha256.SecretBackend` (OpenSSL in every
native executable), and the umbrella `Crypto` imports this module.

**Since 2026-11-14 there is also a type-level refusal**, beneath this link
check (which stays, as defence in depth): every function here takes
`[HmacSha256.SecretBackend]`, which only a host primitive inhabits — the pure
definition has no mint and OpenSSL's does not link into wasm — so a Worker
module that links this one still cannot call `parse` (`Crypto.HmacSha256.Secret`).
The "Why a module boundary, not a type" paragraph above is the reasoning as it
stood for `HmacSha256.Backend`; the answer to it was a second class whose
inhabitants are minted rather than proved.
-/

public section

namespace Crypto

namespace RootKey

/-- **Parse an operator-supplied root key**: `decodeIkm`'s rule, then
HKDF-Extract. The error says what is wrong; `howToGenerate` says what to do.
The root then lives in this process's memory: a native host's operation. -/
@[nospecialize] def parse [HmacSha256.SecretBackend] (s : String) : Except RootKeyError RootKey :=
  match decodeIkm s with
  | .error e => .error e
  | .ok b =>
    -- `decodeIkm` already refused short input; this re-check is what lets the
    -- floor be a field without a proof about `decodeIkm` here.
    if h : minBytes ≤ b.size then .ok (ofIkm b h) else .error (.tooShort b.size)

/-- `parse`, forgetting the reason. -/
def parse? [HmacSha256.SecretBackend] (s : String) : Option RootKey := (parse s).toOption

/-- **A fresh root key from the CSPRNG** (`getrandom(2)`): 32 bytes. For a
process that may manufacture its own key (the web framework's `derived`): the key lives as
long as the process, so a restart signs everyone out. -/
@[nospecialize] def generate [HmacSha256.SecretBackend] : IO RootKey := do
  let b ← randomBytes minBytes
  if h : minBytes ≤ b.size then return ofIkm b h
  else throw <| IO.userError "Crypto.RootKey.generate: CSPRNG returned short"

/-- **A fresh root key as the text `parse` accepts** — 43 characters of
base64url over 32 CSPRNG bytes — for writing to a key file or a secret store.
The caller holds a secret `String`; do not log it. -/
def generateEncoded : IO String := do
  let b ← randomBytes minBytes
  if b.size < minBytes then
    throw <| IO.userError "Crypto.RootKey.generateEncoded: CSPRNG returned short"
  return Rfc4648.encodeString .base64urlUnpadded b

/-- **`parse` is `decodeIkm`, then Extract**: the PRK of a parsed root is the
specification's HKDF-Extract of the decoded bytes, whatever the backend. The
fact the Worker's host-held root is stated against
(the Worker host's held-key type): the two hosts read one text to one PRK. -/
theorem parse_prk [HmacSha256.SecretBackend] {s : String} {r : RootKey} (h : parse s = .ok r) :
    ∃ ikm, decodeIkm s = .ok ikm ∧ r.prk = Hkdf.extractSpec salt ikm := by
  unfold parse at h
  split at h
  · cases h
  · rename_i b hb
    split at h
    · cases h
      exact ⟨b, hb, Hkdf.extract_eq _ _⟩
    · cases h

end RootKey

end Crypto
