-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Internal.UV.System

public section

/-!
# Cryptographically secure random bytes

One source: libuv's `uv_random`, exposed by Lean 4.33 as
`Std.Internal.UV.System.random` and documented "Generates cryptographically
secure random bytes". On Linux this is `getrandom(2)`.

## Why there is no longer an OpenSSL source

There used to be a second, `randomBytesOpenSSL`, over OpenSSL's `RAND_bytes`
in `c/crypto.c`. It was **removed on 2026-09-14** by the FFI-surface audit
(`FFI.md`), because it was a binding this project did not need to own:

* **It had no production caller.** A tree-wide grep found exactly one use —
  the test that existed to exercise it. Nothing in the OAuth layer,
  a PostgreSQL client, the web framework or any site ever called it.
* **The capability was already in Lean.** `Std.Internal.UV.System.random` is
  shipped and maintained by the toolchain, and was already the default here.
  Keeping a private binding for a capability the standard library provides is
  the second criterion of the audit failing: *an FFI thing that could be moved
  inside Lean and simply is not.*

**What this did and did not buy, stated precisely.** It removed 18 lines of C,
one `@[extern]` declaration and one `opaque` from *this project's* trusted base
— trust we wrote, must review, and must keep correct. It did **not** remove
trust in a C CSPRNG: `Std.Internal.UV.System.random` is itself
`@[extern "lean_uv_random"]`, so the randomness still comes from C. The gain is
that the C is the toolchain's rather than ours. Calling this "an axiom deleted"
would be false, and the distinction is the point of the audit rather than a
footnote to it.

The cross-source sanity check the old test performed is genuinely lost. It was
weak — it asserted that two 32-byte draws differ, which holds for any two draws
from any non-degenerate source — and the surviving tests still catch the failure
that matters, a stub returning zeros.
-/

namespace Crypto

/--
`n` cryptographically secure random bytes, from libuv (`getrandom(2)` on Linux),
**with their count in the type**.

`Std.Internal.UV.System.random` hands back an `IO.Promise`, so we block on its
result task. `result?` (rather than `result!`) is used so that a dropped,
never-resolved promise surfaces as an `IO` error instead of panicking or
hanging forever.

Throws rather than returning short: a truncated buffer must never be mistaken
for key material. The size check that does so is the one that produces the
proof `bs.size = n`, so a caller whose specification fixes a length (RFC 7636
§4.1's "32-octet sequence", `Oauth.generateVerifier`) can state it as a
theorem over every value this returns instead of re-checking it.
-/
def randomOctets (n : Nat) : IO {bs : ByteArray // bs.size = n} := do
  if h : n = 0 then return ⟨ByteArray.empty, by simp [h]⟩
  let promise ← Std.Internal.UV.System.random n.toUInt64
  -- `.get` blocks the current thread until the promise resolves.
  match promise.result?.get with
  | none => throw <| IO.userError "Crypto.randomBytes: uv_random promise was dropped unresolved"
  | some (.error e) => throw e
  | some (.ok bs) =>
    if h : bs.size = n then return ⟨bs, h⟩
    else throw <| IO.userError s!"Crypto.randomBytes: short read ({bs.size} of {n} bytes)"

/-- `n` cryptographically secure random bytes: `randomOctets` without the
length proof, for callers that need none. -/
def randomBytes (n : Nat) : IO ByteArray := do
  return (← randomOctets n).val

/-! `generateKey : IO ByteArray` stood here until 2026-10-20. Its docstring
said "base64url-encoded" and it returned raw bytes, and what it returned was a
`ByteArray` any function would take as a key for anything. Keys are now
`Crypto.RootKey.generate` (and `generateEncoded` for the text form), from which
purpose-bound keys are derived — see `Crypto/MacKey.lean`. -/

end Crypto
