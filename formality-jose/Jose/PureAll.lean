-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Jose.Pure
import Jose.Rfc.Rfc7515.Sign
import Jose.Rfc.Rfc7515.SignLeanJson
import Jose.Rfc.Rfc7515.SignHeaderJwk
import Jose.LeanJson
import KernelDecide
import Mints
import ImportGuard

/-!
# `Jose.PureAll` — the audit root of formality-jose (the pure half)

Plain on purpose: `#mints` and `#forbid_imports` refuse inside a `module`. The full audit — `VerifiedJwt`'s mint set over every module that can
build one, the signer pins, the closure pins on the native modules — is
`Jose.All`, in the native JOSE host package, where the whole family is in scope. This
file is what the pure package can say alone, and the package boundary is the
first lock on it (this package does not require the OpenSSL host package, so a
native module cannot be imported); the pins below are the second, against a
future edit that adds the `require`.
-/

/-- info: import closure clear of [Oauth, Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oauth Oidc Auth

/-- info: import closure clear of [CryptoOpenssl, JoseOpenssl] -/
#guard_msgs in
#forbid_imports CryptoOpenssl JoseOpenssl

/-! ## The JSON value's equality is decided by the kernel (2026-11-23)

`Jose.JsonValue`'s `DecidableEq` is formality-rfc8259's `decEq`, and JOSE
writes none of its own. The two theorems below are what a client of the reader
relies on — the shape the OAuth protocol layer's own `jeq` was written for
until this change — and both are closed by **kernel reduction**: `#print
axioms` shows the standard three and nothing else. What the pins rule out is
the compiler's verdict: a `native_decide` proof adds an axiom of its own —
`<decl>._native.native_decide.ax_1_1` under Lean 4.35, `Lean.ofReduceBool`
before it (J60 in `tool/mutations.sh`, run by hand 2026-11-23) — and a kernel
verdict adds none.

Here rather than in `Jose.Json` because this file is *plain*. A module importer
of formality-rfc8259 sees `Decimal`'s `DecidableEq` and `Json.parse`'s body as
that package left them — the first unexposed, the second hidden by design (a
parser is cited through its laws) — and a decision over parsed values needs
both; a plain importer sees every body. The census root is this package's one
plain file, which is the arrangement `Oauth.All` uses for the same reason.

Seen failing (2026-11-23, each reverted): with the instance wrapped
`opaque decEqOpaque := decEq`, **both** theorems stop —
`kernel_decide: the kernel did not reduce the proposition to true` — which is
what an equality the kernel cannot unfold buys; with the second pin re-done by
`native_decide`, the guard below names the compiler's axiom (J60). A *wrong*
instance cannot be written in the first place: `isTrue`/`isFalse` owe a proof of
`a = b`, so the defect this guards is never "answers wrongly", only "does not
answer the kernel" (or answers by the compiler). -/

namespace Jose.Json

/-- **Two spellings, one value, decided equal.** `\/` and `/` denote the same
character (RFC 8259 §7); the decision walks an object's members, an array's
items and a nested object to find every value agreeing. -/
theorem parse_escaped_slash_eq :
    parse "{\"a\":[\"x\\/y\",{\"b\":null}],\"c\":true}" =
      parse "{\"a\":[\"x/y\",{\"b\":null}],\"c\":true}" := by
  kernel_decide

/-- **Different values, decided different.** One number changed in the same
shape — so the decision is a decision, and not a constant. -/
theorem parse_distinct_numbers_ne :
    parse "{\"a\":[1,2],\"c\":true}" ≠ parse "{\"a\":[1,3],\"c\":true}" := by
  kernel_decide

end Jose.Json

/-- info: 'Jose.Json.parse_escaped_slash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Json.parse_escaped_slash_eq

/-- info: 'Jose.Json.parse_distinct_numbers_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Json.parse_distinct_numbers_ne

/-! ## The typed claims payload (2026-11-23): the reader on real texts, and the
constructors that cannot exist

`Jose.Rfc.Rfc7519.Claims` is the payload as a value: the read-back (`ofPayload?`)
is decided once, where the bytes enter, and the builder holds the value. The
pure package has no suite (`gate.json`: the runnable suite is the native
host's `josetest`, because signing needs a host), so the reader's laws are
exercised here, on the texts the native suite's refusal list names: a JSON
object is a claims set; an array, a bare text, invalid UTF-8 and an empty
payload are not; and — the depth rule (RFC 7493 §2.3, the stack's declared
strengthening since 2026-11-19) — an object whose *nested* member repeats a
name is **not**. These are compiled checks (`#guard`), so a reader that
loosens or tightens fails the build; the same statement quantified over every
byte string is `JwtClaims.ofPayload?_isSome_iff`. -/

namespace Jose.JwtClaims

-- a claims set the reader accepts is one, and its payload is the bytes given
#guard (JwtClaims.ofPayload? "{\"sub\":\"x\"}".toUTF8).isSome
#guard ((JwtClaims.ofPayload? "{\"sub\":\"x\"}".toUTF8).map (·.toPayload)) ==
  some "{\"sub\":\"x\"}".toUTF8
-- …an array, a scalar, invalid UTF-8, and nothing at all are refused
#guard !(JwtClaims.ofPayload? "[]".toUTF8).isSome
#guard !(JwtClaims.ofPayload? "x".toUTF8).isSome
#guard !(JwtClaims.ofPayload? ⟨#[0x7b, 0xff, 0x7d]⟩).isSome
#guard !(JwtClaims.ofPayload? ByteArray.empty).isSome
-- …a name twice at the claims set's own level is refused (RFC 7519 §4)
#guard !(JwtClaims.ofPayload? "{\"a\":1,\"a\":2}".toUTF8).isSome
-- …and inside a nested object too (I-JSON, the declared strengthening)
#guard !(JwtClaims.ofPayload? "{\"cnf\":{\"jkt\":\"a\",\"jkt\":\"b\"}}".toUTF8).isSome
-- …while a nested object with distinct names is accepted
#guard (JwtClaims.ofPayload? "{\"cnf\":{\"jkt\":\"a\"}}".toUTF8).isSome

end Jose.JwtClaims

/-! ## The builder's refusal: the missing constructor, as a build-time fact

**The typed builder's refusal has no "not a claims set" constructor** — the
defect `signCompact` used to check at run time has no inhabitant in
`ClaimsSignError`, because the payload is a `JwtClaims`
(`JwtClaims.claimsSet` is a theorem, not a branch). This check fails the
build if the constructor comes back. -/

/-- error: Unknown constant `Jose.ClaimsSignError.notClaimsSet` -/
#guard_msgs in
#check Jose.ClaimsSignError.notClaimsSet

/-! ## The axioms these rest on: the standard three, nothing else -/

/-- info: 'Jose.JwtClaims.claimsSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.JwtClaims.claimsSet

/-- info: 'Jose.JwtClaims.ofPayload?_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.JwtClaims.ofPayload?_isSome_iff

/-- info: 'Jose.JwtClaims.toPayload_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.JwtClaims.toPayload_reads

/-- info: 'Jose.Jws.readsBackClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.Jws.readsBackClaims

/-- info: 'Jose.signClaimsBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jose.signClaimsBy
