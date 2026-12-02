-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Aead.Core
public import Rfc4648
public import Mcp.JsonRpc
public import Json.Derive
import Std.Tactic.BVDecide.Normalize.Prop
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.State` — `requestState` as encrypted, bound, expiring data

MRTR lets a server park state in the client between rounds. The spec is blunt
about what that means (basic/patterns/mrtr, server rules 4–5):

> servers MUST treat `requestState` as an attacker-controlled input. If
> `requestState` influences authorization, resource access, or business logic,
> servers MUST protect its integrity (e.g. HMAC or AEAD) and MUST reject state
> that fails verification. … servers SHOULD include … a short expiry (TTL) …
> [and] an identifier for the originating request, e.g. the method name and a
> digest of its salient parameters.

This package does not leave that to each handler. Handlers return and receive
**plaintext** state; the dispatcher seals on the way out and opens on the way
in, through a `StateSeal`. A handler cannot emit unsealed state (the wire type
for it, `Sealed`, has a private constructor) and cannot receive unverified state
(`Call.state` is filled only by `StateSeal.verify`).

## AEAD, not HMAC (2026-10-15)

Until 2026-10-15 the production seal was an HMAC-signed token: integrity and
expiry, but the client could **read** the state. It is now `aeadSeal`:
ChaCha20-Poly1305 (or AES-256-GCM) from `formality-crypto`, so the client
holds an opaque blob it can neither read nor alter.

### What goes where: the binding is in the PLAINTEXT

The token is `base64(nonce ‖ AEAD(key, nonce, aad, plaintext))` with

* `aad = "formality-mcp requestState v1"` — a fixed purpose label;
* `plaintext = be64 expiresAt ‖ be64 |binding| ‖ binding ‖ state`, where the
  binding is `[method, subject, arguments]` (`stateBinding`), in full.

The usual design puts the binding in the AAD (the verifier knows it, so it
need not travel). We put it in the plaintext, and the reason is a theorem.
With the binding in the AAD, "a token minted for `b` is refused under `b'`"
holds only because a tag collision is *infeasible to find* — a computational
fact no Lean statement can carry. With the binding in the plaintext, it
follows from AEAD **correctness alone** (`decrypt ∘ encrypt = id`): opening
recovers exactly the binding that was sealed, and the comparison refuses.
That is `Mcp.Theory.aead_refuses_other_binding`, for every lawful AEAD.
Provability beats brevity: the cost is that the token grows by the size of the
request's own arguments, bounded by the request that minted it.

Not a digest of the binding, either: `sha256 b = sha256 b'` for `b ≠ b'` is
again only infeasible, so a digest would put the separation back on a
computational assumption. The full binding keeps it a theorem.

Expiry is in the plaintext for the same reason: it is authenticated, and it is
nobody's business but the server's.

### Where the nonce comes from

`StateSeal.mint` takes a `Crypto.Aead.Nonce` — a value only `Nonce.fresh`
(the CSPRNG) can produce. The dispatcher stays pure, so it receives the fresh
nonce as an argument exactly as it receives the time (`serve s now fresh …`);
the IO edges (`Stdio.handleLine`, `McpHttp.respondLive`) draw one per request. One
request seals at most one state (`Body.inputRequired` carries `Option
Sealed`), so one fresh nonce per request is one nonce per sealing. The
residual — a caller hoisting the draw out of its loop — is not prevented by
any type (Lean has no linear types); `Mcp.Theory.freshNonceSpec` pins the part
that is statable: the sealer puts the nonce it is handed on the wire, rather
than one of its own.

## What the binding covers, and what it does not

A state minted for `tools/call deploy {env: "staging"}` is refused on
`tools/call deploy {env: "prod"}`.

It does **not** cover the authenticated principal, which rule 5 also asks for:
over stdio there is no principal, and HTTP authorization belongs to the
layer that admits a request. Nor
does it make state single-use — the spec says so itself, and a server needing
that must keep server-side state.
-/

open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

namespace Mcp

/-- Sealed state, ready for the wire. Only this module can construct one. -/
structure Sealed where
  private mk ::
  token : String

/-- Why opened state was refused. All of them become `-32602`. -/
inductive StateError where
  | invalid (why : String)
  | wrongBinding
  /-- The server holds no seal (`Server.stateSeal = none`), so it never issued
  a `requestState` and none can verify (mrtr rule 4). -/
  | unissued
  deriving Repr

def StateError.describe : StateError → String
  | .invalid w => s!"requestState failed verification: {w}"
  | .wrongBinding => "requestState was issued for a different request"
  | .unissued => "requestState was not issued by this server: it parks no state"

/-- A sealing scheme. `mint`'s result is wrapped by `StateSeal.sealState`, which
is the only place a `Sealed` is created. `mint` takes a FRESH nonce: the only
inhabitants of `Crypto.Aead.Nonce` come from the CSPRNG. -/
structure StateSeal where
  mint : (fresh : Crypto.Aead.Nonce) → (binding : String) → (expiresAt : Nat) →
    (state : String) → String
  verify : (binding : String) → (now : Nat) → (token : String) → Except StateError String

/-- What a sealed state is bound to: method, subject, arguments. Printed by
`jsonText` (formality-parse's), total at any depth, so two bindings never share a text (`printD`, whose fallback past 512 levels would
make every over-deep argument one binding, is not used). -/
def stateBinding (method subject : String) (args : JsonValue) : String :=
  jsonText (.arr [.str method, .str subject, args])

/-- **What sealing needs from one request's transport**: a nonce fresh for
this request when the server has a seal, and nothing when it has none
(`Server.stateSeal = none`). A dependent type, so that a server without a seal
is served without a nonce — and so without a CSPRNG draw or an AEAD in the
host (a Worker) — while a server WITH one cannot be served
without its nonce: "a seal but no nonce" has no inhabitant, where an
`Option Nonce` beside an `Option StateSeal` would have held it. -/
abbrev StateSeal.Fresh : Option StateSeal → Type
  | some _ => Crypto.Aead.Nonce
  | none => Unit

/-- **Draw what sealing one request needs**: `Nonce.fresh` (the CSPRNG) for a
seal, nothing without one. The IO edges' one call for it, so a nonce is drawn
exactly when it can be used. -/
def StateSeal.drawFresh : (sl : Option StateSeal) → IO (StateSeal.Fresh sl)
  | some _ => Crypto.Aead.Nonce.fresh
  | none => pure ()

@[no_expose] def StateSeal.sealState (s : StateSeal) (fresh : Crypto.Aead.Nonce) (binding : String)
    (expiresAt : Nat) (state : String) : Sealed :=
  ⟨s.mint fresh binding expiresAt state⟩

/-! ## The plaintext layout, with both round trips proved -/

namespace StateCodec

/-- 64-bit big-endian. Values ≥ 2⁶⁴ wrap; every theorem below assumes `< 2⁶⁴`
(a Unix time or a length). -/
def be64 (n : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat (n / 2^56), UInt8.ofNat (n / 2^48), UInt8.ofNat (n / 2^40),
     UInt8.ofNat (n / 2^32), UInt8.ofNat (n / 2^24), UInt8.ofNat (n / 2^16),
     UInt8.ofNat (n / 2^8), UInt8.ofNat n]⟩

/-- Read exactly eight bytes, big-endian. -/
def unBe64 (b : ByteArray) : Option Nat :=
  match b.data.toList with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    some (b0.toNat * 2^56 + b1.toNat * 2^48 + b2.toNat * 2^40 + b3.toNat * 2^32 +
      b4.toNat * 2^24 + b5.toNat * 2^16 + b6.toNat * 2^8 + b7.toNat)
  | _ => none

theorem size_be64 (n : Nat) : (be64 n).size = 8 := rfl

theorem unBe64_be64 {n : Nat} (h : n < 2^64) : unBe64 (be64 n) = some n := by
  simp only [unBe64, be64, UInt8.toNat_ofNat', Option.some.injEq]
  omega

theorem be64_of_unBe64 {b : ByteArray} {n : Nat} (h : unBe64 b = some n) : be64 n = b := by
  unfold unBe64 at h
  split at h
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 hl
    simp only [Option.some.injEq] at h
    subst h
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [hl]
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
    have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
    simp only [be64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)
  · cases h

/-- `be64 expiresAt ‖ be64 |binding| ‖ binding ‖ state`. -/
def encodePlain (expiresAt : Nat) (binding state : ByteArray) : ByteArray :=
  be64 expiresAt ++ (be64 binding.size ++ (binding ++ state))

def decodePlain (pt : ByteArray) : Option (Nat × ByteArray × ByteArray) := do
  let e ← unBe64 (pt.extract 0 8)
  let l ← unBe64 (pt.extract 8 16)
  if 16 + l ≤ pt.size then some (e, pt.extract 16 (16 + l), pt.extract (16 + l) pt.size)
  else none

theorem decodePlain_encodePlain {e : Nat} {b s : ByteArray} (he : e < 2^64)
    (hb : b.size < 2^64) : decodePlain (encodePlain e b s) = some (e, b, s) := by
  have hsz : (encodePlain e b s).size = 16 + b.size + s.size := by
    simp only [encodePlain, ByteArray.size_append, size_be64]; omega
  have h1 : (encodePlain e b s).extract 0 8 = be64 e :=
    ByteArray.extract_append_eq_left (size_be64 e).symm
  have h2 : (encodePlain e b s).extract 8 16 = be64 b.size := by
    unfold encodePlain
    rw [ByteArray.extract_append_size_add' (i := 0) (j := 8) (size_be64 e).symm]
    exact ByteArray.extract_append_eq_left (size_be64 _).symm
  have h3 : (encodePlain e b s).extract 16 (16 + b.size) = b := by
    unfold encodePlain
    rw [show (16 : Nat) = 8 + 8 from rfl, Nat.add_assoc,
      ByteArray.extract_append_size_add' (i := 8) (j := 8 + b.size) (size_be64 e).symm,
      ByteArray.extract_append_size_add' (i := 0) (j := b.size) (size_be64 _).symm]
    exact ByteArray.extract_append_eq_left rfl
  have h4 : (encodePlain e b s).extract (16 + b.size) (encodePlain e b s).size = s := by
    rw [hsz]
    unfold encodePlain
    rw [show (16 : Nat) = 8 + 8 from rfl, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
      ByteArray.extract_append_size_add' (size_be64 e).symm,
      ByteArray.extract_append_size_add' (size_be64 _).symm]
    exact ByteArray.extract_append_eq_right rfl rfl
  have hle : 16 + b.size ≤ (encodePlain e b s).size := by omega
  simp only [decodePlain, h1, h2, unBe64_be64 he, unBe64_be64 hb, h3, h4, hle,
    bind, Option.bind, ite_true]

theorem encodePlain_of_decodePlain {pt : ByteArray} {e : Nat} {b s : ByteArray}
    (h : decodePlain pt = some (e, b, s)) : encodePlain e b s = pt := by
  unfold decodePlain at h
  cases he : unBe64 (pt.extract 0 8) with
  | none => simp [he, bind, Option.bind] at h
  | some e' =>
  cases hl : unBe64 (pt.extract 8 16) with
  | none => simp [he, hl, bind, Option.bind] at h
  | some l =>
  simp only [he, hl, bind, Option.bind] at h
  by_cases hle : 16 + l ≤ pt.size
  · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have he8 := be64_of_unBe64 he
    have hl8 := be64_of_unBe64 hl
    have hbs : (pt.extract 16 (16 + l)).size = l := by
      simp [ByteArray.size_extract]; omega
    unfold encodePlain
    rw [he8, hbs, hl8]
    rw [← ByteArray.extract_eq_extract_append_extract (16 + l) (by omega) (by omega),
      ← ByteArray.extract_eq_extract_append_extract 16 (by omega) (by omega),
      ← ByteArray.extract_eq_extract_append_extract 8 (by omega) (by omega),
      ByteArray.extract_zero_size]
  · simp [hle] at h

end StateCodec

/-! ## The AEAD seal -/

open StateCodec

/-- The purpose label, as associated data. A layout change bumps it, so an old
token fails authentication rather than being parsed under the wrong layout. -/
def stateAad : ByteArray := "formality-mcp requestState v1".toUTF8

/-- The sealing construction, over ANY AEAD scheme. Production instantiates it
with OpenSSL (`aeadSeal`, in `Mcp.State.Openssl`); the theorems in `Mcp.Theory` are stated for every
lawful scheme, so they hold of OpenSSL's relative to exactly one named axiom.

`verify` checks, in order: base64, length, **authentication** (before anything
inside is parsed), layout, binding, expiry, UTF-8. -/
def aeadSealOver (sch : Crypto.Aead.Raw.Scheme) (key : ByteArray) : StateSeal where
  mint fresh binding expiresAt state :=
    Rfc4648.encodeString .base64
      (sch.sealBox key fresh stateAad (encodePlain expiresAt binding.toUTF8 state.toUTF8)).toBytes
  verify binding now token :=
    match Rfc4648.decode .base64 token with
    | none => .error (.invalid "not base64")
    | some raw =>
    match Crypto.Aead.Box.ofBytes? raw with
    | none => .error (.invalid "too short")
    | some box =>
    match sch.openBox key stateAad box with
    | none => .error (.invalid "authentication failed")
    | some pt =>
    match decodePlain pt with
    | none => .error (.invalid "malformed")
    | some (e, b, s) =>
      if b ≠ binding.toUTF8 then .error .wrongBinding
      else if e ≤ now then .error (.invalid "expired")
      else match String.fromUTF8? s with
        | none => .error (.invalid "state is not UTF-8")
        | some st => .ok st

/-- The model seal's token: the binding, the expiry and the state, in the clear. -/
structure ModelToken where
  b : String
  e : Nat
  s : String
  deriving Json.Encode, Json.Decode

/-- A transparent seal: the binding and state in the clear, NO integrity.

For the theorems only, where the kernel must be able to compute through the
dispatcher. It is a faithful model of the binding check, and of nothing else.
Using it in a server would violate mrtr rule 4 — which is why it is named for
what it lacks. -/
def unprotectedModelSeal : StateSeal where
  mint _ binding expiresAt state := jsonText (Json.encode ({ b := binding, e := expiresAt, s := state } : ModelToken))
  verify binding now token := do
    match Json.decodeText (α := ModelToken) token with
    | .error (.parse _) => throw (.invalid "not JSON")
    | .error (.decode _) => throw (.invalid "malformed")
    | .ok { b, e, s } =>
        if now ≥ e then throw (.invalid "expired")
        else if b == binding then pure s else throw .wrongBinding

end Mcp
