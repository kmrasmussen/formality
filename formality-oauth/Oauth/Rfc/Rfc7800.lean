-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7638.Core
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A resource server reading `cnf` links no libLean at run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc7800` — the `cnf` claim, as this stack reads and writes it

RFC 7800, *Proof-of-Possession Key Semantics for JSON Web Tokens*, defines the
`cnf` (confirmation) claim: a JSON object whose members name the key a
presenter must prove possession of. RFC 9449 §6.1 adds the confirmation
method this stack uses, `jkt` — the RFC 7638 SHA-256 thumbprint of the DPoP
public key — and §6.2 puts the same object in an introspection answer.

```
"cnf": { "jkt": "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I" }
```

One reader and one writer, shared by the access token (`Oauth.Rfc9068`,
`AccessClaims.cnf`) and the introspection answer (`Oauth.Rfc7662`,
`ActiveClaims.cnf`), so the two formats cannot read the claim differently.

## What is read, and what is refused

* **`{"jkt": <thumbprint>}`, exactly** — `jkt` a canonical unpadded base64url
  string of 32 octets (`Jose.JwkThumbprint.ofWire?`, RFC 9449 §6.1: "the
  base64url encoding … of the JWK SHA-256 Thumbprint").
* **Any other confirmation method is refused** — `x5t#S256` (RFC 8705, mutual
  TLS), `jwk`, `jwe`, `kid` (RFC 7800 §3.2–§3.4), or any of them beside `jkt`.
  Correctness, not taste: a token bound to a key this resource server cannot
  check would otherwise be accepted *unbound*. RFC 7800 §3.1 lets a token
  carry several methods; a reader that checked only `jkt` and ignored a
  certificate binding beside it would accept the token with half its
  confirmation unchecked. Refusing is the fail-closed reading; it costs only
  a token bound to a method this stack does not offer.
* **Not an object** — refused.

## Generic in the confirmation method

The IANA "JWT Confirmation Methods" registry (RFC 7800 §7.2) is open: `jwk`,
`jwe`, `kid` (RFC 7800), `jku` (RFC 8747), `x5t#S256` (RFC 8705, mutual TLS),
`jkt` (RFC 9449, DPoP), `osc` (RFC 9203). So a confirmation method is a
VALUE, `Cnf.Method B` — its registered member name and a codec for its value
with the two laws every method must prove — and the reader and writer are
generic in it (`Method.read`, `Method.write`). `Cnf.jkt` is RFC 9449's
method; `Cnf.read` and `Cnf.write` are the generic ones at `jkt`, exactly
the functions this module had before the generalisation (`read_eq_legacy`
in `Oauth.Rfc9449.Legacy` is that, for every input). `cnf` is generic, not a closed sum.

**One method per reader.** A reader at `Method B` accepts exactly
`{"<name>": v}` with `v` the method's form, and refuses every other object,
so a token carrying a second method beside it is refused rather than read
half-checked (D-DPoP-RS-2, now a property of every method:
`Method.read_ok`). A resource server accepting two methods (DPoP and mutual
TLS) needs a method whose binding type is their sum, and its own reader;
none is written yet (the mTLS instance is a follow-up).

## What is proved

For every method (`Method.read_write`, `Method.write_read`,
`Method.read_ok`), and so for `jkt`:

* `read_write` — the writer's form reads back, for every well-formed binding
  (`Method.WellFormed`; for `jkt`, one `ofWire?` accepts): **the round trip**.
* `write_read` — whatever the reader accepts IS the writer's form of what it
  returned: **strictness**, so there is one spelling of a confirmation.
-/

namespace Oauth.Cnf

open Jose

/-- Why a `cnf` value is not one this stack reads. Carries no token content.

The descriptions name `jkt`, the one method a reader is instantiated at
today; they are wire text (`error_description`), so generalising them to
name the method is a behaviour change, left for the second instance. -/
inductive CnfError where
  /-- RFC 7800 §3.1: `cnf` is a JSON object. -/
  | notObject
  /-- A confirmation method other than the reader's alone — mutual TLS's
  `x5t#S256`, a `jwk`, a `kid`, or any of them beside it — or the method's
  member with a value of the wrong JSON type. -/
  | unsupportedMethod
  /-- The method's member has the right JSON type, but is not a value of the
  method (for `jkt`: not the base64url of a SHA-256 digest, RFC 9449 §6.1). -/
  | badThumbprint
  deriving Repr, DecidableEq

def CnfError.describe : CnfError → String
  | .notObject => "cnf is not a JSON object (RFC 7800 §3.1)"
  | .unsupportedMethod => "cnf names a confirmation method other than jkt alone; this resource server checks DPoP (RFC 9449 §6.1) only, and refuses a binding it cannot check"
  | .badThumbprint => "cnf.jkt is not a base64url SHA-256 JWK thumbprint (RFC 9449 §6.1)"

/-! ## A confirmation method -/

/-- **A confirmation method** (RFC 7800 §3.1, an entry of the IANA "JWT
Confirmation Methods" registry): the member name it is registered under, and
its value's codec, with the two laws that make `cnf` one fact rather than a
reader and a writer that happen to agree.

`readValue` decides its own refusal (`unsupportedMethod` for a value of the
wrong JSON type, `badThumbprint` for a value of the right type that is not
one of the method's), so an instance keeps the error a reader of it always
gave. -/
structure Method (B : Type) where
  /-- The registered member name: `jkt`, `x5t#S256`, … -/
  name : String
  /-- The member's value, read. -/
  readValue : JsonValue → Except CnfError B
  /-- The member's value, written. -/
  writeValue : B → JsonValue
  /-- The bindings the writer's form reads back as. -/
  WellFormed : B → Prop
  /-- **Strictness**: a value the reader accepts is the writer's form of
  what it returned. -/
  write_readValue : ∀ {v : JsonValue} {b : B}, readValue v = .ok b → writeValue b = v
  /-- **Round trip**, for every well-formed binding. -/
  readValue_write : ∀ {b : B}, WellFormed b → readValue (writeValue b) = .ok b

namespace Method

variable {B : Type} (m : Method B)

/-- **The `cnf` object for a binding under `m`**: `{"<name>": <value>}`. -/
def write (b : B) : JsonValue := .obj [(m.name, m.writeValue b)]

/-- **Read a `cnf` value under `m`**: exactly `{"<name>": <value>}`. Any
other member, alone or beside it, is refused (fail closed, D-DPoP-RS-2). -/
def read : JsonValue → Except CnfError B
  | .obj [(n, v)] => if n = m.name then m.readValue v else .error .unsupportedMethod
  | .obj _ => .error .unsupportedMethod
  | _ => .error .notObject

variable {m}

/-- **The round trip**: a well-formed binding's `cnf` reads back as it. -/
theorem read_write {b : B} (h : m.WellFormed b) : m.read (m.write b) = .ok b := by
  simp [read, write, m.readValue_write h]

/-- **Strictness**: whatever the reader accepts is the writer's form of what
it returned — one spelling per confirmation, for every method. -/
theorem write_read {v : JsonValue} {b : B} (h : m.read v = .ok b) : m.write b = v := by
  unfold read at h
  split at h
  · rename_i n x
    split at h
    · rename_i hn; subst hn; simp [write, m.write_readValue h]
    · cases h
  · cases h
  · cases h

/-- **Only the writer's form is read**: a `cnf` the reader accepts is a
one-member object naming the method. -/
theorem read_ok {v : JsonValue} {b : B} (h : m.read v = .ok b) :
    v = .obj [(m.name, m.writeValue b)] :=
  (write_read h).symm

end Method

/-! ## RFC 9449 §6.1: `jkt` -/

/-- `ofWire?` returns the string it was given (formality-jose's law: the
reader's body is hidden). -/
theorem ofWire?_wire {s : String} {t : JwkThumbprint} (h : JwkThumbprint.ofWire? s = some t) :
    t.wire = s :=
  JwkThumbprint.ofWire?_wire h

/-- `jkt`'s value: a string `ofWire?` reads, refused as `badThumbprint`
otherwise; any other JSON type is `unsupportedMethod` (as the reader before
the generalisation had it: `{"jkt": 5}` matched no `jkt` pattern). -/
def jktValue : JsonValue → Except CnfError JwkThumbprint
  | .str s => match JwkThumbprint.ofWire? s with
    | some t => .ok t
    | none => .error .badThumbprint
  | _ => .error .unsupportedMethod

/-- **RFC 9449 §6.1's confirmation method**: `jkt`, the base64url RFC 7638
SHA-256 thumbprint of the DPoP public key. -/
def jkt : Method JwkThumbprint where
  name := "jkt"
  readValue := jktValue
  writeValue t := .str t.wire
  WellFormed t := JwkThumbprint.ofWire? t.wire = some t
  write_readValue := by
    intro v t h
    unfold jktValue at h
    split at h
    · rename_i s
      split at h
      · rename_i t' ht; cases h; simp [ofWire?_wire ht]
      · cases h
    · cases h
  readValue_write := by
    intro t h
    simp [jktValue, h]

/-- **The `cnf` object for a DPoP binding** (RFC 7800 §3.1, RFC 9449 §6.1):
`{"jkt": …}`. -/
def write (t : JwkThumbprint) : JsonValue := jkt.write t

/-- **Read a `cnf` value**: exactly `{"jkt": <thumbprint>}`. -/
def read : JsonValue → Except CnfError JwkThumbprint := jkt.read

theorem write_eq (t : JwkThumbprint) : write t = .obj [("jkt", .str t.wire)] := rfl

/-- **The round trip**: a well-formed thumbprint's `cnf` reads back as it. -/
theorem read_write {t : JwkThumbprint} (h : JwkThumbprint.ofWire? t.wire = some t) :
    read (write t) = .ok t :=
  Method.read_write (m := jkt) h

/-- **Strictness**: whatever the reader accepts is the writer's form of what
it returned — one spelling per confirmation. -/
theorem write_read {v : JsonValue} {t : JwkThumbprint} (h : read v = .ok t) : write t = v :=
  Method.write_read h

/-- **Only the writer's form is read**: a `cnf` the reader accepts is a
one-member object naming `jkt`. -/
theorem read_ok {v : JsonValue} {t : JwkThumbprint} (h : read v = .ok t) :
    v = .obj [("jkt", .str t.wire)] :=
  (write_read h).symm

end Oauth.Cnf
