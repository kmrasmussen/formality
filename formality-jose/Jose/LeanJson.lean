-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7517
public meta import Jose.Rfc.Rfc7517
public import Jose.Json
public meta import Jose.Json
public meta import Jose.Theory
public import Rfc8259.JsonText
public meta import Rfc8259.JsonText
public import Rfc8259.LeanBridge
public meta import Rfc8259.LeanBridge
public import Lean.Data.Json.Printer
public meta import Lean.Data.Json.Printer
public import Lean.Data.Json.Parser
public meta import Lean.Data.Json.Parser
import Jose.Theory.Read

public section

/-!
# `Jose.LeanJson` — this package's JSON against `Lean.Json`, at build time

**Imported by `Jose.All` only, never by a run-time module.** Until
2026-11-12 these comparisons ran in `josetest` at run time, so
the suite imported formality-parse's `Lean.Json` bridge and linked libLean
(131 MB) for them. They run here, at build time, as the `Aws.PostPolicyLean`
pattern runs the old policy printer beside the new one: a broken comparison
fails `lake build`, where it failed the suite. (The JWS header's grid is
`Jose.Rfc.Rfc7515.SignLeanJson`'s, beside the theorem it executes.)

`Lean.Json.compress` is `partial`, so "the bytes are the old ones" is not a
theorem anywhere; it is this differential, over the samples below.

## What is compared

`legacyJwksJson` is `PublishedJwks.toJson` as it stood until 2026-11-11,
verbatim: `Lean.Json.mkObj` of `wire`, which sorts each key's
members. Three statements, for every sample set:

1. **Through the bridge, the bytes are the old ones** (what `josetest`
   checked): `JsonValue.toLean` of today's document, `compress`ed and
   `printD`ed, is the legacy document's text, byte for byte. The bridge sorts
   as `mkObj` did.
2. **What is served today is the same JSON value, and NOT the same bytes.**
   Since 2026-11-12 no route lowers a document through the bridge: the
   authorization server's `/jwks` writes `jsonText` of the value (the web framework's
   body printer), its members in `PublicJwk.members` order — `kty`, `use`,
   `alg`, `kid`, then the key's — where the legacy document had them sorted.
   So the served text, read back by `Lean.Json`'s own parser, is the legacy
   value (an RFC 8259 §4 object is unordered); and its bytes differ, which is
   pinned rather than tolerated (`#guard` below), so that a later claim of
   byte identity has to delete it. Until this module, `josetest` and the
   docstring of `PublishedJwks.toJson` said the served bytes were unchanged:
   true of the bridge they checked, false of the route since then.
   Nothing signs a JWK Set, so the reordering costs nothing a peer can see.
3. Today's text is what formality-parse prints: `jsonText` is `printD` on
   every sample (`jsonText_eq_print`), so (2) is a statement about the body.

## The samples

Google's first published RSA key (`spec/google-jwks.json`, 2026-09-05), the
witness P-256 key whose `x` starts with a zero octet
(`Jose.Theory.witnessEcKey`), both in one rotation set, and an RSA key whose
`kid` holds a quote, a backslash, a control character and two-, three- and
four-byte UTF-8 — the characters the two printers escape differently if
they do.
-/

namespace Jose.JwksLeanJson

open Rfc8259 (jsonText)

/-- **What `PublishedJwks.toJson` was until 2026-11-11**, verbatim — the
`Lean.Json` document, `Lean.Json.mkObj` of `wire` (moved here from
`josetest`). -/
def legacyJwksJson (s : PublishedJwks) : Lean.Json :=
  Lean.Json.mkObj [("keys", .arr (s.wire.map fun ms =>
    Lean.Json.mkObj (ms.map fun (n, v) => (n, Lean.Json.str v))).toArray)]

/-- The document through formality-parse's bridge, as a `Lean.Json` route
served it until 2026-11-12. -/
def bridged (s : PublishedJwks) : Lean.Json := Rfc8259.JsonValue.toLean s.toJson

/-- **The body `/jwks` serves today**: the web framework writes `jsonText` of the
route's document (`documentObject`, which keeps a document whose names are
distinct unchanged). -/
def served (s : PublishedJwks) : String := jsonText s.toJson

/-- Statement 1: through the bridge, `compress` and `printD` write the legacy
bytes. -/
def bridgeBytesAgree (s : PublishedJwks) : Bool :=
  (bridged s).compress == (legacyJwksJson s).compress &&
    Rfc8259.printD (bridged s) == Rfc8259.printD (legacyJwksJson s)

/-- Statement 2: the served text, read back by `Lean.Json`'s parser, is the
legacy value. -/
def servedValueAgrees (s : PublishedJwks) : Bool :=
  match Lean.Json.parse (served s) with
  | .ok j => j.compress == (legacyJwksJson s).compress
  | .error _ => false

/-- Statement 3: the served text is formality-rfc8259's printer's. -/
def servedIsPrinted (s : PublishedJwks) : Bool :=
  Rfc8259.JsonValue.print s.toJson == some (served s)

/-! ## The samples -/

/-- Google's first published key, as `spec/google-jwks.json` holds it. -/
def googleKeyText : String :=
  "{\"keys\":[{\"e\":\"AQAB\",\"n\":\"qhj5FWiUDLfueA6OVLblfXZ9AJt7NLjFKiTk8uspRajkYzT_RiQlBmhvRacEqXCAY1PG5ylPJaaeix4YeufQHoZngjHmE2v7k6OvJnUAJE8Ne4zzvA8mEQpNbrGsF4B0g3Ks01wfWbWxWQjZF0hC0sas2DpHNCjGjuI1vSwcqqdAnpXzM4B8DCqKh9KDaC_JR2_C-STWhQhs3RpZJoLiY1VjXVpMuy7WKBe7QrS6XUTeBX_LDp9a7a3S6mvJ3XuU2zLfqQvdxi6z7HeOKu7CVfxBXjmWB7qkC4B-INwt6goAhADFxs0fw_JAtsG0xdsLV0DlTLlcUghb8AocsDSrWQ\",\"kty\":\"RSA\",\"use\":\"sig\",\"alg\":\"RS256\",\"kid\":\"a8f80b512469959cdc1eeba44b066c2f79944779\"}]}"

/-- Google's key, as a key this package publishes (`none` if it does not
parse — then the `#guard`s below fail, rather than compare nothing). -/
def googleKey? : Option PublicJwk :=
  match parseJwks googleKeyText with
  | .ok s => s.keys.head? >>= fun k => k.key.rsa?.map fun pk =>
      { kid := k.kid.getD "k", key := .rs256 pk }
  | .error _ => none

/-- The witness P-256 key: `x` starts with a zero octet, which the
publisher keeps (RFC 7518 §6.2.1.2). -/
def witnessKey : PublicJwk := { kid := "w", key := .es256 Theory.witnessEcKey }

/-- Every sample set, labelled. `ofKeys?` checks the `kid`s are distinct,
as a rotation read from configuration is checked. -/
def samples : List (String × PublishedJwks) :=
  match googleKey? with
  | none => []
  | some g =>
    let escaped : PublicJwk := { g with kid := "a\"b\\c\u0001\u001fé€𝄞\u2028" }
    [ ("Google's RSA key", [g]), ("the witness P-256 key", [witnessKey])
    , ("RS256 + ES256", [g, witnessKey]), ("an RSA key whose kid needs escaping", [escaped]) ].filterMap
      fun (label, keys) => (PublishedJwks.ofKeys? keys).map (label, ·)

/-! The samples are there: an empty list would make every `#guard` below
vacuous (CLAUDE.md, "a check you have never seen fail"). -/
#guard samples.length == 4

/-! Statement 1, 2 and 3, on every sample. -/
#guard samples.all (bridgeBytesAgree ·.2)
#guard samples.all (servedValueAgrees ·.2)
#guard samples.all (servedIsPrinted ·.2)

/-! **The served bytes are NOT the legacy bytes** — on every sample, because
the members are in `PublicJwk.members` order, not sorted. Pinned, so that a
claim that the bytes did not change has to delete this line. -/
#guard samples.all fun (_, s) => served s != (legacyJwksJson s).compress

/-! ## Why JOSE reads the member list (moved from `josetest`)

`Lean.Json`'s objects are a tree map: a member named twice collapses to one,
so a reader of it cannot see the duplicate RFC 7515 §5.2 step 4 / RFC 7519
§4 tell a JOSE reader to refuse. formality-rfc8259's value keeps the list
(`josetest` checks `countKey "exp" = 2` on the same text). -/
#guard match Rfc8259.parse "{\"exp\":1,\"exp\":9999999999}" with
  | .ok (.obj kvs) => kvs.toList.length == 1
  | _ => false

end Jose.JwksLeanJson
