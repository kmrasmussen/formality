-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Sign
public meta import Jose.Rfc.Rfc7515.Sign
public import Rfc8259.LeanJson
public meta import Rfc8259.LeanJson
public import Rfc8259.MkObj
import KernelDecide
-- The JsonValue printer's equations (`print?_obj`, `print_eq`, `print?_str`),
-- which `text_eq_printD` cites instead of the hidden body.
import Rfc8259.ValueRoundTrip
-- Private: `JwsHeader.text_eq_printD` has the kernel compare the header's
-- three names (`String.compare`'s body is not exposed to modules).
import all Init.Data.Ord.String

public section

/-!
# The JWS header as `Lean.Json` wrote it — byte identity, proved

**The one module of formality-jose that names `Lean.Json`, and nothing on a
run-time path imports it.** `Jose`, `Jose.Rfc.Rfc7515.Sign` and every module
under them are Lean-free (`#lean_free_at_runtime`); this one is
a theory module for the producers that must show their tokens did not change
when the header printer did.

Until 2026-11-11 every JWS this stack signed had its protected header printed
by formality-parse's `Lean.Json` printer (`printD`) from a `Lean.Json.mkObj`
of the header's members. Since 2026-11-11 it is printed by the Lean-free
printer from `JwsHeader.value`. A relying party cannot tell — but an issuer
whose deployed tokens are pinned byte for byte (an authorization server's
`signingInput_legacy`, `compactOf_legacy`, against the OAuth layer's
`mintHeader` literal) needs it as a theorem:

* `JwsHeader.leanJson a h` — the header exactly as the `Lean.Json` emitter
  built it: `Lean.Json.mkObj` of `alg`, then `kid` and `typ` when present;
* `JwsHeader.text_eq_printD` — for **every** algorithm, `kid` and `typ`, the
  Lean-free header text is `printD` of that value, byte for byte. `mkObj`
  sorts its members and `JwsHeader.members` is in sorted order (`alg`, `kid`,
  `typ`), so the two printers write one string
  (`Rfc8259.toList_ofList_of_sorted`).

Until 2026-11-11 both lived in `Jose.Rfc.Rfc7515.Sign`, stated through
`Jose.JsonValue.toLean`, a `Lean.Json` rendering of every JOSE value that put
libLean in every signer. That rendering is gone; this statement needed only
the header, and only at proof time. When the OAuth layer's `mintHeader`
stops being a `Lean.Json` literal (the oauth-as migration), this module and
its consumers' `_legacy` theorems can be restated against bytes and deleted.
-/

namespace Jose

/-- An optional header member, as `Lean.Json`: present iff the value is. -/
def JwsHeader.leanOpt (name : String) : Option String → List (String × Lean.Json)
  | none => []
  | some v => [(name, .str v)]

/-- **The protected header as the `Lean.Json` emitter built it** (until
2026-11-11): `Lean.Json.mkObj` of `alg` — the key's algorithm — then `kid`
and `typ` when present. -/
def JwsHeader.leanJson (a : Alg) (h : JwsHeader) : Lean.Json :=
  Lean.Json.mkObj (("alg", .str a.wire) :: (JwsHeader.leanOpt "kid" h.kid ++ JwsHeader.leanOpt "typ" h.typ))

/-- **The header text is the `Lean.Json` printer's, byte for byte** — for
every algorithm, `typ` and `kid`: what `printD` of `leanJson` wrote until
2026-11-11. `mkObj` sorts the members and `members` is in sorted order
(`alg`, `kid`, `typ`), so the two printers write one string. This is why
tokens did not change (an authorization server's `signingInput_legacy` rests on
it).

**Only for a header without `jwk`** (`hj`): every header the `Lean.Json`
emitter wrote had none, and for one that has it the two printers DISAGREE —
`mkObj` would sort the key's own members (`crv`, `kid`, …), while a JWK is
written in `PublicJwk.members`' order, the order a JWK Set carries. A DPoP
proof (2026-11-29) is the first header with a `jwk`; it has no legacy bytes
to match. -/
theorem JwsHeader.text_eq_printD (a : Alg) (h : JwsHeader) (hj : h.jwk = none) :
    h.text a = Rfc8259.printD (h.leanJson a) := by
  have hp : Rfc8259.JsonValue.print (h.value a) = some (Rfc8259.printD (h.leanJson a)) := by
    obtain ⟨typ, kid, jwk⟩ := h
    simp only at hj
    subst hj
    cases typ <;> cases kid <;>
      simp only [JwsHeader.value, JwsHeader.members, JwsHeader.opt, JwsHeader.optJwk, JwsHeader.leanJson,
        JwsHeader.leanOpt, Rfc8259.mkObj_eq_obj,
        List.nil_append, List.cons_append,
        Rfc8259.printD_eq, Rfc8259.print_eq, Rfc8259.JsonValue.print_eq,
        show Rfc8259.defaultMaxDepth = 511 + 1 from rfl,
        Rfc8259.print?_obj, Rfc8259.JsonValue.print?_obj] <;>
      rw [Rfc8259.toList_ofList_of_sorted (by simp only [List.map_cons, List.map_nil]; kernel_decide)] <;>
      simp only [List.mapM_cons, List.mapM_nil, Rfc8259.print?_str, Rfc8259.JsonValue.print?_str,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
  rw [h.print_value a] at hp
  exact Option.some.inj hp

/-! ## The same, executed

The theorem is about the definitions; this runs them. Until 2026-11-12
`josetest` ran this grid at run time, which put formality-parse's `Lean.Json`
bridge — and libLean, 131 MB — in the suite. It runs here, at build time
(`Jose.All` imports this module; no run-time module does): both algorithms,
`typ` absent or an ID token's or an access token's, `kid` absent, plain, or
needing every kind of escape and multi-byte UTF-8. -/

/-- The header grid `josetest` checked until 2026-11-12. -/
def JwsHeader.leanGrid : List (Alg × JwsHeader) :=
  [Alg.rs256, .es256].flatMap fun a =>
    [none, some "JWT", some "at+jwt"].flatMap fun typ =>
      [none, some "k-1", some "a\"b\\c\u0001é𝄞"].map fun kid => (a, { typ, kid })

#guard JwsHeader.leanGrid.length == 18
#guard JwsHeader.leanGrid.all fun (a, h) => h.text a == Rfc8259.printD (h.leanJson a)

end Jose
