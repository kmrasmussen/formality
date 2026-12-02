-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Principal
public import Mcp.Theory

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.PrincipalAead` — principal binding on the production seal

`Mcp.Principal` proves the principal rule for every seal that `Binds`. This is
the instance that runs: the AEAD seal, where the binding — and so the
framed principal — is sealed INSIDE the plaintext. The refusal follows from
`aeadSeal_refuses_other_binding` (AEAD correctness, through the one named axiom
`Crypto.Aead.Raw.opensslLawful`), for a sealing within the AEAD's size bounds
(`Fits`), since the bindings of two principals differ (`principalBinding_injective`).
-/

namespace Mcp

open Crypto.Aead Mcp.Theory

/-- **On the production seal: state sealed for principal `p` is refused, as
`wrongBinding`, when presented by principal `q ≠ p`** — for any request
binding on either side. -/
theorem aeadSeal_boundTo_refuses_other_principal {alg : Alg} (key : Key alg) (n : Nonce)
    {p q : String} (hpq : p ≠ q) (b b' : String) {e : Nat} (now : Nat) (st : String)
    (hf : Fits (principalBinding p b') e st) :
    ((aeadSeal key).boundTo q).verify b now (((aeadSeal key).boundTo p).mint n b' e st) =
      .error .wrongBinding :=
  aeadSeal_refuses_other_binding key n now st hf
    (fun h => hpq (principalBinding_injective h).1)

end Mcp
