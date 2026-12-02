-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9396.Registry
public import Spec

public section
@[expose] section

/-!
# `Rfc9396.Theory` — the one rule of §5, with teeth

RFC 9396 §5: "The AS MUST refuse to process any unknown authorization details
type" — and the failure it names is the natural shortcut: "be liberal in what
you accept" applied to authorization, where a client that asked for
`[known, payments]` is silently granted `[known]`.

`unknownTypeSpec` is that rule as a `Formality.Spec`: the implementation is
`Registry.decodeRequestJson`, the counter is `Registry.liberalDecoder`, and the
proof that the counter violates the property is a *field*, so the `Spec`
cannot be constructed without it.
-/

namespace Rfc9396

open Jose (JsonValue)

namespace Registry
variable {D : Type} (R : Registry D)

/-- **Unknown types are refused, with teeth** — for every registry and every
type `t` it does not register: the liberal decoder accepts
`[{"type": t}]` as a request for nothing. -/
def unknownTypeSpec (t : String) (ht : t ∉ R.types) : Formality.Spec (Decoder D) where
  prop := R.RefusesUnknownTypes
  impl := R.decodeRequestJson
  satisfies := R.decodeRequestJson_refuses_unknown
  counter := R.liberalDecoder
  rejects := by
    intro h
    exact h [JsonValue.obj [("type", .str t)]] t [] ht (List.mem_singleton.mpr rfl) [] (by
      simp [liberalDecoder, R.decodeEntry_unknown t [] ht, Except.toOption])

end Registry

end Rfc9396
