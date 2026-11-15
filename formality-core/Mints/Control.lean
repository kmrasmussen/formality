-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

/-!
# The planted type for the `Mints` negative control

A structure with a `private mk ::` and exactly one honest mint. It lives in its
own module because `private` is per-module: the forgeries in
`Mints.ControlForge` are only forgeries if they are written somewhere else.

Two fields on purpose. `secret` is the shape of most of this tree's
capabilities (a value whose provenance is the whole guarantee, with nothing a
proof could say about it); `checked` is the shape this audit recommends instead
— a field whose `Prop` only the real check can discharge — so the self-test
can show that a `constructor` forgery of the second kind still needs a proof.
-/

namespace Formality.Mints.Control

/-- A capability protected by `private` alone. -/
structure Minted where
  private mk ::
  secret : String

/-- The one honest mint. -/
def Minted.issue : Minted := ⟨"issued"⟩

/-- A capability whose invariant is a proof field. -/
structure Checked where
  private mk ::
  n : Nat
  pos : 0 < n

/-- The one honest mint for `Checked`. -/
def Checked.of? (n : Nat) : Option Checked :=
  if h : 0 < n then some ⟨n, h⟩ else none

end Formality.Mints.Control

namespace Formality.Mints.Control

/-- A value whose field is private: readable only through `peek`, which a real
type would guard. -/
structure Sealed where
  private mk ::
  private inner : String

def Sealed.seal (s : String) : Sealed := ⟨s⟩

def Sealed.peek (_ : Sealed) : String := "guarded"

end Formality.Mints.Control
