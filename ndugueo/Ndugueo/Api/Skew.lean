-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Api.Gate

public section
@[expose] section

/-!
# A client's API surface, judged — as a typed event

A flashcard app's `noteApiHash` wrote four free-form lines ("API SKEW on …",
"API skew on …") from logic that is not the app's: given the hash a client
declares, today's surface and the released snapshot, decide whether the
client is current, on a compatible release, on a release today breaks, or on
something never released. That is the API gate's question, so it lives here,
and its answer is a `Skew` (`Ndugueo.Event`), not a sentence.

**The client's hash is request data**, so it does not reach the event as sent:
`hashPrefix` keeps at most 12 characters and only if every one is a lowercase
hex digit — a surface identity is a SHA-256 in hex — and otherwise records only
that it was not one, and its length. A header cannot smuggle text into the
event stream through this field.
-/

open ApiCompat

namespace Ndugueo.Api

open Ndugueo

/-- The first 12 hex digits of a declared surface identity, or a description of
what was declared instead. Never more than 12 characters of client input, and
only hex. -/
def hashPrefix (v : String) : String :=
  if !v.isEmpty && v.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then (v.take 12).toString
  else s!"(not a surface hash: {v.length} characters)"

/-- **The verdict on a client's declared surface.** `none`: the client is on
today's surface (nothing to report). -/
def judgeClient (serverHash : String) (surface : Surface) (released : Option Gate.Snapshot) :
    Single String → Option Skew
  | .one v =>
    if v == serverHash then none
    else some <| match released with
      | some snap =>
        match snap.released.find? (·.identity == v) with
        | some rel =>
          let fs := (Surface.compare rel.surface surface).filter (·.isBreaking)
          if fs.isEmpty then .compatible (hashPrefix v) rel.short
          else .breaking (hashPrefix v) rel.short (fs.map (·.render))
        | none => .unreleased (hashPrefix v) (serverHash.take 12).toString
      | none => .unjudged (hashPrefix v) (serverHash.take 12).toString
  | _ => some .undeclared

#guard hashPrefix "0123456789abcdef" == "0123456789ab"
#guard hashPrefix "token=SECRET" == "(not a surface hash: 12 characters)"

end Ndugueo.Api
