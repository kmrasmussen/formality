-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Detail
public import Spec

public section
@[expose] section

/-!
# `Authz.Consent` — the first application's consent screen: a lossless view of a `ContactLandlord`

**Its instance.** Since 2026-10-20 the consent screen
is part of what an application REGISTERS (`Authz.Rar.Registry`: `Clause`,
`render`, `ofClauses`, `ofClauses_render`, `describe`), and the lossless-screen
theorem is proved once for every registry (`Rar.Registry.render_injective`).
This module is the `ContactLandlord` clauses the registration
(`Authz.ContactLandlord.registryOf`, `Authz.Detail.Registry`) points at, and the
`Spec` whose counter is specific to this type's history.

## What RFC 9396 requires, and the rule it cannot state

§3.1: "When gathering user consent, the AS MUST present the merged set of
requirements represented by the authorization request." Nothing in the RFC can
check that what was *presented* is what was *granted*: the screen is HTML from a
template, the grant is a JSON object, and they agree by convention. That is the
Formality's founding complaint, at the AS: two things that must agree and merely do.

## The design

The screen is not rendered from the request by a template that knows the
fields. It is a list of typed `Clause`s computed from the `ContactLandlord`
value by `render`, and `ofClauses` reads the clauses back. The theorem:

* `ofClauses_render : ofClauses (render d) = some d` — the screen carries the
  whole grant, so
* `render_injective` — **two different grants never produce the same screen.**
  A tenant who saw a screen saw exactly one grant.

The `Spec` counter is the bug a real AS ships: **a field added to the
authorization type later, and the template not updated.** `withhold` is that
field here ("never share my phone number" was added after "contact landlords"),
and `renderBeforeWithhold` is the template from before it. It renders the grant
that withholds the phone and the grant that does not identically — a tenant
consenting to one is shown the other.

## What this does NOT establish

* **That the screen shown is `render` of the grant stored.** That is a data-flow
  property of the consent endpoint, and "you cannot prove a function is called"
  applies: it must be stated over the endpoint's OUTPUT, as
  `(approve p).screen = render (approve p).grant`. Not
  built here, because the AS endpoint is not.
* **That `Clause → HTML → English` is faithful.** The last step is natural
  language. It can be made injective on the clause list (each clause renders to
  a distinct, non-empty, delimited line) but "a person reading the English
  understands the grant" is not a statement about Lean values.
-/

namespace Authz.ContactLandlord

/-- One line of the consent screen. -/
inductive Clause where
  | resourceServers (uris : List String)
  | actions (as : List Action)
  | districts (ds : List District)
  | rentAtMost (dkk : Nat)
  | messagesAtMost (n : Nat)
  | during (w : Window)
  | neverDisclose (ws : List Withheld)
  deriving DecidableEq, Repr

/-- **The consent screen for a detail.** Every field becomes a clause. -/
def render (d : ContactLandlord) : List Clause :=
  [ .resourceServers d.locations, .actions d.actions, .districts d.districts,
    .rentAtMost d.maxRentDkk, .messagesAtMost d.maxMessages, .during d.window,
    .neverDisclose d.withhold ]

/-- Read a screen back into the detail it shows. -/
def ofClauses : List Clause → Option ContactLandlord
  | [ .resourceServers u, .actions a, .districts ds, .rentAtMost r, .messagesAtMost n,
      .during w, .neverDisclose ws ] =>
    -- A screen shows only what an entry holds; one an entry could not hold
    -- (no resource server, a figure the wire cannot carry) reads back as none.
    if h : u ≠ [] ∧ r < wireNatBound ∧ n < wireNatBound then some ⟨u, a, ds, r, n, w, ws, h.1, h.2.1, h.2.2⟩
    else none
  | _ => none

/-- **The screen carries the whole grant.** -/
theorem ofClauses_render (d : ContactLandlord) : ofClauses (render d) = some d := by
  have h : d.locations ≠ [] ∧ d.maxRentDkk < wireNatBound ∧ d.maxMessages < wireNatBound :=
    ⟨d.locations_ne, d.maxRentDkk_lt, d.maxMessages_lt⟩
  simp only [ofClauses, render, dite_eq_left h]

/-- **What you saw is what you granted**: different grants, different screens. -/
theorem render_injective : Function.Injective render := by
  intro d₁ d₂ h
  have := congrArg ofClauses h
  rw [ofClauses_render, ofClauses_render] at this
  exact Option.some.inj this

/-- The plausible wrong template: written before `withhold` existed, never
updated. -/
def renderBeforeWithhold (d : ContactLandlord) : List Clause :=
  [ .resourceServers d.locations, .actions d.actions, .districts d.districts,
    .rentAtMost d.maxRentDkk, .messagesAtMost d.maxMessages, .during d.window ]

/-- A grant for the counterexample. -/
private def sample (ws : List Withheld) : ContactLandlord :=
  ⟨["https://rooms.example.com/mcp"], [.sendMessage], [.norrebro], 8000, 5, ⟨0, 604800, by decide, by decide⟩, ws, by decide, by decide, by decide⟩

/-- **The consent property has teeth**: injectivity separates the real renderer
from the stale template, which shows "withhold my phone" and "do not" the same
way. -/
def consentSpec : Formality.Spec (ContactLandlord → List Clause) where
  prop r := Function.Injective r
  impl := render
  satisfies := render_injective
  counter := renderBeforeWithhold
  rejects := by
    intro h
    have := h (a₁ := sample [.phone]) (a₂ := sample []) rfl
    simp [sample] at this

/-! ## In English (the consent page) -/

def districtName : District → String
  | .norrebro => "Nørrebro" | .vesterbro => "Vesterbro" | .osterbro => "Østerbro"
  | .frederiksberg => "Frederiksberg" | .amager => "Amager" | .valby => "Valby"

def withheldName : Withheld → String
  | .phone => "your phone number" | .email => "your e-mail address"

private def listText (xs : List String) : String :=
  if xs.isEmpty then "(none)" else ", ".intercalate xs

/-- One clause, in English — what the consent page shows (moved out of the
authorization server's presentation code: the AS no longer knows this type). Not
a theorem: the last step is natural language. -/
@[no_expose] def describe : Clause → String
  | .resourceServers us => s!"At: {listText us}"
  | .actions as => s!"May: {listText (as.map fun | .sendMessage => "send messages to landlords")}"
  | .districts ds => s!"Only listings in: {listText (ds.map districtName)}"
  | .rentAtMost n => s!"Only listings with monthly rent at most {n} DKK"
  | .messagesAtMost n => s!"At most {n} messages in total"
  | .during w => s!"Only between Unix time {w.notBefore} and {w.notAfter}"
  | .neverDisclose ws => s!"Must never disclose: {listText (ws.map withheldName)}"

end Authz.ContactLandlord
