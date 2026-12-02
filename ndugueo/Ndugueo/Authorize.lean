-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section
@[expose] section

/-!
# `Ndugueo.Authorize` — "this request may act on THAT thing"

## The gap, found by building a photo upload

A route guard (`AnyRoute.provide`) answers *who is asking*: `Auth.requireSession`
turns a cookie into an `Auth.Principal`, and a handler holding one is evidence the
session verified. It cannot answer *may they act on listing 7*, for two
reasons that are both deliberate:

* the guard runs **before the body is decoded** (`AnyRoute.run`: an
  unidentified caller's bytes are not parsed), so it does not have the listing
  id when the id is in the body;
* the guard is **pure** (`Env → RequestContext → Except Refusal Deps`), which
  is what lets `run_refuses_before_handler` and its siblings be stated about
  values rather than about `ContextAsync` computations — and deciding ownership
  needs a database read.

So every "edit my thing" route — the first in this tree is "add a photo to my
listing" — needs a second, later step: after the input is decoded, LOAD the
resource it names and decide. Written inside each handler, that step is a
convention: a route that forgets it compiles, starts, and lets anyone signed in
edit anyone's thing. That is exactly what a photo app's existing create route
would look like if copied for photos — its guard is the session, which every
account has.

## The design: evidence with the equation inside it

`Owned idOf ownerOf` is a principal, a resource and a PROOF that the resource's
owner is the principal. Not a flag, not a private constructor someone could
forget to keep private: the field `owns : ownerOf resource = idOf principal` is
a proposition, so every value of the type satisfies it, whoever built it. The
only general way to obtain one from data is `Owned.check?`, which decides the
equation.

The application then makes its **write functions take `Owned …`** (a photo site:
recording a photo, issuing an upload ticket). A handler that skipped the check
does not have an argument to pass. "A non-owner adds a photo" has no inhabitant
at the persistence layer, whatever the handler does.

`authorizeThen` is the route-level combinator: load-and-decide (effectful,
supplied by the app), then the handler, which receives the evidence. It is
generic over the monad, so its structure is stated for every monad
(`authorizeThen_refusal_continuation`, no laws needed) and its refusal
behaviour for every lawful one (`authorizeThen_refuses`).

## What this does NOT establish — the honest wall

* **That the resource was loaded by the id the request named.** `Owned` proves
  the resource it CARRIES belongs to the principal. A loader that ignored the
  request and loaded some other listing the principal owns would produce valid
  evidence about the wrong thing. The defence is that the handler acts on the
  evidence's resource (its id is read from `o.resource`, not from the input),
  so it can only ever act on something the principal owns — a loader bug
  becomes "acted on the wrong one of MY listings", never "acted on yours".
* **That the database is honest** — the owner column is whatever it holds.
* **That the principal is the requester.** `holds` proves the relation for the
  principal the evidence CARRIES. If `P` is a type anyone can construct — an
  account id, a user row — then true evidence about the wrong person is one
  anonymous constructor away. That happened (2026-10-11, a messaging site): with `P := AccountId`, the session-only guard
  `| some c => .ok ⟨c.id.tenant, c, List.mem_cons_self⟩` compiled, its
  evidence was TRUE (the tenant is a participant), and it stored carol's
  message in bob's name. See "The principal must be a credential" below.
* **Why not inside `AnyRoute.run`.** A third dispatcher phase (decode → IO
  authorize → handler) would let the refusal theorem be stated about `run`
  itself. It would also make `provide`-like reasoning monadic for every route,
  and the existing `run_*` theorems are carefully stated at the value level
  because `ContextAsync` cannot be reasoned through (no
  `Inhabited CancellationContext`, see `Ndugueo.Theory`). The evidence type
  carries the guarantee to where the WRITE happens, which is stronger than any
  statement about dispatch order. A design choice, not settled: if routes start
  to differ only in their authorize step, a dispatcher phase becomes worth its
  cost.
-/

namespace Ndugueo

/-! ## The principal must be a credential, not an identifier

`Authorized` is generic in `P`, and stays so: this package does not know what a
credential is — sessions, signatures and keys are the OAuth layer's, and
Ndugueo does not depend on it. What an application MUST supply as `P` is a type
whose values cannot be conjured from data lying around in a handler: in this
tree, `Auth.Principal key` (a session cookie with the kernel-checked proof
that `key` signed it) or an app type that contains one (a site's
`Account key`, a principal bound to its row). With such a `P`, the evidence's
principal is the requester because no other principal is in scope to put
there.

`P := AccountId`, `P := User`, `P := Nat` all type-check here, and the toy
`Spec`s below use `Nat` deliberately — they are about the RELATION, where the
principal's provenance is not the question. In an application it is the
question. A class constraint (`[IsCredential P]`) would not enforce it: anyone
can write the instance for `AccountId`. Whether the framework should own the
notion — e.g. evidence indexed by the guard's `Deps` — is an open design
question, and the framework has no answer for it yet. -/

/-! ## One concept: evidence that a relation holds

`Authorized rel` is a principal, a resource, and a PROOF that `rel principal
resource`. Every authorization question this framework answers is an instance:

| evidence | the relation | first user |
|---|---|---|
| `Owned idOf ownerOf` | `ownerOf r = idOf p` — THE owner | a photo app |
| `Member idOf membersOf` | `idOf p ∈ membersOf r` — one of a set | a messaging app |

It was `Owned` alone until the second user arrived. A conversation has TWO
participants, and `Owned`'s single owner cannot say that; the tempting move —
a sibling `Participant` structure beside `Owned`, with its own `check?`, its
own soundness theorem and its own `Spec` — is the shape this tree regretted the
last time two agents built the same type twice (`Ndugueo.Page` vs `HtmlPage`).
So the concept is ONE structure indexed by the relation, and `Owned`/`Member`
are two relations. `check?`, `check?_isSome_iff`, `check?_some` and
`authorizeThen` are stated once, here, for every relation.

**`Owned` is a special case of `Member`** — the singleton owner set —
and `Owned.toMember` / `owns_iff_mem_singleton` say so. It is kept as its own
relation rather than *defined* as `Member … (fun r => [ownerOf r])` because its
proofs are equations, which `rw`/`simp` use directly, and because a reader of
`recordPhoto (o : OwnedListing k)` should read "the owner", not "a member of a
one-element list". The conversion theorem is what keeps the two from drifting:
a change that made ownership mean anything other than singleton membership
breaks it.
-/

/-- Evidence that `rel` holds between `principal` and `resource`.

Not a flag, not a private constructor someone could forget to keep private:
`holds` is a proposition, so every value of the type satisfies it, whoever
built it. The general way to obtain one from runtime data is `check?`, which
decides the relation. -/
structure Authorized {P R : Type} (rel : P → R → Prop) where
  principal : P
  resource : R
  holds : rel principal resource

namespace Authorized

variable {P R : Type} {rel : P → R → Prop}

/-- Decide the relation. The only way to get an `Authorized` from runtime data
without writing a proof by hand. -/
def check? (rel : P → R → Prop) [∀ p r, Decidable (rel p r)] (p : P) (r : R) :
    Option (Authorized rel) :=
  if h : rel p r then some ⟨p, r, h⟩ else none

/-- **Sound and complete**: `check?` succeeds exactly when the relation holds. -/
theorem check?_isSome_iff [∀ p r, Decidable (rel p r)] (p : P) (r : R) :
    (check? rel p r).isSome = true ↔ rel p r := by
  unfold check?
  split <;> simp_all

/-- And what it returns is about the SAME principal and resource it was given —
a `check?` that answered about some other pair would satisfy the iff above for
the pair but hand the handler evidence about something else. -/
theorem check?_some [∀ p r, Decidable (rel p r)] {p : P} {r : R} {a : Authorized rel}
    (h : check? rel p r = some a) : a.principal = p ∧ a.resource = r := by
  unfold check? at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

end Authorized

/-! ## Ownership: one owner -/

/-- Evidence that `principal` owns `resource`: the two, and the equation. -/
abbrev Owned {P R K : Type} (idOf : P → K) (ownerOf : R → K) :=
  Authorized (fun (p : P) (r : R) => ownerOf r = idOf p)

namespace Owned

variable {P R K : Type} {idOf : P → K} {ownerOf : R → K}

/-- Decide ownership. -/
def check? [DecidableEq K] (idOf : P → K) (ownerOf : R → K) (p : P) (r : R) :
    Option (Owned idOf ownerOf) :=
  Authorized.check? _ p r

/-- **Sound and complete**: `check?` succeeds exactly when the owner is the
principal. -/
theorem check?_isSome_iff [DecidableEq K] (p : P) (r : R) :
    (check? idOf ownerOf p r).isSome = true ↔ ownerOf r = idOf p :=
  Authorized.check?_isSome_iff p r

/-- The evidence is about the pair asked about. -/
theorem check?_some [DecidableEq K] {p : P} {r : R} {o : Owned idOf ownerOf}
    (h : check? idOf ownerOf p r = some o) : o.principal = p ∧ o.resource = r :=
  Authorized.check?_some h

/-- Whatever evidence exists — however it was built — states ownership. The
reason the write functions take `Owned` rather than a principal and a
resource. -/
theorem owns (o : Owned idOf ownerOf) : ownerOf o.resource = idOf o.principal := o.holds

/-- The same fact under its earlier name. -/
theorem owner_eq (o : Owned idOf ownerOf) : ownerOf o.resource = idOf o.principal := o.holds

end Owned

/-! ## Membership: one of a set -/

/-- Evidence that `principal` is one of `resource`'s members — a conversation's
participants, a project's collaborators, a group's admins. -/
abbrev Member {P R K : Type} (idOf : P → K) (membersOf : R → List K) :=
  Authorized (fun (p : P) (r : R) => idOf p ∈ membersOf r)

namespace Member

variable {P R K : Type} {idOf : P → K} {membersOf : R → List K}

/-- Decide membership. -/
def check? [DecidableEq K] (idOf : P → K) (membersOf : R → List K) (p : P) (r : R) :
    Option (Member idOf membersOf) :=
  Authorized.check? _ p r

/-- **Sound and complete**: `check?` succeeds exactly when the principal is a
member. -/
theorem check?_isSome_iff [DecidableEq K] (p : P) (r : R) :
    (check? idOf membersOf p r).isSome = true ↔ idOf p ∈ membersOf r :=
  Authorized.check?_isSome_iff p r

/-- The evidence is about the pair asked about. -/
theorem check?_some [DecidableEq K] {p : P} {r : R} {m : Member idOf membersOf}
    (h : check? idOf membersOf p r = some m) : m.principal = p ∧ m.resource = r :=
  Authorized.check?_some h

/-- Whatever evidence exists states membership. -/
theorem mem (m : Member idOf membersOf) : idOf m.principal ∈ membersOf m.resource := m.holds

end Member

/-! ## `Owned` is `Member` of the singleton owner set -/

/-- The two relations agree on a one-element set. -/
theorem owns_iff_mem_singleton {P R K : Type} (idOf : P → K) (ownerOf : R → K) (p : P) (r : R) :
    ownerOf r = idOf p ↔ idOf p ∈ [ownerOf r] := by
  simp [eq_comm]

/-- Ownership evidence IS membership evidence, for the singleton set. -/
def Owned.toMember {P R K : Type} {idOf : P → K} {ownerOf : R → K} (o : Owned idOf ownerOf) :
    Member idOf (fun r => [ownerOf r]) :=
  ⟨o.principal, o.resource, (owns_iff_mem_singleton idOf ownerOf _ _).mp o.holds⟩

/-- And back: membership of the singleton owner set is ownership. -/
def Member.toOwned {P R K : Type} {idOf : P → K} {ownerOf : R → K}
    (m : Member idOf (fun r => [ownerOf r])) : Owned idOf ownerOf :=
  ⟨m.principal, m.resource, (owns_iff_mem_singleton idOf ownerOf _ _).mpr m.holds⟩

/-- Deciding ownership and deciding singleton membership succeed on exactly the
same pairs. The two `check?`s cannot come to disagree without this breaking. -/
theorem Owned.check?_isSome_eq_member {P R K : Type} [DecidableEq K] (idOf : P → K)
    (ownerOf : R → K) (p : P) (r : R) :
    (Owned.check? idOf ownerOf p r).isSome
      = (Member.check? idOf (fun r => [ownerOf r]) p r).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [Owned.check?_isSome_iff, Member.check?_isSome_iff]
  exact owns_iff_mem_singleton idOf ownerOf p r

/-! ## The route-level combinator -/

/-- What happens after an authorization step: refusal goes to `onRefuse`,
evidence goes to the handler. Named so its two arms can be stated separately. -/
def authorizeCont {m : Type → Type} {I F E O : Type}
    (onRefuse : F → m O) (handler : E → I → m O) (i : I) : Except F E → m O
  | .error f => onRefuse f
  | .ok e => handler e i

/-- Load-and-decide, then the handler — which receives the evidence and
nothing else that could stand in for it.

`authorize` is the application's (it reads the database); `onRefuse` renders
the refusal in the route's own output type (a 403/404 page, an API error). -/
def authorizeThen {m : Type → Type} [Bind m] {D I F E O : Type}
    (authorize : D → I → m (Except F E)) (onRefuse : F → m O)
    (handler : E → I → m O) : D → I → m O :=
  fun d i => authorize d i >>= authorizeCont onRefuse handler i

/-- **The structure, for every monad, no laws needed**: the handler is reached
only through the `.ok` arm of the authorization's result; a refusal is
`onRefuse` and nothing else. -/
theorem authorizeThen_refusal_continuation {m : Type → Type} [Bind m] {D I F E O : Type}
    (authorize : D → I → m (Except F E)) (onRefuse : F → m O) (handler : E → I → m O)
    (d : D) (i : I) (f : F) :
    authorizeThen authorize onRefuse handler d i
      = authorize d i >>= authorizeCont onRefuse handler i
    ∧ authorizeCont onRefuse handler i (.error f) = onRefuse f :=
  ⟨rfl, rfl⟩

/-- **When the authorization refuses, the result is the refusal** — the handler
is not run. For any lawful monad. -/
theorem authorizeThen_refuses {m : Type → Type} [Monad m] [LawfulMonad m] {D I F E O : Type}
    (authorize : D → I → m (Except F E)) (onRefuse : F → m O) (handler : E → I → m O)
    (d : D) (i : I) (f : F) (h : authorize d i = pure (.error f)) :
    authorizeThen authorize onRefuse handler d i = onRefuse f := by
  simp [authorizeThen, h, authorizeCont]

/-- **And on success the handler sees the evidence the authorization produced.** -/
theorem authorizeThen_admits {m : Type → Type} [Monad m] [LawfulMonad m] {D I F E O : Type}
    (authorize : D → I → m (Except F E)) (onRefuse : F → m O) (handler : E → I → m O)
    (d : D) (i : I) (e : E) (h : authorize d i = pure (.ok e)) :
    authorizeThen authorize onRefuse handler d i = handler e i := by
  simp [authorizeThen, h, authorizeCont]

/-! ## `Formality.Spec`: the property has a wrong version, and rejects it

The plausible wrong "authorization" is the one a photo app already had for
creating a listing: **any signed-in account may**. Stated over a decision
function `P → R → Option E`, the property "succeeds only when the owner is the
principal" separates `Owned.check?` from `fun p r => some …` — the copy-paste of
the session guard onto an edit route. -/

/-- A toy instance to state the Spec over: principals and resources are
numbered, and a resource is its owner's id. -/
abbrev Toy := Owned (P := Nat) (R := Nat × Nat) (K := Nat) id Prod.fst

/-- The session-guard shape: everyone signed in may. It needs SOME evidence to
return, and can only fabricate it for resources that happen to match — so it
returns the evidence for a different (owned) resource, which is the realistic
shape of the bug: "load listing by the session's account, ignore the id". -/
private def anyoneMay : Nat → Nat × Nat → Option Toy :=
  fun p _ => some ⟨p, (p, 0), rfl⟩

@[no_expose] def ownershipSpec : Formality.Spec (Nat → Nat × Nat → Option Toy) where
  prop decide := ∀ p r o, decide p r = some o → o.resource = r ∧ r.1 = p
  impl := Owned.check? id Prod.fst
  satisfies := by
    intro p r o h
    have ⟨hp, hr⟩ := Owned.check?_some h
    refine ⟨hr, ?_⟩
    have := o.owns; rw [hr] at this; simpa [hp] using this
  counter := anyoneMay
  rejects := by
    intro h
    have := h 1 (2, 7) ⟨1, (1, 0), rfl⟩ rfl
    simp at this

/-! ## `Formality.Spec`: membership, and the session guard it replaces

The plausible wrong version for a two-party resource is the one a messaging app
faces: **a handler that checks the user is signed in,
but not that they belong to THIS conversation** — every route behind
`anyRouteGuarded` already knows the first.

Against an evidence API that shortcut cannot be written by OMISSION: a
`Member` needs a membership proof. So the shape it takes when someone is in a
hurry is the one below — make the proof true by construction, about a resource
that is not the one stored: "add the caller to the members". That is
`anyoneJoins`, and it is what an "invite yourself" bug looks like in typed
code. The property — the evidence is about the principal AND resource asked
about — separates it from `Member.check?`. -/

/-- Toy membership: a resource is an id and its member list. -/
abbrev ToyMember := Member (P := Nat) (R := Nat × List Nat) (K := Nat) id Prod.snd

/-- "Signed in is enough", in the only form that type-checks: the caller is
added to the resource's member list, so the evidence is genuine — about a
resource that is not the requested one. -/
private def anyoneJoins : Nat → Nat × List Nat → Option ToyMember :=
  fun p r => some ⟨p, (r.1, p :: r.2), List.mem_cons_self⟩

@[no_expose] def membershipSpec : Formality.Spec (Nat → Nat × List Nat → Option ToyMember) where
  prop decide := ∀ p r m, decide p r = some m → m.principal = p ∧ m.resource = r ∧ p ∈ r.2
  impl := Member.check? id Prod.snd
  satisfies := by
    intro p r m h
    have ⟨hp, hr⟩ := Member.check?_some h
    refine ⟨hp, hr, ?_⟩
    have := m.mem; rw [hp, hr] at this; exact this
  counter := anyoneJoins
  rejects := by
    intro h
    -- Resource 7, whose only member is 2; caller 1.
    have := h 1 (7, [2]) ⟨1, (7, [1, 2]), List.mem_cons_self⟩ rfl
    simp at this

end Ndugueo
