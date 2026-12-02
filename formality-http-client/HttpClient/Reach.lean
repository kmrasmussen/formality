-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Transport
public import Effects.Registry
public import Spec

public section
@[expose] section

/-!
# `HttpClient.Reach` — outbound HTTP as a registered primitive

The design asked for a client handle that cannot ask for a state change, and
noted it is only half the job: "only reads" stops at the handle until the
effect discipline can host a `net` primitive from another package.
formality-effects provides that mechanism (`Effects.Registry`); this module is the
first primitive registered through it.

## The reach, by type

`Call r` is a prepared `Wire` at reach `r`. A `Call .safe` carries the proof
that its method is safe (RFC 9110 §9.2.1: GET, HEAD, OPTIONS — TRACE is never
sent, a declared strengthening), so **a safe call cannot ask for a state
change**:
`Call.safe_method`, by the type. `Call .any` admits every method this client
sends. The reach is an INDEX, not a field, so a call's kind reduces at the
call site whatever the call's value: `primitive.kind (c.op)` is `egress` for
every `c : Call .safe`, and a footprint check by `decide` sees it.

## The registration's obligation, discharged

| reach | kind | class | inert |
|---|---|---|---|
| `.safe` | `egress` (`net-observe`) | `observe` | always — the call's method is safe |
| `.any` | `egressAny` (`net-mutate`) | `mutate` | when its method is safe; not asked |

`inert` is `Rfc9110.Method.isSafe` of the request's method — RFC 9110's own
table, the same one the framework's safe-method rule reads — not a predicate
written for this registration.
`registrationSpec` pins that the classification has teeth: registering every
call as `observe` (a POST-capable client as an observer) has no `Primitive`.

## What `egress` does NOT say

* That no information leaves: a GET's target and headers are data. `Cap.net`
  is not split into read and write for exactly this reason.
* That the peer does nothing: §9.2.1 makes a server's side effect on a GET the
  server's. The model's `Effects.Outside` law is that allocation, stated.

The live interpreter — `HttpClient.Live.send` under an address policy — is
attached in `HttpClient.Registration` (the live library), so this module and
everything that reasons about calls stays free of OpenSSL.
-/

namespace HttpClient

open Rfc9110 (Method)

/-- **What a client may ask of a peer.** `safe`: no state change (§9.2.1).
`any`: whatever this client sends. -/
inductive Reach where
  | safe
  | any
  deriving DecidableEq, Repr

/-- **`net-observe`**: a request of a safe method. -/
def egress : Effects.Primitive.Kind := ⟨.net, .observe⟩

/-- **`net-mutate`**: a request that may ask a peer to change state. -/
def egressAny : Effects.Primitive.Kind := ⟨.net, .mutate⟩

/-- A reach's kind. -/
def Reach.kind : Reach → Effects.Primitive.Kind
  | .safe => egress
  | .any => egressAny

/-- The method a wire sends. -/
def Wire.method (w : Wire) : Method := w.draft.request.method

/-- **A call at reach `r`**: a prepared wire, and the proof that the reach
admits its method. -/
structure Call (r : Reach) where
  wire : Wire
  admitted : r = .safe → wire.method.isSafe = true

/-- **A safe call asks for no state change**, by its type. -/
theorem Call.safe_method (c : Call .safe) : c.wire.method.isSafe = true := c.admitted rfl

/-- `prepare` keeps the request it was given. -/
theorem prepare_request {p : Provenance} {e : Endpoint p} {r : Request} {c? : Option Credential}
    {w : Wire} (h : prepare e r c? = .ok w) : w.draft.request = r := by
  have hd := prepare_draft h
  cases c? with
  | none => simp only [attach, Except.ok.injEq] at hd; rw [← hd]
  | some c =>
    simp only [attach] at hd
    split at hd
    · simp only [Except.ok.injEq] at hd; rw [← hd]
    · cases hd

namespace Call

/-- **Prepare a safe call** (`prepare`, then the reach): the method's safety is
decided where the request is written. -/
def prepareSafe {p : Provenance} (e : Endpoint p) (r : Request) (c? : Option Credential)
    (h : r.method.isSafe = true := by decide) : Except Refusal (Call .safe) :=
  match hw : prepare e r c? with
  | .ok w => .ok ⟨w, fun _ => by
      show w.draft.request.method.isSafe = true
      rw [prepare_request hw]; exact h⟩
  | .error x => .error x

/-- **Prepare a call of any method.** -/
def prepareAny {p : Provenance} (e : Endpoint p) (r : Request) (c? : Option Credential) :
    Except Refusal (Call .any) :=
  (prepare e r c?).map fun w => ⟨w, nofun⟩

end Call

/-! ## The primitive -/

/-- An operation: a call, at its reach. -/
abbrev Op := (r : Reach) × Call r

/-- A call, as the operation it is. -/
def Call.op {r : Reach} (c : Call r) : Op := ⟨r, c⟩

/-- **RFC 9110 §9.2.1 as the domain's predicate**: an operation is inert when
its method is safe. -/
def Op.inert (o : Op) : Prop := o.2.wire.method.isSafe = true

/-- An operation's kind: its reach's. -/
def Op.kind (o : Op) : Effects.Primitive.Kind := o.1.kind

/-- **Outbound HTTP, as a primitive.** The obligation is discharged by the
reach: a `safe` call's method is safe (`admitted`), and `any` is `mutate`, so
nothing is asked of it. -/
def primitive : Effects.Primitive where
  Op := Op
  Ret _ := Except Failure Reply
  kind := Op.kind
  inert := Op.inert
  admissible o h := by
    obtain ⟨r, c⟩ := o
    cases r with
    | safe => exact c.admitted rfl
    | any => exact absurd rfl h
  nonempty _ := ⟨.error (.malformed "no reply")⟩

/-- A safe call is `egress`, whatever its value — what lets a footprint check
by `decide` at a call site. -/
theorem kind_safe (c : Call .safe) : primitive.kind c.op = egress := rfl

/-- A call of any method is `egressAny`. -/
theorem kind_any (c : Call .any) : primitive.kind c.op = egressAny := rfl

/-! ## The classification has teeth -/

/-- How a registration classifies the calls. -/
abbrev Classifier := Op → Effects.Primitive.Kind

/-- **`Formality.Spec`: the registration's classification is admissible.**
The real one (by reach) is; the plausible wrong one — every call registered as
`observe`, a POST-capable client presented to the effect discipline as an
observer, "it is only an HTTP client" — is not: the token request (`POST
/token`, `RetryExample.wire`) would be an `observe` operation that is not
inert. A `Primitive` cannot be built from it. -/
def registrationSpec : Formality.Spec Classifier where
  prop k := Effects.Primitive.Admissible k Op.inert
  impl := Op.kind
  satisfies := primitive.admissible
  counter _ := egress
  rejects h := by
    have : RetryExample.wire.method.isSafe = true := h ⟨.any, ⟨RetryExample.wire, nofun⟩⟩ (by decide)
    revert this
    decide

end HttpClient
