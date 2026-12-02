-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

universe u

/-!
# `Mcp.Principal` — sealed `requestState` bound to who asked

MRTR server rule 5 (basic/patterns/mrtr): servers SHOULD include inside the
integrity-protected `requestState` "the authenticated principal, rejecting
state presented by a different principal". Until 2026-10-15 this package bound
state to the method, the tool/prompt/resource and the arguments
(`Mcp.State.stateBinding`) and listed "no principal binding" on its honest wall:
over stdio there is no principal, and HTTP had no authorization.

Now an authorized HTTP endpoint (`McpHttp.protectedRoute`) knows the caller —
the verified access token's issuer, subject, client and grant — and binds the
server it builds for that caller with `Server.boundTo`. The route does it, not
the application: an app supplies a `Server`, and gets back one whose seal
covers the principal whether or not it thought about MRTR.

## What is changed, and what is not

Only **what is bound** — the binding string handed to whatever `StateSeal` the
server uses — is changed: `StateSeal.boundTo p` frames the principal into it.
The sealing primitive (`aeadSeal`, with its fresh nonce per sealing) is
untouched and need not know principals exist: `boundTo` wraps ANY seal and
passes the nonce through unchanged.

## Why a self-delimiting framing rather than `s!"{p}|{b}"`

`principal ++ "|" ++ binding` is the plausible version, and it is ambiguous:
principal `a|b` with binding `c` and principal `a` with binding `b|c` give the
same string, so a state minted for one is accepted for the other. `frameAll`
prefixes each field with its length (in unary, so the proof is a short
induction rather than a lemma about `Nat.repr`); `frameAll_injective` makes
"different principals, different bindings" a theorem. The framing is hashed
inside the MAC, so its length never reaches the wire.

## What is proved

* `frameAll_injective`, `principalBinding_injective`.
* `boundTo_rejects_other_principal`: for every seal satisfying `Binds`
  (verification succeeds only under the binding it was minted with), state
  minted under one principal does not verify under another.
* `serve_refuses_foreign_state`: on the DISPATCHER's output — a `tools/call`
  carrying such state is answered with an error, and its handler never runs.
* `principalSpec`: the property over binders; the counter is the binder that
  forgets the principal (this package before 2026-10-15).

For the production AEAD seal the binding is sealed inside the
plaintext, so the principal is not even visible to the client, and
`Mcp.PrincipalAead.aeadSeal_boundTo_refuses_other_principal` proves the
refusal from `aeadSeal_refuses_other_binding` — relative to the one named AEAD
axiom (`Crypto.Aead.Raw.opensslLawful`), for inputs within its size bounds.
-/

open Rfc8259 (JsonValue)

namespace Mcp

/-! ## A framing whose injectivity is a theorem -/

/-- One field: its length in unary, a terminator, its characters. -/
def frame1 (s : String) : List Char := List.replicate s.length '1' ++ '0' :: s.toList

def frameAll : List String → List Char
  | [] => []
  | s :: ss => frame1 s ++ frameAll ss

theorem replicate_split (m n : Nat) (x y : List Char)
    (h : List.replicate m '1' ++ '0' :: x = List.replicate n '1' ++ '0' :: y) : m = n ∧ x = y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih n h
      exact ⟨by omega, this.2⟩

theorem frame1_split {s t : String} {a b : List Char} (h : frame1 s ++ a = frame1 t ++ b) :
    s = t ∧ a = b := by
  unfold frame1 at h
  simp only [List.append_assoc, List.cons_append] at h
  obtain ⟨hl, h2⟩ := replicate_split _ _ _ _ h
  have hlen : s.toList.length = t.toList.length := by rw [String.length_toList, String.length_toList]; exact hl
  obtain ⟨h3, h4⟩ := List.append_inj h2 hlen
  exact ⟨String.toList_inj.mp h3, h4⟩

theorem frameAll_injective : ∀ {xs ys : List String}, frameAll xs = frameAll ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by simp [frameAll, frame1] at h
  | x :: xs, [], h => by simp [frameAll, frame1] at h
  | x :: xs, y :: ys, h => by
    obtain ⟨h1, h2⟩ := frame1_split h
    rw [h1, frameAll_injective h2]

/-- The binding a principal-bound seal hands to the underlying seal. -/
def principalBinding (principal binding : String) : String :=
  String.ofList (frameAll [principal, binding])

theorem principalBinding_injective {p q b b' : String}
    (h : principalBinding p b = principalBinding q b') : p = q ∧ b = b' := by
  unfold principalBinding at h
  have h' : frameAll [p, b] = frameAll [q, b'] := by
    have := congrArg String.toList h
    simpa only [String.toList_ofList] using this
  have := frameAll_injective h'
  simp only [List.cons.injEq, and_true] at this
  exact this

/-! ## Binding a seal, and a server, to a principal -/

/-- **A seal whose binding covers `principal`.** Wraps any seal. -/
def StateSeal.boundTo (principal : String) (s : StateSeal) : StateSeal where
  mint fresh b e st := s.mint fresh (principalBinding principal b) e st
  verify b now t := s.verify (principalBinding principal b) now t

/-- **A server whose sealed state is bound to `principal`.** -/
def Server.boundTo {m : Type → Type u} (principal : String) (srv : Server m) : Server m :=
  { srv with stateSeal := srv.stateSeal.map (·.boundTo principal) }

/-- What a seal must do for binding to mean anything: a token verifies only
under the binding it was minted with. -/
def StateSeal.Binds (s : StateSeal) : Prop :=
  ∀ b b' now n e st r, s.verify b now (s.mint n b' e st) = .ok r → b = b'

/-- **State minted under one principal does not open under another.** -/
theorem boundTo_rejects_other_principal {s : StateSeal} (hs : s.Binds) {p q : String}
    (hpq : p ≠ q) (b b' : String) (now : Nat) (n : Crypto.Aead.Nonce) (e : Nat) (st : String)
    (r : String) :
    (s.boundTo q).verify b now ((s.boundTo p).mint n b' e st) ≠ .ok r := by
  intro h
  have := hs _ _ _ _ _ _ _ h
  exact hpq (principalBinding_injective this).1.symm

/-- The bound seal keeps `Binds`. -/
theorem boundTo_binds {s : StateSeal} (hs : s.Binds) (p : String) : (s.boundTo p).Binds := by
  intro b b' now n e st r h
  exact (principalBinding_injective (hs _ _ _ _ _ _ _ h)).2

/-! ## On the dispatcher's output -/

theorem openState_some_error {sl : StateSeal} {b : String} {now : Nat} {t : String}
    (h : ∀ r, sl.verify b now t ≠ .ok r) : ∃ e, openState (some sl) b now (some t) = .error e := by
  unfold openState
  cases hv : sl.verify b now t with
  | ok r => exact absurd hv (h r)
  | error e => exact ⟨_, by simp [hv]; rfl⟩

/-- A server with no seal refuses every `requestState`: it issued none. -/
theorem openState_unissued (b : String) (now : Nat) (t : String) :
    openState none b now (some t) = .error (.invalidParams StateError.unissued.describe) := rfl

/-- So "fails to open" holds of every token at a server with no seal. -/
theorem openState_fails {sl : Option StateSeal} {b : String} {now : Nat} {t : String}
    (h : ∀ s ∈ sl, ∀ r, s.verify b now t ≠ .ok r) : ∃ e, openState sl b now (some t) = .error e := by
  cases sl with
  | none => exact ⟨_, openState_unissued b now t⟩
  | some s => exact openState_some_error (h s rfl)

/-- **A `tools/call` whose `requestState` does not open under this server's
seal is answered with an error — whatever the tool, whatever the arguments —
and the reply is produced without running a handler** (`pure`).

With `boundTo_rejects_other_principal`: a principal-bound server refuses state
minted for anyone else, on its output. -/
theorem serve_refuses_foreign_state {m : Type → Type u} [Monad m] [LawfulMonad m]
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (req : Request) (a : Admitted) (cp : CallToolParams) (t : String)
    (hg : gate s req = .ok a) (hm : a.method = .toolsCall)
    (hp : decodeParams CallToolParams req.params = .ok cp) (ht : cp.requestState = some t)
    (hfails : ∀ sl ∈ s.stateSeal, ∀ b r, sl.verify b now t ≠ .ok r) :
    ∃ e, serve s now fresh scope req = pure { id := req.id, notifications := [], body := .error e } := by
  unfold serve serveWith
  rw [hg]
  simp only
  unfold route routePlan
  rw [hm]
  simp only [hp]
  cases hts : s.tools with
  | none =>
    exact ⟨_, by simp [finish] <;> rfl⟩
  | some ts =>
    simp only
    cases hf : ts.tools.find? (·.name.val == cp.name) with
    | none => exact ⟨_, by simp [finish] <;> rfl⟩
    | some tool =>
      simp only
      cases ts.refusals.find? (·.1.val == cp.name) with
      | some w => exact ⟨_, by simp [finish] <;> rfl⟩
      | none =>
        simp only
        obtain ⟨e, he⟩ := openState_fails (sl := s.stateSeal)
          (b := stateBinding Method.toolsCall.wire cp.name (cp.arguments.getD (.obj []))) (now := now)
          (fun sl hsl => hfails sl hsl _)
        rw [ht, he]
        cases tool.decodeArgs cp.arguments <;> cases InputResponses.decode cp.inputResponses <;>
          exact ⟨_, by simp [finish] <;> rfl⟩

/-! ## The property, with teeth -/

/-- A binder: how a server's seal is specialised to the caller. -/
abbrev Binder := String → StateSeal → StateSeal

/-- **The property**: for every seal that binds, state minted for one principal
never verifies for another. -/
def BindsPrincipal (bind : Binder) : Prop :=
  ∀ s : StateSeal, s.Binds → ∀ p q b b' now n e st r, p ≠ q →
    (bind q s).verify b now ((bind p s).mint n b' e st) ≠ .ok r

/-- The binder this package had until 2026-10-15: the seal as it is. -/
def forgetPrincipal : Binder := fun _ s => s

/-- A seal for the counterexample: the token IS the binding, and it opens to
the constant `"x"`. Binds, trivially — and nothing more. -/
def echoSeal : StateSeal where
  mint _ b _ _ := b
  verify b _ t := if t = b then .ok "x" else .error .wrongBinding

theorem echoSeal_binds : echoSeal.Binds := by
  intro b b' now n e st r h
  simp only [echoSeal] at h
  split at h
  · rename_i heq; exact heq.symm
  · cases h

/-- **mrtr rule 5 has teeth.** The real binder satisfies it; the binder that
forgets the principal lets bob's request open alice's state. -/
def principalSpec : Formality.Spec Binder where
  prop := BindsPrincipal
  impl := StateSeal.boundTo
  satisfies := fun _ hs _ _ b b' now n e st r hpq =>
    boundTo_rejects_other_principal hs hpq b b' now n e st r
  counter := forgetPrincipal
  rejects := by
    intro h
    -- A nonce exists (`Nonce.exists_ne`); none is constructed by hand.
    obtain ⟨n, _⟩ := Crypto.Aead.Nonce.exists_ne ByteArray.empty
    exact h echoSeal echoSeal_binds "alice" "bob" "k" "k" 0 n 0 "s" "x" (by decide)
      (by simp [forgetPrincipal, echoSeal])

end Mcp
