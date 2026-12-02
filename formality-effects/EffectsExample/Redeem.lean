-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Serializable
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Serializable

public section

/-! **Exposed bodies**: `locus`, `model`, `AtMostOnce`, `RedeemLike`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `EffectsExample.Redeem` — "a code is redeemed at most once", over every interleaving

The proof of concept of `Effects.Serializable`, ported from
a smaller model's redemption case onto real programs: each handler is
an `Effects.Program`, written in `do`-notation over a signature shaped like a
web framework's (`Op.codes t` and `Op.jtis t` carry a transaction body, as the
framework's write operation carries a transaction; `Op.random` is the CSPRNG),
and the requests are its `toStep` — the step machine a host holds.

* **`redeem`** — draw a token (environment), then ONE transaction: present
  and unspent → mark spent, answer the token; otherwise refuse.
  `redeem_at_most_once`: for every number of concurrent requests, every
  assignment of codes, every initial database and every interleaving, two
  requests that both succeed on one code are one request. By `Serial.lift`:
  the obligation was `good_step`, about ONE request alone.
* **`broken`** — check in one transaction, mark in a second. Not `AtMostOne`
  (`broken_not_atMostOne`); a six-event interleaving makes both of two
  requests succeed on one code (`broken_double_spend`, by `decide`); that run
  is no sequential run in any order (`broken_not_serializable`). And alone it
  IS the redeemer (`broken_isolated`): every sequential test passes.
* **`token`** — the shape of an OAuth authorization server's `POST /token`: record the client
  assertion's `jti` in its own transaction, then redeem. Two transactions, so
  the plain theorem does not apply (`token_not_atMostOne`). Seen through the
  code table, the `jti` transaction is environment
  (`keeps_codes`: it does not write the code table), and `token_at_most_once`
  follows by the projection corollary (`Serial.lift_projected`).
* **`redeemSpec`**, **`serializableSpec`** — `Formality.Spec`s whose counter
  is the broken redeemer. **`locusSpec`** — the classification's teeth: the
  plausible wrong table, "it is all one request, so everything is
  environment", fails `Located` against the model.
-/

namespace EffectsExample.Redeem

open Effects Effects.Serial Effects.Step

/-! ## The signature, the host, the model -/

/-- A code, and a token, as the model sees them. -/
abbrev Code := Nat
abbrev Token := Nat

/-- What the code table records for a code. -/
inductive CodeState where
  | unspent
  | spent
  deriving @[expose] DecidableEq, Repr

/-- The code table: absent, issued and unspent, or spent. -/
abbrev Codes := Code → Option CodeState

/-- The `jti` table: which assertion ids have been used. -/
abbrev Jtis := Nat → Bool

/-- **The database**: two tables. -/
abbrev Db := Jtis × Codes

/-- Mark one code spent. -/
def Codes.spend (s : Codes) (c : Code) : Codes := fun c' => if c' = c then some .spent else s c'

/-- The kinds: the CSPRNG, and the database. -/
inductive Kind where
  | entropy
  | db
  deriving @[expose] DecidableEq, Repr

/-- **The operations**, in a web framework's shape: a transaction on a table
carries its body and its answer type. -/
inductive Op : Type 1 where
  /-- A random number from the CSPRNG. -/
  | random
  /-- One transaction on the code table. -/
  | codes {α : Type} (t : Codes → Codes × α)
  /-- One transaction on the `jti` table. -/
  | jtis {α : Type} (t : Jtis → Jtis × α)

abbrev Op.Ret : Op → Type
  | .random => Nat
  | @Op.codes α _ => α
  | @Op.jtis α _ => α

abbrev Op.kind : Op → Kind
  | .random => .entropy
  | .codes _ => .db
  | .jtis _ => .db

abbrev sig : Sig.{1} where
  Op := Op
  Ret := Op.Ret
  Kind := Kind
  kind := Op.kind
  kinds := [.entropy, .db]
  mem_kinds k := by cases k <;> decide

/-- **The store classifier**: the database is the store — a read as much as a
write, so the discipline is one transaction, not one write — and the CSPRNG
is environment. -/
@[expose] def locus : Kind → Locus
  | .entropy => .env
  | .db => .store

abbrev cls : sig.Op → Locus := Locus.ofKind sig locus

/-- **The host**: the database is the store; the environment supplies the
CSPRNG's number. Each transaction is one atomic step. -/
abbrev host : Host.{1, 0} sig cls where
  S := Db
  E := Nat
  answer
    | .random, _, e => e
    | .codes _, h, _ => absurd h.symm Locus.env_ne_store
    | .jtis _, h, _ => absurd h.symm Locus.env_ne_store
  txn
    | .random, h, _, _ => absurd h Locus.env_ne_store
    | .codes t, _, _, s => ((t s.2).2, (s.1, (t s.2).1))
    | .jtis t, _, _, s => ((t s.1).2, ((t s.1).1, s.2))

@[simp] theorem host_random (e : Nat) (s : Db) : host.step .random e s = (e, s) :=
  host.step_env rfl e s

@[simp] theorem host_codes {α : Type} (t : Codes → Codes × α) (e : Nat) (s : Db) :
    host.step (.codes t) e s = ((t s.2).2, (s.1, (t s.2).1)) :=
  host.step_store (o := .codes t) rfl e s

@[simp] theorem host_jtis {α : Type} (t : Jtis → Jtis × α) (e : Nat) (s : Db) :
    host.step (.jtis t) e s = ((t s.1).2, ((t s.1).1, s.2)) :=
  host.step_store (o := .jtis t) rfl e s

/-- **A model** of the same server, in the `Effects.Model` form: the CSPRNG is
a counter in the state, as a web framework's model keeps an entropy stream. -/
@[expose] def model : Model sig where
  State := Db × Nat
  step
    | .random, x => (x.2, (x.1, x.2 + 1))
    | .codes t, x => ((t x.1.2).2, ((x.1.1, (t x.1.2).1), x.2))
    | .jtis t, x => ((t x.1.1).2, (((t x.1.1).1, x.1.2), x.2))

/-- The database, as a part of the model's state. -/
def dbPart : Part model.State Db := (Part.whole Db).onFst

/-- **The table, checked against the model**: the one `env` kind, the CSPRNG,
leaves the database as it was. -/
theorem located : Located locus model dbPart := by
  rw [located_iff]
  intro o hl s
  cases o with
  | random => rfl
  | codes t => exact absurd hl.symm Locus.env_ne_store
  | jtis t => exact absurd hl.symm Locus.env_ne_store

/-- **The classification has teeth.** Over kind tables, "every `env` kind
leaves the database as it was": the real table satisfies it; the plausible
wrong one — "a handler is one request's local work, so everything is
environment" — is refused: a code-table transaction changes the database.
(Calling everything `store` would satisfy the property vacuously, and is
sound: it only makes the discipline harder to meet.) -/
def locusSpec : Formality.Spec (Kind → Locus) where
  prop loc := Located loc model dbPart
  impl := locus
  satisfies := located
  counter := fun _ => .env
  rejects h := by
    rw [located_iff] at h
    have := h (.codes fun cs => (Codes.spend cs 7, ())) rfl
      ((fun _ => false, fun c => if c = 7 then some .unspent else none), 0)
    exact absurd (congrFun (congrArg Prod.snd this) 7) (by decide)

/-! ## Handlers, as programs -/

/-- A handler's footprint: the CSPRNG and the database. -/
abbrev ε : Footprint Kind := [.entropy, .db]

/-- The database kind is in the footprint (stated once: `perform`'s default
`by decide` cannot see through an operation holding a local variable). -/
theorem db_mem : Kind.db ∈ ε := by decide

theorem entropy_mem : Kind.entropy ∈ ε := by decide

/-- A handler: a program answering a token or a refusal. -/
abbrev Handler := Program sig ε (Option Token)

/-- A request, as its host holds it. -/
abbrev Req := Step sig (Option Token)

/-- **The transaction**: present and unspent → mark spent, answer the token;
otherwise refuse and write nothing. -/
def redeemTxn (c : Code) (tok : Token) (s : Codes) : Codes × Option Token :=
  if s c = some .unspent then (s.spend c, some tok) else (s, none)

/-- **The redeemer**: draw a token, then ONE transaction. -/
def redeem (c : Code) : Handler := do
  let tok ← Program.perform (σ := sig) .random entropy_mem
  Program.perform (σ := sig) (.codes (redeemTxn c tok)) db_mem

/-- **The broken redeemer**: draw a token, CHECK in one transaction, MARK in a
second. Each transaction is correct on its own. -/
def broken (c : Code) : Handler := do
  let tok ← Program.perform (σ := sig) .random entropy_mem
  let ok : Bool ← Program.perform (σ := sig) (.codes fun s => (s, decide (s c = some .unspent))) db_mem
  if ok then
    let _ : Unit ← Program.perform (σ := sig) (.codes fun s => (s.spend c, ())) db_mem
    pure (some tok)
  else pure none

/-- **The token route's shape**: draw a token, record the client assertion's
`jti` in its own transaction (refusing a replayed one), then redeem. -/
def token (jti : Nat) (c : Code) : Handler := do
  let tok ← Program.perform (σ := sig) .random entropy_mem
  let fresh : Bool ← Program.perform (σ := sig)
    (.jtis fun js => (fun j => j == jti || js j, !js jti)) db_mem
  if fresh then Program.perform (σ := sig) (.codes (redeemTxn c tok)) db_mem else pure none

/-- A request that finished with a token. -/
def succeeded : Req → Bool
  | .done (some _) => true
  | _ => false

/-- Its response, if it has finished. -/
def response? : Req → Option (Option Token) := Step.result?

/-- `n` concurrent requests, request `i` running `handler i`. -/
def start {n : Nat} (handler : Fin n → Handler) (s₀ : Db) : World host n (Option Token) :=
  ⟨s₀, fun i => (handler i).toStep⟩

/-- **The property, over handlers**: under every interleaving of every number
of requests, at most one request succeeds per code. -/
@[expose] def AtMostOnce (handler : Code → Handler) : Prop :=
  ∀ (n : Nat) (codes : Fin n → Code) (s₀ : Db) (sch : List (Fin n × Nat)) (i j : Fin n),
    codes i = codes j →
    succeeded ((run sch (start (fun i => handler (codes i)) s₀)).progs i) = true →
    succeeded ((run sch (start (fun i => handler (codes i)) s₀)).progs j) = true → i = j

/-! ## The discipline -/

theorem redeem_atMostOne (c : Code) : AtMostOne cls (redeem c).toStep :=
  .env _ _ rfl fun _ => .store _ _ rfl fun r => .done r

/-- **The theorem does not apply to the broken redeemer**: on the path where
the check passes, a second transaction follows. -/
theorem broken_not_atMostOne (c : Code) : ¬ AtMostOne cls (broken c).toStep := by
  intro h
  have h1 := AtMostOne.ask_env h rfl 0
  have h2 := AtMostOne.ask_store h1 rfl true
  exact Locus.env_ne_store (StoreFree.ask_inv h2).1.symm

/-- **Nor to the token route**: the `jti` transaction, then the grant's. -/
theorem token_not_atMostOne (jti : Nat) (c : Code) : ¬ AtMostOne cls (token jti c).toStep := by
  intro h
  have h1 := AtMostOne.ask_env h rfl 0
  have h2 := AtMostOne.ask_store h1 rfl true
  exact Locus.env_ne_store (StoreFree.ask_inv h2).1.symm

/-! ## One request, alone -/

section Alone

variable {c' : sig.Op → Locus} (H : Host.{1, 0} sig c') (L : Part H.S Codes)

/-- **What a request does when it runs alone**: either it has not committed —
the store is untouched and it has not succeeded — or it has, and the code
table moved exactly as `redeemTxn` moves it. Over any host whose store has a
code table `L`: the database itself, or the code table seen through a
projection. -/
@[expose] def RedeemLike (c : Code) (p : Req) : Prop :=
  ∀ (es : List H.E) (s : H.S),
    (∃ q, p.runAt H es s = (s, q) ∧ succeeded q = false) ∨
    (∃ tok, p.runAt H es s = (L.set s (redeemTxn c tok (L.get s)).1, .done (redeemTxn c tok (L.get s)).2))

end Alone

/-- The code table of the database. -/
abbrev codesPart : Part Db Codes := Part.snd Jtis Codes

theorem redeem_redeemLike (c : Code) : RedeemLike host codesPart c (redeem c).toStep := by
  intro es s
  match es with
  | [] => exact .inl ⟨_, rfl, rfl⟩
  | [_] => exact .inl ⟨_, rfl, rfl⟩
  | tok :: b :: rest =>
    refine .inr ⟨tok, ?_⟩
    rw [runAt_cons, runAt_cons]
    exact runAt_done _ _ _ _

/-- **Alone, the broken redeemer is the redeemer.** Every sequential test of it
passes: check and mark see the same table when nothing runs between them. -/
theorem broken_isolated (c : Code) : RedeemLike host codesPart c (broken c).toStep := by
  intro es s
  match es with
  | [] => exact .inl ⟨_, rfl, rfl⟩
  | [_] => exact .inl ⟨_, rfl, rfl⟩
  | [_, _] =>
    refine .inl ⟨_, rfl, ?_⟩
    by_cases hc : s.2 c = some .unspent <;>
      simp [broken, Step.stepAt, Program.perform, Program.bind, Program.toStep, hc, succeeded]
  | tok :: b :: d :: rest =>
    refine .inr ⟨tok, ?_⟩
    rw [runAt_cons, runAt_cons, runAt_cons]
    by_cases hc : s.2 c = some .unspent <;>
      simp [broken, Step.stepAt, Program.perform, Program.bind, Program.toStep, hc, redeemTxn, codesPart, Part.snd]

/-! ## The invariant, checked against one request alone -/

section Good

variable {c' : sig.Op → Locus} {H : Host.{1, 0} sig c'} (L : Part H.S Codes)

/-- **The sequential invariant.** Every success has spent its code; two
successes on one code are one request; a success's code was issued and
unspent at the start; the code table never makes a code unspent. -/
structure Good {n : Nat} (codes : Fin n → Code) (s₀ : Codes) (w : World H n (Option Token)) :
    Prop where
  spent : ∀ i, succeeded (w.progs i) = true → L.get w.store (codes i) = some .spent
  once : ∀ i j, codes i = codes j → succeeded (w.progs i) = true →
    succeeded (w.progs j) = true → i = j
  issued : ∀ i, succeeded (w.progs i) = true → s₀ (codes i) = some .unspent
  noMint : ∀ c, L.get w.store c = some .unspent → s₀ c = some .unspent

theorem good_start {n : Nat} (codes : Fin n → Code) (w : World H n (Option Token))
    (hfresh : ∀ i, succeeded (w.progs i) = false) : Good L codes (L.get w.store) w where
  spent i h := by rw [hfresh] at h; cases h
  once i _ _ h := by rw [hfresh] at h; cases h
  issued i h := by rw [hfresh] at h; cases h
  noMint _ h := h

theorem redeemTxn_keeps_spent {c c' : Code} {tok : Token} {s : Codes} (h : s c' = some .spent) :
    (redeemTxn c tok s).1 c' = some .spent := by
  unfold redeemTxn Codes.spend; split
  · dsimp only; split
    · rfl
    · exact h
  · exact h

theorem redeemTxn_noMint {c c' : Code} {tok : Token} {s : Codes}
    (h : (redeemTxn c tok s).1 c' = some .unspent) : s c' = some .unspent := by
  unfold redeemTxn Codes.spend at h; split at h
  · dsimp only at h; split at h
    · cases h
    · exact h
  · exact h

theorem redeemTxn_success {c : Code} {tok : Token} {s : Codes}
    (h : succeeded (.done (redeemTxn c tok s).2) = true) :
    s c = some .unspent ∧ (redeemTxn c tok s).1 c = some .spent := by
  unfold redeemTxn at h ⊢; split
  · next hc => exact ⟨hc, by simp [Codes.spend]⟩
  · next hc => simp [hc, succeeded] at h

/-- **One request alone preserves the invariant** — the whole obligation the
lift leaves; no interleaving appears in it. Holds for ANY redeem-like request,
the broken one included: that is `broken_isolated`'s point. -/
theorem good_step {n : Nat} (codes : Fin n → Code) (s₀ : Codes) (w' : World H n (Option Token))
    (i : Fin n) (es : List H.E) (hl : RedeemLike H L (codes i) (w'.progs i))
    (hg : Good L codes s₀ w') : Good L codes s₀ (w'.solo i es) := by
  have hprog : ∀ j, j ≠ i → (w'.solo i es).progs j = w'.progs j := fun j hj =>
    World.solo_progs_ne _ _ hj
  rcases hl es w'.store with ⟨q, hq, hqs⟩ | ⟨tok, hq⟩
  · -- not committed: the store is the same, request `i` has not succeeded
    have hst : (w'.solo i es).store = w'.store := by simp [hq]
    have hsi : succeeded ((w'.solo i es).progs i) = false := by simp [hq, hqs]
    have hsucc : ∀ j, succeeded ((w'.solo i es).progs j) = true → j ≠ i ∧
        succeeded (w'.progs j) = true := fun j h => by
      by_cases hj : j = i
      · subst hj; rw [hsi] at h; cases h
      · exact ⟨hj, hprog j hj ▸ h⟩
    refine ⟨fun j h => ?_, fun j k hc hj hk => ?_, fun j h => ?_, fun c h => ?_⟩
    · rw [hst]; exact hg.spent j (hsucc j h).2
    · exact hg.once j k hc (hsucc j hj).2 (hsucc k hk).2
    · exact hg.issued j (hsucc j h).2
    · rw [hst] at h; exact hg.noMint c h
  · -- committed: the code table moved exactly as `redeemTxn` moves it
    have hst : L.get (w'.solo i es).store = (redeemTxn (codes i) tok (L.get w'.store)).1 := by
      simp [hq, L.get_set]
    have hpi : (w'.solo i es).progs i = .done (redeemTxn (codes i) tok (L.get w'.store)).2 := by
      simp [hq]
    refine ⟨fun j h => ?_, fun j k hc hj hk => ?_, fun j h => ?_, fun c h => ?_⟩
    · rw [hst]
      by_cases hj : j = i
      · subst hj; rw [hpi] at h; exact (redeemTxn_success h).2
      · rw [hprog j hj] at h; exact redeemTxn_keeps_spent (hg.spent j h)
    · by_cases hji : j = i <;> by_cases hki : k = i
      · exact hji.trans hki.symm
      · -- `i` just succeeded on an unspent code; `k` had already spent it
        subst hji; rw [hpi] at hj; rw [hprog k hki] at hk
        have hun := (redeemTxn_success hj).1
        rw [hc, hg.spent k hk] at hun; cases hun
      · subst hki; rw [hpi] at hk; rw [hprog j hji] at hj
        have hun := (redeemTxn_success hk).1
        rw [← hc, hg.spent j hj] at hun; cases hun
      · rw [hprog j hji] at hj; rw [hprog k hki] at hk; exact hg.once j k hc hj hk
    · by_cases hj : j = i
      · subst hj; rw [hpi] at h; exact hg.noMint _ (redeemTxn_success h).1
      · rw [hprog j hj] at h; exact hg.issued j h
    · rw [hst] at h; exact hg.noMint c (redeemTxn_noMint h)

end Good

/-! ## The theorem, lifted to every interleaving -/

/-- **A code is redeemed at most once, under every interleaving.** For every
number of concurrent requests, every assignment of codes, every initial
database and every schedule. By `Serial.lift`: the only obligation was
`good_step`. -/
theorem redeem_at_most_once : AtMostOnce redeem := by
  intro n codes s₀ sch i j hc hi hj
  exact (lift (Good codesPart codes s₀.2) (start (fun i => redeem (codes i)) s₀)
    (fun _ => redeem_atMostOne _)
    (good_start codesPart codes (start (fun i => redeem (codes i)) s₀) fun _ => rfl)
    (fun w' i es h hg => good_step codesPart codes s₀.2 w' i es (h ▸ redeem_redeemLike _) hg)
    sch).once i j hc hi hj

/-- **And only a code that was issued and unspent.** -/
theorem redeem_needs_issued {n : Nat} (codes : Fin n → Code) (s₀ : Db) (sch : List (Fin n × Nat))
    (i : Fin n) (h : succeeded ((run sch (start (fun i => redeem (codes i)) s₀)).progs i) = true) :
    s₀.2 (codes i) = some .unspent :=
  (lift (Good codesPart codes s₀.2) (start (fun i => redeem (codes i)) s₀)
    (fun _ => redeem_atMostOne _)
    (good_start codesPart codes (start (fun i => redeem (codes i)) s₀) fun _ => rfl)
    (fun w' i es h hg => good_step codesPart codes s₀.2 w' i es (h ▸ redeem_redeemLike _) hg)
    sch).issued i h

/-! ## The broken redeemer: a kernel-checked double spend -/

/-- Two requests, both redeeming code 7. -/
def cexCodes : Fin 2 → Code := fun _ => 7

/-- Code 7 issued and unspent; nothing else; no `jti` used. -/
def cexStore : Db := (fun _ => false, fun c => if c = 7 then some .unspent else none)

/-- **The interleaving**: both draw a token, both check (both see "unspent"),
both mark, both answer. -/
def cexSchedule : List (Fin 2 × Nat) :=
  [(0, 100), (1, 200), (0, 0), (1, 0), (0, 0), (1, 0)]

/-- The two requests, broken. -/
abbrev cexWorld : World host 2 (Option Token) := start (fun i => broken (cexCodes i)) cexStore

/-- **Both requests succeed on one code.** -/
theorem broken_double_spend :
    response? ((run cexSchedule cexWorld).progs 0) = some (some 100) ∧
    response? ((run cexSchedule cexWorld).progs 1) = some (some 200) := by
  decide

theorem broken_both_succeed :
    succeeded ((run cexSchedule cexWorld).progs 0) = true ∧
    succeeded ((run cexSchedule cexWorld).progs 1) = true := by
  decide

/-- **That run is no sequential run, in any order.** Had it been one, the
sequential invariant — which `broken` satisfies alone (`broken_isolated`) —
would hold of it. -/
theorem broken_not_serializable :
    ¬ ∃ π : List (Fin 2), π.Nodup ∧ run cexSchedule cexWorld = serial π cexSchedule cexWorld := by
  intro hser
  have hg := lift_of_serial (Good codesPart cexCodes cexStore.2) cexWorld
    (good_start codesPart cexCodes cexWorld fun _ => rfl)
    (fun w' i es h hg => good_step codesPart cexCodes cexStore.2 w' i es (h ▸ broken_isolated _) hg)
    cexSchedule hser
  exact absurd (hg.once 0 1 rfl broken_both_succeed.1 broken_both_succeed.2) (by decide)

/-- **With teeth.** "At most one success per code under every interleaving",
over redeem handlers: the one-transaction redeemer satisfies it; the
check-then-act redeemer — each of its transactions correct, and identical to
it alone — is rejected by a concrete interleaving. -/
def redeemSpec : Formality.Spec (Code → Handler) where
  prop := AtMostOnce
  impl := redeem
  satisfies := redeem_at_most_once
  counter := broken
  rejects h := absurd
    (h 2 cexCodes cexStore cexSchedule 0 1 rfl broken_both_succeed.1 broken_both_succeed.2)
    (by decide)

/-- **The theorem's own teeth.** "Every interleaving is a sequential run",
over redeem handlers: it holds of the one-transaction redeemer
(`Serial.serializable`) and fails for the two-transaction one — the
`AtMostOne` hypothesis is not decoration. -/
def serializableSpec : Formality.Spec (Code → Handler) where
  prop h := ∀ (n : Nat) (codes : Fin n → Code) (s₀ : Db) (sch : List (Fin n × Nat)),
    ∃ π : List (Fin n), π.Nodup ∧
      run sch (start (fun i => h (codes i)) s₀) = serial π sch (start (fun i => h (codes i)) s₀)
  impl := redeem
  satisfies n codes s₀ sch := by
    obtain ⟨π, hp, he⟩ := serializable (start (fun i => redeem (codes i)) s₀)
      (fun _ => redeem_atMostOne _) sch
    exact ⟨π, hp.nodup_iff.mpr (List.nodup_finRange n), he⟩
  counter := broken
  rejects h := broken_not_serializable (h 2 cexCodes cexStore cexSchedule)

/-! ## The token route, by projection -/

/-- **The classification a property about the code table uses**: the code
table's transactions are its store; everything else — the CSPRNG, and the
`jti` table's transactions — is environment. -/
def onCodes : sig.Op → Locus
  | .codes _ => .store
  | _ => .env

/-- **The side condition**: nothing but a code-table transaction writes the
code table. (A `jti` transaction that READ the code table would be allowed:
its answer would count as the adversary's.) -/
theorem keeps_codes : Keeps onCodes host codesPart := by
  intro o hl e s
  cases o with
  | random => rfl
  | codes t => exact absurd hl Locus.env_ne_store.symm
  | jtis t => rfl

/-- **Seen through the code table, the token route is disciplined**: one
code-table transaction, after two environment steps. -/
theorem token_atMostOne_codes (jti : Nat) (c : Code) : AtMostOne onCodes (token jti c).toStep :=
  .env _ _ rfl fun _ => .env _ _ rfl fun fresh => by
    cases fresh
    · exact .free (.done none)
    · exact .store _ _ rfl fun r => .done r

/-- The code table, as the projected host's whole store. -/
abbrev codesHost := host.project codesPart onCodes

@[simp] theorem codesHost_random (x : Nat × Db) (a : Codes) : codesHost.step .random x a = (x.1, a) := by
  rw [codesHost.step_env rfl]; rfl

@[simp] theorem codesHost_jtis {α : Type} (t : Jtis → Jtis × α) (x : Nat × Db) (a : Codes) :
    codesHost.step (.jtis t) x a = ((t x.2.1).2, a) := by
  rw [codesHost.step_env rfl]; rfl

@[simp] theorem codesHost_codes {α : Type} (t : Codes → Codes × α) (x : Nat × Db) (a : Codes) :
    codesHost.step (.codes t) x a = ((t a).2, (t a).1) := by
  rw [codesHost.step_store (o := .codes t) rfl]; rfl

/-- **Alone, through the code table, the token route redeems** — whatever
the `jti` transaction answered: that answer is the environment's. -/
theorem token_redeemLike (jti : Nat) (c : Code) :
    RedeemLike codesHost (Part.whole Codes) c (token jti c).toStep := by
  intro es s
  match es with
  | [] => exact .inl ⟨_, rfl, rfl⟩
  | [_] => exact .inl ⟨_, rfl, rfl⟩
  | [_, y] =>
    refine .inl ⟨_, rfl, ?_⟩
    cases hf : y.2.1 jti <;> simp [token, Step.stepAt, Program.perform, Program.bind, Program.toStep, hf, succeeded]
  | x :: y :: z :: rest =>
    rw [runAt_cons, runAt_cons, runAt_cons]
    cases hf : y.2.1 jti
    · refine .inr ⟨x.1, ?_⟩
      simp [token, Step.stepAt, Program.perform, Program.bind, Program.toStep, hf, Part.whole]
    · refine .inl ⟨.done none, ?_, rfl⟩
      simp [token, Step.stepAt, Program.perform, Program.bind, Program.toStep, hf]

/-- `n` concurrent token requests, request `i` with assertion id `jti i` and
code `codes i`. -/
def startToken {n : Nat} (jti : Fin n → Nat) (codes : Fin n → Code) (s₀ : Db) :
    World host n (Option Token) :=
  start (fun i => token (jti i) (codes i)) s₀

/-- **The token route redeems a code at most once, under every
interleaving**, although it runs two transactions: by the projection
corollary, with the `jti` transaction as environment. The statement is about
the REAL host's run — the database with both tables. -/
theorem token_at_most_once {n : Nat} (jti : Fin n → Nat) (codes : Fin n → Code) (s₀ : Db)
    (sch : List (Fin n × Nat)) (i j : Fin n) (hc : codes i = codes j)
    (hi : succeeded ((run sch (startToken jti codes s₀)).progs i) = true)
    (hj : succeeded ((run sch (startToken jti codes s₀)).progs j) = true) : i = j :=
  (lift_projected keeps_codes (Good (Part.whole Codes) codes s₀.2) (startToken jti codes s₀)
    (fun i => token_atMostOne_codes (jti i) (codes i))
    (good_start (Part.whole Codes) codes ((startToken jti codes s₀).view codesPart onCodes)
      fun _ => rfl)
    (fun w' i es h hg =>
      good_step (Part.whole Codes) codes s₀.2 w' i es (h ▸ token_redeemLike (jti i) (codes i)) hg)
    sch).once i j hc hi hj

end EffectsExample.Redeem
