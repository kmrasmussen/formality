-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
public import Jose.Json
-- `import all`: this package's own proofs see its own bodies; no other package
-- does.
import all Jose.Json
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section

/-!
# `Jose.Emit` — writing the JSON values `Jose.Json` reads

The issuer's half of `Jose.Json`: an OpenID Provider builds its ID-token
claims and its discovery document as `JsonValue`s, so that the RELYING PARTY's
readers (`lookup`, `asNat?`, `asAudience?`) can be run on them in a theorem.

**The wire rendering is formality-rfc8259's printer** (since 2026-11-11):
`Rfc8259.JsonValue.print`, whose output reads back as the
value it printed (`Rfc8259.JsonValue.parse_print`, for every value —
repeats and member order included). Until then this module had
`JsonValue.toLean`, a rendering to `Lean.Json` (sorted members, repeats
collapsed) whose read-back was a runtime check; it put libLean in every
service that emitted a token. An emitter that still answers with a
`Lean.Json` (an the web framework route body) converts through formality-parse's one
bridge, `Rfc8259.JsonValue.toLean` (`Rfc8259.LeanBridge`),
which is where the `Lean.Json` view belongs — not here.

* `asNat?_ofNat` — the RP's integer reader reads back the integer an emitter
  wrote, for every `n` it admits (`n < 10^20`).
* `lookup` over an appended member list (`lookup_obj_append`) — the lemma every "the wire value of
  claim X is …" proof goes through.
-/

namespace Jose.JsonValue

/-- **The relying party's integer reader reads back what an emitter wrote**:
`asNat? (.num (.ofNat n)) = some n` for every `n` it admits. (Until
2026-11-11 this was `asNat?_repr`, about the spelling `Nat.repr n`; the value
has no spelling now, and `Nat.repr n` is what formality-rfc8259's printer writes
for `.ofNat n`.) -/
theorem asNat?_ofNat {n : Nat} (h : n < 10 ^ 20) :
    asNat? (.num (Rfc8259.Decimal.ofNat n)) = some n := by
  show (if n < 10 ^ 20 then some n else none) = some n
  simp [h]

/-- **What `asNat?` accepts, exactly**: the value an emitter writes for a
natural number below `10 ^ 20` (`.num (.ofNat n)`, printed `Nat.repr n`), and
nothing else — no fraction (not even `1.0`, whose scale is kept), no negative,
no string, nothing at or above the bound. The converse of `asNat?_ofNat`, so
the integer reader is pinned in both directions: a reader that rounded `1.5`
to `1`, or dropped the scale and read `1.5` as `15`, is refused here
(mutation J29). -/
theorem asNat?_eq_some_iff {v : JsonValue} {n : Nat} :
    asNat? v = some n ↔ v = .num (Rfc8259.Decimal.ofNat n) ∧ n < 10 ^ 20 := by
  constructor
  · intro h
    match v, h with
    | .num ⟨.ofNat m, 0⟩, h =>
      simp only [asNat?] at h
      split at h
      · cases h; exact ⟨rfl, by assumption⟩
      · cases h
  · rintro ⟨rfl, hn⟩
    exact asNat?_ofNat hn

/-- **`asIntegralNat?` reads the value, not the spelling**: a decimal denotes
the natural `n` exactly when it is `⟨n * 10^e, e⟩` for some scale `e`. So
`3600`, `3600.0` and `36e2` all read as `3600`, while a fraction (whose value
is not a natural) and a value at or above `10 ^ 20` have no reading. -/
theorem asIntegralNat?_eq_some_iff {v : JsonValue} {n : Nat} :
    asIntegralNat? v = some n ↔
      ∃ e, v = .num ⟨(n : Int) * (10 : Int) ^ e, e⟩ ∧ n < 10 ^ 20 := by
  constructor
  · intro h
    cases v with
    | num d =>
      obtain ⟨m, e⟩ := d
      simp only [asIntegralNat?] at h
      by_cases hmod : (m % (10 : Int) ^ e == 0)
      · simp only [hmod, ite_true] at h
        by_cases hb : (0 ≤ m / (10 : Int) ^ e ∧ m / (10 : Int) ^ e < (10 : Int) ^ 20)
        · simp only [hb, and_self, ite_true, Option.some.injEq] at h
          have hmn : m % (10 : Int) ^ e = 0 := by simpa using hmod
          have hmul : m / (10 : Int) ^ e * (10 : Int) ^ e = m :=
            Int.ediv_mul_cancel_of_emod_eq_zero hmn
          have hk : m / (10 : Int) ^ e = (n : Int) := by
            calc m / (10 : Int) ^ e
                = (((m / (10 : Int) ^ e).toNat : Int)) := (Int.toNat_of_nonneg hb.1).symm
              _ = (n : Int) := by rw [h]
          refine ⟨e, ?_, ?_⟩
          · rw [← hmul, hk]
          · have hlt : (n : Int) < ((10 ^ 20 : Nat) : Int) := by
              simpa using (hk ▸ hb.2)
            exact Int.ofNat_lt.mp hlt
        · simp only [hb, ite_false] at h
          cases h
      · simp only [hmod] at h
        cases h
    | str s => simp [asIntegralNat?] at h
    | null => simp [asIntegralNat?] at h
    | bool b => simp [asIntegralNat?] at h
    | arr xs => simp [asIntegralNat?] at h
    | obj fs => simp [asIntegralNat?] at h
  · rintro ⟨e, rfl, hn⟩
    have hp : (0 : Int) < (10 : Int) ^ e := Int.pow_pos (by decide)
    have hdvd : (10 : Int) ^ e ∣ (n : Int) * (10 : Int) ^ e :=
      ⟨(n : Int), by rw [Int.mul_comm]⟩
    have hmod : ((n : Int) * (10 : Int) ^ e) % (10 : Int) ^ e = 0 :=
      Int.emod_eq_zero_of_dvd hdvd
    have hdiv : (n : Int) * (10 : Int) ^ e / (10 : Int) ^ e = (n : Int) := by
      rw [Int.mul_comm]
      exact Int.mul_ediv_cancel_left (n : Int) (Int.ne_of_gt hp)
    have hb' : 0 ≤ (n : Int) ∧ (n : Int) < (10 : Int) ^ 20 := by
      refine ⟨Int.natCast_nonneg n, ?_⟩
      have hcast : (n : Int) < ((10 ^ 20 : Nat) : Int) := Int.ofNat_lt.mpr hn
      simpa using hcast
    have hbeq : (((n : Int) * (10 : Int) ^ e) % (10 : Int) ^ e == 0) = true := by
      simp [hmod]
    simp only [asIntegralNat?, hbeq, ite_true, hdiv, ite_eq_left hb', Int.toNat_natCast]

/-- **The integer reader reads back what an emitter wrote** — `asNat?`'s
read-back, for the by-value reader. -/
theorem asIntegralNat?_ofNat {n : Nat} (h : n < 10 ^ 20) :
    asIntegralNat? (.num (Rfc8259.Decimal.ofNat n)) = some n :=
  (asIntegralNat?_eq_some_iff).mpr ⟨0, by simp [Rfc8259.Decimal.ofNat], h⟩

/-- **The strict reader refines the by-value one**: every integer `asNat?`
reads, `asIntegralNat?` reads as the same value. So accepting integral
decimals loses no integer. -/
theorem asIntegralNat?_of_asNat? {v : JsonValue} {n : Nat} (h : asNat? v = some n) :
    asIntegralNat? v = some n := by
  obtain ⟨rfl, hn⟩ := (asNat?_eq_some_iff).mp h
  exact asIntegralNat?_ofNat hn

/-- **The property a value reader has**: every spelling of the natural `n` —
any scale `e` — reads as `n`. -/
def ReadsNaturalsByValue (rd : JsonValue → Option Nat) : Prop :=
  ∀ (n e : Nat), n < 10 ^ 20 →
    rd (.num ⟨(n : Int) * (10 : Int) ^ e, e⟩) = some n

theorem asIntegralNat?_readsByValue : ReadsNaturalsByValue asIntegralNat? :=
  fun _n e hn => (asIntegralNat?_eq_some_iff).mpr ⟨e, rfl, hn⟩

/-- **Integral decimals, with teeth**: the counter is `asNat?`, the reader this
replaced for `expires_in` — it refuses `3600.0`, which is 3600 (RFC 8259 §6).
The decision is not to change `asNat?` (it pins the spelling an emitter writes
for a `Nat`); it is that a field whose type is a count reads the *value*
(`asIntegralNat?`). -/
def integralValueSpec : Formality.Spec (JsonValue → Option Nat) where
  prop := ReadsNaturalsByValue
  impl := asIntegralNat?
  satisfies := asIntegralNat?_readsByValue
  counter := asNat?
  rejects := by
    intro h
    have hz := h 3600 1 (by decide)
    simp [asNat?] at hz

/-- Looking a name up in an appended member list: the first part wins. -/
theorem lookup_obj_append (xs ys : List (String × JsonValue)) (k : String) :
    (obj (xs ++ ys)).lookup k = ((obj xs).lookup k).or ((obj ys).lookup k) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨k', v⟩ := p
    simp only [List.cons_append, lookup_obj_cons]
    split <;> simp [ih]

/-- A name no member carries is absent. -/
theorem lookup_obj_none (xs : List (String × JsonValue)) (k : String)
    (h : ∀ p ∈ xs, p.1 ≠ k) : (obj xs).lookup k = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k', v⟩ := p
    have hk : k' ≠ k := h _ List.mem_cons_self
    simp only [lookup_obj_cons, beq_iff_eq, hk, ite_false]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- `lookup_obj_append` over the member walk itself (`lookup` is exposed, a
selector; kept for the proofs that reason member by member). -/
theorem lookup_go_append (xs ys : List (String × JsonValue)) (k : String) :
    lookup.go k (xs ++ ys) = (lookup.go k xs).or (lookup.go k ys) :=
  lookup_obj_append xs ys k

/-- `lookup_obj_none` over the member walk itself. -/
theorem lookup_go_none (xs : List (String × JsonValue)) (k : String)
    (h : ∀ p ∈ xs, p.1 ≠ k) : lookup.go k xs = none :=
  lookup_obj_none xs k h

/-- `countKey` over an object: additive in its member list. -/
theorem countKey_obj_append (xs ys : List (String × JsonValue)) (k : String) :
    countKey (.obj (xs ++ ys)) k = countKey (.obj xs) k + countKey (.obj ys) k := by
  have gen : ∀ (zs : List (String × JsonValue)) (n : Nat),
      zs.foldl (fun n (p : String × JsonValue) => if p.1 == k then n + 1 else n) n
        = n + zs.foldl (fun n (p : String × JsonValue) => if p.1 == k then n + 1 else n) 0 := by
    intro zs
    induction zs with
    | nil => simp
    | cons p ps ih =>
      intro n
      simp only [List.foldl_cons]
      rw [ih, ih (if p.1 == k then 0 + 1 else 0)]
      split <;> omega
  simp only [countKey, List.foldl_append]
  rw [gen ys]

/-- A name no member carries is counted zero times. -/
theorem countKey_obj_none (xs : List (String × JsonValue)) (k : String)
    (h : ∀ p ∈ xs, p.1 ≠ k) : countKey (.obj xs) k = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hk : p.1 ≠ k := h _ List.mem_cons_self
    have := countKey_obj_append [p] ps k
    simp only [List.singleton_append] at this
    rw [this, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp [countKey, hk]

end Jose.JsonValue
