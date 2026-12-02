-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.Key — a tuple of strings as ONE text primary key, proved injective.

## Why this exists

`formality-orm` cannot declare a composite key or a UNIQUE constraint (a
column has `primaryKey : Bool` and nothing else; SQLite refuses two PRIMARY KEY
columns). So "one row per (user, card)" — or a marketplace's "one conversation
per (listing, tenant)" — cannot be said in the schema, and the obvious
substitute, check-then-insert, is a race without transactions.

The substitute that IS race-free is to make the tuple itself the primary key,
written as text: SQLite refuses a duplicate primary key on every INSERT,
whoever races whom. What that needs from Lean is that the text really is the
tuple — that two different tuples never share a key. Concatenation is the
plausible wrong encoding (`"ab" ++ "c" = "a" ++ "bc"`), and so is joining with
a separator that may occur inside a component (an OIDC issuer is a URL; a
subject is any string).

`encode` escapes `\` and `|` inside each component and terminates each with
`|`. `decode_encode` is the round trip; `encode_injective` follows from it.
Every component may be any string at all.

The first such key in the tree was hand-written for two integers (a
`"<listing>:<tenant>"` conversation key, `"7:3"`). This is the general one,
written when a second site needed three strings (an `(issuer, subject, card)`
review key). A table with a hand-written key can adopt it; none was changed for
this module.

## When formality-orm grows composite keys

This file becomes a migration aid rather than a necessity. The rule it states
— the key is a function of the tuple ALONE, and injective — is what a
composite PRIMARY KEY means, so the change is local to each table that uses it.
-/
public import Spec
-- `keySpec.rejects` decides `String.join` on literals; its body is not exposed
-- by Lean core, so this file (only) reads the defining module in full.
import all Init.Data.String.Defs
-- Run-time Lean-free: pinned by `Orm.All`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()` — a legacy root is never slim.

public section
@[expose] section

namespace Orm
namespace Key

/-! ## Over characters -/

/-- Is this character escaped inside a component? -/
def special (c : Char) : Bool := c == '\\' || c == '|'

/-- Escape one component: `\` and `|` are preceded by `\`. -/
def escape : List Char → List Char
  | [] => []
  | c :: cs => if special c then '\\' :: c :: escape cs else c :: escape cs

/-- Every component, escaped and terminated by `|`. -/
def encodeChars : List (List Char) → List Char
  | [] => []
  | p :: ps => escape p ++ '|' :: encodeChars ps

/-- Read one component up to its unescaped terminator. -/
def decodeComp : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c = '|' then some ([], rest)
    else if c = '\\' then
      match rest with
      | [] => none
      | d :: rest' => (decodeComp rest').map fun p => (d :: p.1, p.2)
    else (decodeComp rest).map fun p => (c :: p.1, p.2)

/-- Read components until the input is exhausted, within `n` components. -/
def decodeF : Nat → List Char → Option (List (List Char))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, cs@(_ :: _) =>
    match decodeComp cs with
    | none => none
    | some (p, rest) => (decodeF n rest).map (p :: ·)

theorem decodeComp_escape (p tail : List Char) :
    decodeComp (escape p ++ '|' :: tail) = some (p, tail) := by
  induction p with
  | nil => rw [escape, List.nil_append, decodeComp.eq_def]; simp
  | cons c cs ih =>
    by_cases hs : special c = true
    · have hne : ('\\' : Char) ≠ '|' := by decide
      simp only [escape, hs, ite_true, List.cons_append, decodeComp, hne, ite_false, ih,
        Option.map_some]
    · have hs' : special c = false := by simpa using hs
      have hbar : c ≠ '|' := fun h => by simp [special, h] at hs'
      have hbs : c ≠ '\\' := fun h => by simp [special, h] at hs'
      simp only [escape, hs', Bool.false_eq_true, ite_false, List.cons_append]
      rw [decodeComp.eq_def]; simp only [ite_eq_right hbar, ite_eq_right hbs, ih, Option.map_some]

theorem length_le_encodeChars (ps : List (List Char)) : ps.length ≤ (encodeChars ps).length := by
  induction ps with
  | nil => simp [encodeChars]
  | cons p ps ih => simp [encodeChars]; omega

/-- **The round trip**, given enough fuel — and the length of the input is
always enough. -/
theorem decodeF_encodeChars (ps : List (List Char)) :
    ∀ n, ps.length ≤ n → decodeF n (encodeChars ps) = some ps := by
  induction ps with
  | nil => intro n _; cases n <;> simp [encodeChars, decodeF]
  | cons p ps ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have hcons : ∃ x xs, encodeChars (p :: ps) = x :: xs := by
        simp only [encodeChars]
        cases h : escape p with
        | nil => exact ⟨'|', encodeChars ps, rfl⟩
        | cons x xs => exact ⟨x, xs ++ '|' :: encodeChars ps, rfl⟩
      obtain ⟨x, xs, hx⟩ := hcons
      have hd : decodeComp (encodeChars (p :: ps)) = some (p, encodeChars ps) := by
        simp only [encodeChars]; exact decodeComp_escape p (encodeChars ps)
      rw [hx] at hd ⊢
      simp only [decodeF, hd, ih n (by simp at hn; omega), Option.map_some]

/-! ## Over strings -/

/-- **The key for a tuple of strings.** -/
def encode (parts : List String) : String :=
  String.ofList (encodeChars (parts.map String.toList))

/-- Read a key back into its components. -/
def decode (s : String) : Option (List String) :=
  (decodeF s.toList.length s.toList).map (·.map String.ofList)

/-- **The round trip**: a key decodes to exactly the tuple it was made from. -/
theorem decode_encode (parts : List String) : decode (encode parts) = some parts := by
  unfold decode encode
  rw [String.toList_ofList]
  have hlen : (parts.map String.toList).length ≤ (encodeChars (parts.map String.toList)).length :=
    length_le_encodeChars _
  rw [decodeF_encodeChars _ _ hlen]
  simp [List.map_map, Function.comp_def, String.ofList_toList]

/-- **Two different tuples never share a key.** -/
theorem encode_injective {a b : List String} (h : encode a = encode b) : a = b := by
  have := congrArg decode h
  rw [decode_encode, decode_encode] at this
  exact Option.some.inj this

/-! ## The plausible wrong key, rejected -/

/-- The property, over key functions. -/
def Injective (k : List String → String) : Prop := ∀ a b, k a = k b → a = b

/-- Concatenation — the key someone writes first. -/
def concatKey (parts : List String) : String := String.join parts

/-- `encode` is injective; concatenation is not (`["ab","c"]` and `["a","bc"]`
collide — which, for a review key, is one person's progress written onto
another's). -/
def keySpec : Formality.Spec (List String → String) where
  prop := Injective
  impl := encode
  satisfies := fun _ _ h => encode_injective h
  counter := concatKey
  rejects := by
    intro h
    have := h ["ab", "c"] ["a", "bc"] (by decide)
    exact absurd this (by decide)

end Key
end Orm
