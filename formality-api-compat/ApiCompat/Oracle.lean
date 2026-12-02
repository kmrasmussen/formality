-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Shape

public section
@[expose] section

/-
  ApiCompat.Oracle — `Accept`, executable.

  `Accept` is a `Prop` (so the soundness theorem can quantify over it); the
  differential suite needs to RUN it against the real decoders. `accepts` is
  `Accept` clause by clause, with one difference that is stated rather than
  hidden:

  * `Accept`'s unknown-key clause is "every key `field?` finds is declared";
    `accepts` checks "every key the object LISTS is declared". Over the stack's
    `JsonValue` (since 2026-11-12) the object IS its member list, and `field?`
    finds exactly the names it lists, so the two now agree by construction
    rather than by a well-formedness `Lean.Json`'s map did not carry; that
    `accepts ↔ Accept` is not yet proved is stated where the two are compared.
    The differential suite checks `accepts` against the real readers, and
    `Accept` mirrors `accepts` clause by clause.
-/

open Rfc8259 (JsonValue)

namespace ApiCompat

def keysOf : JsonValue → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

mutual
def accepts (r : Reader) : Shape → JsonValue → Bool
  | .any, _ => true
  | .null, v => match v with | .null => true | _ => false
  | .bool, v => match v with | .bool _ => true | _ => false
  | .num, v => match v with | .num _ => true | _ => false
  | .str e, v => match v, e with
      | .str _, none => true
      | .str s, some l => l.contains s
      | _, _ => false
  | .int lo hi, v => match v with
      | .num d => match Json.integral? d with
        | some m =>
          (match lo with | some l => decide (l ≤ m) | none => true) &&
          (match hi with | some h => decide (m ≤ h) | none => true)
        | none => false
      | _ => false
  | .arr item, v => match v with
      | .arr xs => xs.all (fun x => accepts r item x)
      | _ => false
  | .obj fs ex, v => match v with
      | .obj _ => (Parse.firstRepeated (keysOf v)).isNone &&
          fieldsAccept r fs v && (!ex.refuses r || (keysOf v).all fs.declares)
      | _ => false
  | .oneOf as, v => altsAccept r as v
def fieldsAccept (r : Reader) : Fields → JsonValue → Bool
  | .nil, _ => true
  | .cons n req s rest, v =>
      (!req || (field? v n).isSome) &&
      (match field? v n with | some x => accepts r s x | none => true) &&
      fieldsAccept r rest v
def altsAccept (r : Reader) : Alts → JsonValue → Bool
  | .nil, _ => false
  | .cons s rest, v => accepts r s v || altsAccept r rest v
end

end ApiCompat
