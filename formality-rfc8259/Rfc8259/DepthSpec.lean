-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Depth
import KernelDecide
import Spec

/-!
# The depth bound as a policy, with a parser it rejects

`parse_depth_le` (`Rfc8259/Depth.lean`) is a fact about `parse`. Stated as a
property of *parsers* — every value returned is at most as deep as the budget
the caller passed — it has a plausible wrong implementation, and this file
exhibits it.

**The counter: an array in a member's value costs no level.** `Slip` is
`JsonValue`'s mutual group with one change: `member d` reads its value through
`parseArray d` first, falling back to `parseValue d` — the shape of a "fast
path for the common `"key": [...]` member" written by someone who forgot that
`parseArray d` is the rule `parseValue (d + 1)` delegates to, so it already
assumes the level was paid. Everything else is unchanged; on every document
without an array directly in a member it agrees with `parse`, which is every
document a hand-written test of objects-in-objects or arrays-in-arrays tries.
At budget `d` it accepts documents up to about `2·d` deep — so a consumer
that recurses over the result with a stack sized for `defaultMaxDepth` levels
gets twice that.

A plain file (not a `module`), as `ValueGrammar.lean` is: the rejection is
evaluated by the kernel (`kernel_decide`), which needs bodies a module does not
export.
-/

namespace Rfc8259
open Parse
namespace JsonValue

open Parse Parse.Parser

namespace Slip

mutual

/-- `parseValue`, unchanged but for calling the slipped object rule. The
measures are spaced by 8 because the slipped `member d` calls `parseArray d`,
which the real group orders after it. -/
def parseValue : Nat → Parser false JsonValue
  | 0 => Parser.fail "nesting depth within the configured limit"
  | d + 1 =>
      Parser.label
        (Parser.orElse (Parser.weaken literal)
        (Parser.orElse (Parser.weaken ((fun s => JsonValue.str s) <$$> jsonString))
        (Parser.orElse (Parser.weaken ((fun n => JsonValue.num n) <$$> number))
        (Parser.orElse (parseArray d) (parseObject d)))))
        "a JSON value"
  termination_by d => 8 * d

def arrayTail : Nat → Parser true JsonValue
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> parseValue d
  termination_by d => 8 * d + 1

def parseArray : Nat → Parser false JsonValue
  | d =>
      Parser.weaken <|
        Parser.bytes1 "[".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
            Parser.pure (JsonValue.arr []))
          (parseValue d >>== fun first =>
           ws *>> Parser.many (arrayTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
           Parser.pure (JsonValue.arr (first :: rest.toList)))
  termination_by d => 8 * d + 2

/-- **The slip**: a member's value tries `parseArray d` — one level more than
the member's budget allows — before `parseValue d`. -/
def member : Nat → Parser true (String × JsonValue)
  | d =>
      Parser.cast rfl <|
        jsonString >>== fun k =>
        ws *>> Parser.bytes1 ":".toUTF8 *>> ws *>>
        Parser.orElse (parseArray d) (parseValue d) >>== fun v =>
        Parser.pure (k, v)
  termination_by d => 8 * d + 3

def memberTail : Nat → Parser true (String × JsonValue)
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> member d
  termination_by d => 8 * d + 4

def parseObject : Nat → Parser false JsonValue
  | d =>
      Parser.weaken <|
        Parser.bytes1 "{".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
            Parser.pure (JsonValue.obj []))
          (member d >>== fun first =>
           ws *>> Parser.many (memberTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
           Parser.pure (JsonValue.obj (first :: rest.toList)))
  termination_by d => 8 * d + 5

end

/-- The slipped parser's entry point, `parse`'s shape. -/
def parse (s : String) (maxDepth : Nat := defaultMaxDepth) : Except Parse.Error JsonValue :=
  Parser.parseCompleteStr (ws *>> parseValue maxDepth <<* ws) s

end Slip

/-- `{"a":[1]}`: an array in a member, three levels deep. -/
def arrayInMember : String := "{\"a\":[1]}"

/-- What both parsers would read it as. -/
def arrayInMemberValue : JsonValue := .obj [("a", .arr [.num ⟨1, 0⟩])]

/-- The value is three levels deep. -/
theorem arrayInMember_depth : depth arrayInMemberValue = 3 := by decide

/-- **The real parser refuses it at budget 2** — one level short. -/
theorem parse_arrayInMember_refused : (parse arrayInMember 2).toOption = none := by
  kernel_decide

/-- …and reads it at budget 3, the boundary. -/
theorem parse_arrayInMember_read :
    (parse arrayInMember 3).toOption = some arrayInMemberValue := by
  kernel_decide

/-- **The slipped parser reads it at budget 2.** -/
theorem slip_arrayInMember_read :
    (Slip.parse arrayInMember 2).toOption = some arrayInMemberValue := by
  kernel_decide

/-- **The depth policy** (FP-rgaey7e4): whatever a parser returns at budget
`d` is at most `d` deep — the property every recursive reader of untrusted
JSON in the stack relies on. The implementation is `parse` (and so the fast
parser that runs, `Fast.parse_depth_le`); the counter is `Slip.parse`, which
does not charge for an array in a member's value: it reads `{"a":[1]}`,
depth 3, at budget 2. -/
def depthSpec : Formality.Spec (String → Nat → Except Parse.Error JsonValue) where
  prop p := ∀ s d v, p s d = .ok v → depth v ≤ d
  impl := fun s d => parse s d
  satisfies := fun _ _ _ h => parse_depth_le h
  counter := fun s d => Slip.parse s d
  rejects := by
    intro h
    have hk := slip_arrayInMember_read
    cases hp : Slip.parse arrayInMember 2 with
    | error e => rw [hp] at hk; cases hk
    | ok v =>
      rw [hp] at hk
      cases hk
      have := h arrayInMember 2 arrayInMemberValue hp
      rw [arrayInMember_depth] at this
      omega

/-! ## Kernel-checked boundaries, on both container kinds -/

/-- `[[1]]` is depth 3: read at 3, refused at 2. -/
theorem nestedArray_boundary :
    (parse "[[1]]" 3).toOption = some (.arr [.arr [.num ⟨1, 0⟩]]) ∧
    (parse "[[1]]" 2).toOption = none := by
  kernel_decide

/-- `{"a":{"b":1}}` is depth 3: read at 3, refused at 2. -/
theorem nestedObject_boundary :
    (parse "{\"a\":{\"b\":1}}" 3).toOption = some (.obj [("a", .obj [("b", .num ⟨1, 0⟩)])]) ∧
    (parse "{\"a\":{\"b\":1}}" 2).toOption = none := by
  kernel_decide

/-- A scalar is depth 1: read at 1, refused at 0 — the convention, at its edge. -/
theorem scalar_boundary :
    (parse "true" 1).toOption = some (.bool true) ∧ (parse "true" 0).toOption = none := by
  kernel_decide

end JsonValue
end Rfc8259
