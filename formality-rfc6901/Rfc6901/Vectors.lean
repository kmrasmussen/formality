-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc6901

/-!
# RFC 6901's examples, evaluated by the kernel

§5's example document, and every row of §5's table (JSON strings) and §6's
(URI fragment identifiers), read and evaluated by the real `Pointer.parse`,
`Pointer.ofFragment` and `Pointer.eval`; the fragments we *write* for the same
pointers, byte for byte; §4's `~01`; and the refusals §3 and §4 call error
conditions. `decide +kernel`: no `native_decide`, no compiler trust.

A plain file (not a `module`), as `Rfc8259/KernelChecked.lean` is: the kernel
evaluates `String` equality and `String.ofList` through core bodies a module
does not export.
-/

namespace Rfc6901.Vectors
open Parse

open Rfc8259 (JsonValue)

/-- §5's example document. -/
def doc : JsonValue :=
  .obj [("foo", .arr [.str "bar", .str "baz"]), ("", .num ⟨0, 0⟩), ("a/b", .num ⟨1, 0⟩),
    ("c%d", .num ⟨2, 0⟩), ("e^f", .num ⟨3, 0⟩), ("g|h", .num ⟨4, 0⟩), ("i\\j", .num ⟨5, 0⟩),
    ("k\"l", .num ⟨6, 0⟩), (" ", .num ⟨7, 0⟩), ("m~n", .num ⟨8, 0⟩)]

/-- An evaluation's outcome, as a sum (which has decidable equality). -/
def outcome : Except EvalError JsonValue → EvalError ⊕ JsonValue
  | .ok v => .inr v
  | .error e => .inl e

/-- Parse `s` and evaluate it against `v`. -/
def at? (v : JsonValue) (s : String) : Option (EvalError ⊕ JsonValue) :=
  (Pointer.parse s).map fun p => outcome (p.eval v)

/-- Read the fragment `f` and evaluate it against §5's document. -/
def atFragment? (f : String) : Option (EvalError ⊕ JsonValue) :=
  (Pointer.ofFragment f).map fun p => outcome (p.eval doc)

/-! ## §5: JSON string representation -/

theorem s5_root : at? doc "" = some (.inr doc) := by decide +kernel
theorem s5_foo : at? doc "/foo" = some (.inr (.arr [.str "bar", .str "baz"])) := by decide +kernel
theorem s5_foo0 : at? doc "/foo/0" = some (.inr (.str "bar")) := by decide +kernel
theorem s5_empty : at? doc "/" = some (.inr (.num ⟨0, 0⟩)) := by decide +kernel
theorem s5_slash : at? doc "/a~1b" = some (.inr (.num ⟨1, 0⟩)) := by decide +kernel
theorem s5_percent : at? doc "/c%d" = some (.inr (.num ⟨2, 0⟩)) := by decide +kernel
theorem s5_caret : at? doc "/e^f" = some (.inr (.num ⟨3, 0⟩)) := by decide +kernel
theorem s5_bar : at? doc "/g|h" = some (.inr (.num ⟨4, 0⟩)) := by decide +kernel
theorem s5_backslash : at? doc "/i\\j" = some (.inr (.num ⟨5, 0⟩)) := by decide +kernel
theorem s5_quote : at? doc "/k\"l" = some (.inr (.num ⟨6, 0⟩)) := by decide +kernel
theorem s5_space : at? doc "/ " = some (.inr (.num ⟨7, 0⟩)) := by decide +kernel
theorem s5_tilde : at? doc "/m~0n" = some (.inr (.num ⟨8, 0⟩)) := by decide +kernel

/-! ## §6: URI fragment identifier representation -/

theorem s6_root : atFragment? "" = some (.inr doc) := by decide +kernel
theorem s6_foo : atFragment? "/foo" = some (.inr (.arr [.str "bar", .str "baz"])) := by decide +kernel
theorem s6_foo0 : atFragment? "/foo/0" = some (.inr (.str "bar")) := by decide +kernel
theorem s6_empty : atFragment? "/" = some (.inr (.num ⟨0, 0⟩)) := by decide +kernel
theorem s6_slash : atFragment? "/a~1b" = some (.inr (.num ⟨1, 0⟩)) := by decide +kernel
theorem s6_percent : atFragment? "/c%25d" = some (.inr (.num ⟨2, 0⟩)) := by decide +kernel
theorem s6_caret : atFragment? "/e%5Ef" = some (.inr (.num ⟨3, 0⟩)) := by decide +kernel
theorem s6_bar : atFragment? "/g%7Ch" = some (.inr (.num ⟨4, 0⟩)) := by decide +kernel
theorem s6_backslash : atFragment? "/i%5Cj" = some (.inr (.num ⟨5, 0⟩)) := by decide +kernel
theorem s6_quote : atFragment? "/k%22l" = some (.inr (.num ⟨6, 0⟩)) := by decide +kernel
theorem s6_space : atFragment? "/%20" = some (.inr (.num ⟨7, 0⟩)) := by decide +kernel
theorem s6_tilde : atFragment? "/m~0n" = some (.inr (.num ⟨8, 0⟩)) := by decide +kernel

/-- **What we write is §6's table**, byte for byte: each of §5's pointers, as a
fragment. -/
theorem s6_written :
    ([[], ["foo"], ["foo", "0"], [""], ["a/b"], ["c%d"], ["e^f"], ["g|h"], ["i\\j"], ["k\"l"], [" "],
      ["m~n"]].map fun ts => (Pointer.mk ts).toFragment) =
    ["", "/foo", "/foo/0", "/", "/a~1b", "/c%25d", "/e%5Ef", "/g%7Ch", "/i%5Cj", "/k%22l", "/%20",
      "/m~0n"] := by decide +kernel

/-- And §5's: the text we print for each pointer is the table's string. -/
theorem s5_written :
    ([[], ["foo"], ["foo", "0"], [""], ["a/b"], ["c%d"], ["e^f"], ["g|h"], ["i\\j"], ["k\"l"], [" "],
      ["m~n"]].map fun ts => (Pointer.mk ts).print) =
    ["", "/foo", "/foo/0", "/", "/a~1b", "/c%d", "/e^f", "/g|h", "/i\\j", "/k\"l", "/ ", "/m~0n"] := by
  decide +kernel

/-! ## §4: the order of the substitutions -/

/-- "the string '~01' correctly becomes '~1' after transformation" — not `/`,
which substituting `~0` first would give. -/
theorem unescape_tilde01 : unescape "~01" = some "~1" := by decide +kernel

/-! ## Error conditions (§3, §4, §7) -/

/-- Not §3's grammar: no leading `/`, an escape that is not `~0`/`~1`, a
trailing `~`. -/
theorem refused_syntax :
    (["foo", "/~2", "/a~", "/~", "/a~/b"].map fun s => (Pointer.parse s).isSome) =
      [false, false, false, false, false] := by decide +kernel

/-- Not a fragment (a raw space, a `#`), a malformed triplet, and octets that
are not UTF-8. -/
theorem refused_fragment :
    (["/a b", "/a#b", "/%2", "/%G0", "/%FF"].map fun f => (Pointer.ofFragment f).isSome) =
      [false, false, false, false, false] := by decide +kernel

/-- `-` after `/foo`. -/
theorem dash_past_the_end :
    at? doc "/foo/-" = some (.inl { reached := ⟨["foo"]⟩, reason := .pastTheEnd }) := by decide +kernel

theorem leading_zero :
    at? doc "/foo/01" = some (.inl { reached := ⟨["foo"]⟩, reason := .notAnIndex "01" }) := by decide +kernel

theorem out_of_range :
    at? doc "/foo/2" = some (.inl { reached := ⟨["foo"]⟩, reason := .indexOutOfRange 2 2 }) := by decide +kernel

theorem missing :
    at? doc "/nope" = some (.inl { reached := ⟨[]⟩, reason := .missingMember "nope" }) := by decide +kernel

theorem not_a_container :
    at? doc "/foo/0/x" = some (.inl { reached := ⟨["foo", "0"]⟩, reason := .notAContainer "x" }) := by
  decide +kernel

/-- §4: "If a referenced member name is not unique in an object, the member
that is referenced is undefined, and evaluation fails". -/
theorem duplicate :
    at? (.obj [("a", .null), ("a", .bool true)]) "/a" =
      some (.inl { reached := ⟨[]⟩, reason := .duplicateMember "a" }) := by decide +kernel

/-- A repeated name that is not referenced is no obstacle. -/
theorem duplicate_elsewhere :
    at? (.obj [("a", .null), ("a", .bool true), ("b", .bool false)]) "/b" = some (.inr (.bool false)) := by
  decide +kernel

/-- An index token is a member name on an object. -/
theorem index_on_object : at? (.obj [("0", .null)]) "/0" = some (.inr .null) := by decide +kernel

end Rfc6901.Vectors
