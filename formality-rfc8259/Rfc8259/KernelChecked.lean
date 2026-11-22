-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Theory

/-!
# RFC 8259, evaluated by the kernel — on the parser that runs

Every theorem here is a fact about `Rfc8259`'s **real** functions —
`literal`, `jsonString`, `number`, `parse`, `print?`/`printD` — checked by the
kernel's evaluator (`decide +kernel`): no `native_decide`, no compiler trust,
and no lookalike parser standing in for the one servers run.

## What this replaced

These theorems used to be stated on **stand-ins**. `Literals.lean` rebuilt the
JSON parser as fuel-indexed structural variants (`literalK`, `jsonStringK`,
`numberK`, `valueK`, …, on `Parse.Kernel`'s `bytesAuxS`/`manyAuxS`/…), because
the real parser was believed not to reduce in the kernel. Only one branch of
one variant (`litOne_eq`) was ever bridged back to the real code; nothing
proved `valueK = parseValue`, and `valueK` was not even the same grammar — its
inlined element loop took an optional comma after *every* element, so it
accepted `[1,]`, `[1 2]` and `{"a":1,}` (each checked by `decide +kernel`
before deletion), which `parse` rejects (`trailing_comma_array_rejected`
below). The decide facts were true of a parser nobody ran. The stand-ins and
`Parse.Kernel` are deleted; the facts are restated here on the real code
(an audit of theorems stated about stand-ins rather than the code that
runs).

## Why the real parser reduces

Two facts about Lean 4.35, measured on this tree:

1. **A well-founded definition whose measure is a `Nat` reduces in the kernel
   on closed terms.** Lean compiles it through `WellFounded.Nat.fix`, which
   unrolls on fuel `measure x + 1` rather than on an `Acc` proof — the
   reducing fixpoint is the documented point of that combinator
   (`Init/WF.lean`). `Parse.Core`'s `bytesAux` (`lit.size - i`), `manyAux`,
   `skipManyAux` and `takeWhileAux` (`c.remaining`) are all of that kind, so
   they reduce. `Parse.Kernel`'s premise that they did not was most likely
   never true — `Nat.fix` is already in v4.33.0's `Init/WF.lean` — but that
   was not re-measured on 4.33.
2. **The `mutual` group behind `parse` did not.** Unannotated, Lean gave it a
   *lexicographic* measure (`(d, 1, 0, 0, 0, 0)` for `parseArray`, …), which
   goes through `WellFounded.fix` and an `Acc` proof the kernel cannot
   reduce. `Rfc8259` now declares a `Nat` measure on each function of the
   group (`4 * d` plus a rank; the table is at the `mutual` block). That is a
   change to termination proofs only: the compiled code and the equation lemmas
   are unchanged.

Plain `decide` still fails on all of these, and correctly so: it evaluates in
the elaborator, which respects the `@[irreducible]` Lean puts on every
well-founded definition. `decide +kernel` hands the closed term straight to the
kernel, which ignores reducibility hints. Same statement, same axioms (a kernel
`Eq.refl` — no `Lean.ofReduceBool`).

## The `number` mystery, resolved

`Literals.lean` recorded that `number` would not reduce by `decide` although
each of its parts did "checked individually" — `takeWhile isDigit`,
`intDigits`, the fractional branch — and guessed at the exponent `match`. The
bisection was measuring the wrong thing. Each isolated check asked only
whether the result was `.ok`, and `takeWhile` returns
`let (b, rest) := takeWhileAux …; .ok b rest`: its constructor is `.ok`
without the loop ever running. Composition is what forces the loop — the next
parser inspects `rest`, the cursor `takeWhileAux` returns — and the elaborator
cannot unfold the irreducible `takeWhileAux`. Ask for the cursor and the
isolated part is stuck too (`(takeWhile isDigit).run …` landing at position 2
fails under `decide`, succeeds under `decide +kernel`). Under the kernel,
`number` reduces including exponents (`number_exp_*` below).

## Why a plain file

`decide +kernel` unfolds the bodies of `Parse.Core` and `Rfc8259`, which
a `module` importing them may not do, so — like `ObjectPlain` and the other
`*Plain` files — this file is plain and imported by `Rfc8259.All`, the audit root.
-/

open Lean (Json JsonNumber)
open Parse Parse.Parser

namespace Rfc8259
open Parse

/-- Structural equality on `Json`, fuelled. Needed because `Json` has no
`DecidableEq` — `Std.TreeMap.Raw` has none — so a round trip is stated as
"parses back to something equal" rather than "equal". Objects are compared as
key–value lists, pairwise, in map order. -/
def eqJ' : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .num a, .num b => a == b
  | _ + 1, .str a, .str b => a == b
  | d + 1, .arr a, .arr b =>
      a.size == b.size && (List.zip a.toList b.toList).all (fun p => eqJ' d p.1 p.2)
  | d + 1, .obj a, .obj b =>
      let la := a.toList; let lb := b.toList
      la.length == lb.length &&
      (List.zip la lb).all (fun p => p.1.1 == p.2.1 && eqJ' d p.1.2 p.2.2)
  | _ + 1, _, _ => false

/-! ## Literals (§3) — `literal`

`parseComplete` also requires the parser to consume the whole input, so each
statement says `literal` reads *exactly* these bytes. -/

/-- `null` parses to `Json.null`. -/
theorem roundTrip_null :
    (literal.parseComplete (ByteArray.mk #[110,117,108,108])).toOption.map
      (eqJ' 1 · Json.null) = some true := by decide +kernel

/-- `true` parses to `Json.bool true`. -/
theorem roundTrip_true :
    (literal.parseComplete (ByteArray.mk #[116,114,117,101])).toOption.map
      (eqJ' 1 · (Json.bool true)) = some true := by decide +kernel

/-- `false` parses to `Json.bool false`. -/
theorem roundTrip_false :
    (literal.parseComplete (ByteArray.mk #[102,97,108,115,101])).toOption.map
      (eqJ' 1 · (Json.bool false)) = some true := by decide +kernel

/-! ### Round trip, composed

These take the **printer's own output**, so nothing is transcribed: `printD`
produces the bytes, `literal` consumes them. A hand-written `#[110,117,108,108]`
asserts what the author believes `printD Json.null` emits;
`(printD Json.null).toUTF8` *is* what it emits. -/

theorem roundTrip_null_true :
    (literal.parseComplete (printD Json.null).toUTF8).toOption.map
      (eqJ' 1 · Json.null) = some true := by decide +kernel

theorem roundTrip_true_true :
    (literal.parseComplete (printD (Json.bool true)).toUTF8).toOption.map
      (eqJ' 1 · (Json.bool true)) = some true := by decide +kernel

theorem roundTrip_false_true :
    (literal.parseComplete (printD (Json.bool false)).toUTF8).toOption.map
      (eqJ' 1 · (Json.bool false)) = some true := by decide +kernel

/-! ## Strings (§7) — `jsonString` -/

theorem roundTrip_str_simple :
    (jsonString.parseComplete (printString "a").toUTF8).toOption = some "a" := by
  decide +kernel

theorem roundTrip_str_empty :
    (jsonString.parseComplete (printString "").toUTF8).toOption = some "" := by
  decide +kernel

theorem roundTrip_str_multi :
    (jsonString.parseComplete (printString "abc").toUTF8).toOption = some "abc" := by
  decide +kernel

/-- The escapes §7 requires. Each is a case where the printer emits two bytes
where the value had one, so a round trip that ignored escaping would fail. -/
theorem roundTrip_str_quote :
    (jsonString.parseComplete (printString "\"").toUTF8).toOption = some "\"" := by
  decide +kernel

theorem roundTrip_str_backslash :
    (jsonString.parseComplete (printString "\\").toUTF8).toOption = some "\\" := by
  decide +kernel

theorem roundTrip_str_newline :
    (jsonString.parseComplete (printString "\n").toUTF8).toOption = some "\n" := by
  decide +kernel

theorem roundTrip_str_tab :
    (jsonString.parseComplete (printString "\t").toUTF8).toOption = some "\t" := by
  decide +kernel

/-! ## Numbers (§6) — `number`

`printNumber` renders the decimal directly and never emits an exponent, so the
round trips exercise the integer and fractional paths; the exponent path is
covered by the vectors further down, which the stand-in `numberK` (it omitted
exponents) could not state. -/

theorem roundTrip_num_zero :
    (number.parseComplete (printNumber ⟨0, 0⟩).toUTF8).toOption = some ⟨0, 0⟩ := by
  decide +kernel

theorem roundTrip_num_int :
    (number.parseComplete (printNumber ⟨123, 0⟩).toUTF8).toOption = some ⟨123, 0⟩ := by
  decide +kernel

theorem roundTrip_num_neg :
    (number.parseComplete (printNumber ⟨-5, 0⟩).toUTF8).toOption = some ⟨-5, 0⟩ := by
  decide +kernel

theorem roundTrip_num_frac :
    (number.parseComplete (printNumber ⟨15, 1⟩).toUTF8).toOption = some ⟨15, 1⟩ := by
  decide +kernel

/-- The precision case. `printNumber ⟨1, 3⟩` is `"0.001"`, and no `Float`
appears anywhere in that path — Lean's `Float.toString` prints six digits after
the point (`1e-300` is `"0.000000"`, Lean 4.35), so a Float-mediated printer
would lose this value entirely. -/
theorem roundTrip_num_small :
    (number.parseComplete (printNumber ⟨1, 3⟩).toUTF8).toOption = some ⟨1, 3⟩ := by
  decide +kernel

/-! ## Values — `parse` and `print?`/`printD`

The whole entry point: leading and trailing whitespace, the `mutual` value
grammar, end of input, at the default depth. -/

/-- The round-trip law at one value, as a decidable predicate: print at depth
`d`, parse the result at depth `d`, compare. The shape an induction over the
grammar would need. -/
def roundTripsAt (d : Nat) (j : Json) : Bool :=
  match print? d j with
  | none => false
  | some s => match parse s d with
    | .ok j' => eqJ' d j' j
    | .error _ => false

theorem roundTrip_arr_empty :
    (parse (printD (Json.arr #[]))).toOption.map (eqJ' 3 · (Json.arr #[]))
      = some true := by decide +kernel

theorem roundTrip_arr_literals :
    (let j := Json.arr #[Json.null, Json.bool true]
     (parse (printD j)).toOption.map (eqJ' 3 · j)) = some true := by decide +kernel

theorem roundTrip_arr_nested :
    (let j := Json.arr #[Json.arr #[Json.null]]
     (parse (printD j)).toOption.map (eqJ' 4 · j)) = some true := by decide +kernel

theorem roundTrip_arr_mixed :
    (let j := Json.arr #[Json.num ⟨1, 0⟩, Json.str "a", Json.bool false]
     (parse (printD j)).toOption.map (eqJ' 3 · j)) = some true := by decide +kernel

/-! ### Objects

Compared with `eqJ'` key–value list by list, because `Json` has no
`DecidableEq` and a round-trip law needs to say what "the same value" means.
With these, every `Json` constructor round-trips through `printD` and `parse`. -/

theorem roundTrip_obj_empty :
    (parse (printD (Json.obj ∅))).toOption.map (eqJ' 3 · (Json.obj ∅))
      = some true := by decide +kernel

theorem roundTrip_obj_one :
    (let j := Json.obj (Std.TreeMap.Raw.ofList [("a", Json.null)])
     (parse (printD j)).toOption.map (eqJ' 3 · j)) = some true := by decide +kernel

theorem roundTrip_obj_two :
    (let j := Json.obj (Std.TreeMap.Raw.ofList [("a", Json.bool true), ("b", Json.num ⟨2,0⟩)])
     (parse (printD j)).toOption.map (eqJ' 3 · j)) = some true := by decide +kernel

theorem roundTrip_obj_nested :
    (let j := Json.obj (Std.TreeMap.Raw.ofList
       [("outer", Json.obj (Std.TreeMap.Raw.ofList [("inner", Json.str "v")]))])
     (parse (printD j)).toOption.map (eqJ' 4 · j)) = some true := by decide +kernel

/-- **Every scalar round-trips.** Quantified over the value, not a list of
values, at depth 1: a scalar has no sub-values, so there is nothing to recurse
on and evaluation settles each case once the constructor is fixed. `null` and
`bool` are the only constructors with finitely many inhabitants; `num`, `str`,
`arr` and `obj` range over infinite domains, and their theorems above fix a
representative (the general laws are `StringRT`'s, `Array`'s and `Object`'s). -/
theorem roundTrips_scalars (b : Bool) :
    roundTripsAt 1 Json.null = true ∧
    roundTripsAt 1 (Json.bool b) = true := by
  refine ⟨by decide +kernel, ?_⟩
  cases b <;> decide +kernel

/-! ## Conformance vectors

The RFC's own examples plus the rejections that matter most. These were
`#guard`s in `Rfc8259/Theory.lean` — compiled and run, so evidence rather than
proof. Each is now a theorem about `parse` itself. -/

-- §13 examples, accepted.
theorem empty_object_accepted : (parse "{}").isOk = true := by decide +kernel
theorem empty_array_accepted : (parse "[]").isOk = true := by decide +kernel
theorem nested_accepted : (parse "{\"a\":[1,2,3],\"b\":null}").isOk = true := by decide +kernel
/-- A surrogate pair, recombined to U+1F600. -/
theorem surrogate_pair_accepted : (parse "\"\\uD83D\\uDE00\"").isOk = true := by decide +kernel

-- Numbers: leading zeros, bare fractions and non-JSON literals are rejected.
theorem leading_zero_rejected : (parse "01").isOk = false := by decide +kernel
theorem neg_leading_zero_rejected : (parse "-01").isOk = false := by decide +kernel
theorem bare_fraction_rejected : (parse ".5").isOk = false := by decide +kernel
theorem trailing_point_rejected : (parse "5.").isOk = false := by decide +kernel
theorem plus_sign_rejected : (parse "+1").isOk = false := by decide +kernel
theorem nan_rejected : (parse "NaN").isOk = false := by decide +kernel
theorem infinity_rejected : (parse "Infinity").isOk = false := by decide +kernel
theorem hex_rejected : (parse "0x1F").isOk = false := by decide +kernel

-- Exponents, the path the round trips cannot reach: folded exactly into
-- `JsonNumber`, a positive one into the mantissa, a negative one into the scale.
theorem number_exp_pos :
    (number.parseComplete "1.5e3".toUTF8).toOption = some ⟨1500, 0⟩ := by decide +kernel
theorem number_exp_neg :
    (number.parseComplete "-25E-1".toUTF8).toOption = some ⟨-25, 1⟩ := by decide +kernel

-- Strings: raw control characters and lone surrogates are rejected.
theorem lone_high_surrogate_rejected : (parse "\"\\uD800\"").isOk = false := by decide +kernel
theorem lone_low_surrogate_rejected : (parse "\"\\uDC00\"").isOk = false := by decide +kernel
theorem raw_control_rejected : (parse "\"a\u0001b\"").isOk = false := by decide +kernel

-- Structure: trailing commas, and a trailing second document.
theorem trailing_comma_array_rejected : (parse "[1,]").isOk = false := by decide +kernel
theorem trailing_comma_object_rejected : (parse "{\"a\":1,}").isOk = false := by decide +kernel
theorem second_document_rejected : (parse "{\"a\":1} {\"b\":2}").isOk = false := by
  decide +kernel

-- The depth bound is exact and is a rejection, not a crash.
theorem depth_bound_exact : (parse "[[[[[]]]]]" 5).isOk = true := by decide +kernel
theorem depth_bound_exceeded : (parse "[[[[[]]]]]" 4).isOk = false := by decide +kernel

/-- The exponent bound: the JSONTestSuite input that used to panic
(`maxExponent`). -/
theorem huge_exponent_rejected : (parse "[123123e100000]").isOk = false := by decide +kernel

/-- The bound is on the exponent's value, not its spelling (J1,
found by the differential farm): RFC 8259 §6 lets an exponent have leading
zeros, so `1e00001` is the exponent 1 — the farm's minimised repros. -/
theorem leading_zero_exponent :
    (number.parseComplete "1e00001".toUTF8).toOption = some ⟨10, 0⟩ := by decide +kernel
theorem leading_zero_exponent_negative :
    (number.parseComplete "1E-00999".toUTF8).toOption = some ⟨1, 999⟩ := by decide +kernel
theorem leading_zero_exponent_accepted : (parse "1E+00999").isOk = true := by decide +kernel
/-- …and zeros do not smuggle a value past the bound. -/
theorem leading_zero_exponent_bound : (parse "1e0000000000000000001000").isOk = false := by
  decide +kernel

/-! ## Extensions RFC 8259 §9 allows (MAY) and this parser declines

Each is a commonly accepted non-JSON form; each is refused. The universal
statements behind the declined options are `literal_sound` (literal names are
read only in lowercase, §3) and `parse_bom_rejected` (§8.1), in
`Rfc8259/Complete.lean`. -/

theorem uppercase_true_rejected : (parse "True").isOk = false := by decide +kernel
theorem uppercase_null_rejected : (parse "NULL").isOk = false := by decide +kernel
theorem single_quotes_rejected : (parse "'a'").isOk = false := by decide +kernel
theorem unquoted_name_rejected : (parse "{a:1}").isOk = false := by decide +kernel
theorem comment_rejected : (parse "/*c*/1").isOk = false := by decide +kernel
theorem missing_comma_rejected : (parse "[1 2]").isOk = false := by decide +kernel
theorem bom_rejected : (parse "\uFEFF{}").isOk = false := by decide +kernel
theorem form_feed_ws_rejected : (parse "\u000C1").isOk = false := by decide +kernel

end Rfc8259
