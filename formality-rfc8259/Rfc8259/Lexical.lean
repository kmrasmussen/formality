-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section

/-!
# RFC 8259 — the lexical layer: bytes, tokens, and their printers

The leaves every JSON value parser in this package is built from, and nothing
that names a value type: byte classes (§2, §6, §7), whitespace, strings,
numbers, the nesting limit, and the two token printers (`printString`,
`printNumber`). **No `Lean*` module is imported here, at any phase** — so a
module that needs only these, or only `JsonValue` (`Rfc8259/Value.lean`), puts
no `lean_initialize()` into an executable's start-up: Lean's compiler emits
`lean_initialize()` (which links libLean) only when some module in the
run-time closure imports a `Lean*` module, and
`lean_initialize_runtime_module()` otherwise.

Split out of `Rfc8259.lean` on 2026-11-11, unchanged line for line
except that a number's value is `Decimal`, this package's own exact decimal,
instead of `Lean.JsonNumber`. The parsers built on these leaves:

| value | module | Lean-free |
|---|---|---|
| `JsonValue` — the stack's value | `Rfc8259/Value.lean` | yes |
| `ListJson` — the value as written (spellings, repeats) | `Rfc8259/ListJson.lean` | yes |
| `Lean.Json` — the transitional view | `Rfc8259/LeanBridge.lean` | no, by design |

The module docstring of `Rfc8259.lean` keeps the history: why a
total parser exists beside `Lean.Json`'s, the depth bound, and the
`rao107/rfc4648` architecture.
-/

namespace Rfc8259
open Parse

open Parse.Parser  -- scoped `>>==`, `*>>`, `<<*`, `<$$>`

/-! ## Numbers as values: `Decimal`

A JSON number's value, **exact base 10**: `mantissa * 10^(-exponent)`. The same
representation as `Lean.JsonNumber` (so every proof about `number` and
`printNumber` carried over by renaming), owned here so that the value type
needs no `Lean*` import. **There is no `Float` anywhere in a value**: a lossy
conversion to `Float` is a codec's business and must say so in its name.

`1.0` and `1.00` are different `Decimal`s (`⟨10,1⟩`, `⟨100,2⟩`) denoting one
rational. That is deliberate: the parser records exactly the digits it read
(scaled), and normalising would make `printNumber ∘ number` lose the scale. -/
structure Decimal where
  /-- The digits, signed: `-1.25` has mantissa `-125`. -/
  mantissa : Int
  /-- The number of digits after the decimal point: `-1.25` has exponent `2`. -/
  exponent : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Decimal

/-- An integer, exactly: exponent `0`.
`@[expose]`d: an alias — the constructor at exponent `0` is its whole meaning. -/
@[inline, expose] def ofInt (i : Int) : Decimal := ⟨i, 0⟩

/-- A natural number, exactly: exponent `0`.
`@[expose]`d: an alias — the constructor at exponent `0` is its whole meaning. -/
@[inline, expose] def ofNat (n : Nat) : Decimal := ⟨n, 0⟩

instance {n : Nat} : OfNat Decimal n := ⟨ofNat n⟩

/-- The nearest `Float`, exactly as `Lean.JsonNumber.toFloat` computes it
(sign times `Float.ofScientific |mantissa| true exponent`), so a reader moving
off `Lean.Json` keeps its numeric behaviour. Not a round-trip: `Float` is
inexact, so no theorem relates it to the value; an exact reader uses
`mantissa`/`exponent`.
TheoDD-comment-required: not provable — `Float.ofScientific` is an opaque
runtime primitive (IEEE rounding), so nothing about its result is statable in
the kernel. Covered by `HarnessTest`'s argument checks over the same inputs. -/
def toFloat (d : Decimal) : Float :=
  (if d.mantissa ≥ 0 then 1.0 else -1.0) * OfScientific.ofScientific d.mantissa.natAbs true d.exponent

end Decimal

/-! ## Byte classes (RFC 8259 §2, §6, §7) -/

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )` (§2).

Note what is *absent*: no form feed, no vertical tab, no Unicode space. JSON's
whitespace set is exactly four bytes, and accepting a fifth is a common
divergence.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

/-- `DIGIT = %x30-39` (§6).
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- `%x31-39` — a nonzero leading digit (§6). JSON forbids leading zeros:
`01` is not a number, and neither is `-01`.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isDigit1to9 (b : UInt8) : Bool := 0x31 ≤ b && b ≤ 0x39

/-- Value of an ASCII digit byte. Only meaningful when `isDigit b`.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def digitVal (b : UInt8) : Nat := (b - 0x30).toNat

/-- `HEXDIG = DIGIT / "A"-"F" / "a"-"f"` (§7, for `\uXXXX`).
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

/-- Value of a hex digit byte. Only meaningful when `isHexDigit b`.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def hexVal (b : UInt8) : Nat :=
  if isDigit b then (b - 0x30).toNat
  else if 0x41 ≤ b && b ≤ 0x46 then (b - 0x41).toNat + 10
  else (b - 0x61).toNat + 10

/-- The bytes an unescaped string character may take (§7):

> `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`

i.e. anything except `"` (0x22), `\` (0x5C), and the C0 control characters
below 0x20. **A raw control character in a string is a parse error, not a
character** — the single most commonly violated MUST in JSON parsers.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isUnescaped (b : UInt8) : Bool :=
  b ≥ 0x20 && b != 0x22 && b != 0x5C

/-! ## Whitespace -/

/-- `*ws` — zero or more whitespace bytes. Non-consuming by type, which is
correct: `ws` may legitimately match nothing. -/
@[inline] def ws : Parser false Unit :=
  Parser.skipMany (Parser.satisfy isWs "whitespace")

/-! ## Strings (§7)

The security-relevant corner of JSON. Three MUSTs live here, and all three are
routinely violated:

* **raw control characters are rejected** — `unescaped` starts at `%x20`, so a
  literal newline or NUL inside a string is a parse error, not a character;
* **`\uXXXX` is UTF-16**, so a code point above the BMP arrives as a *surrogate
  pair* that must be recombined;
* **lone surrogates are not characters.** `\uD800` unpaired has no Unicode
  scalar value. Lean's `Char` is a scalar value by construction, so admitting
  one is not merely wrong — it is unrepresentable.

The last point is where the type system does real work: `Char.ofNat` on a
surrogate silently yields `'�'` in Lean, so a parser that reaches for it
loses the error. This one rejects instead.
-/

/-- The two-character escapes of §7, mapping the byte after `\` to the
character it denotes. `none` for any other byte — note that `\'` and `\a` are
*not* JSON escapes however familiar they look from C.
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def simpleEscape (b : UInt8) : Option Char :=
  if b == 0x22 then some '"'        -- \"
  else if b == 0x5C then some '\\'  -- \\
  else if b == 0x2F then some '/'   -- \/
  else if b == 0x62 then some (Char.ofNat 0x08)  -- \b backspace
  else if b == 0x66 then some (Char.ofNat 0x0C)  -- \f form feed
  else if b == 0x6E then some '\n'  -- \n
  else if b == 0x72 then some '\r'  -- \r
  else if b == 0x74 then some '\t'  -- \t
  else none

/-- Is this code unit a UTF-16 high (leading) surrogate?
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isHighSurrogate (n : Nat) : Bool := 0xD800 ≤ n && n ≤ 0xDBFF

/-- Is this code unit a UTF-16 low (trailing) surrogate?
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def isLowSurrogate (n : Nat) : Bool := 0xDC00 ≤ n && n ≤ 0xDFFF

/-- Recombine a UTF-16 surrogate pair into its code point (RFC 2781 §2.2).
`@[expose]`d: RFC data — this table/class IS the standard's normative
content, not an implementation of it. -/
@[inline, expose] def combineSurrogates (hi lo : Nat) : Nat :=
  0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- Exactly four hex digits, as a `Nat` in `0 .. 0xFFFF`. -/
def hex4 : Parser true Nat :=
  Parser.cast rfl <|
    Parser.satisfy isHexDigit "hex digit" >>== fun a =>
    Parser.satisfy isHexDigit "hex digit" >>== fun b =>
    Parser.satisfy isHexDigit "hex digit" >>== fun c =>
    Parser.satisfy isHexDigit "hex digit" >>== fun d =>
    Parser.pure (((hexVal a * 16 + hexVal b) * 16 + hexVal c) * 16 + hexVal d)

/-- A `\uXXXX` escape, including surrogate-pair recombination.

Rejects a lone surrogate in either direction: a high surrogate not followed by
`\uDC00-\uDFFF`, and a low surrogate appearing first. Both are well-formedness
errors in Unicode, and neither denotes a `Char`. -/
def unicodeEscape : Parser true Char :=
  -- `hex4` consumes, so the bind's index is `true || _` regardless of the
  -- branch; each branch is therefore free to be non-consuming.
  Parser.cast rfl <|
    hex4 >>== fun n =>
      (if isHighSurrogate n then
        -- MUST be followed by `\uDC00-\uDFFF` to form a scalar value.
        Parser.weaken <|
          (Parser.bytes1 "\\u".toUTF8 *>> hex4 >>== fun lo =>
            if isLowSurrogate lo then
              (Parser.pure (Char.ofNat (combineSurrogates n lo)) : Parser false Char)
            else
              Parser.fail "low surrogate (\\uDC00-\\uDFFF) after high surrogate")
      else if isLowSurrogate n then
        Parser.fail "not an unpaired low surrogate"
      else
        Parser.pure (Char.ofNat n) : Parser false Char)

/-- One character of a string body: an unescaped byte, or an escape sequence.

Unescaped bytes ≥ 0x80 are UTF-8 continuation bytes of a multi-byte sequence.
They are accumulated as raw bytes and decoded once at the end, which is both
faster and — more importantly — lets Lean's own verified UTF-8 decoder
(`String.fromUTF8?`, with explicit overlong and surrogate rejection) be the
single authority on UTF-8 validity, rather than re-deriving that judgement here. -/
def stringChar : Parser true (Array UInt8) :=
  Parser.orElse
    ((fun b => (#[b] : Array UInt8)) <$$> Parser.satisfy isUnescaped "unescaped character")
    -- The leading `\` consumes, so the branches may be non-consuming.
    (Parser.cast rfl <|
      Parser.bytes1 "\\".toUTF8 *>>
      Parser.satisfy (fun b => (simpleEscape b).isSome || b == 0x75) "escape character"
        >>== fun e =>
      (if e == 0x75 then
        Parser.weaken ((fun c => (String.singleton c).toUTF8.data) <$$> unicodeEscape)
      else
        match simpleEscape e with
        | some c => Parser.pure (String.singleton c).toUTF8.data
        | none => Parser.fail "valid escape" : Parser false (Array UInt8)))

/-- A quoted JSON string (§7). The bytes are collected and decoded as UTF-8 in
one pass at the end; invalid UTF-8 in the input is rejected there. -/
def jsonString : Parser true String :=
  Parser.cast rfl <|
    Parser.bytes1 "\"".toUTF8 *>>
    Parser.many stringChar >>== fun parts =>
    Parser.bytes1 "\"".toUTF8 *>>
    (let bytes := parts.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)
     match String.fromUTF8? (ByteArray.mk bytes) with
     | some str => Parser.pure str
     | none => Parser.fail "well-formed UTF-8 in string")

/-! ## Numbers (§6)

```
number = [ minus ] int [ frac ] [ exp ]
int    = zero / ( digit1-9 *DIGIT )
frac   = decimal-point 1*DIGIT
exp    = e [ minus / plus ] 1*DIGIT
```

Three rejections matter and are easy to get wrong:

* **no leading zeros** — `01` is not a number, because `int` is either exactly
  `0` or a nonzero digit followed by more digits;
* **no bare `.5` and no trailing `5.`** — `frac` requires `1*DIGIT` after the
  point, and the point cannot start the number;
* **no `Infinity`, `NaN`, `+1`, or hex.** JSON has no such literals, however
  many parsers accept them.

Values land in `Decimal` (the same fields as `Lean.JsonNumber`) — `mantissa : Int`, `exponent : Nat`,
meaning `mantissa * 10^(-exponent)`. That is **exact base 10**: no `Float`
appears anywhere in this parser, so none of `Float.toString`'s precision loss
(it prints six digits after the point: `1e-300` is `"0.000000"`, Lean 4.35)
can reach a parsed value.

A negative exponent (`1e5`) has no representation in that type, so it is folded
into the mantissa by multiplication — `1e5` becomes `⟨100000, 0⟩`. This is
exact, but it means a large positive exponent allocates: `1e1000000` is a
million-digit integer. That is a real resource consideration, recorded honestly
rather than hidden, and it is bounded in `parseValue` by the input length —
you must write the digits to ask for them.
-/

/-- `int` (§6): either a single `0`, or a nonzero digit followed by digits.
Returns the digit bytes. -/
def intDigits : Parser true (Array UInt8) :=
  Parser.orElse
    ((fun b => (#[b] : Array UInt8)) <$$> Parser.satisfy (· == 0x30) "'0'")
    (Parser.cast rfl <|
      Parser.satisfy isDigit1to9 "digit 1-9" >>== fun d =>
      ((fun rest => #[d] ++ ByteArray.data rest) <$$> Parser.takeWhile isDigit))

/-- Fold digit bytes into a `Nat`, most significant first. -/
def digitsToNat (ds : Array UInt8) : Nat :=
  ds.foldl (fun acc b => acc * 10 + digitVal b) 0

/-- `digitsToNat`, **saturating at `cap`**: once the running value reaches
`cap` it stops growing. So it does one step per digit, on numbers below
`10 * cap + 10`, however many digits it is given — a 134-digit exponent costs
134 small steps, not a 134-digit integer — and it agrees with `digitsToNat`
exactly where it matters (`digitsToNatSat_lt_iff`, `digitsToNatSat_eq`): it is
below `cap` iff the value is, and then it IS the value.

It replaced a digit-count guard (`ds.size > 4` before the value) that judged
the exponent's *spelling* instead of its value, refusing `1e00001` — an
exponent of 1, which RFC 8259 §6 allows (`exp = e [ minus / plus ] 1*DIGIT`
admits leading zeros). Found by the differential farm (J1). -/
def digitsToNatSat (cap : Nat) (ds : Array UInt8) : Nat :=
  ds.foldl (fun acc b => if cap ≤ acc then acc else acc * 10 + digitVal b) 0

/-- Once saturated, the saturating fold stays put. -/
theorem foldl_sat_of_le (cap : Nat) (l : List UInt8) (acc : Nat) (h : cap ≤ acc) :
    l.foldl (fun acc b => if cap ≤ acc then acc else acc * 10 + digitVal b) acc = acc := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [List.foldl_cons, h, ↓reduceIte]; exact ih

/-- The unsaturated fold never decreases. -/
theorem le_foldl_digits (l : List UInt8) (acc : Nat) :
    acc ≤ l.foldl (fun acc b => acc * 10 + digitVal b) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b t ih => exact Nat.le_trans (by omega) (ih (acc * 10 + digitVal b))

/-- Both folds, from any start: below `cap` together, and equal when below. -/
theorem foldl_sat_agrees (cap : Nat) (l : List UInt8) (acc : Nat) :
    (l.foldl (fun acc b => if cap ≤ acc then acc else acc * 10 + digitVal b) acc < cap ↔
      l.foldl (fun acc b => acc * 10 + digitVal b) acc < cap) ∧
    (l.foldl (fun acc b => acc * 10 + digitVal b) acc < cap →
      l.foldl (fun acc b => if cap ≤ acc then acc else acc * 10 + digitVal b) acc =
        l.foldl (fun acc b => acc * 10 + digitVal b) acc) := by
  induction l generalizing acc with
  | nil => exact ⟨Iff.rfl, fun _ => rfl⟩
  | cons b t ih =>
    by_cases h : cap ≤ acc
    · rw [foldl_sat_of_le cap _ acc h]
      have := le_foldl_digits (b :: t) acc
      exact ⟨⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩,
        fun h' => absurd h' (by omega)⟩
    · simp only [List.foldl_cons, h, ↓reduceIte]
      exact ih _

/-- **The saturated value is below `cap` exactly when the value is.** -/
theorem digitsToNatSat_lt_iff (cap : Nat) (ds : Array UInt8) :
    digitsToNatSat cap ds < cap ↔ digitsToNat ds < cap := by
  unfold digitsToNatSat digitsToNat
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact (foldl_sat_agrees cap ds.toList 0).1

/-- **Below `cap`, the saturated value is the value.** -/
theorem digitsToNatSat_eq {cap : Nat} {ds : Array UInt8} (h : digitsToNat ds < cap) :
    digitsToNatSat cap ds = digitsToNat ds := by
  unfold digitsToNatSat
  unfold digitsToNat at h ⊢
  rw [← Array.foldl_toList] at h ⊢
  rw [← Array.foldl_toList]
  exact (foldl_sat_agrees cap ds.toList 0).2 h

/-- The bound on an exponent's **value**: an exponent is accepted when its
magnitude is below it, however it is spelt (`1e00001` is the exponent 1).
RFC 8259 §9 explicitly permits an implementation to set limits on the
range of a number, and this is that limit.

**This bound is load-bearing, and it exists because of a real bug.** Without it,
`[123123e100000]` — thirteen bytes, from JSONTestSuite — makes the parser
evaluate `10 ^ 100000` and, for a large enough exponent, panic outright:

```
INTERNAL PANIC: Nat.pow exponent is too big
```

That is a denial of service in one short line of input, and strictly worse than
the nesting hazard this module was written to fix, because it needs no size at
all. `i_number_huge_exp.json` carries a **134-digit** exponent.

The lesson generalizes past JSON: *a parser being total is not the same as a
parser being safe.* Termination says the function returns; it says nothing
about whether it allocates a number with 10^134 digits on the way. Resource
bounds are a separate obligation from termination, and they do not come free
with a proof of the latter.
`@[expose]`d: a policy constant (RFC 8259 §9 permits limits) — its value is
the contract a caller configures against. -/
@[expose] def maxExponent : Nat := 1000

/-- A JSON number (§6), as an exact base-10 `Decimal`. -/
def number : Parser true Decimal :=
  Parser.cast rfl <|
    Parser.optional (Parser.satisfy (· == 0x2D) "'-'") >>== fun neg =>
    intDigits >>== fun intPart =>
    Parser.optional
      (Parser.cast rfl <|
        Parser.satisfy (· == 0x2E) "'.'" *>>
        Parser.takeWhile1 isDigit "digit after '.'") >>== fun frac =>
    Parser.optional
      (Parser.cast rfl <|
        Parser.satisfy (fun b => b == 0x65 || b == 0x45) "'e'" *>>
        Parser.optional (Parser.satisfy (fun b => b == 0x2B || b == 0x2D) "sign")
          >>== fun sign =>
        ((fun ds => (sign, ds)) <$$>
          Parser.takeWhile1 isDigit "digit in exponent")) >>== fun ex =>
    let fracDigits := (frac.map (·.data)).getD #[]
    -- Concatenating the fractional digits onto the integer digits and recording
    -- their count as a negative power of ten is exactly `Decimal`'s meaning.
    let allDigits := intPart ++ fracDigits
    let magnitude : Int := Int.ofNat (digitsToNat allDigits)
    let m : Int := if neg.isSome then -magnitude else magnitude
    let scale : Nat := fracDigits.size
    match ex with
    | none => Parser.pure (⟨m, scale⟩ : Decimal)
    | some (sign, ds) =>
      -- Bound the exponent's VALUE before computing anything with it: the
      -- saturating fold never builds a number past `maxExponent`, so a
      -- 134-digit exponent is 134 small steps, and leading zeros (§6 allows
      -- them) cost nothing. Not the digit count: that judged the spelling,
      -- and refused `1e00001` (J1).
      let e := digitsToNatSat maxExponent ds.data
      if e ≥ maxExponent then
        Parser.fail s!"exponent below {maxExponent}"
      else
        let negExp := match sign with | some b => b == 0x2D | none => false
        if negExp then
          Parser.pure (⟨m, scale + e⟩ : Decimal)
        else if e ≤ scale then
          Parser.pure (⟨m, scale - e⟩ : Decimal)
        else
          -- `Decimal.exponent` is a `Nat`, so a net-positive exponent must be
          -- folded into the mantissa. Exact, but allocates proportionally to
          -- `e` — which is why `maxExponent` above is not optional.
          Parser.pure (⟨m * (10 : Int) ^ (e - scale), 0⟩ : Decimal)


/-! ## Values, arrays and objects (§3, §4, §5)

### The depth bound, and why it is a `Nat` parameter

This is the part base64 gave no guidance on, because base64's grammar is flat.
JSON's is **recursive**: `value → array → value`. That recursion is not on the
cursor — an array element parser is invoked at a position the caller has not yet
advanced past — so `Cursor.remaining` is not available as a measure here.

The measure is instead an explicit `depth : Nat` that **strictly decreases**
on every descent into an array or object. So:

* `parseValue` is an ordinary `def`. No `partial`, and no measure that mentions
  the input: each function of the `mutual` group below declares a
  `termination_by` that is a function of `depth` alone, and its equations are
  available to state theorems about.
* The depth bound is not a runtime check that could be forgotten or disabled.
  It is the recursion's termination argument. **You cannot construct a call
  that exceeds it**, because the parameter that bounds it is the same parameter
  that makes the definition well-founded.

What this buys, measured: `Lean.Json` aborts the *process* at
~8,000,000 nesting levels (SIGABRT, uncatchable). Here, exceeding `depth`
returns a `Parse.Error` like any other rejection.
-/

/-- The default nesting limit. Chosen to sit far above anything a legitimate
document uses and far below anything that threatens the stack: RFC 8259 §9
explicitly permits an implementation to set limits, and names nesting depth as
the example. For reference, `serde_json` defaults to 128, Python's `json` to
1000, and Go's `encoding/json` to 10000.
`@[expose]`d: a policy constant (RFC 8259 §9 permits limits) — its value is
the contract a caller configures against. -/
@[expose] def defaultMaxDepth : Nat := 512

/-! ## Printing tokens (§7)

The value printers (`JsonValue.print?` in `Rfc8259/Value.lean`, the `Lean.Json`
one in `Rfc8259/LeanBridge.lean`) differ only in how they walk containers;
the tokens they emit are these two functions, so a string or a number prints
the same whichever value type holds it.

### Escaping

The rule is deliberately conservative: escape what §7 requires (`"`, `\`, and
everything below 0x20), and nothing else. In particular `/` is **not** escaped
— it is legal unescaped, and escaping it is a habit from HTML embedding, not a
JSON requirement. Non-ASCII characters are emitted as literal UTF-8 rather than
`\uXXXX`, which is both shorter and what every mainstream serializer does.

The five short escapes (`\b \f \n \r \t`) are used where they apply; every
other control character becomes `\u00XX`. That choice matters for round-trip:
the parser accepts both forms, so printing must pick one, and picking the
shorter one consistently is what makes printing a *function* of the value. -/

/-- Two lowercase hex digits of a byte below 0x100.
Hidden: a procedure, specified by `hex2_toList` (`Rfc8259/Generator.lean`). -/
def hex2 (n : Nat) : String :=
  let tbl := "0123456789abcdef".toList
  let d (k : Nat) : Char := tbl.getD k '0'
  String.ofList [d (n / 16), d (n % 16)]

/-- Escape one character per §7.
Hidden: a procedure, specified by `escapeChar_escaped_iff` and
`scalarChar_escapeChar` (`Rfc8259/Generator.lean`) and read back by
`parse_printString`. -/
def escapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c.toNat == 0x08 then "\\b"
  else if c.toNat == 0x0C then "\\f"
  else if c.toNat < 0x20 then "\\u00" ++ hex2 c.toNat
  else String.singleton c

/-- A JSON string literal, quotes included.
Hidden: a procedure, specified by `printString_toList`,
`printString_injective` (`Rfc8259/Generator.lean`) and the round trip
`parse_printString` (`Rfc8259/ScalarRT.lean`). -/
def printString (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- Render a `Decimal` in a form this module's parser accepts.

`Decimal` means `mantissa * 10^(-exponent)`, so an exponent of zero is just
the integer, and otherwise the decimal point is inserted by hand — deliberately
avoiding `Float` entirely, since `Float.toString` loses precision (it prints
six digits after the point: `1e-300` is `"0.000000"`, Lean 4.35).
Specified by `printNumber_within` (`Rfc8259/Generator.lean`), its round trip
(`Rfc8259/NumberRT.lean`) and, for an integer, `printNumber_exp_zero` (below).
A procedure. -/
def printNumber (n : Decimal) : String :=
  if n.exponent == 0 then toString n.mantissa
  else
    let neg := n.mantissa < 0
    let digits := toString n.mantissa.natAbs
    let e := n.exponent
    -- Left-pad so there is at least one digit before the point.
    let digits := if digits.length ≤ e then
        String.ofList (List.replicate (e + 1 - digits.length) '0') ++ digits
      else digits
    let cut := digits.length - e
    let intPart := digits.take cut
    let fracPart := digits.drop cut
    (if neg then "-" else "") ++ intPart ++ "." ++ fracPart

/-- **An integer prints as itself**: a number at exponent 0 is its mantissa's
decimal text (`Int`'s `toString`: a `-` for a negative, no leading zeros). -/
theorem printNumber_exp_zero (m : Int) : printNumber ⟨m, 0⟩ = toString m := by
  simp [printNumber]

end Rfc8259
