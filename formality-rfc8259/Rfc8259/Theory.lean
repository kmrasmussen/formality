-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.LeanJson
import Parse.Laws
-- Proofs here reduce core String/ByteArray bodies (rfl/decide on literals),
-- which modules do not export: make them visible to this file only.
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.String.Decode
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.LeanJson
import all Rfc8259.Lexical

public section

/-!
# RFC 8259 — what is proved

Separated from the parser so the proof surface is legible without reading the
implementation. The division is the point of the layout: `Rfc8259.lean` says
what the parser *does*; this file says what is *known* about it, and the gap
between them is stated here rather than left to be inferred.

The gap used to be wide — three theorems, none characterizing the grammar. It
has narrowed. The round-trip law is now **proved for `null`, every `bool`, every
`String` and every `Int`-valued number**, quantified over the value, against the
real `parse`. It is still only tested for numbers with a non-zero exponent and
for arrays and objects.

The proofs live in the sibling modules — `RoundTrip.lean` (the `Runs`/`RunsUpTo`
machinery), `StringRT.lean` (strings and the top-level bridge), `Number.lean`
(`RunsBefore`, for greedy parsers) and `Integer.lean` (integers at the top
level). This file keeps the index and the honest statement of where the
development stops, under "The round-trip law: what is proved, and what is not".

Two statements had to change on the way, and saying so is the point of this
file: `parse (print j) = .ok j` is **false** for objects, and
`Runs number (printNumber n).toUTF8 n` is **false** because `takeWhile` is
greedy. Both are documented where they bite.
-/

namespace Rfc8259
open Parse

open Lean (Json JsonNumber)
open Parse.Parser

/-! ## Theorems

What is actually *proved* here, as opposed to constructed or tested. This
section is deliberately modest, and the README says so: the headline
round-trip law is **not** among these yet.

### What comes for free from the type

Two of the four properties named in the README are discharged by construction
rather than by proof, and it is worth being precise about which:

* **Totality.** `parseValue` and `print?` are ordinary `def`s — no `partial`,
  no `termination_by`. The kernel accepted them by structural recursion on
  `depth`, which *is* the termination proof. There is nothing left to state.
* **No overrun.** Inherited from `Parse.Core`: `Cursor.hle` is a field, so a
  cursor past the end of its input cannot be constructed. `Theory.no_overrun`
  proves it for every parser in the library, this one included.

The theorems below are the ones that needed actual work.
-/

section Theorems

/-- The depth guard fires exactly at zero: no input is accepted at depth 0.
Trivial, but it is the base case every depth-monotonicity argument needs, and
it pins down that the bound is a real refusal rather than a default value. -/
theorem parseValue_zero (c : Cursor) :
    ∃ e, (parseValue 0).run c = .err e := by
  unfold parseValue
  exact ⟨_, Parser.run_fail _ c⟩

/-- `parse` at depth 0 rejects every input. The user-visible form of the
above: a caller who passes 0 gets a parser that accepts nothing, rather than
one that silently behaves like some default. -/
theorem parse_zero (s : String) : (parse s 0).isOk = false := by
  cases h : parse s 0 with
  | error _ => rfl
  | ok v =>
    exfalso
    rw [parse, Parser.parseCompleteStr_eq, Parser.parseComplete_eq_ok_iff] at h
    obtain ⟨_, hr, -⟩ := h
    obtain ⟨_, m, hm, -⟩ := Parser.run_bind_eq_ok_iff.mp (Parser.seqLeft_eq _ _ ▸ hr)
    obtain ⟨_, m', -, hv⟩ := Parser.run_bind_eq_ok_iff.mp (Parser.seqRight_eq _ _ ▸ hm)
    obtain ⟨e, he⟩ := parseValue_zero m'
    rw [he] at hv; cases hv

/-! ### Depth-monotonicity of printing

A larger budget never turns a printable value unprintable and never changes the
output. Needed before round-trip can be stated usefully, since `print` fixes the
budget at `defaultMaxDepth` while `print?` is the general form.

The container cases go through `mapM_mono`, proved generically first. Doing it
that way is what makes the proof work: `simp only [Option.bind_eq_some_iff]`
does not reduce `List.mapM` over `Option` — the `do`-block stays as a `match`
that dependent elimination cannot solve — so each intermediate is destructed
explicitly with `cases` instead. -/

theorem mapM_mono {α β : Type} {f g : α → Option β} (h : ∀ a b, f a = some b → g a = some b) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → l.mapM g = some r := by
  intro l
  induction l with
  | nil => intro r hr; simpa using hr
  | cons a t ih =>
    intro r hr
    rw [List.mapM_cons] at hr ⊢
    cases hfa : f a with
    | none => rw [hfa] at hr; simp at hr
    | some b =>
      cases hrest : t.mapM f with
      | none => rw [hfa, hrest] at hr; simp at hr
      | some rs =>
        rw [hfa, hrest] at hr; simp at hr
        rw [h a b hfa, ih rs hrest]
        simp [← hr]

theorem print?_le : ∀ (d : Nat) (d' : Nat), d ≤ d' → ∀ (j : Json) (out : String),
    print? d j = some out → print? d' j = some out := by
  intro d
  induction d with
  | zero => intro _ _ _ _ hj; simp [print?] at hj
  | succ n ih =>
    intro d' hle j out hj
    match d' with
    | 0 => omega
    | m + 1 =>
      have hnm : n ≤ m := by omega
      match j with
      | .null | .bool true | .bool false | .num _ | .str _ => simpa [print?] using hj
      | .arr elems =>
        rw [print?] at hj ⊢
        cases hp : elems.toList.mapM (print? n) with
        | none => rw [hp] at hj; simp at hj
        | some parts =>
          rw [hp] at hj
          rw [mapM_mono (fun a b => ih m hnm a b) _ _ hp]
          simpa using hj
      | .obj kvs =>
        rw [print?] at hj ⊢
        cases hp : kvs.toList.mapM
            (fun kv => do let v ← print? n kv.2; some (printString kv.1 ++ ":" ++ v)) with
        | none => rw [hp] at hj; simp at hj
        | some parts =>
          rw [hp] at hj
          have hstep : ∀ (kv : String × Json) (b : String),
              (do let v ← print? n kv.2; some (printString kv.1 ++ ":" ++ v)) = some b →
              (do let v ← print? m kv.2; some (printString kv.1 ++ ":" ++ v)) = some b := by
            intro kv b hb
            cases hv : print? n kv.2 with
            | none => rw [hv] at hb; simp at hb
            | some v => rw [hv] at hb; rw [ih m hnm kv.2 v hv]; simpa using hb
          rw [mapM_mono hstep _ _ hp]
          simpa using hj

/-- `print` succeeds whenever `print?` does at any budget within the default.
The user-facing corollary: callers need not reason about the budget. -/
theorem print_of_print?_le {d : Nat} (h : d ≤ defaultMaxDepth) (j : Json) {out : String}
    (hj : print? d j = some out) : print j = some out :=
  print?_le d defaultMaxDepth h j out hj

/-! ### Axioms

The axiom audit is done by a tool outside this package that computes each
declaration's axioms from the bodies. The `#print axioms` lines that stood here
went when this file became a `module`: inside a module they read Lean's
exported axiom summary, a cache that can under-report (Lean 4.33's
`exportedAxiomsExt` is inexact on cyclic dependencies, so an imported
theorem's `#print axioms` can say it uses none). -/

/-! ### The printer, kernel-checked

`print?` is structural on `depth` and reaches no well-founded definition, so
it reduces even for the elaborator, and these are `rfl` — checked by the
kernel, with no `native_decide` and no compiler trust. (The parser reduces only
in the kernel itself, through `decide +kernel`: `Rfc8259/KernelChecked.lean`
says why.)

The escaping cases are the ones that matter. §7 requires `"`, `\\` and every
byte below `0x20` to be escaped, and requires nothing of `/` — escaping which is
a habit imported from HTML embedding, not a JSON rule. Getting this wrong in
either direction produces output that a strict reader rejects, or worse, output
whose quoting an attacker controls. -/

theorem printString_escapes_quote : printString "\"" = "\"\\\"\"" := by rfl
theorem printString_escapes_backslash : printString "\\" = "\"\\\\\"" := by rfl
theorem printString_escapes_newline : printString "\n" = "\"\\n\"" := by rfl

/-- A control character with no short escape becomes `\u00XX`. -/
theorem printString_control :
    printString (String.singleton (Char.ofNat 1)) = "\"\\u0001\"" := by rfl

/-- `/` is *not* escaped: legal unescaped, and §7 does not ask for it. -/
theorem printString_no_slash_escape : printString "/" = "\"/\"" := by rfl

theorem printNumber_int : printNumber ⟨123, 0⟩ = "123" := by rfl
theorem printNumber_neg : printNumber ⟨-5, 0⟩ = "-5" := by rfl
theorem printNumber_frac : printNumber ⟨15, 1⟩ = "1.5" := by rfl

/-- Exact base-10, with no `Float` in the path: Lean's `Float.toString` prints
six digits after the point (`1e-300` is `"0.000000"`, Lean 4.35), and nothing
here can reach that. -/
theorem printNumber_small : printNumber ⟨1, 3⟩ = "0.001" := by rfl

/-- Recursion through a container, also kernel-checked. -/
theorem print_nested :
    print? 3 (Json.arr #[Json.null, Json.bool true]) = some "[null,true]" := by rfl

/-! ### What the printer accepts, exactly

`print?` takes a depth budget and returns `Option`, so "when does it succeed?"
is a real question with a real answer, and the answer is worth proving rather
than assuming — a caller who cannot predict failure will either not handle it or
handle it by discarding data.

`fitsDepth` mirrors `print?`'s recursion exactly and the two theorems below make
it an **exact characterization**: `print?_of_fits` says every value within budget
prints, `fits_of_print?` says every value that prints was within budget. One
direction alone would leave open whether the condition is far from necessary.

These are universally quantified over every `Json` value — not vectors, not a
corpus. That is the difference between this and the round-trip law below, which
is still only tested.
-/

/-- Is this value printable within `d` levels? Structural on `d`, mirroring
`print?` exactly, so the two agree by construction.
`@[expose]`d: a decidable specification — theorems are stated through it,
so its body is its meaning. -/
@[expose] def fitsDepth : Nat → Json → Bool
  | 0, _ => false
  | _ + 1, .null | _ + 1, .bool _ | _ + 1, .num _ | _ + 1, .str _ => true
  | d + 1, .arr elems => elems.toList.all (fitsDepth d)
  | d + 1, .obj kvs => kvs.toList.all (fun kv => fitsDepth d kv.2)

/-- If every element of a list prints, the list prints. The lemma both container
cases need, stated once over an arbitrary list rather than re-derived inside each
`match` branch — where the induction hypothesis is about `elems.toList` and does
not generalize. -/
theorem mapM_some_of_all {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, f x = some y) → ∃ ys, l.mapM f = some ys := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons a t iht =>
    intro h
    obtain ⟨ya, hya⟩ := h a (by simp)
    obtain ⟨yt, hyt⟩ := iht (fun x hx => h x (by simp [hx]))
    refine ⟨ya :: yt, ?_⟩
    rw [List.mapM_cons, hya, hyt]; rfl

/-- The inverse of `mapM_some_of_all`: if `mapM` succeeded then every element
succeeded. -/
theorem mapM_some_of_all_inv {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys →
      ∀ x ∈ l, ∃ y, f x = some y := by
  intro l
  induction l with
  | nil => intro ys _ x hx; simp at hx
  | cons a t iht =>
    intro ys h x hx
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some ya =>
      rw [hfa] at h
      cases hft : t.mapM f with
      | none => rw [hft] at h; simp at h
      | some yt =>
        rw [hft] at h
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx
        · subst hx; exact ⟨ya, hfa⟩
        · exact iht yt hft x hx

/-- **The printer succeeds on exactly the values that fit.** One direction: a
value within budget prints. -/
theorem print?_of_fits : ∀ (d : Nat) (j : Json), fitsDepth d j = true →
    ∃ s, print? d j = some s := by
  intro d
  induction d with
  | zero => intro j h; simp [fitsDepth] at h
  | succ n ih =>
    intro j h
    match j with
    | .null => exact ⟨"null", rfl⟩
    | .bool true => exact ⟨"true", rfl⟩
    | .bool false => exact ⟨"false", rfl⟩
    | .num x => exact ⟨printNumber (.ofLean x), rfl⟩
    | .str x => exact ⟨printString x, rfl⟩
    | .arr elems =>
      simp only [fitsDepth, List.all_eq_true] at h
      obtain ⟨parts, hp⟩ := mapM_some_of_all (print? n) elems.toList
        (fun x hx => ih x (h x hx))
      exact ⟨_, by rw [print?, hp]; rfl⟩
    | .obj kvs =>
      simp only [fitsDepth, List.all_eq_true] at h
      obtain ⟨parts, hp⟩ := mapM_some_of_all
        (fun kv => do let v ← print? n kv.2; some (printString kv.1 ++ ":" ++ v))
        kvs.toList
        (fun x hx => by
          obtain ⟨sx, hsx⟩ := ih x.2 (h x hx)
          exact ⟨printString x.1 ++ ":" ++ sx, by rw [hsx]; rfl⟩)
      exact ⟨_, by rw [print?, hp]; rfl⟩
/-- The converse: a value the printer handles fits. Together with
`print?_of_fits` this makes `fitsDepth` an exact characterization of what the
printer accepts, rather than a sufficient condition that might be far from
necessary. -/
theorem fits_of_print? : ∀ (d : Nat) (j : Json) (s : String),
    print? d j = some s → fitsDepth d j = true := by
  intro d
  induction d with
  | zero => intro j s h; simp [print?] at h
  | succ n ih =>
    intro j s h
    match j with
    | .null | .bool true | .bool false | .num _ | .str _ => rfl
    | .arr elems =>
      rw [print?] at h
      cases hp : elems.toList.mapM (print? n) with
      | none => rw [hp] at h; simp at h
      | some parts =>
        simp only [fitsDepth, List.all_eq_true]
        intro x hx
        -- Every element printed, because `mapM` succeeded.
        obtain ⟨y, hy⟩ := mapM_some_of_all_inv (print? n) elems.toList parts hp x hx
        exact ih x y hy
    | .obj kvs =>
      rw [print?] at h
      cases hp : kvs.toList.mapM
          (fun kv => do let v ← print? n kv.2; some (printString kv.1 ++ ":" ++ v)) with
      | none => rw [hp] at h; simp at h
      | some parts =>
        simp only [fitsDepth, List.all_eq_true]
        intro x hx
        obtain ⟨y, hy⟩ := mapM_some_of_all_inv _ kvs.toList parts hp x hx
        cases hv : print? n x.2 with
        | none => rw [hv] at hy; simp at hy
        | some v => exact ih x.2 v hv

/-! ### Structure of the printer's output

The scaffolding an inductive round-trip proof needs, and the part that can be
proved today: what the printer *emits* for each constructor, related to what it
emits for the sub-values.

These are not round-trip theorems. They are the half of the argument that does
not mention the parser — and stating them separately is what would let an
induction over the grammar proceed one constructor at a time, with the parser
side supplied by a matching characterization.
-/

/-- Printing an array is its elements' printings, joined. The structural fact
any inductive round-trip argument needs. -/
theorem print_arr_parts (d : Nat) (elems : Array Json) (parts : List String)
    (h : elems.toList.mapM (print? d) = some parts) :
    print? (d+1) (Json.arr elems) = some ("[" ++ String.intercalate "," parts ++ "]") := by
  rw [print?, h]
  rfl
/-- The object counterpart: printing an object is its members' printings,
joined, where each member is `"key":value`. -/
theorem print_obj_parts (d : Nat) (kvs : Std.TreeMap.Raw String Json)
    (parts : List String)
    (h : kvs.toList.mapM
          (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
         = some parts) :
    print? (d+1) (Json.obj kvs) = some ("{" ++ String.intercalate "," parts ++ "}") := by
  rw [print?, h]
  rfl

/-- Scalars print without recursion, so their output does not depend on the
budget beyond being nonzero. The base case of any inductive argument. -/
theorem print_scalar_indep (d e : Nat) :
    print? (d+1) Json.null = print? (e+1) Json.null ∧
    (∀ b, print? (d+1) (Json.bool b) = print? (e+1) (Json.bool b)) ∧
    (∀ n, print? (d+1) (Json.num n) = print? (e+1) (Json.num n)) ∧
    (∀ s, print? (d+1) (Json.str s) = print? (e+1) (Json.str s)) := by
  refine ⟨rfl, fun b => ?_, fun _ => rfl, fun _ => rfl⟩
  cases b <;> rfl

/-! ### The round-trip law: what is proved, and what is not

**Read `RoundTrip.lean`, `StringRT.lean`, `Number.lean` and `Integer.lean` for
the proofs.** This section is the index, and the honest statement of where the
development stops.

#### The law one wants is FALSE

```lean
theorem parse_print (j : Json) (out : String) (h : print j = some out) : parse out = .ok j
```

is **false**, and not narrowly. `Json.obj` holds a `Std.TreeMap.Raw`, whose
internal shape depends on insertion order; the printer emits sorted members and
the parser rebuilds by inserting left-to-right, so the parser can only ever
construct the sorted-insertion shape. Exhaustive permutation search over key
sets of size 3-6 finds **606 counterexamples, the smallest at size 4**. See
`Equiv.lean` for the concrete tree pictures. The honest law is round trip **up
to `Equiv`**, and `Equiv` is the relation supplying it.

#### The other statement that turned out FALSE

`Runs number (printNumber n).toUTF8 n` is false too, and for an unrelated
reason. `number` is built on `Parser.takeWhile isDigit`, which is **greedy**:
its result is a function of the input *and its suffix*. Three bytes suffice —
`number.run` over `"123"` returns `⟨123,0⟩` at position 3, while
`printNumber ⟨12,0⟩` is `"12"`. `Number.lean` records this, and replaces `Runs`
with `RunsBefore`, which carries a predicate saying which following bytes would
let the parser keep going. `many` is suffix-sensitive in the same way, which is
why `RoundTrip.lean` has `RunsUpTo` and a `Fails` terminator obligation.

That both statements had to change is the substantive finding of this
development: **a round-trip law for a real parser cannot be stated without
saying something about the suffix**, and for a real data model it cannot be
stated with propositional equality.

#### Proved, quantified over the value

The headline, in `Object.lean`:

```lean
theorem parse_print_equiv (j : Json) (out : String)
    (hol : ObjLeaf defaultMaxDepth j) (hp : print j = some out) :
    ∃ j', parse out = .ok j' ∧ Equiv j' j
```

covering **all six constructors** — every scalar, arrays nested arbitrarily,
and objects at the root or inside arrays.

| Constructor | Theorem | Where | Equality |
|---|---|---|---|
| `null` | `parse_printD_null` | `StringRT.lean` | propositional |
| `bool` | `parse_printD_bool` (every `b`) | `StringRT.lean` | propositional |
| `str` | `parse_printD_str` (every `String`) | `StringRT.lean` | propositional |
| `num` | `parse_printD_num` (every `JsonNumber`) | `NumberRT.lean` | propositional, **both fields** |
| any object-free value | `parse_printD_noObj` | `Array.lean` | propositional |
| **objects too** | `parse_print_equiv` | `Object.lean` | **`Equiv`** |

All kernel-checked — `propext` / `Classical.choice` / `Quot.sound`, no
`native_decide`, and about the **real** `parse` (as are the evaluated
instances in `KernelChecked.lean`; the lookalike `Literals.lean` once used is
deleted). They supersede the `native_decide`-based
`roundTrip_literals` that used to sit below, which has been deleted.

Three of these are worth singling out.

`parse_printD_num` recovers **both** fields of the `JsonNumber` exactly, not up
to normalisation: `⟨100,2⟩` comes back as `⟨100,2⟩`, not the equal-valued
`⟨1,0⟩`. It rests on the structural fact that `printNumber` can **never** emit a
bare `.5` — the padding targets `e + 1` digits so the cut is always at least one
(`padList_length_gt`). Had that been false the round trip itself would have been
false, since the parser rejects `.5`; it was checked rather than assumed.

`parse_printD_noObj` is the strongest *propositional* statement available:
`Equiv` is not needed where no object is present, and the exclusion is a stated
hypothesis (`NoObj`, decidable) rather than a weakened conclusion.

`parse_print_equiv` is the first theorem here that **needs** `Equiv`, and
measurement confirms it must:

```
Json.obj (ofList ["b","c","d","a"])   tree shape  (((.a.)b.)c(.d.))
parse (printD …)                      tree shape  ((.a.)b(.c(.d.)))
```

Different trees, identical content. The crux is `rebuildMap_toList`: the
parser's `foldl insert` rebuild recovers the original's `toList`
*propositionally*, because `toList` is sorted and therefore blind to the shape
difference.

#### Not proved

* **Objects nested inside objects** — `{"a":{"b":1}}`. `ObjLeaf` states the
  restriction exactly. One congruence lemma is missing,
  `EquivPairs a b → EquivPairs (rebuildMap a).toList (rebuildMap b).toList`,
  which is true (`insert` dispatches on the key alone, and `EquivPairs.cons`
  carries `x.1 = y.1`, so the insertion sequence is identical) and needs an
  induction mirroring `foldl_insert_perm` carrying `EquivPairs` instead of
  `Perm`.

#### One hypothesis that cannot be removed here

`parse_print_equiv` requires `kvs.WF` for every object. That is a finding about
`Lean.Json`, not a weakness of the proof: `Json.obj` holds a **bare** `Raw`,
`Raw.mk` accepts any tree at all, and for an unbalanced one `toList` is unsorted
and the round trip genuinely fails. Every object *the parser builds* is
well-formed — but that has to be **stated**, because `Json.obj`'s type does not
say it. Fixing it means changing `Lean.Json`.

#### Three false statements found on the way

Recorded because a refuted statement is worth more than a proved one here.

1. `parse (print j) = .ok j` with propositional equality — false for objects,
   606 counterexamples, smallest at four keys. This is why `Equiv` exists.
2. `Runs number (printNumber n).toUTF8 n` — false, because `takeWhile` is
   greedy. Three bytes suffice: `number.run "123"` is `⟨123,0⟩` while
   `printNumber ⟨12,0⟩` is `"12"`. Hence `RunsBefore`.
3. The unrestricted induction hypothesis
   `∀ (j : Json) (s : String), print? d j = some s → RunsBefore …` — **stronger
   than the induction can supply**. Using it, the array case never has to show
   its elements belong to the array, and closing it would need `x ∈ l` from
   `print? d x = some s` alone. The repair is to restrict to
   `∀ j ∈ elems.toList`.

And one false *measurement*, which is a different failure worth naming: an
early check of the tree-shape gap used `==` on `Json` and found no
counterexamples, suggesting the gap did not exist. `Lean.Json`'s `BEq` is the
`private partial def` this package refuses to depend on; it compares by content
and so cannot see a shape difference. **Measuring with the wrong instrument
looks exactly like a negative result.**

#### A methodological note, because it cost a round

The fractional-number case was once recorded here as blocked on core having no
`String.take`/`String.drop` theory, on the evidence that
`Init/Data/String/TakeDrop.lean` is 583 lines with zero theorems. That file
holds the *definitions*. The lemmas live in
`Init/Data/String/Lemmas/TakeDrop.lean`, all `@[simp]`, and they close their
goals by `simp` alone. The object case then found what it needed in
`Std/Data/TreeMap/Raw/Lemmas.lean` — 894 theorems — by checking that directory
first.

**Absence of a file is not absence of a theory.** Check the `Lemmas/` sibling
directory before declaring a core gap.

The whole law is verified by execution over all 104 parseable JSONTestSuite
files (`test/RoundTrip.lean`) — zero failures. That remains the only evidence
for objects nested inside objects.
-/

/-- The printer's output for the three literals, checked by the **kernel**
(`rfl`, not `native_decide`). This half of round-trip needs no compiler trust
because `printD` reduces definitionally. -/
theorem printD_literals :
    printD Json.null = "null" ∧
    printD (Json.bool true) = "true" ∧
    printD (Json.bool false) = "false" :=
  ⟨rfl, rfl, rfl⟩

/-! ### Deleted: `roundTrip_literals`

It used to live here, and it rested on `native_decide` — three uses, the only
compiler-trusted claims in this module. It has been **deleted rather than
kept**, because `parse_printD_null`, `parse_printD_true` and
`parse_printD_false` in `StringRT.lean` prove strictly more:

* they are **kernel-checked** (`propext`/`Classical.choice`/`Quot.sound`), where
  `roundTrip_literals` trusted the compiler and the generated C;
* they are about the **real** `parse`. (`Literals.lean`'s `decide`-checked
  versions were about `valueK`/`runVal`, a lookalike that was never proved
  equal to the real thing — and was not: it accepted `[1,]`. Those stand-ins
  are deleted; their facts are restated on `parse` in
  `Rfc8259/KernelChecked.lean`.)
* `parse_printD_bool` is quantified over the boolean rather than proved twice.

Keeping a weaker duplicate around would have inflated the `native_decide`
ratchet for no gain. `native_decide` was reached for because plain `decide`
cannot evaluate the parser: every well-founded definition is `@[irreducible]`
to the elaborator. The kernel ignores that hint, and since the value grammar's
`mutual` group has a `Nat` measure the whole parser reduces under
`decide +kernel` — which is how the conformance vectors that were `#guard`s
here became theorems (`KernelChecked.lean`).

What made the general proof possible was not making the parser reduce, but not
needing it to: `Runs`/`RunsBefore` reason about `p.run c` symbolically through
the combinator laws, so `bytesAux`'s irreducibility never comes up. -/

end Theorems

/-! ## Conformance vectors

The RFC's own examples and the rejections that matter most were `#guard`s here
— compiled and run, evidence rather than proof. They are theorems about `parse`
now, checked by the kernel's evaluator: `Rfc8259/KernelChecked.lean`
(`empty_object_accepted` … `huge_exponent_rejected`). -/


end Rfc8259
