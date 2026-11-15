-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
public import Parse.Laws
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.Value

public section

/-!
# RFC 8259 — the member-list view: objects as written, numbers as spelled

**No `Lean*` module is imported here** (FP-3zqf1b9n): `ListJson`, its parser
and its repeat detector run without libLean.

`ListJson` is the value as written. It is `JsonValue` plus one thing: each
number keeps the bytes it was spelled with.

| | `Lean.Json` (`Rfc8259.parse`) | `JsonValue` (`JsonValue.parse`) | `ListJson` (`ListJson.parse`) |
|---|---|---|---|
| object | `TreeMap` — sorted, repeats collapsed last-wins | member list, document order, repeats kept | the same |
| array | `Array Json` | `List JsonValue` | `List ListJson` |
| number | `JsonNumber` | `Decimal` | `Decimal` **and its spelling** (`1e3` vs `1000`) |
| string | `String` | `String` | `String` (the same decoder, `jsonString`) |

A tree map **collapses repeated names, last-wins**, before any caller sees
them, and forgets the order members were written in. For a reader whose
standard says what to do with a repeated name that is the wrong value, because
the decision has already been taken for it: RFC 7515 §4 / §10.12, RFC 7517 §4
/ §5 and RFC 7519 §4 make names unique a MUST and let a parser either *refuse*
a repeated name or read the *lexically last* one (ECMAScript 5.1 §15.12). A
JWT reader that refuses an exponent-form `exp` must also see which spelling it
got. Hence this view, which formality-jose reads (JOSE rung T7).

## One parser, three views — not a second JSON parser

`ListJson.parseValue` is `Rfc8259`'s mutual group line for line: every leaf —
`ws`, the literals, `jsonString`, `number` — is `Lexical`'s, the error
messages and the termination measure are the same, and only the values
differ: the object case keeps its list and the number case captures its
spelling (`Parser.capture`). Two simulations relate it to the other views:

```
JsonValue.parse s d = (ListJson.parse s d).map toValue      -- JsonValue.parse_eq_listJson (here)
Rfc8259.parse s d   = (ListJson.parse s d).map toJson       -- ListJson.parse_eq (LeanBridge)
```

So `JsonValue` and the tree-map view are *derived* from this one by theorems,
and every grammar theorem transfers (`Rfc8259/ListJsonGrammar.lean`,
`Rfc8259/ValueGrammar.lean`). The simulation machinery — `Sim`, preserved by
every combinator — is below, Lean-free; the `Lean.Json` instance of it lives
in `Rfc8259/LeanBridge.lean`.

## Repeated names: the detector

`duplicateName?` names the first member name an object repeats, `none`
exactly when its names are pairwise distinct (`duplicateName?_eq_none_iff`).
`lookup` reads the first occurrence, `lookupLast` the lexically last; on
distinct names they agree (`lookup_eq_lookupLast`), which is the theorem a
reader that refuses repeats needs to say no parser differential remains.
-/

namespace Rfc8259
open Parse

open Parse.Parser

/-- A JSON value as written (RFC 8259 §3): objects keep their members in
document order with repeated names, and numbers keep their spelling.
`toValue` forgets the spelling (`JsonValue.parse_eq_listJson`); the bridge's
`toJson` forgets order and repeats too (`ListJson.parse_eq`). -/
inductive ListJson where
  | null
  | bool (b : Bool)
  /-- A number: its exact value, and the bytes it was written as (`1E+03`,
  `1000` and `1000.0` are one value, three spellings). The spelling is ASCII:
  `number` reads no other byte. -/
  | num (value : Decimal) (spelling : String)
  | str (s : String)
  | arr (items : List ListJson)
  | obj (members : List (String × ListJson))
  deriving Inhabited

namespace ListJson

/-! ## The parser

`Rfc8259`'s mutual group, line for line, with the object case keeping its
list and the number case keeping its spelling. Read it beside
`JsonValue.parseValue` (`Rfc8259/Value.lean`): the difference is the
spelling, and `JsonValue.run_parseValue` (below) is the proof there is no
other. -/

/-- The spelling of a number: its bytes, each an ASCII character (`number`
reads only `-+.0123456789eE`). -/
def spellingOf (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.map fun b => Char.ofNat b.toNat)

/-- `false` / `null` / `true`, as `Rfc8259.literal`. -/
def literal : Parser true ListJson :=
  Parser.orElse ((Parser.bytes1 "true".toUTF8).map (fun _ => ListJson.bool true))
    (Parser.orElse ((Parser.bytes1 "false".toUTF8).map (fun _ => ListJson.bool false))
      ((Parser.bytes1 "null".toUTF8).map (fun _ => ListJson.null)))

mutual

/-- A JSON value at nesting budget `depth`, as `Rfc8259.parseValue`. -/
def parseValue : Nat → Parser false ListJson
  | 0 => Parser.fail "nesting depth within the configured limit"
  | d + 1 =>
      Parser.label
        (Parser.orElse (Parser.weaken literal)
        (Parser.orElse (Parser.weaken ((fun s => ListJson.str s) <$$> jsonString))
        (Parser.orElse (Parser.weaken
          ((fun (nb : Decimal × ByteArray) => ListJson.num nb.1 (spellingOf nb.2))
            <$$> Parser.capture number))
        (Parser.orElse (parseArray d) (parseObject d)))))
        "a JSON value"
  termination_by d => 4 * d

/-- `array` (§5), as `Rfc8259.parseArray`. -/
def parseArray : Nat → Parser false ListJson
  | d =>
      Parser.weaken <|
        Parser.bytes1 "[".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
            Parser.pure (ListJson.arr []))
          (parseValue d >>== fun first =>
           ws *>> Parser.many (arrayTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "]".toUTF8) >>== fun _ =>
           Parser.pure (ListJson.arr (first :: rest.toList)))
  termination_by d => 4 * d + 2

/-- `, value`, as `Rfc8259.arrayTail`. -/
def arrayTail : Nat → Parser true ListJson
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> parseValue d
  termination_by d => 4 * d + 1

/-- `object` (§4), as `Rfc8259.parseObject` — **but the members are kept, in
document order, repeats included.** This is the one line that differs. -/
def parseObject : Nat → Parser false ListJson
  | d =>
      Parser.weaken <|
        Parser.bytes1 "{".toUTF8 *>> ws *>>
        Parser.orElse
          (Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
            Parser.pure (ListJson.obj []))
          (member d >>== fun first =>
           ws *>> Parser.many (memberTail d) >>== fun rest =>
           ws *>> Parser.weaken (Parser.bytes1 "}".toUTF8) >>== fun _ =>
           Parser.pure (ListJson.obj (first :: rest.toList)))
  termination_by d => 4 * d + 3

/-- `member` (§4), as `Rfc8259.member`. -/
def member : Nat → Parser true (String × ListJson)
  | d =>
      Parser.cast rfl <|
        jsonString >>== fun k =>
        ws *>> Parser.bytes1 ":".toUTF8 *>> ws *>>
        parseValue d >>== fun v =>
        Parser.pure (k, v)
  termination_by d => 4 * d + 1

/-- `, member`, as `Rfc8259.memberTail`. -/
def memberTail : Nat → Parser true (String × ListJson)
  | d =>
      Parser.cast rfl <|
        ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> member d
  termination_by d => 4 * d + 2

end

/-- Parse a complete JSON text (§2) into its member-list view: optional
whitespace, one value, optional whitespace, end of input — `Rfc8259.parse`'s
entry point exactly. -/
def parse (s : String) (maxDepth : Nat := defaultMaxDepth) : Except Parse.Error ListJson :=
  Parser.parseCompleteStr (ws *>> parseValue maxDepth <<* ws) s

/-! ## Repeated member names (RFC 8259 §4)

§4: "The names within an object SHOULD be unique." The detector reads only an
object's *own* members; a member's value is a separate object with its own
names, and whether its repeats matter is the reader's business. -/

/-- An object's member names in document order, repeats included; `[]` for
anything that is not an object. -/
def names : ListJson → List String
  | .obj ms => ms.map (·.1)
  | _ => []

/-- The first element of `ns` that occurs again later in it, if any — the
package's one detector, `Parse.firstRepeated` (`Parse/Distinct.lean`), which
RFC 9112's request renderer shares (`Rfc9112.Request.repeatedName?`). -/
abbrev firstRepeated (ns : List String) : Option String := Parse.firstRepeated ns

/-- **A member name the object repeats**, if any (the first, in document
order); `none` exactly when its names are distinct
(`duplicateName?_eq_none_iff`). -/
def duplicateName? (v : ListJson) : Option String :=
  firstRepeated v.names

/-- `firstRepeated` finds a repeat exactly when there is one. -/
theorem firstRepeated_eq_none_iff (ns : List String) : firstRepeated ns = none ↔ ns.Nodup :=
  Parse.firstRepeated_eq_none_iff ns

/-- What `firstRepeated` names really is repeated. -/
theorem firstRepeated_some {ns : List String} {n : String} (h : firstRepeated ns = some n) :
    2 ≤ ns.count n :=
  Parse.firstRepeated_some h

theorem duplicateName?_eq_none_iff (v : ListJson) : v.duplicateName? = none ↔ v.names.Nodup :=
  firstRepeated_eq_none_iff _

/-! ## First-wins, lexically-last, and when they agree -/

/-- The value of the **first** member named `key`. -/
def lookup (v : ListJson) (key : String) : Option ListJson :=
  match v with
  | .obj ms => (ms.find? (·.1 == key)).map (·.2)
  | _ => none

/-- The value of the **lexically last** member named `key` — ECMAScript 5.1
§15.12.2's reading of a repeated name, and the one `toJson`'s tree map keeps
(`Rfc8259/LeanBridge.lean`). -/
def lookupLast (v : ListJson) (key : String) : Option ListJson :=
  match v with
  | .obj ms => (ms.reverse.find? (·.1 == key)).map (·.2)
  | _ => none

theorem find?_reverse_of_nodup {α : Type} {f : α → String} {key : String} :
    ∀ {ms : List α}, (ms.map f).Nodup → ms.reverse.find? (f · == key) = ms.find? (f · == key)
  | [], _ => rfl
  | m :: ms, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.reverse_cons, List.find?_append, find?_reverse_of_nodup h.2, List.find?_cons]
    by_cases hk : f m = key
    · have : ms.find? (f · == key) = none := by
        rw [List.find?_eq_none]
        intro x hx hfx
        exact h.1 (List.mem_map.mpr ⟨x, hx, by rw [hk]; exact (beq_iff_eq.mp hfx)⟩)
      simp [this, hk]
    · have hb : (f m == key) = false := by simpa using hk
      cases hms : ms.find? (f · == key) <;> simp [hb, hms]

/-- **On distinct names, first-wins and lexically-last read the same value**:
a reader that refuses repeated names (`duplicateName?`) and then reads with
`lookup` agrees with every ECMAScript-semantics reader. -/
theorem lookup_eq_lookupLast {v : ListJson} (h : v.names.Nodup) (key : String) :
    v.lookup key = v.lookupLast key := by
  cases v with
  | obj ms =>
    simp only [names] at h
    simp only [lookup, lookupLast]
    rw [find?_reverse_of_nodup (f := fun kv : String × ListJson => kv.1) h]
  | _ => rfl

/-! ## Simulation: one parser run as another, followed by a function

`Sim f p q`: on every cursor, `p`'s result is `q`'s with `f` applied to the
value — same cursor after, same error. Each combinator preserves it, so two
mutual groups built from the same combinators in the same shape simulate each
other by induction on the depth. Used twice: `JsonValue` below, `Lean.Json`
in `Rfc8259/LeanBridge.lean`. -/

/-- A parse result with its value mapped; the cursor and any error unchanged. -/
def mapResult {α β : Type} (f : α → β) : Parse.Result α → Parse.Result β
  | .ok a r => .ok (f a) r
  | .err e => .err e

/-- `p` runs as `q` followed by `f`.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Sim {α β : Type} {c₁ c₂ : Bool} (f : β → α) (p : Parser c₁ α) (q : Parser c₂ β) : Prop :=
  ∀ cur, p.run cur = mapResult f (q.run cur)

section Sim
variable {α β γ δ : Type} {a b a' b' : Bool}

theorem sim_refl (p : Parser a α) : Sim id p p := by
  intro cur; cases p.run cur <;> rfl

theorem sim_bind {p : Parser a α} {q : Parser a' β} {k : α → Parser b γ} {k' : β → Parser b' δ}
    {f : β → α} {g : δ → γ} (hp : Sim f p q) (hk : ∀ y, Sim g (k (f y)) (k' y)) :
    Sim g (Parser.bind p k) (Parser.bind q k') := by
  intro cur
  rw [Parser.run_bind, Parser.run_bind, hp cur]
  cases q.run cur with
  | ok y r => exact hk y r
  | err e => rfl

theorem sim_seqRight {p : Parser a α} {k : Parser b γ} {k' : Parser b' δ} {g : δ → γ}
    (hk : Sim g k k') : Sim g (Parser.seqRight p k) (Parser.seqRight p k') :=
  sim_bind (sim_refl p) (fun _ => hk)

theorem sim_map {p : Parser a α} {q : Parser a' β} {f : β → α} {g : α → γ} {g' : β → δ}
    {h : δ → γ} (hp : Sim f p q) (hg : ∀ y, g (f y) = h (g' y)) :
    Sim h (Parser.map g p) (Parser.map g' q) := by
  intro cur
  rw [Parser.run_map, Parser.run_map, hp cur]
  cases q.run cur with
  | ok y r => simp only [mapResult, hg]
  | err e => rfl

theorem sim_seqLeft {p : Parser a α} {q : Parser a' β} {r : Parser b γ} {f : β → α}
    (hp : Sim f p q) : Sim f (Parser.seqLeft p r) (Parser.seqLeft q r) := by
  unfold Parser.seqLeft
  exact sim_bind hp (fun _ => sim_map (sim_refl r) (fun _ => rfl))

theorem sim_orElse {p : Parser a α} {p' : Parser b α} {q : Parser a' β} {q' : Parser b' β}
    {f : β → α} (hp : Sim f p q) (hp' : Sim f p' q') :
    Sim f (Parser.orElse p p') (Parser.orElse q q') := by
  intro cur
  rw [Parser.run_orElse, Parser.run_orElse, hp cur, hp' cur]
  cases q.run cur <;> cases q'.run cur <;> rfl

theorem sim_label {p : Parser a α} {q : Parser a' β} {f : β → α} (hp : Sim f p q) (s : String) :
    Sim f (Parser.label p s) (Parser.label q s) := by
  intro cur
  rw [Parser.run_label, Parser.run_label, hp cur]
  cases q.run cur <;> rfl

theorem sim_weaken {p : Parser true α} {q : Parser true β} {f : β → α} (hp : Sim f p q) :
    Sim f (Parser.weaken p) (Parser.weaken q) := hp

theorem sim_cast {p : Parser a α} {q : Parser a' β} {f : β → α} (hp : Sim f p q)
    (h : a = b) (h' : a' = b') : Sim f (Parser.cast h p) (Parser.cast h' q) := hp

theorem sim_pure {x : α} {y : β} {f : β → α} (h : x = f y) :
    Sim f (Parser.pure x) (Parser.pure y) := by
  intro cur; subst h; rw [Parser.run_pure, Parser.run_pure]; rfl

theorem sim_fail {f : β → α} (s : String) :
    Sim f (Parser.fail (c₁ := a) s : Parser a α) (Parser.fail (c₁ := a') s : Parser a' β) := by
  intro cur; rw [Parser.run_fail, Parser.run_fail]; rfl

theorem sim_capture (p : Parser a α) : Sim Prod.fst p (Parser.capture p) := by
  intro cur
  rw [Parser.run_capture]
  cases p.run cur <;> rfl

/-- **Simulation lifts to whole documents**: `p` reads a document as `q` does,
followed by `f` — the same texts accepted, the same error where they fail. -/
theorem parseCompleteStr_sim {p : Parser a α} {q : Parser a' β} {f : β → α} (hs : Sim f p q)
    (s : String) : p.parseCompleteStr s = (q.parseCompleteStr s).map f := by
  rw [Parser.parseCompleteStr_eq, Parser.parseCompleteStr_eq]
  cases hq : q.run (Cursor.ofByteArray s.toUTF8) with
  | ok v r =>
    rw [Parser.parseComplete_of_run_ok hq,
      Parser.parseComplete_of_run_ok (v := f v) (r := r) (by rw [hs, hq]; rfl)]
    by_cases hr : r.pos = s.toUTF8.size
    · rw [ite_eq_left hr, ite_eq_left hr]; rfl
    · rw [ite_eq_right hr, ite_eq_right hr]; rfl
  | err e =>
    rw [Parser.parseComplete_of_run_err hq,
      Parser.parseComplete_of_run_err (e := e) (by rw [hs, hq]; rfl)]
    rfl

/-- A run of `many q` is a run of `many p`, item by item through `f`. -/
theorem manyRun_sim {p : Parser true α} {q : Parser true β} {f : β → α} (hp : Sim f p q)
    {c r : Cursor} {xs : List β} (h : Parser.ManyRun q c xs r) : Parser.ManyRun p c (xs.map f) r := by
  induction h with
  | stop he => exact .stop (by rw [hp, he]; rfl)
  | step h1 hlt _ ih => exact .step (by rw [hp, h1]; rfl) hlt ih
  | stall h1 hn => exact .stall (by rw [hp, h1]; rfl) hn

theorem sim_many {p : Parser true α} {q : Parser true β} {f : β → α} (hp : Sim f p q) :
    Sim (Array.map f) (Parser.many p) (Parser.many q) := by
  intro cur
  obtain ⟨xs, r, h⟩ := Parser.run_many_exists q cur
  have h' : (Parser.many p).run cur = .ok (xs.map f) r :=
    Parser.run_many_eq_ok_iff.mpr (by
      rw [Array.toList_map]; exact manyRun_sim hp (Parser.run_many_eq_ok_iff.mp h))
  rw [h, h']
  rfl

end Sim

/-! ## Forgetting the spelling: `toValue` -/

mutual
/-- **The `JsonValue` a value as written stands for**: the same shape,
constructor for constructor, with each number's spelling dropped. Members,
their order and their repeats are kept. -/
def toValue : ListJson → JsonValue
  | .null => .null
  | .bool b => .bool b
  | .num n _ => .num n
  | .str s => .str s
  | .arr items => .arr (toValueItems items)
  | .obj ms => .obj (toValueMembers ms)

/-- `toValue` on each item. -/
def toValueItems : List ListJson → List JsonValue
  | [] => []
  | x :: xs => toValue x :: toValueItems xs

/-- `toValue` on each member's value. -/
def toValueMembers : List (String × ListJson) → List (String × JsonValue)
  | [] => []
  | (k, v) :: ms => (k, toValue v) :: toValueMembers ms
end

theorem toValueItems_eq_map (xs : List ListJson) : toValueItems xs = xs.map toValue := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toValueItems, ih]

theorem toValueMembers_eq_map (ms : List (String × ListJson)) :
    toValueMembers ms = ms.map (fun kv => (kv.1, toValue kv.2)) := by
  induction ms with
  | nil => rfl
  | cons kv ms ih => obtain ⟨k, v⟩ := kv; simp [toValueMembers, ih]

/-- A member with its value's spelling dropped. -/
def toValueMember (kv : String × ListJson) : String × JsonValue := (kv.1, toValue kv.2)

/-- Names survive `toValue`: the detector reads the same list either way. -/
theorem names_toValue (v : ListJson) : v.toValue.names = v.names := by
  cases v with
  | obj ms =>
    simp only [toValue, JsonValue.names, names, toValueMembers_eq_map, List.map_map]
    rfl
  | _ => rfl

end ListJson

/-! ## `JsonValue`'s parser is `ListJson`'s followed by `toValue` -/

namespace JsonValue

open ListJson (Sim mapResult sim_refl sim_bind sim_seqRight sim_map sim_seqLeft sim_orElse
  sim_label sim_weaken sim_cast sim_pure sim_fail sim_capture sim_many toValue toValueMember)

theorem sim_literal : Sim toValue JsonValue.literal ListJson.literal :=
  sim_orElse (sim_map (sim_refl _) (fun _ => rfl))
    (sim_orElse (sim_map (sim_refl _) (fun _ => rfl)) (sim_map (sim_refl _) (fun _ => rfl)))

theorem toValue_arr (first : ListJson) (rest : Array ListJson) :
    JsonValue.arr (toValue first :: (rest.map toValue).toList)
      = toValue (.arr (first :: rest.toList)) := by
  simp [ListJson.toValue, ListJson.toValueItems_eq_map]

theorem toValue_obj (first : String × ListJson) (rest : Array (String × ListJson)) :
    JsonValue.obj (toValueMember first :: (rest.map toValueMember).toList)
      = toValue (.obj (first :: rest.toList)) := by
  simp [ListJson.toValue, ListJson.toValueMembers_eq_map, toValueMember]

/-- The value case at `d + 1`, from the containers at `d`. -/
theorem sim_parseValue_succ (d : Nat)
    (ha : Sim toValue (parseArray d) (ListJson.parseArray d))
    (ho : Sim toValue (parseObject d) (ListJson.parseObject d)) :
    Sim toValue (parseValue (d + 1)) (ListJson.parseValue (d + 1)) := by
  rw [parseValue, ListJson.parseValue]
  refine sim_label (sim_orElse (sim_weaken sim_literal) (sim_orElse ?_ (sim_orElse ?_
    (sim_orElse ha ho)))) _
  · exact sim_weaken (sim_map (sim_refl _) (fun _ => rfl))
  · exact sim_weaken (sim_map (sim_capture _) (fun _ => rfl))

/-- Everything at depth `d`, from the value case at `d`. -/
theorem sim_rest (d : Nat) (hv : Sim toValue (parseValue d) (ListJson.parseValue d)) :
    Sim toValue (arrayTail d) (ListJson.arrayTail d) ∧
    Sim toValueMember (member d) (ListJson.member d) ∧
    Sim toValueMember (memberTail d) (ListJson.memberTail d) ∧
    Sim toValue (parseArray d) (ListJson.parseArray d) ∧
    Sim toValue (parseObject d) (ListJson.parseObject d) := by
  have ht : Sim toValue (arrayTail d) (ListJson.arrayTail d) := by
    rw [arrayTail, ListJson.arrayTail]
    exact sim_cast (sim_seqRight hv) _ _
  have hm : Sim toValueMember (member d) (ListJson.member d) := by
    rw [member, ListJson.member]
    refine sim_cast ?_ _ _
    refine sim_bind (sim_refl _) (fun k => ?_)
    refine sim_bind (sim_seqRight hv) (fun v => ?_)
    exact sim_pure rfl
  have hmt : Sim toValueMember (memberTail d) (ListJson.memberTail d) := by
    rw [memberTail, ListJson.memberTail]
    exact sim_cast (sim_seqRight hm) _ _
  refine ⟨ht, hm, hmt, ?_, ?_⟩
  · rw [parseArray, ListJson.parseArray]
    refine sim_weaken (sim_seqRight (sim_orElse ?_ ?_))
    · exact sim_bind (sim_refl _) fun _ => sim_pure rfl
    · refine sim_bind hv (fun first => ?_)
      refine sim_bind (sim_seqRight (sim_many ht)) (fun rest => ?_)
      refine sim_bind (sim_seqRight (sim_refl _)) (fun _ => ?_)
      exact sim_pure (toValue_arr first rest)
  · rw [parseObject, ListJson.parseObject]
    refine sim_weaken (sim_seqRight (sim_orElse ?_ ?_))
    · exact sim_bind (sim_refl _) fun _ => sim_pure rfl
    · refine sim_bind hm (fun first => ?_)
      refine sim_bind (sim_seqRight (sim_many hmt)) (fun rest => ?_)
      refine sim_bind (sim_seqRight (sim_refl _)) (fun _ => ?_)
      exact sim_pure (toValue_obj first rest)

theorem sim_parseValue : ∀ d, Sim toValue (parseValue d) (ListJson.parseValue d)
  | 0 => by rw [parseValue, ListJson.parseValue]; exact sim_fail _
  | d + 1 =>
    have h := sim_rest d (sim_parseValue d)
    sim_parseValue_succ d h.2.2.2.1 h.2.2.2.2

/-- **The `JsonValue` parser is the member-list parser with spellings
dropped**, on every cursor and at every depth: same success, same cursor
after, same error. -/
theorem run_parseValue (d : Nat) (cur : Cursor) :
    (parseValue d).run cur = mapResult toValue ((ListJson.parseValue d).run cur) :=
  sim_parseValue d cur

/-- **`JsonValue.parse` is `ListJson.parse` followed by `toValue`**: it accepts
exactly the same texts, fails with the same error, and returns the value as
written with the spellings forgotten. Every grammar theorem about
`ListJson.parse` is a theorem about this parser
(`Rfc8259/ValueGrammar.lean`). -/
theorem parse_eq_listJson (s : String) (d : Nat) :
    parse s d = (ListJson.parse s d).map toValue := by
  have hs : Sim toValue (ws *>> parseValue d <<* ws) (ws *>> ListJson.parseValue d <<* ws) :=
    sim_seqLeft (sim_seqRight (sim_parseValue d))
  exact Rfc8259.ListJson.parseCompleteStr_sim hs s

end JsonValue
end Rfc8259
