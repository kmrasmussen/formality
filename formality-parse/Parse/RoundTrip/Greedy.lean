-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.RoundTrip
-- The package's own theory sees its own implementation: `Parse.Core`'s
-- procedures are not exposed (NOTES.md, "What is exposed, and why").
import all Parse.Core
-- Proofs here reduce core ByteArray bodies, which modules do not export:
-- visible to this file only.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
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
import all Init.Data.ByteArray.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString

public section

/-!
# Round-trip laws for greedy parsers: `RunsBefore`

`Parse.RoundTrip`'s `Runs p bs v` says `p` consumes exactly `bs` from *any*
cursor whose remaining input begins with `bs`, saying nothing about what
follows. For a parser built on `Parser.takeWhile` that is **false**: a greedy
scanner consumes every byte its predicate accepts, so its result is a function
of the input *and its suffix*. JSON's `number` over `"123"` returns `⟨123,0⟩`
while `printNumber ⟨12,0⟩` is `"12"`; HTTP's `token` over a method name runs on
into whatever `tchar` follows. A round-trip law for such a parser has to carry
a hypothesis about the next byte.

That hypothesis is a **predicate**, not a terminator byte:

```lean
def RunsBefore (p) (bs) (v) (bad : UInt8 → Bool) : Prop :=
  ∀ c, Sees c bs → c.pos + bs.size ≤ c.input.size →
    (∀ b, c.input[c.pos + bs.size]? = some b → bad b = false) →
    p.run c = .ok v (advCur c bs.size h)
```

Read: from any cursor seeing `bs`, **whose next byte after `bs` is either absent
(end of input) or rejected by `bad`**, `p` consumes exactly `bs` and yields `v`.
The `= some b → …` phrasing makes end of input the vacuous case for free, which
is exactly right: `takeWhileAux` stops at end of input too. A predicate rather
than a byte because a JSON array element needs *one of* `,` `]` `}` and
whitespace after it — a set, which composes without a case split.

`RunsBefore p bs v (fun _ => false)` is `Runs p bs v` (`runs_of_runsBefore_never`),
so the two are not rival notions.

Moved here from `Parse.Rfc.Rfc8259.Number` on 2026-11-12 (FP-wm6mdjn5), with
the `takeWhile` laws, so that `Rfc9112` states its head and chunk round
trips without importing JSON. Names unchanged, namespace `Parse.Rfc8259` →
`Parse`.
-/

namespace Parse

open Parse.Parser

/-! ## `RunsBefore` — `Runs` for greedy parsers -/

/-- `getElem?` on the right of an append. The counterpart of
`ba_getElem?_append_left`, needed to read the byte just past the first
component. -/
theorem ba_getElem?_append_right (a b : ByteArray) (k : Nat) (hk : k < b.size) :
    (a ++ b)[a.size + k]? = b[k]? := by
  have h1 : a.size + k < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [show (a ++ b)[a.size + k]? = some (a ++ b)[a.size + k] by simp,
      show b[k]? = some b[k] by simp]
  rw [ByteArray.getElem_append_right (by omega)]
  simp

/-- `RunsBefore p bs v bad` — `p` consumes exactly `bs` and yields `v`, from any
cursor that sees `bs` and whose *next* byte is absent or rejected by `bad`.

`Runs` is the special case where `bad` rejects everything (`fun _ => false`);
see `runs_of_runsBefore_never`. `@[expose]`d: a Prop specification — its
body is its meaning. -/
@[expose] def RunsBefore {α : Type} {b : Bool} (p : Parser b α) (bs : ByteArray) (v : α)
    (bad : UInt8 → Bool) : Prop :=
  ∀ (c : Cursor) (_ : Sees c bs) (h : c.pos + bs.size ≤ c.input.size),
    (∀ x, c.input[c.pos + bs.size]? = some x → bad x = false) →
    p.run c = .ok v (advCur c bs.size h)

/-- A `RunsBefore` with a vacuous side condition is a `Runs`. -/
theorem runs_of_runsBefore_never {α : Type} {b : Bool} {p : Parser b α} {bs v}
    (h : RunsBefore p bs v (fun _ => false)) : Runs p bs v :=
  fun c hs hle => h c hs hle (fun _ _ => rfl)

/-- Every `Runs` is a `RunsBefore` for any side condition — the guarantee is
just stronger. -/
theorem runsBefore_of_runs {α : Type} {b : Bool} {p : Parser b α} {bs v} {bad}
    (h : Runs p bs v) : RunsBefore p bs v bad :=
  fun c hs hle _ => h c hs hle

/-- Weaken the side condition along an implication between predicates. -/
theorem runsBefore_mono {α : Type} {b : Bool} {p : Parser b α} {bs v} {bad bad' : UInt8 → Bool}
    (himp : ∀ x, bad' x = false → bad x = false) (h : RunsBefore p bs v bad) :
    RunsBefore p bs v bad' :=
  fun c hs hle hb => h c hs hle (fun x hx => himp x (hb x hx))

/-- Transfer a `RunsBefore` along an equality of consumed bytes. -/
theorem runsBefore_congr {α : Type} {b : Bool} {p : Parser b α} {bs bs' : ByteArray} {v bad}
    (h : bs = bs') (hp : RunsBefore p bs v bad) : RunsBefore p bs' v bad := by
  subst h; exact hp

/-! ### Composition

`bind` is where the side condition earns its keep: the *first* parser's
lookahead obligation is discharged from the second parser's bytes, and only the
combined parser inherits an obligation about what follows both. -/

/-- `bind`, where the first parser is greedy. The first component's side
condition is discharged by the head of `bs2` when `bs2` is nonempty; when `bs2`
is empty the obligation passes outward unchanged. -/
theorem runsBefore_bind {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {bs1 bs2 : ByteArray} {v : α} {w : β} {bad1 bad2 : UInt8 → Bool}
    (hp : RunsBefore p bs1 v bad1) (hf : RunsBefore (f v) bs2 w bad2)
    (hhead : ∀ (x : UInt8), bs2[0]? = some x → bad1 x = false)
    (hempty : bs2.size = 0 → ∀ x, bad2 x = false → bad1 x = false) :
    RunsBefore (Parser.bind p f) (bs1 ++ bs2) w bad2 := by
  intro c hs hle hb
  rw [ByteArray.size_append] at hle
  have hle1 : c.pos + bs1.size ≤ c.input.size := by omega
  -- The first parser's obligation: the byte at `c.pos + bs1.size`.
  have hb1 : ∀ x, c.input[c.pos + bs1.size]? = some x → bad1 x = false := by
    intro x hx
    rcases Nat.eq_zero_or_pos bs2.size with h0 | h0
    · -- `bs2` empty: `c.pos + bs1.size = c.pos + (bs1 ++ bs2).size`, so the
      -- outer obligation applies directly.
      refine hempty h0 x (hb x ?_)
      rw [ByteArray.size_append, h0]
      simpa using hx
    · -- `bs2` nonempty: the byte there is `bs2[0]`, which `hhead` rejects.
      have hsee : c.input[c.pos + bs1.size]? = bs2[0]? := by
        have hh := hs bs1.size (by rw [ByteArray.size_append]; omega)
        have hr := ba_getElem?_append_right bs1 bs2 0 h0
        rw [show bs1.size + 0 = bs1.size by omega] at hr
        rw [hh, hr]
      rw [hsee] at hx
      exact hhead x hx
  show (match p.run c with
        | .ok a rest => (f a).run rest
        | .err e => .err e) = _
  rw [hp c (sees_prefix hs) hle1 hb1]
  have hs2 := sees_suffix hs (by rw [ByteArray.size_append]; omega)
  have hle2 : (advCur c bs1.size hle1).pos + bs2.size ≤ (advCur c bs1.size hle1).input.size := by
    simp only [advCur_pos, advCur_input]; omega
  have hb2 : ∀ x, (advCur c bs1.size hle1).input[(advCur c bs1.size hle1).pos + bs2.size]?
      = some x → bad2 x = false := by
    intro x hx
    refine hb x ?_
    rw [ByteArray.size_append]
    simp only [advCur_pos, advCur_input] at hx
    rw [show c.pos + (bs1.size + bs2.size) = c.pos + bs1.size + bs2.size by omega]
    exact hx
  simp only []
  rw [hf _ hs2 hle2 hb2]
  refine congrArg _ ?_
  refine cursor_ext rfl ?_
  simp only [advCur_pos, ByteArray.size_append]
  omega

theorem runsBefore_map {α β : Type} {b : Bool} {p : Parser b α} {bs v bad} (f : α → β)
    (h : RunsBefore p bs v bad) : RunsBefore (Parser.map f p) bs (f v) bad := by
  intro c hs hle hb
  simp only [Parser.map, h c hs hle hb]

theorem runsBefore_cast {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {bs v bad} (h : b1 = b2)
    (hp : RunsBefore p bs v bad) : RunsBefore (Parser.cast h p) bs v bad := hp

theorem runsBefore_weaken {α : Type} {p : Parser true α} {bs v bad}
    (hp : RunsBefore p bs v bad) : RunsBefore (Parser.weaken p) bs v bad := hp

theorem runsBefore_orElse_left {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {bs v bad} (hp : RunsBefore p bs v bad) :
    RunsBefore (Parser.orElse p q) bs v bad := by
  intro c hs hle hb
  simp only [Parser.orElse, hp c hs hle hb]

theorem runsBefore_orElse_right {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {bs v bad} (hq : RunsBefore q bs v bad)
    (hp : ∀ c : Cursor, Sees c bs → c.pos + bs.size ≤ c.input.size →
            ∃ e, p.run c = .err e) : RunsBefore (Parser.orElse p q) bs v bad := by
  intro c hs hle hb
  obtain ⟨e, he⟩ := hp c hs hle
  simp only [Parser.orElse, he, hq c hs hle hb]

/-- `optional p` consumes nothing when `p` fails. -/
theorem runsBefore_optional_none {α : Type} {b : Bool} {p : Parser b α} {bad}
    (hp : ∀ c : Cursor, ∃ e, p.run c = .err e) :
    RunsBefore (Parser.optional p) ByteArray.empty none bad :=
  runsBefore_of_runs (runs_optional_none hp)

/-- `optional p` runs `p` when `p` runs. -/
theorem runsBefore_optional_some {α : Type} {b : Bool} {p : Parser b α} {bs v bad}
    (hp : RunsBefore p bs v bad) : RunsBefore (Parser.optional p) bs (some v) bad := by
  intro c hs hle hb
  show (match p.run c with
        | .ok a rest => Result.ok (some a) rest
        | .err _ => Result.ok none c) = _
  rw [hp c hs hle hb]


/-! ## `takeWhile`, the greedy scanner

The lemma the whole file turns on. `takeWhileAux` walks forward while `pred`
holds and stops at the first rejection *or at end of input*, so its result is
determined by the accepted run **and the byte after it**. That is the concrete
form of the observation in the module header.

Stated over an index `i` into `ds` rather than by peeling `ds`, because the
cursor advances through a fixed `ds` — peeling would need `ds` itself to shrink,
which it does not. -/

/-- `ByteArray` extensionality via `getElem?`, which is what the `Sees`
development speaks in. A thin wrapper over `ByteArray.ext_getElem`; it exists
because every hypothesis in this file is phrased with `getElem?` (a
proof-carrying index breaks `rw` motives, per the `RoundTrip` module header). -/
theorem ba_ext_getElem? {a b : ByteArray} (hsize : a.size = b.size)
    (h : ∀ k, k < a.size → a[k]? = b[k]?) : a = b := by
  refine ByteArray.ext_getElem hsize (fun k hk hk' => ?_)
  have hh := h k hk
  rw [show a[k]? = some a[k] by simp [hk], show b[k]? = some b[k] by simp [hk']] at hh
  exact Option.some.inj hh

/-- Pushing `ds[i]` then taking `ds[i+1:]` is taking `ds[i:]`. The accumulator
step of `takeWhileAux_run`: one byte moves from the unscanned tail into the
accumulator, and the two sides stay equal. -/
theorem ba_push_append_extract (acc ds : ByteArray) (i : Nat) (hi : i < ds.size) :
    acc ++ ds.extract i ds.size = (acc.push ds[i]) ++ ds.extract (i + 1) ds.size := by
  refine ByteArray.ext_getElem ?_ (fun k hk hk' => ?_)
  · simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_push]
    omega
  · simp only [ByteArray.size_append, ByteArray.size_extract] at hk
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_push] at hk'
    by_cases hlt : k < acc.size
    · -- Both sides read out of the accumulator.
      rw [ByteArray.getElem_append_left hlt,
          ByteArray.getElem_append_left (i := k) (a := acc.push ds[i])
            (by simp only [ByteArray.size_push]; omega)]
      exact (Array.getElem_push_lt hlt).symm
    · rw [ByteArray.getElem_append_right (Nat.not_lt.mp hlt)]
      rw [ByteArray.getElem_extract]
      by_cases hk0 : k = acc.size
      · -- The byte that just moved: it is `ds[i]`, now the pushed element.
        subst hk0
        rw [ByteArray.getElem_append_left (i := acc.size) (a := acc.push ds[i])
              (by simp only [ByteArray.size_push]; omega)]
        rw [show ds[i + (acc.size - acc.size)]'(by omega) = ds[i] by congr 1; omega]
        exact Array.getElem_push_eq.symm
      · -- Both sides read out of the (differently offset) extracts.
        rw [ByteArray.getElem_append_right
              (a := acc.push ds[i]) (by simp only [ByteArray.size_push]; omega)]
        rw [ByteArray.getElem_extract]
        simp only [ByteArray.size_push]
        congr 1
        omega

/-- **`takeWhileAux` consumes exactly the accepted prefix.**

`i` is how far into `ds` the cursor already is, `acc` holds what has been scanned
so far. Induction is on `ds.size - i`, matching `takeWhileAux`'s own measure
translated into the fixed array `ds`. -/
private theorem takeWhileAux_run (pred : UInt8 → Bool) (ds : ByteArray)
    (hall : ∀ k, ∀ hk : k < ds.size, pred ds[k] = true) :
    ∀ (i : Nat) (acc : ByteArray) (c : Cursor),
      (∀ k, i ≤ k → k < ds.size → c.input[c.pos + (k - i)]? = ds[k]?) →
      (∀ x, c.input[c.pos + (ds.size - i)]? = some x → pred x = false) →
      ∀ (h : c.pos + (ds.size - i) ≤ c.input.size),
        takeWhileAux pred acc c
          = (acc ++ ds.extract i ds.size, advCur c (ds.size - i) h) := by
  intro i
  induction hd : (ds.size - i) generalizing i with
  | zero =>
    intro acc c hsee hstop h
    have hext : ds.extract i ds.size = ByteArray.empty := by
      refine ba_ext_getElem? ?_ (fun k hk => ?_)
      · simp only [ByteArray.size_extract, ByteArray.size_empty]; omega
      · simp only [ByteArray.size_extract] at hk; omega
    rw [takeWhileAux]
    by_cases hn : c.hasNext
    · have hlt : c.pos < c.input.size := by rw [Cursor.hasNext_iff] at hn; exact hn
      have hcur : c.input[c.pos + 0]? = some (c.curr hn) := by
        rw [Nat.add_zero, Cursor.curr]
        simp [hlt]
      rw [dite_eq_left hn, ite_eq_right (by rw [hstop _ hcur]; exact Bool.false_ne_true)]
      rw [hext, ba_append_empty]
      exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos, Nat.add_zero]))
    · rw [dite_eq_right hn, hext, ba_append_empty]
      exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos, Nat.add_zero]))
  | succ n ih =>
    intro acc c hsee hstop h
    have hi : i < ds.size := by omega
    have h0 := hsee i (Nat.le_refl i) hi
    simp only [Nat.sub_self, Nat.add_zero] at h0
    have hlt : c.pos < c.input.size := by omega
    have hn : c.hasNext = true := by rw [Cursor.hasNext_iff]; exact hlt
    have hcur : c.curr hn = ds[i] := by
      rw [show c.input[c.pos]? = some c.input[c.pos] by simp [hlt],
          show ds[i]? = some ds[i] by simp [hi]] at h0
      rw [Cursor.curr]; exact Option.some.inj h0
    rw [takeWhileAux, dite_eq_left hn, ite_eq_left (by rw [hcur]; exact hall i hi)]
    have hsub : ds.size - (i + 1) = n := by omega
    have hnext_le : (c.next hn).pos + n ≤ (c.next hn).input.size := by
      simp only [Cursor.next]; omega
    have hrec := ih (i + 1) hsub (acc.push (c.curr hn)) (c.next hn) ?_ ?_ hnext_le
    · rw [hrec]
      refine Prod.ext ?_ ?_
      · simp only []
        rw [hcur]
        exact (ba_push_append_extract acc ds i hi).symm
      · simp only []
        refine cursor_ext rfl ?_
        simp only [advCur_pos, Cursor.next]
        omega
    · intro k hik hk
      have hk2 := hsee k (by omega) hk
      have hidx : (c.next hn).pos + (k - (i + 1)) = c.pos + (k - i) := by
        simp only [Cursor.next]; omega
      rw [hidx]
      simpa [Cursor.next] using hk2
    · intro x hx
      refine hstop x ?_
      simp only [Cursor.next] at hx
      rw [show c.pos + (n + 1) = c.pos + 1 + n by omega]
      exact hx

/-- `ds.extract 0 ds.size = ds`. -/
theorem ba_extract_all (ds : ByteArray) : ds.extract 0 ds.size = ds := by
  refine ByteArray.ext_getElem ?_ (fun k hk hk' => ?_)
  · simp only [ByteArray.size_extract]; omega
  · rw [ByteArray.getElem_extract]
    congr 1
    omega

/-- **`takeWhile` runs its accepted run.** The `RunsBefore` form: every byte of
`ds` is accepted, and whatever follows is rejected (or absent). -/
theorem runsBefore_takeWhile (pred : UInt8 → Bool) (ds : ByteArray)
    (hall : ∀ k, ∀ hk : k < ds.size, pred ds[k] = true) :
    RunsBefore (Parser.takeWhile pred) ds ds pred := by
  intro c hs hle hb
  show (let (b, rest) := takeWhileAux pred ByteArray.empty c; Result.ok b rest) = _
  rw [takeWhileAux_run pred ds hall 0 ByteArray.empty c
        (fun k _ hk => by simpa using hs k hk)
        (by intro x hx; exact hb x (by simpa using hx))
        (by simpa using hle)]
  simp only []
  rw [ba_extract_all, ba_empty_append]
  exact congrArg _ (advCur_congr (Nat.sub_zero _))

/-- **`takeWhile1` runs its accepted run**, provided the run is nonempty. -/
theorem runsBefore_takeWhile1 (pred : UInt8 → Bool) (e : String) (ds : ByteArray)
    (hne : 0 < ds.size) (hall : ∀ k, ∀ hk : k < ds.size, pred ds[k] = true) :
    RunsBefore (Parser.takeWhile1 pred e) ds ds pred := by
  intro c hs hle hb
  obtain ⟨hn, hcur⟩ := curr_of_sees hs hne hle
  show (if h : c.hasNext then
          if pred (c.curr h) then
            (let (b, rest) := takeWhileAux pred (ByteArray.empty.push (c.curr h)) (c.next h)
             Result.ok b rest)
          else .err { pos := c.pos, expected := e }
        else .err { pos := c.pos, expected := e ++ " (got end of input)" }) = _
  rw [dite_eq_left hn, ite_eq_left (by rw [hcur]; exact hall 0 hne)]
  have hnext_le : (c.next hn).pos + (ds.size - 1) ≤ (c.next hn).input.size := by
    simp only [Cursor.next]; omega
  rw [takeWhileAux_run pred ds hall 1 (ByteArray.empty.push (c.curr hn)) (c.next hn)
        ?see ?stop hnext_le]
  · simp only []
    have hval : ByteArray.empty.push (c.curr hn) ++ ds.extract 1 ds.size = ds := by
      have hpa := ba_push_append_extract ByteArray.empty ds 0 hne
      rw [ba_empty_append, ba_extract_all] at hpa
      rw [hcur] at *
      exact hpa.symm
    have hcursor : advCur (c.next hn) (ds.size - 1) hnext_le = advCur c ds.size hle :=
      cursor_ext rfl (by simp only [advCur_pos, Cursor.next]; omega)
    rw [hval, hcursor]
  case see =>
    intro k hik hk
    have hk2 := hs k hk
    have hidx : (c.next hn).pos + (k - 1) = c.pos + k := by
      simp only [Cursor.next]; omega
    rw [hidx]
    simpa [Cursor.next] using hk2
  case stop =>
    intro x hx
    refine hb x ?_
    simp only [Cursor.next] at hx
    rw [show c.pos + ds.size = c.pos + 1 + (ds.size - 1) by omega]
    exact hx

/-! ## `take`, the counted scanner -/

/-- `Parser.takeAux` from index `i` of `ds` collects the rest of `ds`. -/
private theorem takeAux_run (ds : ByteArray) :
    ∀ (i : Nat) (acc : ByteArray) (c : Cursor),
      (∀ k, i ≤ k → k < ds.size → c.input[c.pos + (k - i)]? = ds[k]?) →
      ∀ (h : c.pos + (ds.size - i) ≤ c.input.size),
        Parser.takeAux (ds.size - i) acc c
          = .ok (acc ++ ds.extract i ds.size) (advCur c (ds.size - i) h) := by
  intro i
  induction hd : (ds.size - i) generalizing i with
  | zero =>
    intro acc c _ h
    have hext : ds.extract i ds.size = ByteArray.empty := by
      refine ba_ext_getElem? ?_ (fun k hk => ?_)
      · simp only [ByteArray.size_extract, ByteArray.size_empty]; omega
      · simp only [ByteArray.size_extract] at hk; omega
    rw [Parser.takeAux, hext, ba_append_empty]
    exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos, Nat.add_zero]))
  | succ n ih =>
    intro acc c hsee h
    have hi : i < ds.size := by omega
    have h0 := hsee i (Nat.le_refl i) hi
    simp only [Nat.sub_self, Nat.add_zero] at h0
    have hlt : c.pos < c.input.size := by omega
    have hn : c.hasNext = true := by rw [Cursor.hasNext_iff]; exact hlt
    have hcur : c.curr hn = ds[i] := by
      rw [show c.input[c.pos]? = some c.input[c.pos] by simp [hlt],
          show ds[i]? = some ds[i] by simp [hi]] at h0
      rw [Cursor.curr]; exact Option.some.inj h0
    rw [Parser.takeAux, dite_eq_left hn]
    have hsub : ds.size - (i + 1) = n := by omega
    have hnext_le : (c.next hn).pos + n ≤ (c.next hn).input.size := by
      simp only [Cursor.next]; omega
    have hrec := ih (i + 1) hsub (acc.push (c.curr hn)) (c.next hn) ?_ hnext_le
    · rw [hrec, hcur, ← ba_push_append_extract acc ds i hi]
      refine congrArg _ (cursor_ext rfl ?_)
      simp only [advCur_pos, Cursor.next]; omega
    · intro k hik hk
      have hk2 := hsee k (by omega) hk
      have hidx : (c.next hn).pos + (k - (i + 1)) = c.pos + (k - i) := by
        simp only [Cursor.next]; omega
      rw [hidx]
      simpa [Cursor.next] using hk2

/-- **`take`, as a `Runs` fact**: on a cursor that sees `ds`, `take ds.size` returns
exactly `ds` and stops after it. (Moved from formality-rfc9112's `Chunked`,
2026-11-15, FP-dza201wz: it unfolds `takeAux`, which only this package sees.) -/
theorem runs_take (ds : ByteArray) : Runs (Parser.take ds.size) ds ds := by
  intro c hs hle
  show Parser.takeAux ds.size ByteArray.empty c = _
  have := takeAux_run ds 0 ByteArray.empty c (fun k _ hk => by simpa using hs k hk)
    (by simpa using hle)
  simp only [Nat.sub_zero] at this
  rw [this, ba_empty_append, show ds.extract 0 ds.size = ds from
    ba_ext_getElem? (by simp) (fun k hk => by simp at hk ⊢)]

/-! ## `optional` after a greedy scanner -/

/-- **`optional p` consumes nothing, given a side condition that makes `p`
fail.** The `RunsBefore` form of `runs_optional_none`: rather than requiring `p`
to fail everywhere (which is false for the `.` and `e` branches of JSON's
`number`), it requires `p` to fail wherever the next byte is rejected by `bad`.

This is the shape every `optional` after a greedy scanner needs, and stating it
once keeps each use from re-deriving the `Parser.optional` unfolding. -/
theorem runsBefore_optional_none_at {α : Type} {b : Bool} {p : Parser b α}
    {bad : UInt8 → Bool}
    (hp : ∀ c : Cursor, (∀ x, c.input[c.pos]? = some x → bad x = false) →
            ∃ e, p.run c = .err e) :
    RunsBefore (Parser.optional p) ByteArray.empty none bad := by
  intro c _ hle hb
  have hb' : ∀ x, c.input[c.pos]? = some x → bad x = false := by
    intro x hx
    refine hb x ?_
    rw [show c.pos + ByteArray.empty.size = c.pos from rfl]
    exact hx
  obtain ⟨e, he⟩ := hp c hb'
  show (match p.run c with
        | .ok a rest => Result.ok (some a) rest
        | .err _ => Result.ok none c) = _
  rw [he]
  show Result.ok none c = _
  exact congrArg _ (cursor_ext rfl (by simp only [advCur_pos]; rfl))

end Parse
