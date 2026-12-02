-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Shape
public import Spec
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop

public section
@[expose] section

/-
  ApiCompat.Compatible — when may an old peer talk to a new one?

  **Version skew is schema evolution on the wire.** A browser holding last
  week's script talks to this week's server; a mobile client that has not
  updated talks to every server after it. Two directions, two readers:

  | direction | writer | reader | the question |
  |---|---|---|---|
  | request  | an OLD client | the NEW server (`Reader.server`) | is every value valid under the old input shape admitted under the new? |
  | response | the NEW server | an OLD client (`Reader.client`) | is every value valid under the new output shape decoded by the old? |

  One checker answers both, because both are the same question with the
  shapes in different seats: `problems fuel r src tgt` lists every way a value
  `Emits src` might fail `Accept r tgt`. **The list IS the checker** — there
  is no separate boolean that could agree with the explanation by convention.
  `compatible` is "the list is empty", and `problems_sound` proves that an
  empty list means no value is refused:

  ```
  problems n r src tgt = [] → Emits src v → Accept r tgt v
  ```

  So a request change is compatible iff `problems _ .server old new = []`,
  and a response change iff `problems _ .client new old = []`.

  ## Sound, not complete

  An empty list is a proof. A non-empty list is a refusal that MAY be
  conservative: a field the target declares and an open-world source does not
  is refused even when the target's shape is `any`, and a fuel exhaustion is
  reported as `.depth` rather than guessed. Conservative is the right
  direction for a gate: a false alarm costs a human a look, a false pass
  costs a client.

  ## What the theorem is about, and what it is not

  It is about ACCEPTANCE: the old reader does not refuse. It is not about
  MEANING. An optional response field the new server stopped sending is
  accepted by an old client — as `none`. That is information loss, not a
  crash, and a gate reports it as a note rather than a break
  (`ApiCompat.shapeNotes`, in `ApiCompat.Report`). A theorem that claimed more
  would be false.
-/

open Rfc8259 (JsonValue)

namespace ApiCompat

/-! ## Where in a value, and what went wrong -/

/-- One step into a JSON value. -/
inductive Seg where
  | field (name : String)
  | item
  | alt (index : Nat)
  deriving DecidableEq, Repr

/-- `.unlocked[].term` -/
def Seg.render : Seg → String
  | .field n => "." ++ n
  | .item => "[]"
  | .alt i => s!"<alt {i}>"

/-- What the source may send that the target reader refuses. Phrased from the
source/target seats; `Breach.describe` turns it into words for a direction. -/
inductive Breach where
  /-- Different kinds of JSON (`integer` vs `string`). -/
  | kind (src tgt : String)
  /-- The source may send these strings; the target's enumeration lacks them. -/
  | enumCases (cases : List String)
  /-- The source sends any string; the target is an enumeration. -/
  | enumOpened
  /-- The source's integer range is wider than the target's. -/
  | range (src tgt : Option Int × Option Int)
  /-- The target requires a field the source may omit. -/
  | missing
  /-- The source may send a field the target refuses as unknown. -/
  | unknown
  /-- The source is open-world, so it may carry ANY key, and the target refuses
  unknown keys. -/
  | openSource
  /-- The source is open-world and does not declare this field, so it may send
  anything under it. Conservative: refused even if the target would accept. -/
  | undeclaredOpen
  /-- No alternative of the target accepts this source. -/
  | noAlternative
  /-- The checker ran out of fuel. Never happens with `compatible`'s fuel; a
  refusal rather than a guess if it ever does. -/
  | depth
  deriving DecidableEq, Repr

/-- A breach at a path. -/
structure Problem where
  path : List Seg
  breach : Breach
  deriving DecidableEq, Repr

def Problem.under (s : Seg) (p : Problem) : Problem := { p with path := s :: p.path }

/-! ## The checker -/

/-- Problems for each declared field of the TARGET, given the source's fields. -/
def Fields.targetProblems : Fields → (Shape → Shape → List Problem) → Fields → Extra →
    List Problem
  | .nil, _, _, _ => []
  | .cons n rb sb rest, rec, fa, ea =>
      (match fa.find? n with
       | some (ra, sa) =>
           (if rb && !ra then [⟨[.field n], .missing⟩] else []) ++
           (rec sa sb).map (·.under (.field n))
       | none =>
           (if rb then [⟨[.field n], .missing⟩] else []) ++
           (if ea = .open then [⟨[.field n], .undeclaredOpen⟩] else []))
      ++ targetProblems rest rec fa ea

/-- The source's fields the target does not declare. -/
def Fields.undeclaredIn (fb : Fields) : Fields → List Problem
  | .nil => []
  | .cons n _ _ rest =>
      (if fb.declares n then [] else [⟨[.field n], .unknown⟩]) ++ undeclaredIn fb rest

/-- Every alternative of the source must fit the target. -/
def Alts.eachFits (f : Shape → List Problem) : Nat → Alts → List Problem
  | _, .nil => []
  | i, .cons s rest => (f s).map (·.under (.alt i)) ++ eachFits f (i + 1) rest

/-- Some alternative of the target takes the source whole. -/
def Alts.someTakes (f : Shape → List Problem) : Alts → Bool
  | .nil => false
  | .cons s rest => (f s).isEmpty || someTakes f rest

def rangeProblems (lo hi lo' hi' : Option Int) : List Problem :=
  let loOk := match lo' with
    | none => true
    | some l' => match lo with | some l => decide (l' ≤ l) | none => false
  let hiOk := match hi' with
    | none => true
    | some h' => match hi with | some h => decide (h ≤ h') | none => false
  if loOk && hiOk then [] else [⟨[], .range (lo, hi) (lo', hi')⟩]

def enumProblems : Option (List String) → Option (List String) → List Problem
  | _, none => []
  | none, some _ => [⟨[], .enumOpened⟩]
  | some src, some tgt =>
      match src.filter (fun c => !tgt.contains c) with
      | [] => []
      | extra => [⟨[], .enumCases extra⟩]

/-- **Every way a value the source emits may be refused by `r` reading it as
the target.** Fuel bounds the recursion; `compatible` supplies enough. -/
def problems : Nat → Reader → Shape → Shape → List Problem
  | 0, _, _, _ => [⟨[], .depth⟩]
  | n + 1, r, a, b =>
    match a, b with
    | _, .any => []
    | .oneOf as, _ => as.eachFits (fun s => problems n r s b) 0
    | _, .oneOf bs => if bs.someTakes (fun s => problems n r a s) then [] else [⟨[], .noAlternative⟩]
    | .null, .null => []
    | .bool, .bool => []
    | .num, .num => []
    | .int _ _, .num => []
    | .int lo hi, .int lo' hi' => rangeProblems lo hi lo' hi'
    | .str e, .str e' => enumProblems e e'
    | .arr x, .arr y => (problems n r x y).map (·.under .item)
    | .obj fa ea, .obj fb eb =>
        fb.targetProblems (problems n r) fa ea ++
        (if eb.refuses r then
          (if ea = .open then [⟨[], .openSource⟩] else []) ++ fb.undeclaredIn fa
         else [])
    | a, b => [⟨[], .kind a.head b.head⟩]

/-- The checker, with enough fuel: every step strips a node from one side. -/
def problemsFor (r : Reader) (src tgt : Shape) : List Problem :=
  problems (src.size + tgt.size + 1) r src tgt

/-- A reader `r` of `tgt` accepts everything a writer of `src` may send. -/
def compatible (r : Reader) (src tgt : Shape) : Bool := (problemsFor r src tgt).isEmpty

/-! ## Soundness -/

private theorem eachFits_nil {f : Shape → List Problem} :
    ∀ {i : Nat} {as : Alts}, as.eachFits f i = [] → ∀ v, AltsAccept .server as v →
      ∃ s, f s = [] ∧ Accept .server s v
  | _, .nil, _, _, h => by simp [AltsAccept] at h
  | i, .cons s rest, he, v, ha => by
    simp only [Alts.eachFits, List.append_eq_nil_iff, List.map_eq_nil_iff] at he
    simp only [AltsAccept] at ha
    rcases ha with ha | ha
    · exact ⟨s, he.1, ha⟩
    · exact eachFits_nil he.2 v ha

private theorem someTakes_true {f : Shape → List Problem} {r : Reader} {v : JsonValue} :
    ∀ {bs : Alts}, bs.someTakes f = true → (∀ s, f s = [] → Accept r s v) → AltsAccept r bs v
  | .nil, h, _ => by simp [Alts.someTakes] at h
  | .cons s rest, h, k => by
    simp only [Alts.someTakes, Bool.or_eq_true, List.isEmpty_iff] at h
    simp only [AltsAccept]
    rcases h with h | h
    · exact .inl (k s h)
    · exact .inr (someTakes_true h k)

private theorem targetProblems_nil {rec : Shape → Shape → List Problem} {r : Reader}
    {fa : Fields} {ea : Extra} {v : JsonValue}
    (hfa : FieldsAccept .server fa v)
    (hclosed : ea ≠ .open → ∀ k x, field? v k = some x → fa.declares k = true)
    (ih : ∀ sa sb x, rec sa sb = [] → Accept .server sa x → Accept r sb x) :
    ∀ {fb : Fields}, fb.targetProblems rec fa ea = [] → FieldsAccept r fb v
  | .nil, _ => by simp [FieldsAccept]
  | .cons n rb sb rest, h => by
    simp only [Fields.targetProblems, List.append_eq_nil_iff] at h
    obtain ⟨hn, hrest⟩ := h
    simp only [FieldsAccept]
    refine ⟨?_, ?_, targetProblems_nil hfa hclosed ih hrest⟩
    · intro hrb
      cases hf : fa.find? n with
      | none => rw [hf] at hn; simp [hrb] at hn
      | some p =>
        obtain ⟨ra, sa⟩ := p
        rw [hf] at hn
        simp only [List.append_eq_nil_iff] at hn
        have hra : ra = true := by
          cases ra <;> simp_all
        exact (FieldsAccept.of_find hfa hf).1 hra
    · intro x hx
      cases hf : fa.find? n with
      | none =>
        rw [hf] at hn
        simp only [List.append_eq_nil_iff] at hn
        have hopen : ea ≠ .open := by
          intro he; simp [he] at hn
        have := hclosed hopen n x hx
        simp [Fields.declares, hf] at this
      | some p =>
        obtain ⟨ra, sa⟩ := p
        rw [hf] at hn
        simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at hn
        exact ih sa sb x hn.2 ((FieldsAccept.of_find hfa hf).2 x hx)

private theorem undeclaredIn_nil {fb : Fields} :
    ∀ {fa : Fields}, fb.undeclaredIn fa = [] → ∀ k, fa.declares k = true → fb.declares k = true
  | .nil, _, k, hk => by simp [Fields.declares, Fields.find?] at hk
  | .cons n _ _ rest, h, k, hk => by
    simp only [Fields.undeclaredIn, List.append_eq_nil_iff] at h
    simp only [Fields.declares, Fields.find?] at hk
    split at hk
    · subst_vars
      cases hd : fb.declares k
      · simp [hd] at h
      · rfl
    · exact undeclaredIn_nil h.2 k hk

private theorem refuses_server_of_ne_open {e : Extra} (h : e ≠ .open) : e.refuses .server = true := by
  cases e <;> simp_all [Extra.refuses]

private theorem rangeProblems_nil {lo hi lo' hi' : Option Int} {m : Int}
    (h : rangeProblems lo hi lo' hi' = [])
    (hlo : ∀ l, lo = some l → l ≤ m) (hhi : ∀ x, hi = some x → m ≤ x) :
    (∀ l, lo' = some l → l ≤ m) ∧ (∀ x, hi' = some x → m ≤ x) := by
  cases lo' <;> cases hi' <;> cases lo <;> cases hi <;>
    simp_all [rangeProblems] <;> omega

private theorem enumProblems_nil {e e' : Option (List String)} {s : String}
    (h : enumProblems e e' = []) (hs : ∀ l, e = some l → s ∈ l) : ∀ l, e' = some l → s ∈ l := by
  intro l hl
  subst hl
  cases e with
  | none => simp [enumProblems] at h
  | some src =>
    simp only [enumProblems] at h
    split at h
    · rename_i hf
      have hsrc := hs src rfl
      have : ¬ (s ∈ List.filter (fun c => !l.contains c) src) := by rw [hf]; simp
      simp only [List.mem_filter, Bool.not_eq_true', not_and] at this
      have := this hsrc
      simpa using this
    · simp at h

private theorem accept_obj {r : Reader} {fa fb : Fields} {ea eb : Extra} {v : JsonValue}
    {rec : Shape → Shape → List Problem}
    (ih : ∀ sa sb x, rec sa sb = [] → Accept .server sa x → Accept r sb x)
    (h : fb.targetProblems rec fa ea ++
        (if eb.refuses r then
          (if ea = .open then [⟨[], .openSource⟩] else []) ++ fb.undeclaredIn fa
         else []) = [])
    (ha : Emits (.obj fa ea) v) : Accept r (.obj fb eb) v := by
  simp only [Emits, Accept] at ha
  obtain ⟨hobj, hfa, hcl⟩ := ha
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨ht, hu⟩ := h
  have hclosed : ea ≠ .open → ∀ k x, field? v k = some x → fa.declares k = true :=
    fun hne => hcl (refuses_server_of_ne_open hne)
  simp only [Accept]
  refine ⟨hobj, targetProblems_nil hfa hclosed ih ht, ?_⟩
  intro href k x hx
  rw [ite_eq_left href] at hu
  simp only [List.append_eq_nil_iff] at hu
  obtain ⟨hopen, hund⟩ := hu
  have hne : ea ≠ .open := by intro he; simp [he] at hopen
  exact undeclaredIn_nil hund k (hclosed hne k x hx)

private theorem accept_arr {r : Reader} {x y : Shape} {v : JsonValue}
    {rec : Shape → Shape → List Problem}
    (ih : ∀ x' : JsonValue, rec x y = [] → Accept .server x x' → Accept r y x')
    (h : (rec x y).map (·.under .item) = []) (ha : Emits (.arr x) v) : Accept r (.arr y) v := by
  simp only [Emits, Accept] at ha ⊢
  obtain ⟨xs, hv, hall⟩ := ha
  exact ⟨xs, hv, fun e he => ih e (List.map_eq_nil_iff.mp h) (hall e he)⟩

/-- **The soundness theorem.** If the checker finds no problem, then every
value a writer of `a` may send is accepted by reader `r` reading it as `b`. -/
theorem problems_sound : ∀ (n : Nat) (r : Reader) (a b : Shape) (v : JsonValue),
    problems n r a b = [] → Emits a v → Accept r b v
  | 0, _, _, _, _, h, _ => by simp [problems] at h
  | n + 1, r, a, b, v, h, ha => by
    have ih := problems_sound n r
    cases b with
    | any => simp [Accept]
    | oneOf bs =>
      cases a with
      | oneOf as =>
        simp only [problems] at h
        obtain ⟨s, hs, hsv⟩ := eachFits_nil h v ha
        exact ih s _ v hs hsv
      | _ =>
        simp only [problems] at h
        split at h
        · rename_i hk
          exact someTakes_true hk fun s hs => ih _ s v hs ha
        · simp at h
    | _ =>
      cases a with
      | oneOf as =>
        simp only [problems] at h
        obtain ⟨s, hs, hsv⟩ := eachFits_nil h v ha
        exact ih s _ v hs hsv
      | _ =>
        all_goals
          simp only [problems] at h
          first
          | (simp at h; done)
          | (simp only [Emits, Accept] at ha ⊢; exact ha)
          | (simp only [Emits, Accept] at ha ⊢
             obtain ⟨d, m, hv, _, _, _⟩ := ha
             exact ⟨_, hv⟩)
          | (simp only [Emits, Accept] at ha ⊢
             obtain ⟨d, m, hv, hi, hlo, hhi⟩ := ha
             exact ⟨d, m, hv, hi, rangeProblems_nil h hlo hhi⟩)
          | (simp only [Emits, Accept] at ha ⊢
             obtain ⟨s, hv, hs⟩ := ha
             exact ⟨s, hv, enumProblems_nil h hs⟩)
          | exact accept_arr (fun x' hx hxa => ih _ _ x' hx hxa) h ha
          | exact accept_obj (fun sa sb x hx hxa => ih sa sb x hx hxa) h ha

/-- The checker, sound: `compatible r src tgt` means no value is refused. -/
theorem compatible_sound {r : Reader} {src tgt : Shape} (h : compatible r src tgt = true)
    {v : JsonValue} (hv : Emits src v) : Accept r tgt v :=
  problems_sound _ r src tgt v (List.isEmpty_iff.mp h) hv

/-! ## Teeth: the plausible wrong checkers, rejected

A checker is a function from a reader and two shapes to a verdict. The property
that matters is that it is SOUND — a `true` verdict means nothing is refused —
and the evidence that the property says something is a wrong checker that it
provably rejects. Three wrong checkers below, each one somebody would write. -/

namespace Teeth

/-- A one-member object. -/
def single (k : String) (x : JsonValue) : JsonValue := .obj [(k, x)]

theorem single_field (k : String) (x : JsonValue) (k' : String) :
    field? (single k x) k' = if k = k' then some x else none := by
  by_cases hk : k = k'
  · subst hk; simp [field?, single, JsonValue.lookup_obj]
  · simp [field?, single, JsonValue.lookup_obj, hk]

/-- A compatibility checker. -/
abbrev Checker := Reader → Shape → Shape → Bool

/-- Soundness: a `true` verdict means every value the source emits is accepted
by the reader as the target. -/
def Sound (c : Checker) : Prop :=
  ∀ r a b v, c r a b = true → Emits a v → Accept r b v

theorem compatible_isSound : Sound compatible :=
  fun _ _ _ _ h hv => compatible_sound h hv

/-- **Wrong checker 1: field names.** "Every field the old type has is still
there, and the kinds match." The check a hand-written API linter does first,
and the one that misses an enum widening, a type change under a kept name, and
`optional → required`. -/
def namesOnly : Checker := fun _ a b =>
  match a, b with
  | .obj fa _, .obj fb _ => fb.toList.all (fun (n, _, _) => fa.declares n)
  | a, b => a.head == b.head

mutual
/-- Forget enumerations and integer bounds: what is left is JSON Schema's
`type` keyword alone. -/
def eraseShape : Shape → Shape
  | .str _ => .str none
  | .int _ _ => .int none none
  | .arr i => .arr (eraseShape i)
  | .obj fs e => .obj (eraseFields fs) e
  | .oneOf as => .oneOf (eraseAlts as)
  | s => s
def eraseFields : Fields → Fields
  | .nil => .nil
  | .cons n r s rest => .cons n r (eraseShape s) (eraseFields rest)
def eraseAlts : Alts → Alts
  | .nil => .nil
  | .cons s rest => .cons (eraseShape s) (eraseAlts rest)
end

/-- **Wrong checker 2: JSON types only.** The real checker, run on shapes with
enumerations and integer formats erased — what a checker that compares
JSON Schema `type` keywords does. It calls a new response enum case additive
(it is breaking: the old decoder refuses the string) and `Int → Nat` on a
request field a no-op (it is breaking: the new server refuses `-1`). -/
def typesOnly : Checker := fun r a b => compatible r (eraseShape a) (eraseShape b)

/-- A response whose `phase` gained a case: `{"phase": "archived"}`. -/
def phaseObj (cases : List String) : Shape :=
  .obj (.cons "phase" true (.str (some cases)) .nil) .closed

/-- `{"phase": "archived"}`. (Over `Lean.Json` it had to be built from the tree
map directly so its lookups were provable from `Std.TreeMap`'s lemmas; a member
list is its own lookup.) -/
def archived : JsonValue := single "phase" (.str "archived")

theorem archived_field (k : String) :
    field? archived k = if "phase" = k then some (.str "archived") else none :=
  single_field _ _ _

theorem archived_phase : field? archived "phase" = some (.str "archived") := by
  rw [archived_field]; simp

theorem archived_new : Emits (phaseObj ["active", "archived"]) archived := by
  simp only [Emits, Accept, phaseObj, FieldsAccept, Extra.refuses]
  refine ⟨⟨_, rfl, by decide⟩, ⟨fun _ => by rw [archived_phase]; rfl, fun x hx => ?_, trivial⟩, ?_⟩
  · rw [archived_phase] at hx; cases hx
    exact ⟨"archived", rfl, fun l hl => by cases hl; simp⟩
  · intro _ k x hx
    rw [archived_field] at hx
    by_cases hk : "phase" = k
    · subst hk; simp [Fields.declares, Fields.find?]
    · simp [hk] at hx

theorem archived_refused_by_old : ¬ Accept .client (phaseObj ["active"]) archived := by
  simp only [Accept, phaseObj, FieldsAccept]
  intro ⟨_, ⟨_, h, _⟩, _⟩
  obtain ⟨s, hs, hin⟩ := h _ archived_phase
  cases hs
  simpa using hin _ rfl

/-- The `Spec`: soundness, with the names-only checker as the counter. -/
def compatibleSpec : Formality.Spec Checker where
  prop := Sound
  impl := compatible
  satisfies := compatible_isSound
  counter := namesOnly
  rejects := fun h =>
    archived_refused_by_old
      (h .client (phaseObj ["active", "archived"]) (phaseObj ["active"]) archived
        (by rfl) archived_new)

theorem typesOnly_unsound_enum : ¬ Sound typesOnly := fun h =>
  archived_refused_by_old
    (h .client (phaseObj ["active", "archived"]) (phaseObj ["active"]) archived
      (by rfl) archived_new)

/-- A request field `n`, as an integer of the given format. -/
def countObj (lo : Option Int) : Shape :=
  .obj (.cons "n" true (.int lo none) .nil) .closed

/-- `{"n": -1}`. -/
def minusOne : JsonValue := single "n" (.num ⟨-1, 0⟩)

theorem minusOne_field (k : String) :
    field? minusOne k = if "n" = k then some (.num ⟨-1, 0⟩) else none :=
  single_field _ _ _

/-- An old client of an `Int` field sends `-1`. -/
theorem minusOne_old : Emits (countObj none) minusOne := by
  simp only [Emits, Accept, countObj, FieldsAccept, Extra.refuses]
  refine ⟨⟨_, rfl, by decide⟩, ⟨fun _ => by rw [minusOne_field]; rfl, fun x hx => ?_, trivial⟩, ?_⟩
  · rw [minusOne_field] at hx; simp at hx; subst hx
    exact ⟨⟨-1, 0⟩, -1, rfl, rfl, by simp, by simp⟩
  · intro _ k x hx
    rw [minusOne_field] at hx
    by_cases hk : "n" = k
    · subst hk; simp [Fields.declares, Fields.find?]
    · simp [hk] at hx

/-- The new server, whose field is now a `Nat`, refuses it. -/
theorem minusOne_refused_by_nat : ¬ Accept .server (countObj (some 0)) minusOne := by
  simp only [Accept, countObj, FieldsAccept]
  intro ⟨_, ⟨_, h, _⟩, _⟩
  rw [minusOne_field] at h
  obtain ⟨d, m, hm, hi, hlo, _⟩ := h (.num ⟨-1, 0⟩) (by simp)
  cases hm
  have hm' : m = -1 := by
    have : Json.integral? ⟨-1, 0⟩ = some (-1) := rfl
    rw [this] at hi; cases hi; rfl
  have := hlo 0 rfl
  omega

/-- `Int → Nat` on a request field is invisible to a types-only checker. -/
theorem typesOnly_unsound_format : ¬ Sound typesOnly := fun h =>
  minusOne_refused_by_nat
    (h .server (countObj none) (countObj (some 0)) minusOne (by rfl) minusOne_old)

/-- And the real checker refuses both changes, naming the breach. -/
theorem compatible_refuses_enum_case :
    problemsFor .client (phaseObj ["active", "archived"]) (phaseObj ["active"]) =
      [⟨[.field "phase"], .enumCases ["archived"]⟩] := by rfl

theorem compatible_refuses_narrowing :
    problemsFor .server (countObj none) (countObj (some 0)) =
      [⟨[.field "n"], .range (none, none) (some 0, none)⟩] := by rfl

end Teeth


/-! ## Composition: request edges compose, response edges do not

The version graph of the long-term design is a chain or DAG of released
surfaces. Whether "compatible with the previous release" is enough depends on
the direction, and the answer is different for the two. -/

/-- **Requests compose.** The server reads both seats, so compatibility is
inclusion of `Emits`, which is transitive: a client two releases old is served
if each step was compatible. -/
theorem request_compose {a b c : Shape} (hab : compatible .server a b = true)
    (hbc : compatible .server b c = true) {v : JsonValue} (hv : Emits a v) : Emits c v :=
  compatible_sound hbc (compatible_sound hab hv)

namespace Teeth

/-- v1: an optional `s` with one case. -/
def r1 : Shape := .obj (.cons "s" false (.str (some ["x"])) .nil) .closed
/-- v2: `s` dropped (old clients read it as absent: compatible). -/
def r2 : Shape := .obj .nil .closed
/-- v3: `s` back, with a second case (v2's clients ignore it: compatible). -/
def r3 : Shape := .obj (.cons "s" true (.str (some ["x", "y"])) .nil) .closed

theorem r3_r2 : compatible .client r3 r2 = true := by rfl
theorem r2_r1 : compatible .client r2 r1 = true := by rfl
theorem r3_r1 : compatible .client r3 r1 = false := by rfl

/-- **Responses do not compose.** v3 is compatible with v2's clients and v2
with v1's, yet v3 sends `{"s": "y"}`, which v1's clients refuse. So a server
must be checked against EVERY surface a live client may still hold, not only
against the previous release — the version graph cannot be validated edge by
edge in the response direction. -/
theorem response_not_compose :
    compatible .client r3 r2 = true ∧ compatible .client r2 r1 = true ∧
    Emits r3 (single "s" (.str "y")) ∧ ¬ Accept .client r1 (single "s" (.str "y")) := by
  refine ⟨r3_r2, r2_r1, ?_, ?_⟩
  · simp only [Emits, Accept, r3, FieldsAccept, Extra.refuses]
    refine ⟨⟨_, rfl, by decide⟩, ⟨fun _ => by rw [single_field]; rfl, fun x hx => ?_, trivial⟩, ?_⟩
    · rw [single_field] at hx; simp at hx; subst hx
      exact ⟨"y", rfl, fun l hl => by cases hl; simp⟩
    · intro _ k x hx
      rw [single_field] at hx
      by_cases hk : "s" = k
      · subst hk; simp [Fields.declares, Fields.find?]
      · simp [hk] at hx
  · simp only [Accept, r1, FieldsAccept]
    intro ⟨_, ⟨_, h, _⟩, _⟩
    obtain ⟨s, hs, hin⟩ := h (.str "y") (by rw [single_field]; simp)
    cases hs
    simpa using hin _ rfl

end Teeth

end ApiCompat
