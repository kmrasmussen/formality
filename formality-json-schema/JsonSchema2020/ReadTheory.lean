-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Read
-- `import all`: the round trip reasons about the emitter's and
-- the reader's bodies, which no other package sees (README.md, "What is
-- exposed, and why").
import all JsonSchema2020.Keywords
import all JsonSchema2020.Vocabulary
import all JsonSchema2020.Emit
import all JsonSchema2020.Read
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# What is proved about `Json.Schema.ofValue`

* **Refusal of unimplemented keywords, everywhere** —
  `ofValueWith_refuses_unimplemented`: a document holding, at any schema
  position (`DocReaches`), a member named by a keyword 2020-12 defines and
  this package does not implement (`unimplemented2020`) is refused. The
  `Formality.Spec` giving it teeth (`JsonSchemaTest.unimplementedKeywordSpec`)
  has as its counter the reader that drops every name it does not implement.
* **Unknown keywords are annotations** — `ofValueWith_unknown_annotation`,
  `read_unknown_annotation`: a member no 2020-12 vocabulary defines changes
  nothing; the object reads as it would without it (2020-12 §6.5).
  `JsonSchemaTest.unknownAnnotationSpec` refutes the reader that refused them.
* **The emitter writes no empty schema array** —
  `toValue_schemaArrays_nonempty`: at every schema position of a document
  `toValue` writes, `prefixItems`, `anyOf` and `oneOf` are non-empty arrays
  (2020-12 §10.2.1.2–3, §10.3.1.1); an applicator of no alternative is
  written as `false`.
* **Refusal of foreign dialects** — `ofValueWith_refuses_dialect`: a `$schema`
  string other than 2020-12's is refused with `SchemaError.Reason.unsupportedDialect`, naming it.
* **Only local references** — `refDefinition_local`: a `$ref` the reader
  follows is a fragment whose RFC 6901 pointer is `/$defs/<name>`;
  `refDefinition_remote`: one that is not a fragment is refused as remote;
  `refDefinition_refTarget`: what the emitter writes for any name reads back
  as that name.
* **The round trip** — `ofValueWith_toValue`: `ofValueWith b (toValue s) = .ok s`
  for every schema `s` that is `canonical` within `Bounds.maxDepth b` levels: the
  schemas the reader can produce at all (a `Json.Schema` value can hold
  forms no 2020-12 document means, such as a `string` with an `anyOf`, which
  the validator ignores); every derived schema is one (checked by `lake exe jsonschematest`).
-/

namespace Json.Schema

open Rfc8259 (JsonValue)

/-! ## The reading monad -/

private theorem bind_apply {α β : Type} (x : ReadM α) (f : α → ReadM β) (n : Nat) :
    (x >>= f) n = (match x n with
      | .ok (a, n') => f a n'
      | .error e => .error e) := by
  show StateT.bind x f n = _
  simp only [StateT.bind]
  cases x n <;> rfl

private theorem bind_ok {α β : Type} {x : ReadM α} {f : α → ReadM β} {n : Nat} {a : α} {n' : Nat}
    (h : x n = .ok (a, n')) : (x >>= f) n = f a n' := by
  rw [bind_apply, h]

private theorem bind_error {α β : Type} {x : ReadM α} {f : α → ReadM β} {n : Nat} {e : SchemaError}
    (h : x n = .error e) : (x >>= f) n = .error e := by
  rw [bind_apply, h]

private theorem bind_ok_inv {α β : Type} {x : ReadM α} {f : α → ReadM β} {n : Nat} {r : β × Nat}
    (h : (x >>= f) n = .ok r) : ∃ a n', x n = .ok (a, n') ∧ f a n' = .ok r := by
  rw [bind_apply] at h
  cases hx : x n with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem map_apply {α β : Type} (g : α → β) (x : ReadM α) (n : Nat) :
    (g <$> x) n = (match x n with
      | .ok (a, n') => .ok (g a, n')
      | .error e => .error e) := by
  show StateT.map g x n = _
  simp only [StateT.map]
  cases x n <;> rfl

private theorem map_ok_inv {α β : Type} {g : α → β} {x : ReadM α} {n : Nat} {r : β × Nat}
    (h : (g <$> x) n = .ok r) : ∃ a n', x n = .ok (a, n') := by
  rw [map_apply] at h
  cases hx : x n with
  | error e => rw [hx] at h; cases h
  | ok p => exact ⟨p.1, p.2, rfl⟩

private theorem pure_apply {α : Type} (a : α) (n : Nat) : (pure a : ReadM α) n = .ok (a, n) := rfl

private theorem liftE_ok {α : Type} (a : α) (n : Nat) : liftE (.ok a) n = .ok (a, n) := rfl

private theorem liftE_error {α : Type} (e : SchemaError) (n : Nat) :
    (liftE (.error e) : ReadM α) n = .error e := rfl

private theorem liftE_ok_inv {α : Type} {x : Except SchemaError α} {n : Nat} {r : α × Nat}
    (h : liftE x n = .ok r) : x = .ok r.1 ∧ r.2 = n := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨rfl, rfl⟩

private theorem within_ok_iff {α : Type} (s : Step) (x : ReadM α) (n : Nat) (r : α × Nat) :
    within s x n = .ok r ↔ x n = .ok r := by
  unfold within
  cases x n <;> simp

/-! ## Classification -/

/-- **A member named by a keyword 2020-12 defines and this package does not
implement refuses the object.** -/
private theorem classify_unimplemented {ms : List (String × JsonValue)} {n : String} {v : JsonValue}
    (hm : (n, v) ∈ ms) (hu : n ∈ unimplemented2020) : ∃ e, classify ms = .error e := by
  induction ms with
  | nil => cases hm
  | cons p rest ih =>
    obtain ⟨n', v'⟩ := p
    unfold classify
    rcases List.mem_cons.mp hm with h | h
    · cases h
      rw [unimplemented2020_not_keyword hu]
      simp only [List.contains_iff_mem, hu, ite_true]
      exact ⟨_, rfl⟩
    · obtain ⟨e, he⟩ := ih h
      cases hk : Keyword.ofName? n' with
      | none =>
        simp only
        split
        · exact ⟨_, rfl⟩
        · exact ⟨e, he⟩
      | some k => exact ⟨e, by simp only [he]⟩

/-- **A member no 2020-12 vocabulary defines is dropped**, wherever it stands
among the members: classification is as if it were absent (2020-12 §6.5: an
unknown keyword is an annotation). -/
theorem classify_unknown (ms₁ ms₂ : List (String × JsonValue)) {n : String} (v : JsonValue)
    (hk : Keyword.ofName? n = none) (hu : n ∉ unimplemented2020) :
    classify (ms₁ ++ (n, v) :: ms₂) = classify (ms₁ ++ ms₂) := by
  induction ms₁ with
  | nil =>
    simp only [List.nil_append]
    rw [classify, hk]
    simp [hu]
  | cons p rest ih =>
    obtain ⟨n', v'⟩ := p
    simp only [List.cons_append]
    rw [classify, classify, ih]

/-- What `classify` returns names each member by its keyword. -/
private theorem classify_mem {ms : List (String × JsonValue)} {m : KwMap} (h : classify ms = .ok m)
    {k : Keyword} {v : JsonValue} (hm : (k.name, v) ∈ ms) : (k, v) ∈ m := by
  induction ms generalizing m with
  | nil => cases hm
  | cons p rest ih =>
    obtain ⟨n', v'⟩ := p
    unfold classify at h
    cases hk : Keyword.ofName? n' with
    | none =>
      rw [hk] at h
      simp only at h
      split at h
      · cases h
      · rcases List.mem_cons.mp hm with he | he
        · cases he; rw [Keyword.ofName?_name] at hk; cases hk
        · exact ih h he
    | some k' =>
      rw [hk] at h
      simp only at h
      cases hr : classify rest with
      | error e => rw [hr] at h; cases h
      | ok m' =>
        rw [hr] at h
        simp only at h
        split at h
        · cases h
        · cases h
          rcases List.mem_cons.mp hm with he | he
          · cases he
            rw [Keyword.ofName?_name] at hk
            cases hk
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hr he)

/-- Each keyword at most once in what `classify` returns. -/
private theorem classify_nodup {ms : List (String × JsonValue)} {m : KwMap} (h : classify ms = .ok m) :
    (m.map (·.1)).Nodup := by
  induction ms generalizing m with
  | nil => cases h; simp
  | cons p rest ih =>
    obtain ⟨n', v'⟩ := p
    unfold classify at h
    cases hk : Keyword.ofName? n' with
    | none =>
      rw [hk] at h
      simp only at h
      split at h
      · cases h
      · exact ih h
    | some k' =>
      rw [hk] at h
      simp only at h
      cases hr : classify rest with
      | error e => rw [hr] at h; cases h
      | ok m' =>
        rw [hr] at h
        simp only at h
        split at h
        · cases h
        · rename_i hany
          cases h
          simp only [List.map_cons, List.nodup_cons, ih hr, and_true]
          intro hmem
          apply hany
          obtain ⟨⟨k, w⟩, hw, rfl⟩ := List.mem_map.mp hmem
          exact List.any_eq_true.mpr ⟨(k, w), hw, by simp⟩

/-- In a map naming each keyword once, a member is what `get` finds. -/
private theorem get_of_mem {m : KwMap} (hn : (m.map (·.1)).Nodup) {k : Keyword} {v : JsonValue}
    (hm : (k, v) ∈ m) : m.get k = some v := by
  induction m with
  | nil => cases hm
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold KwMap.get
    rcases List.mem_cons.mp hm with he | he
    · cases he; simp [List.lookup]
    · have hne : k ≠ k' := by
        rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨(k, v), he, rfl⟩)
      have : (k == k') = false := by simpa using hne
      simp only [List.lookup, this]
      exact ih hn.2 he

/-! ## Refusing an unimplemented keyword; reading past an unknown one -/

/-- **An object schema with a member named by an unimplemented 2020-12
keyword is refused**, at any fuel, whatever the definitions and the budget. -/
theorem read_refuses_unimplemented (f : Nat) (defs : List (DefKey × JsonValue))
    (stack : List DefKey) {ms : List (String × JsonValue)} {n : String} {v : JsonValue}
    (hm : (n, v) ∈ ms) (hu : n ∈ unimplemented2020) (budget : Nat) :
    ∃ e, read f defs stack (.obj ms) budget = .error e := by
  cases f with
  | zero => exact ⟨_, rfl⟩
  | succ f =>
    obtain ⟨e, he⟩ := classify_unimplemented hm hu
    refine ⟨e, ?_⟩
    simp only [read]
    exact bind_error (by rw [he]; rfl)

/-- **An unknown keyword is an annotation**: a schema object holding a member
that no 2020-12 vocabulary defines reads exactly as it does without that
member — the same schema, or the same refusal, and the same `$ref` budget
left (2020-12 §6.5). Every subschema of a document is read by `read`, so this
is the rule at every schema position. -/
theorem read_unknown_annotation (f : Nat) (defs : List (DefKey × JsonValue)) (stack : List DefKey)
    (ms₁ ms₂ : List (String × JsonValue)) {n : String} (v : JsonValue)
    (hk : Keyword.ofName? n = none) (hu : n ∉ unimplemented2020) :
    read f defs stack (.obj (ms₁ ++ (n, v) :: ms₂)) = read f defs stack (.obj (ms₁ ++ ms₂)) := by
  cases f with
  | zero => rfl
  | succ f => simp only [read, classify_unknown ms₁ ms₂ v hk hu]

/-! ## Subschema positions -/

/-- The keywords whose value is one subschema. -/
@[expose] def singleKeywords : List Keyword :=
  [.items, .additionalProperties, .not, .«if», .«then», .«else»]

/-- The keywords whose value is a non-empty array of subschemas. -/
@[expose] def listKeywords : List Keyword := [.prefixItems, .allOf, .anyOf, .oneOf]

/-- `c` is a subschema of the schema object `v`, one step down: a member of
`properties`, the value of a keyword holding one subschema, or an item of a
keyword holding an array of them. -/
inductive Child : JsonValue → JsonValue → Prop
  | property {ms : List (String × JsonValue)} {ps : List (String × JsonValue)} {n : String}
      {c : JsonValue} :
      (Keyword.properties.name, JsonValue.obj ps) ∈ ms → (n, c) ∈ ps → Child (.obj ms) c
  | single {ms : List (String × JsonValue)} {k : Keyword} {c : JsonValue} :
      k ∈ singleKeywords → (k.name, c) ∈ ms → Child (.obj ms) c
  | array {ms : List (String × JsonValue)} {k : Keyword} {cs : List JsonValue} {c : JsonValue} :
      k ∈ listKeywords → (k.name, JsonValue.arr cs) ∈ ms → c ∈ cs → Child (.obj ms) c

/-- `t` is a schema position of `v`: `v` itself, or below a `Child`. -/
inductive Reaches : JsonValue → JsonValue → Prop
  | refl (v : JsonValue) : Reaches v v
  | step {v c t : JsonValue} : Child v c → Reaches c t → Reaches v t

/-- The root keywords that hold definitions: `$defs`, and its older
spelling `"definitions"` (Validation Appendix A). -/
def defsKeywords : List Keyword := [.defs, .definitions]

/-- `t` is a schema position of the document `doc`: of its root schema, or
of one of its root definitions (under `$defs` or `"definitions"`). -/
inductive DocReaches : JsonValue → JsonValue → Prop
  | root {doc t : JsonValue} : Reaches doc t → DocReaches doc t
  | defn {ms ds : List (String × JsonValue)} {k : Keyword} {n : String} {d t : JsonValue} :
      k ∈ defsKeywords → (k.name, JsonValue.obj ds) ∈ ms → (n, d) ∈ ds → Reaches d t →
      DocReaches (.obj ms) t

/-! ## A node that reads, read its subschemas -/

private theorem readMembers_ok_mem {r : JsonValue → ReadM Schema} {ps : List (String × JsonValue)}
    {n : Nat} {res : List (String × Schema) × Nat} (h : readMembers r ps n = .ok res)
    {nm : String} {c : JsonValue} (hc : (nm, c) ∈ ps) : ∃ n' res', r c n' = .ok res' := by
  induction ps generalizing n res with
  | nil => cases hc
  | cons p rest ih =>
    obtain ⟨nm', v⟩ := p
    simp only [readMembers] at h
    obtain ⟨a, n1, h1, h2⟩ := bind_ok_inv h
    obtain ⟨b, n2, h3, -⟩ := bind_ok_inv h2
    rcases List.mem_cons.mp hc with he | he
    · cases he; exact ⟨n, _, (within_ok_iff _ _ _ _).mp h1⟩
    · exact ih h3 he

private theorem readEach_ok_mem {r : JsonValue → ReadM Schema} {vs : List JsonValue} {i n : Nat}
    {res : List Schema × Nat} (h : readEach r vs i n = .ok res) {c : JsonValue} (hc : c ∈ vs) :
    ∃ n' res', r c n' = .ok res' := by
  induction vs generalizing i n res with
  | nil => cases hc
  | cons v rest ih =>
    simp only [readEach] at h
    obtain ⟨a, n1, h1, h2⟩ := bind_ok_inv h
    obtain ⟨b, n2, h3, -⟩ := bind_ok_inv h2
    rcases List.mem_cons.mp hc with he | he
    · cases he; exact ⟨n, _, (within_ok_iff _ _ _ _).mp h1⟩
    · exact ih h3 he

private theorem readProperties_ok_mem {r : JsonValue → ReadM Schema} {ps : List (String × JsonValue)}
    {n : Nat} {res : List (String × Schema) × Nat}
    (h : readProperties r (some (.obj ps)) n = .ok res) {nm : String} {c : JsonValue}
    (hc : (nm, c) ∈ ps) : ∃ n' res', r c n' = .ok res' := by
  cases hf : Parse.firstRepeated (ps.map (·.1)) with
  | some _ => simp only [readProperties, hf] at h; cases h
  | none =>
    simp only [readProperties, hf] at h
    exact readMembers_ok_mem ((within_ok_iff _ _ _ _).mp h) hc

private theorem readOne_ok {k : Keyword} {r : JsonValue → ReadM Schema} {c : JsonValue} {n : Nat}
    {res : Option Schema × Nat} (h : readOne k r (some c) n = .ok res) :
    ∃ n' res', r c n' = .ok res' := by
  simp only [readOne] at h
  obtain ⟨a, n1, h1⟩ := map_ok_inv h
  exact ⟨n, _, (within_ok_iff _ _ _ _).mp h1⟩

private theorem readList_ok_mem {k : Keyword} {r : JsonValue → ReadM Schema} {cs : List JsonValue}
    {n : Nat} {res : List Schema × Nat} (h : readList k r (some (.arr cs)) n = .ok res)
    {c : JsonValue} (hc : c ∈ cs) : ∃ n' res', r c n' = .ok res' := by
  cases cs with
  | nil => cases hc
  | cons v vs =>
    simp only [readList] at h
    exact readEach_ok_mem ((within_ok_iff _ _ _ _).mp h) hc

/-- `$ref` stands beside annotations only. -/
private theorem checkRefSiblings_mem {m : KwMap} (h : checkRefSiblings m = .ok ()) {k : Keyword}
    {v : JsonValue} (hm : (k, v) ∈ m) : k = .ref ∨ k.role = .annotation := by
  induction m with
  | nil => cases hm
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : (k' == .ref || k'.role == .annotation) = true
    · simp only [checkRefSiblings, hk, ite_true] at h
      rcases List.mem_cons.mp hm with he | he
      · cases he; simpa using hk
      · exact ih h he
    · simp only [checkRefSiblings, hk] at h; cases h

/-- A node that reads read its subschemas, when it has any: a `$ref` node has
none (`checkRefSiblings`). -/
private theorem readNode_children {r : JsonValue → ReadM Schema}
    {expand : DefKey → JsonValue → ReadM Schema} {defs : List (DefKey × JsonValue)}
    {stack : List DefKey} {m : KwMap} {n : Nat} {res : Schema × Nat}
    (h : readNode r expand defs stack m n = .ok res) {k : Keyword} {v : JsonValue}
    (hm : (k, v) ∈ m) (hk : k.role = .assertion) :
    ∃ n' res', readChildren r m n' = .ok res' := by
  simp only [readNode] at h
  obtain ⟨_, n1, -, h1⟩ := bind_ok_inv h
  cases hr : m.get .ref with
  | some ref =>
    simp only [hr] at h1
    obtain ⟨_, n2, h2, -⟩ := bind_ok_inv h1
    have := checkRefSiblings_mem (liftE_ok_inv h2).1 hm
    rcases this with rfl | ha
    · cases hk
    · rw [ha] at hk; cases hk
  | none =>
    simp only [hr] at h1
    obtain ⟨c, n2, h2, -⟩ := bind_ok_inv h1
    exact ⟨n1, _, h2⟩

private theorem readChildren_ok {r : JsonValue → ReadM Schema} {m : KwMap} {n : Nat}
    {res : Children × Nat} (h : readChildren r m n = .ok res) :
    (∃ n' res', readProperties r (m.get .properties) n' = .ok res') ∧
    (∀ k ∈ singleKeywords, ∃ n' res', readOne k r (m.get k) n' = .ok res') ∧
    (∀ k ∈ listKeywords, ∃ n' res', readList k r (m.get k) n' = .ok res') := by
  simp only [readChildren] at h
  obtain ⟨_, n1, h1, h2⟩ := bind_ok_inv h
  obtain ⟨_, n2, h3, h4⟩ := bind_ok_inv h2
  obtain ⟨_, n3, h5, h6⟩ := bind_ok_inv h4
  obtain ⟨_, n4, h7, h8⟩ := bind_ok_inv h6
  obtain ⟨_, n5, h9, h10⟩ := bind_ok_inv h8
  obtain ⟨_, n6, h11, h12⟩ := bind_ok_inv h10
  obtain ⟨_, n7, h13, h14⟩ := bind_ok_inv h12
  obtain ⟨_, n8, h15, h16⟩ := bind_ok_inv h14
  obtain ⟨_, n9, h17, h18⟩ := bind_ok_inv h16
  obtain ⟨_, n10, h19, h20⟩ := bind_ok_inv h18
  obtain ⟨_, n11, h21, -⟩ := bind_ok_inv h20
  refine ⟨⟨_, _, h1⟩, ?_, ?_⟩
  · intro k hk
    simp only [singleKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, h3⟩
    · exact ⟨_, _, h7⟩
    · exact ⟨_, _, h15⟩
    · exact ⟨_, _, h17⟩
    · exact ⟨_, _, h19⟩
    · exact ⟨_, _, h21⟩
  · intro k hk
    simp only [listKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨_, _, h5⟩
    · exact ⟨_, _, h9⟩
    · exact ⟨_, _, h11⟩
    · exact ⟨_, _, h13⟩

private theorem single_assertion {k : Keyword} (hk : k ∈ singleKeywords) : k.role = .assertion := by
  simp only [singleKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem list_assertion {k : Keyword} (hk : k ∈ listKeywords) : k.role = .assertion := by
  simp only [listKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> rfl

/-- **A schema object that reads, read each of its subschemas** (one level of
fuel down, same definitions, same expansion stack). -/
theorem read_child_ok {f : Nat} {defs : List (DefKey × JsonValue)} {stack : List DefKey}
    {v c : JsonValue} {n : Nat} {res : Schema × Nat}
    (h : read (f + 1) defs stack v n = .ok res) (hc : Child v c) :
    ∃ n' res', read f defs stack c n' = .ok res' := by
  cases hc with
  | @property ms ps nm c hp hmem =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have hpm := classify_mem hcl hp
    obtain ⟨_, _, hch⟩ := readNode_children h2 hpm rfl
    obtain ⟨⟨_, _, hpr⟩, -⟩ := readChildren_ok hch
    rw [get_of_mem (classify_nodup hcl) hpm] at hpr
    exact readProperties_ok_mem hpr hmem
  | @single ms k c hk hi =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have him := classify_mem hcl hi
    obtain ⟨_, _, hch⟩ := readNode_children h2 him (single_assertion hk)
    obtain ⟨-, hs, -⟩ := readChildren_ok hch
    obtain ⟨_, _, hit⟩ := hs k hk
    rw [get_of_mem (classify_nodup hcl) him] at hit
    exact readOne_ok hit
  | @array ms k cs c hk hp hmem =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have hpm := classify_mem hcl hp
    obtain ⟨_, _, hch⟩ := readNode_children h2 hpm (list_assertion hk)
    obtain ⟨-, -, hl⟩ := readChildren_ok hch
    obtain ⟨_, _, hpr⟩ := hl k hk
    rw [get_of_mem (classify_nodup hcl) hpm] at hpr
    exact readList_ok_mem hpr hmem

/-- A schema that reads, read every schema position below it. -/
theorem read_reaches_ok {f : Nat} {defs : List (DefKey × JsonValue)} {stack : List DefKey}
    {v t : JsonValue} {n : Nat} {res : Schema × Nat}
    (h : read f defs stack v n = .ok res) (hr : Reaches v t) :
    ∃ f' n' res', read f' defs stack t n' = .ok res' := by
  induction hr generalizing f n res with
  | refl => exact ⟨f, n, res, h⟩
  | step hc _ ih =>
    cases f with
    | zero => cases h
    | succ f =>
      obtain ⟨n', res', h'⟩ := read_child_ok h hc
      exact ih h'

/-- **An unimplemented keyword at any schema position refuses the schema.** -/
theorem read_refuses_unimplemented_below (f : Nat) (defs : List (DefKey × JsonValue))
    (stack : List DefKey) {v : JsonValue} {ms : List (String × JsonValue)}
    (hr : Reaches v (.obj ms)) {k : String} {x : JsonValue} (hm : (k, x) ∈ ms)
    (hu : k ∈ unimplemented2020) (budget : Nat) :
    ∃ e, read f defs stack v budget = .error e := by
  cases hv : read f defs stack v budget with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    obtain ⟨f', n', res', h'⟩ := read_reaches_ok hv hr
    obtain ⟨e, he⟩ := read_refuses_unimplemented f' defs stack hm hu n'
    rw [he] at h'; cases h'

/-! ## The document -/

private theorem readAllDefs_ok_mem {fuel : Nat} {defs l : List (DefKey × JsonValue)} {n : Nat}
    {res : Unit × Nat} (h : readAllDefs fuel defs l n = .ok res) {nm : DefKey} {d : JsonValue}
    (hd : (nm, d) ∈ l) : ∃ n' res', read fuel defs [nm] d n' = .ok res' := by
  induction l generalizing n res with
  | nil => cases hd
  | cons p rest ih =>
    obtain ⟨⟨k', nm'⟩, d'⟩ := p
    simp only [readAllDefs] at h
    obtain ⟨_, n1, h1, h2⟩ := bind_ok_inv h
    rcases List.mem_cons.mp hd with he | he
    · cases he
      exact ⟨n, _, (within_ok_iff _ _ _ _).mp ((within_ok_iff _ _ _ _).mp h1)⟩
    · exact ih h2 he

private theorem not_root_of_single {k : Keyword} (hk : k ∈ singleKeywords ∨ k ∈ listKeywords) :
    k ≠ .schema ∧ k ≠ .defs ∧ k ≠ .definitions := by
  simp only [singleKeywords, listKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> decide

/-- A child of the root is a child of the root without `$schema`/`$defs`. -/
private theorem child_rootless {ms : List (String × JsonValue)} {c : JsonValue}
    (hc : Child (.obj ms) c) : Child (.obj (rootless ms)) c := by
  have keep : ∀ {k : Keyword} {x : JsonValue}, k ≠ .schema → k ≠ .defs → k ≠ .definitions →
      (k.name, x) ∈ ms → (k.name, x) ∈ rootless ms := by
    intro k x h1 h2 h3 hm
    unfold rootless
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    have n1 : k.name ≠ Keyword.schema.name := fun he =>
      h1 (by have := Keyword.ofName?_name k; rw [he, Keyword.ofName?_name] at this; cases this; rfl)
    have n2 : k.name ≠ Keyword.defs.name := fun he =>
      h2 (by have := Keyword.ofName?_name k; rw [he, Keyword.ofName?_name] at this; cases this; rfl)
    have n3 : k.name ≠ Keyword.definitions.name := fun he =>
      h3 (by have := Keyword.ofName?_name k; rw [he, Keyword.ofName?_name] at this; cases this; rfl)
    simp [n1, n2, n3]
  cases hc with
  | property hp hm => exact .property (keep (by decide) (by decide) (by decide) hp) hm
  | single hk hi =>
    obtain ⟨a, b, c⟩ := not_root_of_single (Or.inl hk)
    exact .single hk (keep a b c hi)
  | array hk hp hm =>
    obtain ⟨a, b, c⟩ := not_root_of_single (Or.inr hk)
    exact .array hk (keep a b c hp) hm

/-- **`ofValueWith` refuses a keyword 2020-12 defines and this package does
not implement, at any schema position of the document** — its root schema,
every subschema, every definition in `$defs` (referenced or not). The
guardrail of `JsonSchema2020.Read`'s docstring: a keyword we know the meaning
of and cannot honour is never ignored. -/
theorem ofValueWith_refuses_unimplemented (b : Bounds) {doc : JsonValue}
    {ms : List (String × JsonValue)} (hr : DocReaches doc (.obj ms)) {k : String} {x : JsonValue}
    (hm : (k, x) ∈ ms) (hu : k ∈ unimplemented2020) :
    ∃ e, ofValueWith b doc = .error e := by
  unfold ofValueWith
  split
  · exact ⟨_, rfl⟩
  · cases hroot : readRoot b doc b.maxRefs with
    | error e => exact ⟨e, rfl⟩
    | ok res =>
      exfalso
      -- the root's run, read off a successful one
      have root : ∀ top, doc = .obj top → ∃ m ds olds n4 n5 res',
          classify top = .ok m ∧ readDefs .defs (m.get .defs) = .ok ds ∧
          readDefs .definitions (m.get .definitions) = .ok olds ∧
          readAllDefs b.maxDepth (ds ++ olds) (ds ++ olds) n4 = .ok ((), n5) ∧
          read b.maxDepth (ds ++ olds) [] (.obj (rootless top)) n5 = .ok res' := by
        intro top hdoc
        subst hdoc
        simp only [readRoot] at hroot
        obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv hroot
        obtain ⟨_, n2, -, h3⟩ := bind_ok_inv h2
        obtain ⟨ds, n3, h4, h5⟩ := bind_ok_inv h3
        obtain ⟨olds, n3', h4o, h5o⟩ := bind_ok_inv h5
        obtain ⟨u, n4, h6, h7⟩ := bind_ok_inv h5o
        exact ⟨m, ds, olds, n3', n4, res, (liftE_ok_inv h1).1, (liftE_ok_inv h4).1,
          (liftE_ok_inv h4o).1, h6, h7⟩
      cases hr with
      | root hr =>
        cases doc with
        | obj top =>
          obtain ⟨m, ds, olds, _, n5, _, hcl, -, -, -, hread⟩ := root top rfl
          cases hr with
          | refl =>
            obtain ⟨e, he⟩ := classify_unimplemented hm hu
            rw [he] at hcl; cases hcl
          | step hc hr' =>
            obtain ⟨e, he⟩ := read_refuses_unimplemented_below b.maxDepth (ds ++ olds) []
              (Reaches.step (child_rootless hc) hr') hm hu n5
            rw [he] at hread; cases hread
        | _ =>
          simp only [readRoot] at hroot
          obtain ⟨e, he⟩ := read_refuses_unimplemented_below b.maxDepth [] [] hr hm hu b.maxRefs
          rw [he] at hroot; cases hroot
      | @defn top dl k nm d _ hk hd hmem hr' =>
        obtain ⟨m, ds, olds, n4, _, _, hcl, hds, holds, hall, -⟩ := root top rfl
        -- the definition, read under its key
        have hin : ((k, nm), d) ∈ ds ++ olds := by
          have hget := get_of_mem (classify_nodup hcl) (classify_mem hcl hd)
          have tagged : ∀ {l}, readDefs k (some (.obj dl)) = .ok l → ((k, nm), d) ∈ l := by
            intro l hl
            simp only [readDefs] at hl
            split at hl
            · cases hl
            · cases hl; exact List.mem_map.mpr ⟨(nm, d), hmem, rfl⟩
          simp only [defsKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · rw [hget] at hds; exact List.mem_append_left _ (tagged hds)
          · rw [hget] at holds; exact List.mem_append_right _ (tagged holds)
        obtain ⟨n', res', hread⟩ := readAllDefs_ok_mem hall hin
        obtain ⟨e, he⟩ := read_refuses_unimplemented_below b.maxDepth (ds ++ olds) [(k, nm)] hr' hm hu n'
        rw [he] at hread; cases hread

/-- **An unknown keyword at the document's root is an annotation**: a
member no 2020-12 vocabulary defines, anywhere among the root's members,
changes nothing — the document reads as it does without it (2020-12 §6.5:
"Implementations SHOULD treat keywords they do not support as annotations").
Below the root, `read_unknown_annotation` says the same of every subschema. -/
theorem ofValueWith_unknown_annotation (b : Bounds) (ms₁ ms₂ : List (String × JsonValue))
    {n : String} (v : JsonValue) (hk : Keyword.ofName? n = none) (hu : n ∉ unimplemented2020) :
    ofValueWith b (.obj (ms₁ ++ (n, v) :: ms₂)) = ofValueWith b (.obj (ms₁ ++ ms₂)) := by
  have hs : n ≠ Keyword.schema.name := fun h => by rw [h, Keyword.ofName?_name] at hk; cases hk
  have hd : n ≠ Keyword.defs.name := fun h => by rw [h, Keyword.ofName?_name] at hk; cases hk
  have hd' : n ≠ Keyword.definitions.name := fun h => by
    rw [h, Keyword.ofName?_name] at hk; cases hk
  have hf : foreignDialect? (.obj (ms₁ ++ (n, v) :: ms₂)) = foreignDialect? (.obj (ms₁ ++ ms₂)) := by
    simp only [foreignDialect?, List.findSome?_append, List.findSome?_cons, hs, ite_false]
  have hr : rootless (ms₁ ++ (n, v) :: ms₂) = rootless ms₁ ++ (n, v) :: rootless ms₂ := by
    simp [rootless, List.filter_append, hs, hd, hd']
  have hr' : rootless (ms₁ ++ ms₂) = rootless ms₁ ++ rootless ms₂ := by
    simp [rootless, List.filter_append]
  unfold ofValueWith
  rw [hf]
  simp only [readRoot, classify_unknown ms₁ ms₂ v hk hu, hr, hr',
    read_unknown_annotation _ _ _ _ _ v hk hu]

/-! ## The dialect -/

/-- **A `$schema` naming another dialect is refused, as such**: whatever else
the document holds, `ofValueWith` answers `SchemaError.Reason.unsupportedDialect`, naming a
`$schema` value of the document that is not 2020-12's (MCP: "an appropriate
error indicating the dialect is not supported"). -/
theorem ofValueWith_refuses_dialect (b : Bounds) {ms : List (String × JsonValue)} {u : String}
    (hm : (Keyword.schema.name, .str u) ∈ ms) (hu : u ≠ dialect2020) :
    ∃ u', u' ≠ dialect2020 ∧ (Keyword.schema.name, .str u') ∈ ms ∧
      ofValueWith b (.obj ms) = .error { reason := .unsupportedDialect u' } := by
  have hsome : foreignDialect? (.obj ms) ≠ none := by
    simp only [foreignDialect?]
    intro h
    have := List.findSome?_eq_none_iff.mp h _ hm
    simp [hu] at this
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hsome
  have hfs := hu'
  simp only [foreignDialect?] at hfs
  obtain ⟨⟨n, v⟩, hmem, hg⟩ := List.exists_of_findSome?_eq_some hfs
  by_cases hn : n = Keyword.schema.name
  · subst hn
    cases v with
    | str w =>
      by_cases hw : w = dialect2020
      · simp [hw] at hg
      · simp [hw] at hg
        subst hg
        refine ⟨w, hw, hmem, ?_⟩
        unfold ofValueWith
        rw [hu']
    | _ => simp at hg
  · simp [hn] at hg

/-! ## References -/

/-- **A `$ref` that is not a fragment is refused as remote** — never fetched,
never treated as permissive (MCP: "MUST NOT automatically dereference `$ref`
values that resolve to a network URI"; "SHOULD be rejected rather than
silently treated as permissive"). -/
theorem refDefinition_remote {r : String} (h : ¬ "#".toList <+: r.toList) :
    refDefinition (.str r) = .error { reason := .remoteRef r } := by
  simp only [refDefinition]
  cases hr : r.toList with
  | nil => rfl
  | cons c f =>
    have hc : c ≠ '#' := fun hc => h (by rw [hr, hc]; exact ⟨f, rfl⟩)
    simp [hc]

/-- **A `$ref` the reader follows points into the document's own
definitions**: it is a fragment whose RFC 6901 pointer (§6) is
`/$defs/<name>` or `/definitions/<name>`, and the key it returns names that
container and that name. -/
theorem refDefinition_local {v : JsonValue} {key : DefKey} (h : refDefinition v = .ok key) :
    key.1 ∈ defsKeywords ∧ ∃ r f, v = .str r ∧ r.toList = '#' :: f ∧
      Rfc6901.Pointer.ofFragment (String.ofList f) = some ⟨[key.1.name, key.2]⟩ := by
  cases v with
  | str r =>
    simp only [refDefinition] at h
    cases hr : r.toList with
    | nil => simp [hr] at h
    | cons c f =>
      rw [hr] at h
      by_cases hc : c = '#'
      · subst hc
        simp only [ite_true] at h
        cases hp : Rfc6901.Pointer.ofFragment (String.ofList f) with
        | none => simp [hp] at h
        | some p =>
          rw [hp] at h
          match p, h with
          | ⟨[d, name']⟩, h =>
            by_cases hd : d = Keyword.defs.name
            · subst hd
              simp only [↓reduceIte, Except.ok.injEq] at h
              subst h
              exact ⟨by simp [defsKeywords], r, f, rfl, hr, hp⟩
            · by_cases hd' : d = Keyword.definitions.name
              · subst hd'
                simp only [show Keyword.definitions.name ≠ Keyword.defs.name by decide,
                  ↓reduceIte, Except.ok.injEq] at h
                subst h
                exact ⟨by simp [defsKeywords], r, f, rfl, hr, hp⟩
              · simp only [hd, hd', ↓reduceIte, reduceCtorEq] at h
          | ⟨[]⟩, h => cases h
          | ⟨[_]⟩, h => cases h
          | ⟨_ :: _ :: _ :: _⟩, h => cases h
      · simp [hc] at h
  | _ => cases h

/-- **The reader reads back what the emitter writes**, for every definition
name — `/`, `~`, `%`, a space, a non-ASCII letter included. The regression
theorem for the emitter that wrote names raw (`/` read as two tokens) and then
escaped but did not percent-encode them (a name with a space wrote a `$ref`
that is no URI-reference). -/
theorem refDefinition_refTarget (name : String) :
    refDefinition (.str (refTarget name)) = .ok (.defs, name) := by
  have ht : (refTarget name).toList = '#' :: (refPointer name).toFragment.toList := by
    simp [refTarget]
  simp only [refDefinition]
  rw [ht]
  simp [Rfc6901.Pointer.ofFragment_toFragment, refPointer]

/-! ## The round trip

`nodeCanonical` and `canonical` are `@[expose]`d: a decidable specification —
`read_toValueCore` and `ofValueWith_toValue` are stated through `canonical`,
so its body is its meaning, and a client discharges it by `decide` on its
own schema. With the schema type in 2020-12's shape the reader combines
nothing, so a node is canonical when it holds nothing the reader refuses:
no `refName` (a reference is inlined when read), no name twice in
`properties`, `required`, `type` or `dependentRequired`, and a `multipleOf`
above 0. -/

/-- **A node the reader can produce**: what it refuses, absent. -/
@[expose] def nodeCanonical (s : Schema) : Bool :=
  s.refName.isNone && decide (s.properties.map (·.1)).Nodup && decide s.required.Nodup &&
  decide s.type.Nodup && s.multipleOf.all (fun d => decide (0 < d.mantissa)) &&
  decide (s.dependentRequired.map (·.1)).Nodup &&
  s.dependentRequired.all (fun d => decide d.2.Nodup)

/-- **`s` is canonical, nesting at most `d` deep**: every node is
`nodeCanonical`. Structural on `d`, so `decide` evaluates it. -/
@[expose] def canonical : Nat → Schema → Bool
  | 0, _ => false
  | d + 1, s => s.nodeCanonical &&
      s.prefixItems.all (canonical d) && s.items.all (canonical d) &&
      s.properties.all (fun p => canonical d p.2) && s.additionalProperties.all (canonical d) &&
      s.allOf.all (canonical d) && s.anyOf.all (canonical d) && s.oneOf.all (canonical d) &&
      s.not.all (canonical d) && s.«if».all (canonical d) && s.«then».all (canonical d) &&
      s.«else».all (canonical d)

private theorem toValueProps_eq (ps : List (String × Schema)) :
    toValueProps ps = ps.map fun p => (p.1, toValueCore p.2) := by
  induction ps with
  | nil => rw [toValueProps]; rfl
  | cons p rest ih => obtain ⟨n, s⟩ := p; rw [toValueProps, ih]; rfl

private theorem toValueList_eq (l : List Schema) : toValueList l = l.map toValueCore := by
  induction l with
  | nil => rw [toValueList]; rfl
  | cons s rest ih => rw [toValueList, ih]; rfl

private theorem toValueOpt_eq (o : Option Schema) : toValueOpt o = o.map toValueCore := by
  cases o <;> rw [toValueOpt] <;> rfl

/-- `items` and `additionalProperties` write the empty schema as `true`. -/
private def boolOr (s : Schema) : JsonValue := if s.isEmpty then .bool true else toValueCore s

private theorem toValueBool_eq (o : Option Schema) : toValueBool o = o.map boolOr := by
  cases o <;> rw [toValueBool] <;> rfl

/-- What a schema's subschemas are written as. -/
private def written (s : Schema) : Written :=
  { properties := s.properties.map fun p => (p.1, toValueCore p.2)
    items := s.items.map boolOr
    prefixItems := s.prefixItems.map toValueCore
    additionalProperties := s.additionalProperties.map boolOr
    allOf := s.allOf.map toValueCore
    anyOf := s.anyOf.map toValueCore
    oneOf := s.oneOf.map toValueCore
    not := s.not.map toValueCore
    «if» := s.«if».map toValueCore
    «then» := s.«then».map toValueCore
    «else» := s.«else».map toValueCore }

/-- `false` is written `false`. -/
private theorem toValueCore_isNothing {s : Schema} (h : s.refName = none) (hf : s.isNothing = true) :
    toValueCore s = .bool false := by
  rw [toValueCore]; simp [h, hf]

private theorem toValueCore_eq (s : Schema) (h : s.refName = none) (hf : s.isNothing = false) :
    toValueCore s = .obj (emitMembers s (written s)) := by
  rw [toValueCore]
  simp only [h, hf, Bool.false_eq_true, ite_false, written, toValueProps_eq, toValueList_eq,
    toValueOpt_eq, toValueBool_eq]

private def emitMap (s : Schema) (w : Written) : KwMap :=
  Keyword.emitOrder.filterMap fun k => (keywordValue s w k).map (k, ·)

private theorem classify_filterMap (l : List Keyword) (hl : l.Nodup) (g : Keyword → Option JsonValue) :
    classify (l.filterMap fun k => (g k).map (k.name, ·)) =
      .ok (l.filterMap fun k => (g k).map (k, ·)) := by
  induction l with
  | nil => rfl
  | cons k rest ih =>
    rw [List.nodup_cons] at hl
    cases hg : g k with
    | none => simp only [List.filterMap_cons, hg, Option.map_none]; exact ih hl.2
    | some v =>
      simp only [List.filterMap_cons, hg, Option.map_some]
      rw [classify, Keyword.ofName?_name]
      simp only [ih hl.2]
      have : (rest.filterMap fun k => (g k).map (k, ·)).any (·.1 == k) = false := by
        rw [List.any_eq_false]
        intro x hx
        obtain ⟨k', hk', hx'⟩ := List.mem_filterMap.mp hx
        cases hgk : g k' with
        | none => rw [hgk] at hx'; cases hx'
        | some w =>
          rw [hgk] at hx'; cases hx'
          intro he
          exact hl.1 (by simp at he; exact he ▸ hk')
      simp [this]

private theorem get_filterMap (l : List Keyword) (hl : l.Nodup) (g : Keyword → Option JsonValue)
    (k : Keyword) (hk : k ∉ l → g k = none) :
    KwMap.get (l.filterMap fun k => (g k).map (k, ·)) k = g k := by
  induction l with
  | nil => exact (hk (by simp)).symm
  | cons k' rest ih =>
    rw [List.nodup_cons] at hl
    by_cases he : k = k'
    · subst he
      cases hg : g k with
      | none =>
        simp only [List.filterMap_cons, hg, Option.map_none]
        exact (ih hl.2 (fun _ => hg)).trans hg
      | some v => simp [hg, KwMap.get]
    · have hk' : k ∉ rest → g k = none := fun hn => hk (by simp [he, hn])
      cases hg : g k' with
      | none => simp only [List.filterMap_cons, hg, Option.map_none]; exact ih hl.2 hk'
      | some v =>
        simp only [List.filterMap_cons, hg, Option.map_some, KwMap.get, List.lookup]
        have : (k == k') = false := by simpa using he
        simp only [this]
        exact ih hl.2 hk'

private theorem keywordValue_none {s : Schema} {w : Written} {k : Keyword}
    (hk : k ∉ Keyword.emitOrder) : keywordValue s w k = none := by
  cases k <;> first | rfl | exact absurd (by decide) hk

private theorem get_emitMap (s : Schema) (w : Written) (k : Keyword) :
    (emitMap s w).get k = keywordValue s w k :=
  get_filterMap _ Keyword.emitOrder_nodup _ k keywordValue_none

private theorem classify_emit (s : Schema) (w : Written) :
    classify (emitMembers s w) = .ok (emitMap s w) :=
  classify_filterMap _ Keyword.emitOrder_nodup _

/-! ### Each keyword's value reads back -/

private theorem optString_map (k : Keyword) (o : Option String) : optString k (o.map .str) = .ok o := by
  cases o <;> rfl

private theorem optNumber_map (k : Keyword) (o : Option Rfc8259.Decimal) :
    optNumber k (o.map .num) = .ok o := by
  cases o <;> rfl

private theorem optCount_map (k : Keyword) (o : Option Nat) : optCount k (o.map natValue) = .ok o := by
  cases o with
  | none => rfl
  | some n => simp [optCount, natValue]

private theorem optBool_map {α : Type} (k : Keyword) (e : String) (o : Option α) (b : Bool) :
    optBool k e (o.map fun _ => .bool b) = .ok (o.map fun _ => b) := by
  cases o <;> rfl

private theorem strings_map (k : Keyword) (l : List String) : strings k (l.map .str) = .ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, strings, ih]; rfl

private theorem readRequired_emit (r : List String) (hr : r.Nodup) :
    readRequired (if r.isEmpty then none else some (.arr (r.map .str))) = .ok r := by
  cases r with
  | nil => rfl
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, readRequired, strings_map]
    simp only [bind, Except.bind, (Parse.firstRepeated_eq_none_iff _).mpr hr]

private theorem optPositive_map (k : Keyword) (o : Option Rfc8259.Decimal)
    (h : o.all (fun d => decide (0 < d.mantissa)) = true) : optPositive k (o.map .num) = .ok o := by
  cases o with
  | none => rfl
  | some d =>
    simp only [Option.all_some, decide_eq_true_eq] at h
    simp only [Option.map_some, optPositive, h, ite_true]

private theorem readDeps_emit (ds : List (String × List String))
    (h : (ds.all fun d => decide d.2.Nodup) = true) :
    readDeps (ds.map fun (k, fs) => (k, JsonValue.arr (fs.map .str))) = .ok ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨k, fs⟩ := d
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, readDeps, strings_map, bind, Except.bind,
      (Parse.firstRepeated_eq_none_iff _).mpr h.1, ih h.2]
    rfl

private theorem readDependentRequired_emit (o : Option (List (String × List String)))
    (h : (o.all fun ds => decide (ds.map (·.1)).Nodup && ds.all fun d => decide d.2.Nodup) = true) :
    readDependentRequired (o.map dependentRequiredValue) = .ok o := by
  cases o with
  | none => rfl
  | some ds =>
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Option.map_some, dependentRequiredValue, readDependentRequired, List.map_map]
    have : ((fun x : String × JsonValue => x.1) ∘ fun x : String × List String =>
        (x.1, JsonValue.arr (x.2.map .str))) = fun x => x.1 := rfl
    rw [this, (Parse.firstRepeated_eq_none_iff _).mpr h.1, readDeps_emit ds h.2]
    rfl

private theorem readTypes_emit (ts : List InstanceType) (h : ts.Nodup) :
    readTypes (typeValue ts) = .ok ts := by
  match ts, h with
  | [], _ => rfl
  | [t], _ => cases t <;> rfl
  | t :: u :: rest, h =>
    simp only [typeValue, readTypes]
    have hm : ((t :: u :: rest).map fun x => JsonValue.str x.name).mapM typeName? =
        .ok (t :: u :: rest) := by
      generalize t :: u :: rest = l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, ih]
        cases x <;> rfl
    simp only [hm, bind, Except.bind, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      (Parse.firstRepeated_eq_none_iff _).mpr h]

private theorem readEnum_emit (e : Option (List JsonValue)) : readEnum (e.map .arr) = .ok e := by
  cases e <;> rfl

private theorem readDependentRequired_emit' (l : List (String × List String))
    (h1 : (l.map (·.1)).Nodup) (h2 : (l.all fun d => decide d.2.Nodup) = true) :
    (readDependentRequired (if l.isEmpty then none else some (dependentRequiredValue l))).map
      (·.getD []) = .ok l := by
  cases l with
  | nil => rfl
  | cons d rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    have := readDependentRequired_emit (some (d :: rest)) (by
      simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩)
    simp only [Option.map_some] at this
    rw [this]; rfl

/-- **A node's keywords and subschemas, read back, assemble the node.** -/
private theorem assemble_emit (s : Schema) (hc : s.nodeCanonical = true) :
    assemble (emitMap s (written s))
      { properties := s.properties, items := s.items, prefixItems := s.prefixItems,
        additionalProperties := s.additionalProperties, allOf := s.allOf, anyOf := s.anyOf,
        oneOf := s.oneOf, not := s.not, «if» := s.«if», «then» := s.«then», «else» := s.«else» } =
      .ok { s with refName := none } := by
  simp only [nodeCanonical, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hprops⟩, hreq⟩, htype⟩, hmul⟩, hdeps1⟩, hdeps2⟩ := hc
  have hd := readDependentRequired_emit' s.dependentRequired hdeps1 hdeps2
  unfold assemble
  simp only [get_emitMap, keywordValue, written, optString_map, optNumber_map, optCount_map,
    readTypes_emit _ htype, readEnum_emit, readRequired_emit _ hreq, optPositive_map _ _ hmul,
    bind, Except.bind]
  cases hdr : readDependentRequired
      (if s.dependentRequired.isEmpty then none else some (dependentRequiredValue s.dependentRequired)) with
  | error e => rw [hdr] at hd; cases hd
  | ok o =>
    rw [hdr] at hd
    simp only [Except.map, Except.ok.injEq] at hd
    simp only [pure, Except.pure, Except.ok.injEq]
    cases s
    simp_all

/-- `true` and `false` read back. -/
private theorem read_bool (d : Nat) (defs : List (DefKey × JsonValue)) (stack : List DefKey)
    (b : Bool) (n : Nat) :
    read (d + 1) defs stack (.bool b) n = .ok (if b then Schema.any else Schema.nothing, n) := rfl

private theorem checkNode_of_forall {m : KwMap}
    (h : ∀ x ∈ m, x.1 ≠ .schema ∧ x.1 ≠ .defs ∧ x.1 ≠ .definitions ∧
      checkAnnotation x = .ok ()) :
    checkNode m = .ok () := by
  induction m with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h1, h2, h2', h3⟩ := h x List.mem_cons_self
    have : (x.1 == .schema || x.1 == .defs || x.1 == .definitions) = false := by
      simp [h1, h2, h2']
    simp only [checkNode, this, h3]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem mem_emitMap {s : Schema} {w : Written} {k : Keyword} {v : JsonValue}
    (h : (k, v) ∈ emitMap s w) : keywordValue s w k = some v := by
  obtain ⟨k', -, hx'⟩ := List.mem_filterMap.mp h
  cases h' : keywordValue s w k' with
  | none => rw [h'] at hx'; cases hx'
  | some v' => rw [h'] at hx'; cases hx'; exact h'

/-- The written keywords pass `checkNode`: no root keyword, and the one
annotation written, `description`, a string. -/
private theorem checkNode_emit (s : Schema) (w : Written) : checkNode (emitMap s w) = .ok () := by
  apply checkNode_of_forall
  intro ⟨k, v⟩ hx
  have hkv := mem_emitMap hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [keywordValue] at hkv
  · rintro rfl; simp [keywordValue] at hkv
  · rintro rfl; simp [keywordValue] at hkv
  · cases k <;> simp only [keywordValue] at hkv <;>
      first
      | (simp at hkv; done)
      | (cases v <;> rfl)
      | (obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp hkv; rfl)

private theorem readMembers_emit {r : JsonValue → ReadM Schema} {ps : List (String × Schema)}
    (h : ∀ p ∈ ps, ∀ n, r (toValueCore p.2) n = .ok (p.2, n)) (n : Nat) :
    readMembers r (ps.map fun p => (p.1, toValueCore p.2)) n = .ok (ps, n) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, readMembers]
    rw [bind_ok ((within_ok_iff _ _ _ _).mpr (h p List.mem_cons_self n))]
    rw [bind_ok (ih fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rfl

private theorem readEach_emit {r : JsonValue → ReadM Schema} {l : List Schema}
    (h : ∀ s ∈ l, ∀ n, r (toValueCore s) n = .ok (s, n)) (i n : Nat) :
    readEach r (l.map toValueCore) i n = .ok (l, n) := by
  induction l generalizing i with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, readEach]
    rw [bind_ok ((within_ok_iff _ _ _ _).mpr (h s List.mem_cons_self n))]
    rw [bind_ok (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (i + 1))]
    rfl

private theorem map_ok {α β : Type} {g : α → β} {x : ReadM α} {n : Nat} {a : α} {n' : Nat}
    (h : x n = .ok (a, n')) : (g <$> x) n = .ok (g a, n') := by
  rw [map_apply, h]

private theorem readList_emit {k : Keyword} {r : JsonValue → ReadM Schema} {l : List Schema}
    (h : ∀ s ∈ l, ∀ n, r (toValueCore s) n = .ok (s, n)) (n : Nat) :
    readList k r (schemaArray (l.map toValueCore)) n = .ok (l, n) := by
  cases l with
  | nil => rfl
  | cons s rest =>
    simp only [List.map_cons, schemaArray, readList]
    have := readEach_emit h 0 n
    simp only [List.map_cons] at this
    exact (within_ok_iff _ _ _ _).mpr this

private theorem readOne_emit {k : Keyword} {r : JsonValue → ReadM Schema} {o : Option Schema}
    (g : Schema → JsonValue) (h : ∀ s, o = some s → ∀ n, r (g s) n = .ok (s, n)) (n : Nat) :
    readOne k r (o.map g) n = .ok (o, n) := by
  cases o with
  | none => rfl
  | some s => exact map_ok ((within_ok_iff _ _ _ _).mpr (h s rfl n))

/-- **The subschemas, written, read back** — given that each one does. -/
private theorem readChildren_emit (s : Schema) (r : JsonValue → ReadM Schema)
    (hc : s.nodeCanonical = true)
    (hp : ∀ p ∈ s.properties, ∀ n, r (toValueCore p.2) n = .ok (p.2, n))
    (hi : ∀ i, s.items = some i → ∀ n, r (boolOr i) n = .ok (i, n))
    (hpi : ∀ x ∈ s.prefixItems, ∀ n, r (toValueCore x) n = .ok (x, n))
    (ha : ∀ i, s.additionalProperties = some i → ∀ n, r (boolOr i) n = .ok (i, n))
    (hall : ∀ x ∈ s.allOf, ∀ n, r (toValueCore x) n = .ok (x, n))
    (hany : ∀ x ∈ s.anyOf, ∀ n, r (toValueCore x) n = .ok (x, n))
    (hone : ∀ x ∈ s.oneOf, ∀ n, r (toValueCore x) n = .ok (x, n))
    (hnot : ∀ i, s.not = some i → ∀ n, r (toValueCore i) n = .ok (i, n))
    (hif : ∀ i, s.«if» = some i → ∀ n, r (toValueCore i) n = .ok (i, n))
    (hthen : ∀ i, s.«then» = some i → ∀ n, r (toValueCore i) n = .ok (i, n))
    (helse : ∀ i, s.«else» = some i → ∀ n, r (toValueCore i) n = .ok (i, n)) (n : Nat) :
    readChildren r (emitMap s (written s)) n =
      .ok ({ properties := s.properties, items := s.items, prefixItems := s.prefixItems,
             additionalProperties := s.additionalProperties, allOf := s.allOf,
             anyOf := s.anyOf, oneOf := s.oneOf, not := s.not, «if» := s.«if»,
             «then» := s.«then», «else» := s.«else» }, n) := by
  simp only [nodeCanonical, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hprops⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  simp only [readChildren, get_emitMap, keywordValue, written]
  have h1 : readProperties r (if (s.properties.map fun p => (p.1, toValueCore p.2)).isEmpty then none
      else some (.obj (s.properties.map fun p => (p.1, toValueCore p.2)))) n =
      .ok (s.properties, n) := by
    cases hps : s.properties with
    | nil => rfl
    | cons p rest =>
      rw [hps] at hprops hp
      replace hprops := (Parse.firstRepeated_eq_none_iff _).mpr hprops
      simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false, readProperties,
        List.map_map]
      have : ((fun x : String × JsonValue => x.1) ∘ fun p : String × Schema => (p.1, toValueCore p.2))
          = fun p => p.1 := rfl
      simp only [this]
      rw [show (p.1 :: List.map (fun p => p.1) rest) = (p :: rest).map (·.1) from rfl, hprops]
      exact (within_ok_iff _ _ _ _).mpr (by
        have := readMembers_emit (ps := p :: rest) hp n
        simpa using this)
  rw [bind_ok h1, bind_ok (readOne_emit boolOr hi n), bind_ok (readList_emit hpi n),
    bind_ok (readOne_emit boolOr ha n), bind_ok (readList_emit hall n),
    bind_ok (readList_emit hany n), bind_ok (readList_emit hone n),
    bind_ok (readOne_emit toValueCore hnot n), bind_ok (readOne_emit toValueCore hif n),
    bind_ok (readOne_emit toValueCore hthen n), bind_ok (readOne_emit toValueCore helse n)]
  rfl

/-- What `items` and `additionalProperties` write reads back. -/
private theorem read_boolOr {d : Nat} {defs : List (DefKey × JsonValue)} {stack : List DefKey}
    {s : Schema} (h : ∀ n, read d defs stack (toValueCore s) n = .ok (s, n)) (hd : d ≠ 0) (n : Nat) :
    read d defs stack (boolOr s) n = .ok (s, n) := by
  unfold boolOr
  split
  · rename_i he
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [read_bool, Schema.eq_of_isEmpty he]; rfl
  · exact h n

/-- **The round trip, per node, by induction on the depth**: a canonical
schema, written, reads back as itself — leaving the `$ref` budget untouched,
whatever the definitions and the stack. -/
theorem read_toValueCore (d : Nat) : ∀ (s : Schema), canonical d s = true →
    ∀ (defs : List (DefKey × JsonValue)) (stack : List DefKey) (n : Nat),
      read d defs stack (toValueCore s) n = .ok (s, n) := by
  induction d with
  | zero => intro s hc; simp [canonical] at hc
  | succ d ih =>
    intro s hc defs stack n
    simp only [canonical, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnode, hpre⟩, hitems⟩, hprops⟩, hadd⟩, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩,
      hthen⟩, helse⟩ := hc
    have href : s.refName = none := by
      simp only [nodeCanonical, Bool.and_eq_true] at hnode
      exact Option.isNone_iff_eq_none.mp hnode.1.1.1.1.1.1
    cases hf : s.isNothing with
    | true =>
      rw [toValueCore_isNothing href hf, read_bool, Schema.eq_nothing_of_isNothing hf]
      rfl
    | false =>
    have hd0 : d + 1 ≠ 0 := by omega
    rw [toValueCore_eq s href hf]
    simp only [read]
    rw [bind_ok (by rw [classify_emit]; rfl)]
    simp only [readNode]
    rw [bind_ok (by rw [checkNode_emit]; rfl)]
    simp only [get_emitMap, keywordValue]
    have opt : ∀ (o : Option Schema), o.all (canonical d) = true →
        ∀ i, o = some i → ∀ n, read d defs stack (toValueCore i) n = .ok (i, n) :=
      fun o ho i hi n => ih i (by rw [hi] at ho; simpa using ho) defs stack n
    have lst : ∀ (l : List Schema), l.all (canonical d) = true →
        ∀ x ∈ l, ∀ n, read d defs stack (toValueCore x) n = .ok (x, n) :=
      fun l hl x hx n => ih x (List.all_eq_true.mp hl x hx) defs stack n
    have boolOpt : ∀ (o : Option Schema), o.all (canonical d) = true →
        ∀ i, o = some i → ∀ n, read d defs stack (boolOr i) n = .ok (i, n) := by
      intro o ho i hi n
      cases d with
      | zero => rw [hi] at ho; simp [canonical] at ho
      | succ d' => exact read_boolOr (fun n => opt o ho i hi n) (by omega) n
    have hch := readChildren_emit s (read d defs stack) hnode
      (fun p hp n => ih p.2 (List.all_eq_true.mp hprops p hp) defs stack n)
      (boolOpt _ hitems) (lst _ hpre) (boolOpt _ hadd) (lst _ hall) (lst _ hany) (lst _ hone)
      (opt _ hnot) (opt _ hif) (opt _ hthen) (opt _ helse) n
    rw [bind_ok hch]
    simp only [assemble_emit s hnode]
    have : ({ s with refName := none } : Schema) = s := by cases s; simp_all
    rw [this]
    rfl

/-! ### The document: no `$defs`, no `$schema` -/

private theorem foldProps_nil {α : Type} {f : Schema → List α} {ps : List (String × Schema)}
    (h : ∀ p ∈ ps, Schema.fold f p.2 = []) : Schema.foldProps f ps = [] := by
  induction ps with
  | nil => rw [Schema.foldProps]
  | cons p rest ih =>
    obtain ⟨n, s⟩ := p
    rw [Schema.foldProps, h _ List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

private theorem foldList_nil {α : Type} {f : Schema → List α} {l : List Schema}
    (h : ∀ s ∈ l, Schema.fold f s = []) : Schema.foldList f l = [] := by
  induction l with
  | nil => rw [Schema.foldList]
  | cons s rest ih =>
    rw [Schema.foldList, h _ List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

/-- A fold that is empty at every node without a `refName` is empty on a
canonical schema. -/
private theorem fold_canonical {α : Type} (f : Schema → List α) (hf : ∀ s, s.refName = none → f s = [])
    (d : Nat) : ∀ s : Schema, canonical d s = true → Schema.fold f s = [] := by
  induction d with
  | zero => intro s hc; simp [canonical] at hc
  | succ d ih =>
    intro s hc
    simp only [canonical, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnode, hpre⟩, hitems⟩, hprops⟩, hadd⟩, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩,
      hthen⟩, helse⟩ := hc
    have href : s.refName = none := by
      simp only [nodeCanonical, Bool.and_eq_true] at hnode
      exact Option.isNone_iff_eq_none.mp hnode.1.1.1.1.1.1
    have L : ∀ l : List Schema, l.all (canonical d) = true → Schema.foldList f l = [] :=
      fun l hl => foldList_nil fun x hx => ih x (List.all_eq_true.mp hl x hx)
    have O : ∀ o : Option Schema, o.all (canonical d) = true → Schema.foldOpt f o = [] := by
      intro o ho
      cases o with
      | none => rw [Schema.foldOpt]
      | some i => rw [Schema.foldOpt]; exact ih i (by simpa using ho)
    have P : Schema.foldProps f s.properties = [] :=
      foldProps_nil fun p hp => ih p.2 (List.all_eq_true.mp hprops p hp)
    rw [Schema.fold, hf s href, L _ hpre, O _ hitems, P, O _ hadd, L _ hall, L _ hany, L _ hone,
      O _ hnot, O _ hif, O _ hthen, O _ helse]
    rfl

/-- A canonical schema hoists nothing: no node has a `refName`. -/
theorem refDefs_canonical {d : Nat} {s : Schema} (h : canonical d s = true) : s.refDefs = [] :=
  fold_canonical _ (fun s hs => by simp [hs]) d s h

/-- What the emitter writes for a canonical schema: its node, alone. -/
private theorem toValue_canonical {d : Nat} {s : Schema} (h : canonical d s = true) :
    toValue s = toValueCore s := by
  have hc : s.refsCoherent = true := refsCoherent_of_fold fun f hf => fold_canonical f hf d s h
  unfold toValue
  simp only [hc, ↓reduceIte]
  unfold toValueHoisted
  rw [refDefs_canonical h]
  simp only [dedupByKey, List.foldl_nil, List.isEmpty_nil, ite_true]

private theorem emitMembers_names {s : Schema} {w : Written} {n : String} {v : JsonValue}
    (h : (n, v) ∈ emitMembers s w) : ∃ k ∈ Keyword.emitOrder, k.name = n := by
  obtain ⟨k, hk, hx⟩ := List.mem_filterMap.mp h
  cases hkv : keywordValue s w k with
  | none => rw [hkv] at hx; cases hx
  | some v' => rw [hkv] at hx; cases hx; exact ⟨k, hk, rfl⟩

/-- The emitter writes neither `$schema` nor `$defs` for a canonical schema. -/
private theorem emitMembers_not_root {s : Schema} {w : Written} {n : String} {v : JsonValue}
    (h : (n, v) ∈ emitMembers s w) :
    n ≠ Keyword.schema.name ∧ n ≠ Keyword.defs.name ∧ n ≠ Keyword.definitions.name := by
  obtain ⟨k, hk, rfl⟩ := emitMembers_names h
  have ne : ∀ k', k' ∉ Keyword.emitOrder → k.name ≠ k'.name := fun k' hk' he => by
    have := Keyword.ofName?_name k
    rw [he, Keyword.ofName?_name] at this
    cases this; exact hk' hk
  exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide)⟩

/-- **The round trip**: every canonical schema, written by the emitter and
read back within the bounds, is itself. -/
theorem ofValueWith_toValue (b : Bounds) (s : Schema) (h : canonical b.maxDepth s = true) :
    ofValueWith b (toValue s) = .ok s := by
  rw [toValue_canonical h]
  have hd : b.maxDepth ≠ 0 := by
    intro h0; rw [h0] at h; simp [canonical] at h
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hnode : s.nodeCanonical = true := by
    rw [hd'] at h; simp only [canonical, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1
  have hnoref : s.refName = none := by
    simp only [nodeCanonical, Bool.and_eq_true] at hnode
    exact Option.isNone_iff_eq_none.mp hnode.1.1.1.1.1.1
  cases hf : s.isNothing with
  | true =>
    rw [toValueCore_isNothing hnoref hf, Schema.eq_nothing_of_isNothing hf]
    unfold ofValueWith
    simp only [foreignDialect?, readRoot, hd']
    rfl
  | false =>
  rw [toValueCore_eq s hnoref hf]
  have hnone : foreignDialect? (.obj (emitMembers s (written s))) = none := by
    simp only [foreignDialect?]
    rw [List.findSome?_eq_none_iff]
    intro ⟨n, v⟩ hm
    simp [(emitMembers_not_root hm).1]
  have hroot : rootless (emitMembers s (written s)) = emitMembers s (written s) := by
    unfold rootless
    rw [List.filter_eq_self]
    intro ⟨n, v⟩ hm
    have := emitMembers_not_root hm
    simp [this.1, this.2.1, this.2.2]
  unfold ofValueWith
  rw [hnone]
  simp only [readRoot]
  rw [bind_ok (by rw [classify_emit]; rfl)]
  rw [get_emitMap, get_emitMap, get_emitMap]
  simp only [keywordValue]
  rw [bind_ok (x := liftE (checkDialect none)) rfl, bind_ok (x := liftE (readDefs .defs none)) rfl,
    bind_ok (x := liftE (readDefs .definitions none)) rfl]
  simp only [List.append_nil]
  rw [bind_ok (x := readAllDefs b.maxDepth [] []) rfl, hroot, ← toValueCore_eq s hnoref hf,
    read_toValueCore _ s h]

/-! ## The emitter writes no empty schema array

2020-12 requires `prefixItems` (Core §10.3.1.1), `allOf`, `anyOf` and `oneOf`
(§10.2.1) to be non-empty arrays of schemas. The schema type cannot hold one
empty (`[]` is the keyword absent), and the emitter writes a list only when it
is non-empty (`schemaArray`). The theorem is stated over the *document*: at
every schema position `toValue` writes (`DocReaches`, the reader's own notion
of a schema position), such a member is a non-empty array. -/

private theorem toValueCore_ref {s : Schema} {name : String} (h : s.refName = some name) :
    toValueCore s = .obj [refMember name] := by
  rw [toValueCore]; simp [h]

/-- A member the emitter writes for keyword `k` is `k`'s value. -/
private theorem keywordValue_of_mem {s : Schema} {w : Written} {k : Keyword} {v : JsonValue}
    (h : (k.name, v) ∈ emitMembers s w) : keywordValue s w k = some v := by
  obtain ⟨k', -, hx⟩ := List.mem_filterMap.mp h
  cases hkv : keywordValue s w k' with
  | none => rw [hkv] at hx; cases hx
  | some v' =>
    rw [hkv] at hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨hn, rfl⟩ := hx
    have := Keyword.ofName?_name k'
    rw [hn, Keyword.ofName?_name] at this
    cases this
    exact hkv

/-- The names a `Child` step follows. -/
private def childNames : List String :=
  Keyword.properties.name :: (singleKeywords ++ listKeywords).map (·.name)

/-- A `Child` step follows a member named in `childNames`. -/
private theorem child_name {ms : List (String × JsonValue)} {c : JsonValue}
    (h : Child (.obj ms) c) : ∃ n ∈ childNames, ∃ x, (n, x) ∈ ms := by
  cases h with
  | property hp _ => exact ⟨_, by simp [childNames], _, hp⟩
  | single hk hi => exact ⟨_, by simp [childNames]; exact Or.inr (Or.inl ⟨_, hk, rfl⟩), _, hi⟩
  | array hk hp _ => exact ⟨_, by simp [childNames]; exact Or.inr (Or.inr ⟨_, hk, rfl⟩), _, hp⟩

/-- A member that is no `Child` name does not change the children. -/
private theorem child_of_cons {n : String} {x : JsonValue} {ms : List (String × JsonValue)}
    {c : JsonValue} (hn : n ∉ childNames) (h : Child (.obj ((n, x) :: ms)) c) :
    Child (.obj ms) c := by
  have tl : ∀ {m : String} {y : JsonValue}, m ∈ childNames → (m, y) ∈ (n, x) :: ms → (m, y) ∈ ms :=
    fun hm hy => by
      rcases List.mem_cons.mp hy with he | he
      · cases he; exact absurd hm hn
      · exact he
  cases h with
  | property hp hm => exact .property (tl (by simp [childNames]) hp) hm
  | single hk hi =>
    exact .single hk (tl (by simp [childNames]; exact Or.inr (Or.inl ⟨_, hk, rfl⟩)) hi)
  | array hk hp hm =>
    exact .array hk (tl (by simp [childNames]; exact Or.inr (Or.inr ⟨_, hk, rfl⟩)) hp) hm

/-- A value the emitter writes at a schema position: a written schema, or
`true` (the empty schema, under `items` or `additionalProperties`). -/
private def Emitted (v : JsonValue) : Prop := (∃ s, v = toValueCore s) ∨ v = .bool true

private theorem written_list {l : List Schema} {cs : List JsonValue} {c : JsonValue}
    (h : schemaArray (l.map toValueCore) = some (.arr cs)) (hc : c ∈ cs) : Emitted c := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.map_cons, schemaArray, Option.some.injEq, JsonValue.arr.injEq] at h
    subst h
    have hc' : c ∈ (x :: xs).map toValueCore := by simpa using hc
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hc'
    exact Or.inl ⟨y, rfl⟩

private theorem written_opt {o : Option Schema} {c : JsonValue} (h : o.map toValueCore = some c) :
    Emitted c := by
  cases o with
  | none => cases h
  | some i => cases h; exact Or.inl ⟨i, rfl⟩

private theorem written_bool {o : Option Schema} {c : JsonValue} (h : o.map boolOr = some c) :
    Emitted c := by
  cases o with
  | none => cases h
  | some i =>
    cases h
    unfold boolOr
    split
    · exact Or.inr rfl
    · exact Or.inl ⟨i, rfl⟩

/-- **A subschema of a written schema is written.** -/
private theorem child_toValueCore {s : Schema} {c : JsonValue} (h : Child (toValueCore s) c) :
    Emitted c := by
  cases hr : s.refName with
  | some name =>
    rw [toValueCore_ref hr] at h
    obtain ⟨n, hn, x, hx⟩ := child_name h
    simp only [List.mem_singleton, refMember, Prod.mk.injEq] at hx
    rw [hx.1] at hn
    exact absurd hn (by decide)
  | none =>
    cases hf : s.isNothing with
    | true => rw [toValueCore_isNothing hr hf] at h; cases h
    | false =>
      rw [toValueCore_eq s hr hf] at h
      cases h with
      | property hp hm =>
        have hk := keywordValue_of_mem hp
        simp only [keywordValue, written] at hk
        cases hemp : (s.properties.map fun p => (p.1, toValueCore p.2)).isEmpty
        · simp only [hemp, Bool.false_eq_true, ite_false] at hk
          simp only [Option.some.injEq, JsonValue.obj.injEq] at hk
          subst hk
          obtain ⟨p, -, hp'⟩ := List.mem_map.mp hm
          cases hp'
          exact Or.inl ⟨p.2, rfl⟩
        · simp only [hemp, ite_true] at hk; cases hk
      | single hk hi =>
        have hkv := keywordValue_of_mem hi
        simp only [singleKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [keywordValue, written] at hkv
        · exact written_bool hkv
        · exact written_bool hkv
        all_goals exact written_opt hkv
      | array hk hp hm =>
        have hkv := keywordValue_of_mem hp
        simp only [listKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp only [keywordValue, written] at hkv <;>
          exact written_list hkv hm

/-- Every schema position below a written schema is written. -/
private theorem reaches_emitted {v t : JsonValue} (hv : Emitted v) (h : Reaches v t) :
    Emitted t := by
  induction h with
  | refl => exact hv
  | step hc _ ih =>
    rcases hv with ⟨s, rfl⟩ | rfl
    · exact ih (child_toValueCore hc)
    · cases hc

/-- **A written schema object's `prefixItems`, `allOf`, `anyOf` and `oneOf`
are non-empty arrays.** -/
private theorem toValueCore_schemaArray {s : Schema} {ms : List (String × JsonValue)}
    (h : toValueCore s = .obj ms) {k : Keyword} (hk : k ∈ listKeywords) {v : JsonValue}
    (hm : (k.name, v) ∈ ms) : ∃ x xs, v = .arr (x :: xs) := by
  cases hr : s.refName with
  | some name =>
    rw [toValueCore_ref hr] at h
    cases h
    simp only [List.mem_singleton, refMember, Prod.mk.injEq] at hm
    have := Keyword.ofName?_name k
    rw [hm.1, Keyword.ofName?_name] at this
    cases this
    simp [listKeywords] at hk
  | none =>
    cases hf : s.isNothing with
    | true => rw [toValueCore_isNothing hr hf] at h; cases h
    | false =>
      rw [toValueCore_eq s hr hf] at h
      cases h
      have hv := keywordValue_of_mem hm
      simp only [listKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp only [keywordValue] at hv <;>
        exact schemaArray_ne_nil hv

/-- Neither `$defs` nor `"definitions"` is a member of a written schema
object. -/
private theorem toValueCore_no_defs {s : Schema} {ms : List (String × JsonValue)}
    (h : toValueCore s = .obj ms) {k : Keyword} (hk : k ∈ defsKeywords) {x : JsonValue} :
    (k.name, x) ∉ ms := by
  intro hm
  simp only [defsKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
  cases hr : s.refName with
  | some name =>
    rw [toValueCore_ref hr] at h
    cases h
    simp only [List.mem_singleton, refMember, Prod.mk.injEq] at hm
    rcases hk with rfl | rfl <;> exact absurd hm.1 (by decide)
  | none =>
    cases hf : s.isNothing with
    | true => rw [toValueCore_isNothing hr hf] at h; cases h
    | false =>
      rw [toValueCore_eq s hr hf] at h
      cases h
      have := emitMembers_not_root hm
      rcases hk with rfl | rfl
      · exact this.2.1 rfl
      · exact this.2.2 rfl

/-- The hoisted definitions, as `toValue` writes them. -/
private def defsValue (s : Schema) : JsonValue :=
  .obj ((dedupByKey (Schema.refDefs s)).map fun (name, s') =>
    (name, toValueCore { s' with refName := none }))

/-- `toValueHoisted`'s three shapes. -/
private theorem toValue_cases (s : Schema) :
    toValueHoisted s = toValueCore s ∨
    (∃ name, toValueHoisted s = .obj [(Keyword.defs.name, defsValue s), refMember name]) ∨
    (∃ kvs, toValueCore s = .obj kvs ∧ toValueHoisted s = .obj ((Keyword.defs.name, defsValue s) :: kvs)) := by
  unfold toValueHoisted
  by_cases he : (dedupByKey s.refDefs).isEmpty = true
  · exact Or.inl (by simp only [he, ite_true])
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hr : s.refName with
    | some name => exact Or.inr (Or.inl ⟨name, rfl⟩)
    | none =>
      simp only
      cases hc : toValueCore s with
      | obj kvs => exact Or.inr (Or.inr ⟨kvs, rfl, rfl⟩)
      | _ => exact Or.inl rfl

private theorem list_name {k : Keyword} (hk : k ∈ listKeywords) :
    k.name ≠ Keyword.defs.name ∧ k.name ≠ Keyword.ref.name := by
  simp only [listKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- **Every `prefixItems`, `allOf`, `anyOf` and `oneOf` the emitter writes is a
non-empty array** (Core §10.3.1.1, §10.2.1: "MUST be a non-empty array"), at
every schema position of the document — its root, every subschema, every
`$defs` entry. The regression theorem for the emitter that wrote
`{"anyOf":[]}` for `false`; since the 2020-12-shaped type, an empty one has
no inhabitant to write. -/
theorem toValueHoisted_schemaArrays_nonempty (s : Schema) {ms : List (String × JsonValue)}
    (hr : DocReaches (toValueHoisted s) (.obj ms)) {k : Keyword} (hk : k ∈ listKeywords) {v : JsonValue}
    (hm : (k.name, v) ∈ ms) : ∃ x xs, v = .arr (x :: xs) := by
  obtain ⟨hkd, hkr⟩ := list_name hk
  have below : ∀ {s' : Schema}, Reaches (toValueCore s') (.obj ms) → ∃ x xs, v = .arr (x :: xs) :=
    fun h => by
      rcases reaches_emitted (Or.inl ⟨_, rfl⟩) h with ⟨s'', hs''⟩ | hb
      · exact toValueCore_schemaArray hs''.symm hk hm
      · cases hb
  have defn : ∀ {ds : List (String × JsonValue)} {n : String} {d : JsonValue},
      JsonValue.obj ds = defsValue s → (n, d) ∈ ds → Reaches d (.obj ms) →
      ∃ x xs, v = .arr (x :: xs) := fun hds hd hr' => by
    simp only [defsValue, JsonValue.obj.injEq] at hds
    subst hds
    obtain ⟨⟨n', s'⟩, -, he⟩ := List.mem_map.mp hd
    cases he
    exact below hr'
  rcases toValue_cases s with h | ⟨name, h⟩ | ⟨kvs, hkvs, h⟩ <;> rw [h] at hr
  · generalize hT : toValueCore s = T at hr
    cases hr with
    | root hr => rw [← hT] at hr; exact below hr
    | defn hk' hdefs _ _ => exact absurd hdefs (toValueCore_no_defs hT hk')
  · cases hr with
    | root hr =>
      cases hr with
      | refl =>
        simp only [List.mem_cons, refMember, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd h1 hkd
        · exact absurd h1 hkr
      | step hc _ =>
        obtain ⟨n, hn, x, hx⟩ := child_name hc
        simp only [List.mem_cons, refMember, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd hn (by decide)
    | defn hk' hdefs hd hr' =>
      simp only [List.mem_cons, refMember, Prod.mk.injEq, List.not_mem_nil, or_false] at hdefs
      rcases hdefs with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact defn h2 hd hr'
      · simp only [defsKeywords, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl <;> exact absurd h1 (by decide)
  · cases hr with
    | root hr =>
      cases hr with
      | refl =>
        rcases List.mem_cons.mp hm with he | he
        · simp only [Prod.mk.injEq] at he; exact absurd he.1 hkd
        · exact toValueCore_schemaArray hkvs hk he
      | step hc hr' =>
        have hc' := child_of_cons (by decide) hc
        rw [← hkvs] at hc'
        rcases reaches_emitted (child_toValueCore hc') hr' with ⟨s'', hs''⟩ | hb
        · exact toValueCore_schemaArray hs''.symm hk hm
        · cases hb
    | defn hk' hdefs hd hr' =>
      rcases List.mem_cons.mp hdefs with he | he
      · simp only [Prod.mk.injEq] at he
        exact defn he.2 hd hr'
      · exact absurd he (toValueCore_no_defs hkvs hk')

/-- **Every `prefixItems`, `allOf`, `anyOf` and `oneOf` the emitter writes is a
non-empty array**, at every schema position of the document: `toValue` is
`toValueHoisted` of the schema or of its erasure (`toValue_hoists_coherent`). -/
theorem toValue_schemaArrays_nonempty (s : Schema) {ms : List (String × JsonValue)}
    (hr : DocReaches (toValue s) (.obj ms)) {k : Keyword} (hk : k ∈ listKeywords) {v : JsonValue}
    (hm : (k.name, v) ∈ ms) : ∃ x xs, v = .arr (x :: xs) := by
  unfold toValue at hr
  exact toValueHoisted_schemaArrays_nonempty _ hr hk hm

end Json.Schema
