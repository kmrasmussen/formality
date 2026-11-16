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
theorem read_refuses_unimplemented (f : Nat) (defs : List (String × JsonValue))
    (stack : List String) {ms : List (String × JsonValue)} {n : String} {v : JsonValue}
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
theorem read_unknown_annotation (f : Nat) (defs : List (String × JsonValue)) (stack : List String)
    (ms₁ ms₂ : List (String × JsonValue)) {n : String} (v : JsonValue)
    (hk : Keyword.ofName? n = none) (hu : n ∉ unimplemented2020) :
    read f defs stack (.obj (ms₁ ++ (n, v) :: ms₂)) = read f defs stack (.obj (ms₁ ++ ms₂)) := by
  cases f with
  | zero => rfl
  | succ f => simp only [read, classify_unknown ms₁ ms₂ v hk hu]

/-! ## Subschema positions -/

/-- `c` is a subschema of the schema object `v`, one step down: a member of
`properties`, the `items` schema, an item of `prefixItems`, `anyOf` or
`oneOf`. -/
inductive Child : JsonValue → JsonValue → Prop
  | property {ms : List (String × JsonValue)} {ps : List (String × JsonValue)} {n : String}
      {c : JsonValue} :
      (Keyword.properties.name, JsonValue.obj ps) ∈ ms → (n, c) ∈ ps → Child (.obj ms) c
  | items {ms : List (String × JsonValue)} {c : JsonValue} :
      (Keyword.items.name, c) ∈ ms → Child (.obj ms) c
  | prefixItem {ms : List (String × JsonValue)} {cs : List JsonValue} {c : JsonValue} :
      (Keyword.prefixItems.name, JsonValue.arr cs) ∈ ms → c ∈ cs → Child (.obj ms) c
  | anyOf {ms : List (String × JsonValue)} {cs : List JsonValue} {c : JsonValue} :
      (Keyword.anyOf.name, JsonValue.arr cs) ∈ ms → c ∈ cs → Child (.obj ms) c
  | oneOf {ms : List (String × JsonValue)} {cs : List JsonValue} {c : JsonValue} :
      (Keyword.oneOf.name, JsonValue.arr cs) ∈ ms → c ∈ cs → Child (.obj ms) c

/-- `t` is a schema position of `v`: `v` itself, or below a `Child`. -/
inductive Reaches : JsonValue → JsonValue → Prop
  | refl (v : JsonValue) : Reaches v v
  | step {v c t : JsonValue} : Child v c → Reaches c t → Reaches v t

/-- `t` is a schema position of the document `doc`: of its root schema, or
of one of its root `$defs`. -/
inductive DocReaches : JsonValue → JsonValue → Prop
  | root {doc t : JsonValue} : Reaches doc t → DocReaches doc t
  | defn {ms ds : List (String × JsonValue)} {n : String} {d t : JsonValue} :
      (Keyword.defs.name, JsonValue.obj ds) ∈ ms → (n, d) ∈ ds → Reaches d t →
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
    {n : Nat} {res : Option (List (String × Schema)) × Nat}
    (h : readProperties r (some (.obj ps)) n = .ok res) {nm : String} {c : JsonValue}
    (hc : (nm, c) ∈ ps) : ∃ n' res', r c n' = .ok res' := by
  cases hf : Parse.firstRepeated (ps.map (·.1)) with
  | some _ => simp only [readProperties, hf] at h; cases h
  | none =>
    simp only [readProperties, hf] at h
    obtain ⟨a, n1, h1⟩ := map_ok_inv h
    exact readMembers_ok_mem ((within_ok_iff _ _ _ _).mp h1) hc

private theorem readItems_ok {r : JsonValue → ReadM Schema} {c : JsonValue} {n : Nat}
    {res : Option Schema × Nat} (h : readItems r (some c) n = .ok res) :
    ∃ n' res', r c n' = .ok res' := by
  simp only [readItems] at h
  obtain ⟨a, n1, h1⟩ := map_ok_inv h
  exact ⟨n, _, (within_ok_iff _ _ _ _).mp h1⟩

private theorem readList_ok_mem {k : Keyword} {r : JsonValue → ReadM Schema} {cs : List JsonValue}
    {n : Nat} {res : Option (List Schema) × Nat} (h : readList k r (some (.arr cs)) n = .ok res)
    {c : JsonValue} (hc : c ∈ cs) : ∃ n' res', r c n' = .ok res' := by
  cases cs with
  | nil => cases hc
  | cons v vs =>
    simp only [readList] at h
    obtain ⟨a, n1, h1⟩ := map_ok_inv h
    exact readEach_ok_mem ((within_ok_iff _ _ _ _).mp h1) hc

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
    {expand : String → JsonValue → ReadM Schema} {defs : List (String × JsonValue)}
    {stack : List String} {m : KwMap} {n : Nat} {res : Schema × Nat}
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
    (∃ n' res', readItems r (m.get .items) n' = .ok res') ∧
    (∃ n' res', readList .prefixItems r (m.get .prefixItems) n' = .ok res') ∧
    (∃ n' res', readList .anyOf r (m.get .anyOf) n' = .ok res') ∧
    (∃ n' res', readList .oneOf r (m.get .oneOf) n' = .ok res') := by
  simp only [readChildren] at h
  obtain ⟨_, n1, h1, h2⟩ := bind_ok_inv h
  obtain ⟨_, n2, h3, h4⟩ := bind_ok_inv h2
  obtain ⟨_, n3, h5, h6⟩ := bind_ok_inv h4
  obtain ⟨_, n4, h7, h8⟩ := bind_ok_inv h6
  obtain ⟨_, n5, h9, -⟩ := bind_ok_inv h8
  exact ⟨⟨_, _, h1⟩, ⟨_, _, h3⟩, ⟨_, _, h5⟩, ⟨_, _, h7⟩, ⟨_, _, h9⟩⟩

/-- **A schema object that reads, read each of its subschemas** (one level of
fuel down, same definitions, same expansion stack). -/
theorem read_child_ok {f : Nat} {defs : List (String × JsonValue)} {stack : List String}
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
  | @items ms c hi =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have him := classify_mem hcl hi
    obtain ⟨_, _, hch⟩ := readNode_children h2 him rfl
    obtain ⟨-, ⟨_, _, hit⟩, -⟩ := readChildren_ok hch
    rw [get_of_mem (classify_nodup hcl) him] at hit
    exact readItems_ok hit
  | @prefixItem ms cs c hp hmem =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have hpm := classify_mem hcl hp
    obtain ⟨_, _, hch⟩ := readNode_children h2 hpm rfl
    obtain ⟨-, -, ⟨_, _, hpr⟩, -⟩ := readChildren_ok hch
    rw [get_of_mem (classify_nodup hcl) hpm] at hpr
    exact readList_ok_mem hpr hmem
  | @anyOf ms cs c hp hmem =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have hpm := classify_mem hcl hp
    obtain ⟨_, _, hch⟩ := readNode_children h2 hpm rfl
    obtain ⟨-, -, -, ⟨_, _, hpr⟩, -⟩ := readChildren_ok hch
    rw [get_of_mem (classify_nodup hcl) hpm] at hpr
    exact readList_ok_mem hpr hmem
  | @oneOf ms cs c hp hmem =>
    simp only [read] at h
    obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv h
    have hcl := (liftE_ok_inv h1).1
    have hpm := classify_mem hcl hp
    obtain ⟨_, _, hch⟩ := readNode_children h2 hpm rfl
    obtain ⟨-, -, -, -, ⟨_, _, hpr⟩⟩ := readChildren_ok hch
    rw [get_of_mem (classify_nodup hcl) hpm] at hpr
    exact readList_ok_mem hpr hmem

/-- A schema that reads, read every schema position below it. -/
theorem read_reaches_ok {f : Nat} {defs : List (String × JsonValue)} {stack : List String}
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
theorem read_refuses_unimplemented_below (f : Nat) (defs : List (String × JsonValue))
    (stack : List String) {v : JsonValue} {ms : List (String × JsonValue)}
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

private theorem readAllDefs_ok_mem {fuel : Nat} {defs l : List (String × JsonValue)} {n : Nat}
    {res : Unit × Nat} (h : readAllDefs fuel defs l n = .ok res) {nm : String} {d : JsonValue}
    (hd : (nm, d) ∈ l) : ∃ n' res', read fuel defs [nm] d n' = .ok res' := by
  induction l generalizing n res with
  | nil => cases hd
  | cons p rest ih =>
    obtain ⟨nm', d'⟩ := p
    simp only [readAllDefs] at h
    obtain ⟨_, n1, h1, h2⟩ := bind_ok_inv h
    rcases List.mem_cons.mp hd with he | he
    · cases he
      exact ⟨n, _, (within_ok_iff _ _ _ _).mp ((within_ok_iff _ _ _ _).mp h1)⟩
    · exact ih h2 he

/-- A child of the root is a child of the root without `$schema`/`$defs`. -/
private theorem child_rootless {ms : List (String × JsonValue)} {c : JsonValue}
    (hc : Child (.obj ms) c) : Child (.obj (rootless ms)) c := by
  have keep : ∀ {k : Keyword} {x : JsonValue}, k ≠ .schema → k ≠ .defs →
      (k.name, x) ∈ ms → (k.name, x) ∈ rootless ms := by
    intro k x h1 h2 hm
    unfold rootless
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    have n1 : k.name ≠ Keyword.schema.name := fun he =>
      h1 (by have := Keyword.ofName?_name k; rw [he, Keyword.ofName?_name] at this; cases this; rfl)
    have n2 : k.name ≠ Keyword.defs.name := fun he =>
      h2 (by have := Keyword.ofName?_name k; rw [he, Keyword.ofName?_name] at this; cases this; rfl)
    simp [n1, n2]
  cases hc with
  | property hp hm => exact .property (keep (by decide) (by decide) hp) hm
  | items hi => exact .items (keep (by decide) (by decide) hi)
  | prefixItem hp hm => exact .prefixItem (keep (by decide) (by decide) hp) hm
  | anyOf hp hm => exact .anyOf (keep (by decide) (by decide) hp) hm
  | oneOf hp hm => exact .oneOf (keep (by decide) (by decide) hp) hm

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
      have root : ∀ top, doc = .obj top → ∃ m defs n4 n5 res',
          classify top = .ok m ∧ readDefs (m.get .defs) = .ok defs ∧
          readAllDefs b.maxDepth defs defs n4 = .ok ((), n5) ∧
          read b.maxDepth defs [] (.obj (rootless top)) n5 = .ok res' := by
        intro top hdoc
        subst hdoc
        simp only [readRoot] at hroot
        obtain ⟨m, n1, h1, h2⟩ := bind_ok_inv hroot
        obtain ⟨_, n2, -, h3⟩ := bind_ok_inv h2
        obtain ⟨defs, n3, h4, h5⟩ := bind_ok_inv h3
        obtain ⟨u, n4, h6, h7⟩ := bind_ok_inv h5
        have h4' := liftE_ok_inv h4
        exact ⟨m, defs, n3, n4, res, (liftE_ok_inv h1).1, h4'.1, h6, h7⟩
      cases hr with
      | root hr =>
        cases doc with
        | obj top =>
          obtain ⟨m, defs, _, n5, _, hcl, -, -, hread⟩ := root top rfl
          cases hr with
          | refl =>
            obtain ⟨e, he⟩ := classify_unimplemented hm hu
            rw [he] at hcl; cases hcl
          | step hc hr' =>
            obtain ⟨e, he⟩ := read_refuses_unimplemented_below b.maxDepth defs []
              (Reaches.step (child_rootless hc) hr') hm hu n5
            rw [he] at hread; cases hread
        | _ =>
          simp only [readRoot] at hroot
          obtain ⟨e, he⟩ := read_refuses_unimplemented_below b.maxDepth [] [] hr hm hu b.maxRefs
          rw [he] at hroot; cases hroot
      | @defn top ds nm d _ hd hmem hr' =>
        obtain ⟨m, defs, n4, _, _, hcl, hdefs, hall, -⟩ := root top rfl
        rw [get_of_mem (classify_nodup hcl) (classify_mem hcl hd)] at hdefs
        have hds : defs = ds := by
          simp only [readDefs] at hdefs
          split at hdefs
          · cases hdefs
          · cases hdefs; rfl
        subst hds
        obtain ⟨n', res', hread⟩ := readAllDefs_ok_mem hall hmem
        obtain ⟨e, he⟩ := read_refuses_unimplemented_below b.maxDepth defs [nm] hr' hm hu n'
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
  have hf : foreignDialect? (.obj (ms₁ ++ (n, v) :: ms₂)) = foreignDialect? (.obj (ms₁ ++ ms₂)) := by
    simp only [foreignDialect?, List.findSome?_append, List.findSome?_cons, hs, ite_false]
  have hr : rootless (ms₁ ++ (n, v) :: ms₂) = rootless ms₁ ++ (n, v) :: rootless ms₂ := by
    simp [rootless, List.filter_append, hs, hd]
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

/-- **A `$ref` the reader follows points into the document's own `$defs`**: it
is a fragment whose RFC 6901 pointer (§6) is `/$defs/<name>`. -/
theorem refDefinition_local {v : JsonValue} {name : String} (h : refDefinition v = .ok name) :
    ∃ r f, v = .str r ∧ r.toList = '#' :: f ∧
      Rfc6901.Pointer.ofFragment (String.ofList f) = some (refPointer name) := by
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
            · simp only [hd, ite_true, Except.ok.injEq] at h
              subst h hd
              exact ⟨r, f, rfl, hr, hp⟩
            · simp [hd] at h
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
theorem refDefinition_refTarget (name : String) : refDefinition (.str (refTarget name)) = .ok name := by
  have ht : (refTarget name).toList = '#' :: (refPointer name).toFragment.toList := by
    simp [refTarget]
  simp only [refDefinition]
  rw [ht]
  simp [Rfc6901.Pointer.ofFragment_toFragment, refPointer]

/-! ## The round trip

`free`, `nodeCanonical` and `canonical` are `@[expose]`d: a decidable
specification — `read_toValueCore` and `ofValueWith_toValue` are stated
through `canonical`, so its body is its meaning, and a client discharges it
by `decide` on its own schema. The lemmas between here and the round trip
are its steps, private. -/

/-- No keyword that constrains one type, no `enum`: what an `any`, `anyOf` or
`oneOf` node must be for the reader to produce it. -/
@[expose] def free (s : Schema) : Bool :=
  s.properties.isNone && s.required.isEmpty && s.items.isNone && s.prefixItems.isNone &&
  s.minimum.isNone && s.maximum.isNone && s.minLength.isNone && s.maxLength.isNone &&
  s.minItems.isNone && s.maxItems.isNone && s.enum.isNone && !s.additionalProperties

/-- **A node the reader can produce.** Each condition is a form the emitter
can write but the reader cannot give back, because no 2020-12 document means
it, or because it means the same as another value:

* a `refName` (a reference is inlined when read);
* `additionalProperties: true` without `properties` (not consulted, so not
  written);
* a name twice in `properties` or `required` (refused on reading);
* `enum` on a kind other than `string` (the validator consults it only there);
* an empty `prefixItems` or `oneOf` (not a 2020-12 schema:
  `#/$defs/schemaArray` has `minItems: 1`; the emitter omits the first and
  writes a `oneOf` of none as `false`, which reads back as `anyOf []`), and an
  empty `anyOf` on any node but `Schema.nothing` itself — the one empty
  applicator that round-trips, through the document `false`;
* an `anyOf`, a `oneOf` or a type-specific keyword beside a kind they are not
  read with (the validator ignores them there; the reader refuses the
  combination). -/
@[expose] def nodeCanonical (s : Schema) : Bool :=
  s.refName.isNone &&
  (s.properties.isSome || !s.additionalProperties) &&
  (s.properties.all fun ps => decide (ps.map (·.1)).Nodup) &&
  decide s.required.Nodup &&
  (s.enum.isNone || s.kind == .string) &&
  (s.prefixItems.all (!·.isEmpty)) && (s.anyOf.all (!·.isEmpty) || s.description.isNone) &&
  (s.oneOf.all (!·.isEmpty)) &&
  (match s.kind with
   | .anyOf => s.anyOf.isSome && s.oneOf.isNone && s.free
   | .oneOf => s.oneOf.isSome && s.anyOf.isNone && s.free
   | .any => s.anyOf.isNone && s.oneOf.isNone && s.free
   | _ => s.anyOf.isNone && s.oneOf.isNone)

/-- **`s` is canonical, nesting at most `d` deep**: every node is
`nodeCanonical`. Structural on `d`, so `decide` evaluates it on a concrete
schema. -/
@[expose] def canonical : Nat → Schema → Bool
  | 0, _ => false
  | d + 1, s => s.nodeCanonical &&
      (s.properties.all fun ps => ps.all fun p => canonical d p.2) &&
      (s.items.all (canonical d)) &&
      (s.prefixItems.all (·.all (canonical d))) &&
      (s.anyOf.all (·.all (canonical d))) &&
      (s.oneOf.all (·.all (canonical d)))

private theorem toValueProps_eq (ps : List (String × Schema)) :
    toValueProps ps = ps.map fun p => (p.1, toValueCore p.2) := by
  induction ps with
  | nil => rw [toValueProps]; rfl
  | cons p rest ih => obtain ⟨n, s⟩ := p; rw [toValueProps, ih]; rfl

private theorem toValueList_eq (l : List Schema) : toValueList l = l.map toValueCore := by
  induction l with
  | nil => rw [toValueList]; rfl
  | cons s rest ih => rw [toValueList, ih]; rfl

/-- What a schema's subschemas are written as. -/
private def written (s : Schema) : Written :=
  { properties := s.properties.map fun ps => ps.map fun p => (p.1, toValueCore p.2)
    items := s.items.map toValueCore
    prefixItems := s.prefixItems.map (·.map toValueCore)
    anyOf := s.anyOf.map (·.map toValueCore)
    oneOf := s.oneOf.map (·.map toValueCore) }

/-- An applicator of no alternative is written as `false`. -/
private theorem toValueCore_isFalse {s : Schema} (h : s.refName = none) (hf : s.isFalse = true) :
    toValueCore s = .bool false := by
  rw [toValueCore]
  simp [h, hf]

private theorem toValueCore_eq (s : Schema) (h : s.refName = none) (hf : s.isFalse = false) :
    toValueCore s = .obj (emitMembers s (written s)) := by
  rw [toValueCore]
  simp only [h, hf, Bool.false_eq_true, ite_false, written]
  congr 3
  · split <;> simp_all [toValueProps_eq]
  · split <;> simp_all
  · split <;> simp_all [toValueList_eq]
  · split <;> simp_all [toValueList_eq]
  · split <;> simp_all [toValueList_eq]

/-- The written keywords, classified. -/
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

private theorem readTypes_emit (k : Kind) :
    readTypes (k.typeName?.map .str) = .ok (k.typeName?.map fun _ => [k]) := by
  cases k <;> rfl

private theorem enumValues_map (k : Keyword) (vs : List String) :
    (vs.map JsonValue.str).mapM (enumValue k) = .ok (vs.map some) := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih, enumValue]; rfl

private theorem readEnum_emit (e : Option (List String)) :
    readEnum (e.map fun vals => .arr (vals.map .str)) none = .ok (e.map fun vs => (vs, false)) := by
  cases e with
  | none => rfl
  | some vs =>
    simp only [readEnum, Option.map_some, enumValues_map]
    simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map, List.filterMap_map]

private theorem objectWorld_emit (s : Schema) (h : (s.properties.isSome || !s.additionalProperties) = true) :
    objectWorld s.properties (s.properties.map fun _ => s.additionalProperties) =
      (s.properties, s.additionalProperties) := by
  cases hp : s.properties with
  | some ps => rfl
  | none =>
    rw [hp] at h
    simp at h
    simp [objectWorld, h]

private theorem constraintKeyword_emit (s : Schema) (hf : s.free = true) :
    constraintKeyword? (emitMap s (written s)) = none := by
  unfold constraintKeyword?
  suffices h : (emitMap s (written s)).find? (·.1.typeSpecific) = none by rw [h]; rfl
  rw [List.find?_eq_none]
  intro ⟨k, v⟩ hx
  have hkv : keywordValue s (written s) k = some v := by
    obtain ⟨k', -, hx'⟩ := List.mem_filterMap.mp hx
    cases h' : keywordValue s (written s) k' with
    | none => rw [h'] at hx'; cases hx'
    | some v' => rw [h'] at hx'; cases hx'; exact h'
  clear hx
  simp only [free, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff,
    Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hr⟩, hi⟩, hpi⟩, hmin⟩, hmax⟩, hminl⟩, hmaxl⟩, hmini⟩, hmaxi⟩, he⟩, ha⟩ := hf
  cases k <;> simp_all [keywordValue, written, Keyword.typeSpecific]

/-- **A node's keywords and subschemas, read back, assemble the node.** -/
private theorem assemble_emit (s : Schema) (hc : s.nodeCanonical = true) :
    assemble (emitMap s (written s))
      { properties := s.properties, items := s.items, prefixItems := s.prefixItems,
        anyOf := s.anyOf, oneOf := s.oneOf } = .ok s := by
  simp only [nodeCanonical, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨href, hworld⟩, hprops⟩, hreq⟩, henum⟩, hpre⟩, hany⟩, hone⟩, hkind⟩ := hc
  have hcons : s.kind = .anyOf ∨ s.kind = .oneOf ∨ s.kind = .any →
      constraintKeyword? (emitMap s (written s)) = none := by
    intro h
    apply constraintKeyword_emit
    rcases h with h | h | h <;>
      (rw [h] at hkind; simp only [Bool.and_eq_true] at hkind; exact hkind.2)
  unfold assemble
  simp only [get_emitMap, keywordValue, written, Option.map_map, Function.comp_def,
    optString_map, optNumber_map, optCount_map, readTypes_emit, readEnum_emit,
    readRequired_emit _ (of_decide_eq_true hreq), optBool_map, bind, Except.bind]
  simp only [written] at hcons
  rw [objectWorld_emit s hworld]
  cases s with
  | mk kind properties addl items prefixItems required description enum minimum maximum anyOf
      oneOf minLength maxLength minItems maxItems refName =>
  simp only at *
  cases kind
  case anyOf =>
    have h0 := hcons (Or.inl rfl); cases anyOf <;> cases oneOf <;> simp_all [shape, free, Kind.typeName?]
  case oneOf =>
    have h0 := hcons (Or.inr (Or.inl rfl)); cases anyOf <;> cases oneOf <;> simp_all [shape, free, Kind.typeName?]
  case any => have h0 := hcons (Or.inr (Or.inr rfl)); simp_all [shape, free, Kind.typeName?]
  all_goals (cases enum <;> simp_all [shape, admits, Kind.typeName?, List.filter])

private theorem checkNode_of_forall {m : KwMap}
    (h : ∀ x ∈ m, x.1 ≠ .schema ∧ x.1 ≠ .defs ∧ checkAnnotation x = .ok ()) :
    checkNode m = .ok () := by
  induction m with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self
    have : (x.1 == .schema || x.1 == .defs) = false := by simp [h1, h2]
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
  refine ⟨?_, ?_, ?_⟩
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

private theorem readList_emit {k : Keyword} {r : JsonValue → ReadM Schema} {o : Option (List Schema)}
    (hne : o.all (!·.isEmpty) = true) (h : ∀ l, o = some l → ∀ s ∈ l, ∀ n, r (toValueCore s) n = .ok (s, n))
    (n : Nat) : readList k r ((o.map (·.map toValueCore)).bind schemaArray) n = .ok (o, n) := by
  cases o with
  | none => rfl
  | some l =>
    cases l with
    | nil => simp at hne
    | cons s rest =>
      simp only [Option.map_some, List.map_cons, Option.bind_some, schemaArray, readList]
      have := readEach_emit (h _ rfl) 0 n
      simp only [List.map_cons] at this
      exact map_ok ((within_ok_iff _ _ _ _).mpr this)

/-- A canonical node that is not `false` has no empty `anyOf`: the one
canonical node with an empty `anyOf` is `Schema.nothing`. -/
private theorem anyOf_nonempty_of_canonical {s : Schema} (hc : s.nodeCanonical = true)
    (hf : s.isFalse = false) : s.anyOf.all (!·.isEmpty) = true := by
  rcases s with ⟨kind, properties, addl, items, prefixItems, required, description, enum, minimum,
    maximum, anyOf, oneOf, minLength, maxLength, minItems, maxItems, refName⟩
  cases anyOf with
  | none => rfl
  | some l =>
    cases l with
    | cons => rfl
    | nil =>
      exfalso
      simp only [nodeCanonical, Bool.and_eq_true] at hc
      cases kind <;> simp_all [Schema.isFalse]

/-- **A canonical node that is `false` is `Schema.nothing`**: an `anyOf` of
none, with no other keyword — what the reader makes of the document
`false`. -/
private theorem eq_nothing_of_canonical {s : Schema} (hc : s.nodeCanonical = true)
    (hf : s.isFalse = true) : s = Schema.nothing := by
  rcases s with ⟨kind, properties, addl, items, prefixItems, required, description, enum, minimum,
    maximum, anyOf, oneOf, minLength, maxLength, minItems, maxItems, refName⟩
  simp only [nodeCanonical, free, Bool.and_eq_true] at hc
  cases kind <;> try (simp [Schema.isFalse] at hf; done)
  · cases anyOf with
    | none => simp [Schema.isFalse] at hf
    | some l =>
      cases l with
      | cons => simp [Schema.isFalse] at hf
      | nil =>
        simp only [Option.isNone_iff_eq_none, Option.isSome_some, decide_eq_true_eq] at hc
        simp_all [Schema.nothing, Schema.anyOfSchemas]
  · cases oneOf with
    | none => simp [Schema.isFalse] at hf
    | some l =>
      cases l with
      | cons => simp [Schema.isFalse] at hf
      | nil => simp_all

/-- **The subschemas, written, read back** — given that each one does. -/
private theorem readChildren_emit (s : Schema) (r : JsonValue → ReadM Schema)
    (hc : s.nodeCanonical = true) (hf : s.isFalse = false)
    (hp : ∀ ps, s.properties = some ps → ∀ p ∈ ps, ∀ n, r (toValueCore p.2) n = .ok (p.2, n))
    (hi : ∀ i, s.items = some i → ∀ n, r (toValueCore i) n = .ok (i, n))
    (hpi : ∀ l, s.prefixItems = some l → ∀ x ∈ l, ∀ n, r (toValueCore x) n = .ok (x, n))
    (ha : ∀ l, s.anyOf = some l → ∀ x ∈ l, ∀ n, r (toValueCore x) n = .ok (x, n))
    (ho : ∀ l, s.oneOf = some l → ∀ x ∈ l, ∀ n, r (toValueCore x) n = .ok (x, n)) (n : Nat) :
    readChildren r (emitMap s (written s)) n =
      .ok ({ properties := s.properties, items := s.items, prefixItems := s.prefixItems,
             anyOf := s.anyOf, oneOf := s.oneOf }, n) := by
  have hany := anyOf_nonempty_of_canonical hc hf
  simp only [nodeCanonical, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hprops⟩, -⟩, -⟩, hpre⟩, -⟩, hone⟩, -⟩ := hc
  simp only [readChildren, get_emitMap, keywordValue, written]
  have h1 : readProperties r (Option.map JsonValue.obj
      (s.properties.map fun ps => ps.map fun p => (p.1, toValueCore p.2))) n =
      .ok (s.properties, n) := by
    cases hps : s.properties with
    | none => rfl
    | some ps =>
      rw [hps] at hprops
      simp only [Option.all_some, decide_eq_true_eq] at hprops
      replace hprops := (Parse.firstRepeated_eq_none_iff _).mpr hprops
      simp only [Option.map_some, readProperties, List.map_map]
      have : ((fun x : String × JsonValue => x.1) ∘ fun p : String × Schema => (p.1, toValueCore p.2))
          = fun p => p.1 := rfl
      rw [this, hprops]
      exact map_ok ((within_ok_iff _ _ _ _).mpr (readMembers_emit (hp ps hps) n))
  have h2 : readItems r (s.items.map toValueCore) n = .ok (s.items, n) := by
    cases his : s.items with
    | none => rfl
    | some i => exact map_ok ((within_ok_iff _ _ _ _).mpr (hi i his n))
  rw [bind_ok h1, bind_ok h2, bind_ok (readList_emit hpre hpi n), bind_ok (readList_emit hany ha n),
    bind_ok (readList_emit hone ho n)]
  rfl

/-- **The round trip, per node, by induction on the depth**: a canonical
schema, written, reads back as itself — leaving the `$ref` budget untouched,
whatever the definitions and the stack. -/
theorem read_toValueCore (d : Nat) : ∀ (s : Schema), canonical d s = true →
    ∀ (defs : List (String × JsonValue)) (stack : List String) (n : Nat),
      read d defs stack (toValueCore s) n = .ok (s, n) := by
  induction d with
  | zero => intro s hc; simp [canonical] at hc
  | succ d ih =>
    intro s hc defs stack n
    simp only [canonical, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hnode, hprops⟩, hitems⟩, hpre⟩, hany⟩, hone⟩ := hc
    have href : s.refName = none := by
      simp only [nodeCanonical, Bool.and_eq_true] at hnode
      exact Option.isNone_iff_eq_none.mp hnode.1.1.1.1.1.1.1.1
    cases hf : s.isFalse with
    | true =>
      -- `false`, written and read: `Schema.nothing`, which `s` is
      rw [toValueCore_isFalse href hf, eq_nothing_of_canonical hnode hf]
      rfl
    | false =>
    rw [toValueCore_eq s href hf]
    simp only [read]
    rw [bind_ok (by rw [classify_emit]; rfl)]
    simp only [readNode]
    rw [bind_ok (by rw [checkNode_emit]; rfl)]
    simp only [get_emitMap, keywordValue]
    have hch := readChildren_emit s (read d defs stack) hnode hf
      (fun ps hps p hp n => ih _ (by
        rw [hps] at hprops; simp only [Option.all_some, List.all_eq_true] at hprops
        exact hprops p hp) _ _ _)
      (fun i hi n => ih _ (by rw [hi] at hitems; simpa using hitems) _ _ _)
      (fun l hl x hx n => ih _ (by
        rw [hl] at hpre; simp only [Option.all_some, List.all_eq_true] at hpre
        exact hpre x hx) _ _ _)
      (fun l hl x hx n => ih _ (by
        rw [hl] at hany; simp only [Option.all_some, List.all_eq_true] at hany
        exact hany x hx) _ _ _)
      (fun l hl x hx n => ih _ (by
        rw [hl] at hone; simp only [Option.all_some, List.all_eq_true] at hone
        exact hone x hx) _ _ _) n
    rw [bind_ok hch]
    simp only [assemble_emit s hnode]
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
    obtain ⟨⟨⟨⟨⟨hnode, hprops⟩, hitems⟩, hpre⟩, hany⟩, hone⟩ := hc
    have href : s.refName = none := by
      simp only [nodeCanonical, Bool.and_eq_true] at hnode
      exact Option.isNone_iff_eq_none.mp hnode.1.1.1.1.1.1.1.1
    have hP : ∀ ps, s.properties = some ps → Schema.foldProps f ps = [] := fun ps hps => by
      rw [hps] at hprops; simp only [Option.all_some, List.all_eq_true] at hprops
      exact foldProps_nil fun p hp => ih _ (hprops p hp)
    have hI : ∀ i, s.items = some i → Schema.fold f i = [] := fun i hi => by
      rw [hi] at hitems; exact ih _ (by simpa using hitems)
    have hPI : ∀ l, s.prefixItems = some l → Schema.foldList f l = [] := fun l hl => by
      rw [hl] at hpre; simp only [Option.all_some, List.all_eq_true] at hpre
      exact foldList_nil fun x hx => ih _ (hpre x hx)
    have hA : ∀ l, s.anyOf = some l → Schema.foldList f l = [] := fun l hl => by
      rw [hl] at hany; simp only [Option.all_some, List.all_eq_true] at hany
      exact foldList_nil fun x hx => ih _ (hany x hx)
    have hO : ∀ l, s.oneOf = some l → Schema.foldList f l = [] := fun l hl => by
      rw [hl] at hone; simp only [Option.all_some, List.all_eq_true] at hone
      exact foldList_nil fun x hx => ih _ (hone x hx)
    rw [Schema.fold, hf s href]
    repeat' split
    all_goals simp_all

/-- A canonical schema hoists nothing: no node has a `refName`. -/
theorem refDefs_canonical {d : Nat} {s : Schema} (h : canonical d s = true) : s.refDefs = [] :=
  fold_canonical _ (fun s hs => by simp [hs]) d s h

/-- What the emitter writes for a canonical schema: its node, alone. -/
private theorem toValue_canonical {d : Nat} {s : Schema} (h : canonical d s = true) :
    toValue s = toValueCore s := by
  unfold toValue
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
    (h : (n, v) ∈ emitMembers s w) : n ≠ Keyword.schema.name ∧ n ≠ Keyword.defs.name := by
  obtain ⟨k, hk, rfl⟩ := emitMembers_names h
  have ne : ∀ k', k' ∉ Keyword.emitOrder → k.name ≠ k'.name := fun k' hk' he => by
    have := Keyword.ofName?_name k
    rw [he, Keyword.ofName?_name] at this
    cases this; exact hk' hk
  exact ⟨ne _ (by decide), ne _ (by decide)⟩

/-- **The round trip**: every canonical schema, written by the emitter and
read back within the bounds, is itself. -/
theorem ofValueWith_toValue (b : Bounds) (s : Schema) (h : canonical b.maxDepth s = true) :
    ofValueWith b (toValue s) = .ok s := by
  rw [toValue_canonical h]
  have hd : b.maxDepth ≠ 0 := by
    intro h0; rw [h0] at h; simp [canonical] at h
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hnode : s.nodeCanonical = true := by
    rw [hd'] at h; simp only [canonical, Bool.and_eq_true] at h; exact h.1.1.1.1.1
  have hnoref : s.refName = none := by
    simp only [nodeCanonical, Bool.and_eq_true] at hnode
    exact Option.isNone_iff_eq_none.mp hnode.1.1.1.1.1.1.1.1
  cases hf : s.isFalse with
  | true =>
    -- `false`: read at the root as `Schema.nothing`, which `s` is
    rw [toValueCore_isFalse hnoref hf, eq_nothing_of_canonical hnode hf]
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
    simp [this.1, this.2]
  unfold ofValueWith
  rw [hnone]
  simp only [readRoot]
  rw [bind_ok (by rw [classify_emit]; rfl)]
  rw [get_emitMap, get_emitMap]
  simp only [keywordValue]
  rw [bind_ok (x := liftE (checkDialect none)) rfl, bind_ok (x := liftE (readDefs none)) rfl]
  rw [bind_ok (x := readAllDefs b.maxDepth [] []) rfl, hroot, ← toValueCore_eq s hnoref hf,
    read_toValueCore _ s h]


/-! ## The emitter writes no empty schema array

2020-12 requires `prefixItems` (§10.3.1.1), `anyOf` (§10.2.1.2) and `oneOf`
(§10.2.1.3) to be non-empty arrays of schemas. The emitter writes each from a
list of subschemas through `schemaArray`, which writes no member for an empty
list, and writes a node whose applicator has no alternative as `false`
(`Schema.isFalse`). The theorem is stated over the *document*: at every schema
position `toValue` writes (`DocReaches`, the reader's own notion of a schema
position), a `prefixItems`, `anyOf` or `oneOf` member is a non-empty array. -/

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
  [Keyword.properties.name, Keyword.items.name, Keyword.prefixItems.name, Keyword.anyOf.name,
   Keyword.oneOf.name]

/-- A `Child` step follows a member named in `childNames`. -/
private theorem child_name {ms : List (String × JsonValue)} {c : JsonValue}
    (h : Child (.obj ms) c) : ∃ n ∈ childNames, ∃ x, (n, x) ∈ ms := by
  cases h with
  | property hp _ => exact ⟨_, by simp [childNames], _, hp⟩
  | items hi => exact ⟨_, by simp [childNames], _, hi⟩
  | prefixItem hp _ => exact ⟨_, by simp [childNames], _, hp⟩
  | anyOf hp _ => exact ⟨_, by simp [childNames], _, hp⟩
  | oneOf hp _ => exact ⟨_, by simp [childNames], _, hp⟩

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
  | items hi => exact .items (tl (by simp [childNames]) hi)
  | prefixItem hp hm => exact .prefixItem (tl (by simp [childNames]) hp) hm
  | anyOf hp hm => exact .anyOf (tl (by simp [childNames]) hp) hm
  | oneOf hp hm => exact .oneOf (tl (by simp [childNames]) hp) hm

/-- A schema array the emitter wrote holds written schemas. -/
private theorem written_list {o : Option (List Schema)} {cs : List JsonValue} {c : JsonValue}
    (h : (o.map (·.map toValueCore)).bind schemaArray = some (.arr cs)) (hc : c ∈ cs) :
    ∃ s', c = toValueCore s' := by
  cases o with
  | none => cases h
  | some l =>
    cases l with
    | nil => cases h
    | cons x xs =>
      simp only [Option.map_some, List.map_cons, Option.bind_some, schemaArray, Option.some.injEq,
        JsonValue.arr.injEq] at h
      subst h
      have hc' : c ∈ (x :: xs).map toValueCore := by simpa using hc
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hc'
      exact ⟨y, rfl⟩

/-- **A subschema of a written schema is a written schema.** -/
private theorem child_toValueCore {s : Schema} {c : JsonValue} (h : Child (toValueCore s) c) :
    ∃ s', c = toValueCore s' := by
  cases hr : s.refName with
  | some name =>
    rw [toValueCore_ref hr] at h
    obtain ⟨n, hn, x, hx⟩ := child_name h
    simp only [List.mem_singleton, refMember, Prod.mk.injEq] at hx
    rw [hx.1] at hn
    exact absurd hn (by decide)
  | none =>
    cases hf : s.isFalse with
    | true => rw [toValueCore_isFalse hr hf] at h; cases h
    | false =>
      rw [toValueCore_eq s hr hf] at h
      cases h with
      | property hp hm =>
        have hk := keywordValue_of_mem hp
        simp only [keywordValue, written] at hk
        cases hps : s.properties with
        | none => rw [hps] at hk; cases hk
        | some ps =>
          rw [hps] at hk
          simp only [Option.map_some, Option.some.injEq, JsonValue.obj.injEq] at hk
          subst hk
          obtain ⟨p, -, hp'⟩ := List.mem_map.mp hm
          cases hp'
          exact ⟨p.2, rfl⟩
      | items hi =>
        have hk := keywordValue_of_mem hi
        simp only [keywordValue, written] at hk
        cases his : s.items with
        | none => rw [his] at hk; cases hk
        | some i => rw [his] at hk; cases hk; exact ⟨i, rfl⟩
      | prefixItem hp hm =>
        have hk := keywordValue_of_mem hp
        simp only [keywordValue, written] at hk
        exact written_list hk hm
      | anyOf hp hm =>
        have hk := keywordValue_of_mem hp
        simp only [keywordValue, written] at hk
        exact written_list hk hm
      | oneOf hp hm =>
        have hk := keywordValue_of_mem hp
        simp only [keywordValue, written] at hk
        exact written_list hk hm

/-- Every schema position below a written schema is a written schema. -/
private theorem reaches_toValueCore {s : Schema} {t : JsonValue} (h : Reaches (toValueCore s) t) :
    ∃ s', t = toValueCore s' := by
  generalize hv : toValueCore s = v at h
  induction h generalizing s with
  | refl => exact ⟨s, hv.symm⟩
  | step hc _ ih =>
    subst hv
    obtain ⟨s', rfl⟩ := child_toValueCore hc
    exact ih rfl

/-- The keywords whose value 2020-12 requires to be a non-empty array of
schemas. -/
private def schemaArrayKeyword : Keyword → Bool
  | .prefixItems | .anyOf | .oneOf => true
  | _ => false

/-- **A written schema object's `prefixItems`, `anyOf` and `oneOf` are
non-empty arrays.** -/
private theorem toValueCore_schemaArray {s : Schema} {ms : List (String × JsonValue)}
    (h : toValueCore s = .obj ms) {k : Keyword} (hk : schemaArrayKeyword k = true) {v : JsonValue}
    (hm : (k.name, v) ∈ ms) : ∃ x xs, v = .arr (x :: xs) := by
  cases hr : s.refName with
  | some name =>
    rw [toValueCore_ref hr] at h
    cases h
    simp only [List.mem_singleton, refMember, Prod.mk.injEq] at hm
    have := Keyword.ofName?_name k
    rw [hm.1, Keyword.ofName?_name] at this
    cases this
    cases hk
  | none =>
    cases hf : s.isFalse with
    | true => rw [toValueCore_isFalse hr hf] at h; cases h
    | false =>
      rw [toValueCore_eq s hr hf] at h
      cases h
      have hv := keywordValue_of_mem hm
      cases k <;> (try cases hk) <;> simp only [keywordValue] at hv <;>
        (obtain ⟨l, -, hl⟩ := Option.bind_eq_some_iff.mp hv; exact schemaArray_ne_nil hl)

/-- `$defs` is a member of no written schema object. -/
private theorem toValueCore_no_defs {s : Schema} {ms : List (String × JsonValue)}
    (h : toValueCore s = .obj ms) {x : JsonValue} : (Keyword.defs.name, x) ∉ ms := by
  intro hm
  cases hr : s.refName with
  | some name =>
    rw [toValueCore_ref hr] at h
    cases h
    simp only [List.mem_singleton, refMember, Prod.mk.injEq] at hm
    exact absurd hm.1 (by decide)
  | none =>
    cases hf : s.isFalse with
    | true => rw [toValueCore_isFalse hr hf] at h; cases h
    | false =>
      rw [toValueCore_eq s hr hf] at h
      cases h
      exact (emitMembers_not_root hm).2 rfl

/-- The hoisted definitions, as `toValue` writes them. -/
private def defsValue (s : Schema) : JsonValue :=
  .obj ((dedupByKey (Schema.refDefs s)).map fun (name, s') =>
    (name, toValueCore { s' with refName := none }))

/-- `toValue`'s three shapes: the node alone; a reference beside `$defs`; the
node's members after `$defs`. -/
private theorem toValue_cases (s : Schema) :
    toValue s = toValueCore s ∨
    (∃ name, toValue s = .obj [(Keyword.defs.name, defsValue s), refMember name]) ∨
    (∃ kvs, toValueCore s = .obj kvs ∧ toValue s = .obj ((Keyword.defs.name, defsValue s) :: kvs)) := by
  unfold toValue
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

private theorem schemaArray_name {k : Keyword} (hk : schemaArrayKeyword k = true) :
    k.name ≠ Keyword.defs.name ∧ k.name ≠ Keyword.ref.name := by
  cases k <;> (try cases hk) <;> exact ⟨by decide, by decide⟩

/-- **Every `prefixItems`, `anyOf` and `oneOf` the emitter writes is a
non-empty array** (2020-12 §10.3.1.1, §10.2.1.2, §10.2.1.3: "MUST be a
non-empty array"), at every schema position of the document — its root, every
subschema, every `$defs` entry. The regression theorem for the emitter that
wrote `{"anyOf":[]}` for `false` (and `prefixItems: []` for `Schema.tuple []`). -/
theorem toValue_schemaArrays_nonempty (s : Schema) {ms : List (String × JsonValue)}
    (hr : DocReaches (toValue s) (.obj ms)) {k : Keyword}
    (hk : k = .prefixItems ∨ k = .anyOf ∨ k = .oneOf) {v : JsonValue}
    (hm : (k.name, v) ∈ ms) : ∃ x xs, v = .arr (x :: xs) := by
  have hk' : schemaArrayKeyword k = true := by rcases hk with rfl | rfl | rfl <;> rfl
  obtain ⟨hkd, hkr⟩ := schemaArray_name hk'
  -- a schema position below a written schema
  have below : ∀ {s' : Schema}, Reaches (toValueCore s') (.obj ms) → ∃ x xs, v = .arr (x :: xs) :=
    fun h => by
      obtain ⟨s'', hs''⟩ := reaches_toValueCore h
      exact toValueCore_schemaArray hs''.symm hk' hm
  -- a `$defs` entry
  have defn : ∀ {ds : List (String × JsonValue)} {n : String} {d : JsonValue},
      JsonValue.obj ds = defsValue s → (n, d) ∈ ds → Reaches d (.obj ms) →
      ∃ x xs, v = .arr (x :: xs) := fun hds hd hr' => by
    simp only [defsValue, JsonValue.obj.injEq] at hds
    subst hds
    obtain ⟨⟨n', s'⟩, -, he⟩ := List.mem_map.mp hd
    cases he
    exact below hr'
  rcases toValue_cases s with h | ⟨name, h⟩ | ⟨kvs, hkvs, h⟩ <;> rw [h] at hr
  · -- the node alone
    generalize hT : toValueCore s = T at hr
    cases hr with
    | root hr => rw [← hT] at hr; exact below hr
    | defn hdefs _ _ => exact absurd hdefs (toValueCore_no_defs hT)
  · -- a reference at the root, beside `$defs`
    cases hr with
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
    | defn hdefs hd hr' =>
      simp only [List.mem_cons, refMember, Prod.mk.injEq, List.not_mem_nil, or_false] at hdefs
      rcases hdefs with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact defn h2 hd hr'
      · exact absurd h1 (by decide)
  · -- the root node, `$defs` prepended
    cases hr with
    | root hr =>
      cases hr with
      | refl =>
        rcases List.mem_cons.mp hm with he | he
        · simp only [Prod.mk.injEq] at he; exact absurd he.1 hkd
        · exact toValueCore_schemaArray hkvs hk' he
      | step hc hr' =>
        have hc' := child_of_cons (by decide) hc
        rw [← hkvs] at hc'
        obtain ⟨s', rfl⟩ := child_toValueCore hc'
        exact below hr'
    | defn hdefs hd hr' =>
      rcases List.mem_cons.mp hdefs with he | he
      · simp only [Prod.mk.injEq] at he
        exact defn he.2 hd hr'
      · exact absurd he (toValueCore_no_defs hkvs)

end Json.Schema
