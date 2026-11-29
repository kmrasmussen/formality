-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.ClientSecretBasic
public import Url.Origin
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Extension` — the slots an OAuth extension sits on (RFC 6749 §8)

RFC 6749 §8 gives extensions five things: protocol parameters (§8.2), grant
types (§8.3), response types (§8.4), error codes (§8.5) and access-token types
(§8.1). Four are registries of *names*; the fifth is a dispatch. The base's
job is to **own the
wire encoding and the name hygiene, never own the names**: RFC 9396 (Rich
Authorization Requests) is a package of its own, requiring this package,
and the base does not import it — the direction is a property of the build
graph, not a convention.

This module is the whole client-side surface of that decision:

| name | what it is |
|---|---|
| `ParamName` | a name an extension owns: unreserved, so it needs no encoding |
| `Ext base` | the parameters one extension adds to one message, given the message's base names |
| `Ext.none` | a caller that uses no extension — the default everywhere |
| `Ext.render` | the one place an extension's values are encoded |
| `Ext.read_once` | the one way an extension reads its own parameter back |
| `readOnceSpec` | that reader, with the first-wins lookup it replaced as the counter |

## Why `fresh` is a field

`Ext.fresh` says no owned name is a base name. That is what makes *an
extension redefining a base parameter* — a second `state`, a second
`code_challenge`, `authorization_details` shadowing whatever the base sends
under that name — have **no inhabitant** rather than be ruled out by a test.
RFC 6749 §3.1: "Request and response parameters MUST NOT be included more
than once". Two consequences, both proved below: the base's pairs are a prefix
of what goes on the wire (`params_base` at each caller), and the rendered
pairs never carry a base name (`Ext.render_fresh`).

## Why `render` is the only encoder

`Ext.values` holds plaintext, and `Ext.render` percent-encodes every value.
So an extension cannot put `&`, `=` or `#` into a URL — the injection an
extension that "just appends its JSON" would have (`Ext.render_no_delims`).
The owned *name* needs no encoding (it is unreserved by the type), and the
name is written as such.

## Why `read_once`

An extension reads its own parameter from the message the base has already
read. A first-wins lookup silently *resolves* HTTP parameter pollution
(`?authorization_details=a&authorization_details=b` becomes `a`); the same
defect the JSON side refuses with `repeatedMember`. `Ext.read_once` answers
`none`, the one value, or a refusal — never a choice among several. The
`Spec`'s counter is the lookup the base has always used (`Oauth.lookupParam`,
first occurrence wins), so "refused, not resolved" is stated with teeth rather
than asserted.
-/

namespace Oauth

/-! ## A parameter name an extension owns -/

/-- **A parameter name an extension owns.** Unreserved (RFC 3986 §2.3:
`ALPHA / DIGIT / "-" / "." / "_" / "~"`) and non-empty, so it needs no
encoding, cannot be read as `&`, `=` or `#`, and can always be found again in
a query string. The proofs are fields: a name outside the set has no
inhabitant. -/
structure ParamName where
  /-- The name as it goes on the wire. -/
  wire : String
  /-- A nameless parameter is not a parameter. -/
  nonempty : wire ≠ ""
  /-- RFC 3986 §2.3's unreserved set, character by character. -/
  unreserved : ∀ c ∈ wire.toList,
    (c.isAlphanum = true) ∨ c = '-' ∨ c = '.' ∨ c = '_' ∨ c = '~'

/-- The name is the wire string: two `ParamName`s with the same `wire` are the
same name (the rest are proofs, and proof irrelevance is definitional). -/
theorem ParamName.wire_injective : Function.Injective ParamName.wire := by
  rintro ⟨w, h1, h2⟩ ⟨w', h1', h2'⟩ rfl
  rfl

instance : DecidableEq ParamName := fun a b =>
  match decEq a.wire b.wire with
  | isTrue h => isTrue (ParamName.wire_injective h)
  | isFalse h => isFalse fun e => h (congrArg ParamName.wire e)

/-- **An owned name carries no parameter delimiter** — a corollary of
`unreserved`, and the reason an extension's *key* is written as such. -/
theorem ParamName.no_delims (n : ParamName) :
    '&' ∉ n.wire.toList ∧ '=' ∉ n.wire.toList ∧ '#' ∉ n.wire.toList := by
  have h : ∀ c ∈ n.wire.toList, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '#' := by
    intro c hc
    rcases n.unreserved c hc with h | h | h | h | h <;>
      (refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he] at h <;> revert h <;> decide)
  refine ⟨?_, ?_, ?_⟩
  · intro hm; exact (h '&' hm).1 rfl
  · intro hm; exact (h '=' hm).2.1 rfl
  · intro hm; exact (h '#' hm).2.2 rfl

/-! ## The parameters one extension adds to one message -/

/-- **The parameters one extension adds to one message**, given that message's
base names. Every field is a guarantee the message builder then relies on:

* `owned_nodup` — a name is owned once, so the wire cannot carry one twice by
  the extension's own doing;
* `fresh` — no owned name is a base name (RFC 6749 §3.1: no parameter twice;
  the base's `state`, `code_challenge` and `resource` stay the base's);
* `values_owned` — a value is written under a name the extension declared;
* `values_nodup` — a name is given at most one value.

An extension that spells a base parameter therefore has no inhabitant, and
`Ext.render_fresh` states the consequence on the wire. -/
structure Ext (base : List String) where
  /-- The names this extension owns on this message. -/
  owned : List ParamName
  owned_nodup : (owned.map (·.wire)).Nodup
  /-- **The freshness rule**: no owned name is one of the base's. -/
  fresh : ∀ n ∈ owned.map (·.wire), n ∉ base
  /-- The pairs, values unencoded. -/
  values : List (String × String)
  /-- Every pair is under a name the extension owns. -/
  values_owned : ∀ kv ∈ values, kv.1 ∈ owned.map (·.wire)
  /-- A name is given once. -/
  values_nodup : (values.map (·.1)).Nodup

/-- **A caller that uses no extension** — byte-identical to a request built
before this slot existed. The default of every request type. -/
def Ext.none (base : List String) : Ext base :=
  ⟨[], by simp, by simp, [], by simp, by simp⟩

/-- **Values are unencoded here, and encoded exactly once, here.** The only
way an extension's value reaches a URL, so an extension cannot inject a
separator into it. -/
def Ext.render {base : List String} (e : Ext base) : List (String × String) :=
  e.values.map fun kv => (kv.1, percentEncode kv.2)

/-! ### What `render` guarantees -/

/-- Every rendered pair is under a name the extension owns. -/
theorem Ext.render_keys {base : List String} (e : Ext base) :
    ∀ kv ∈ e.render, kv.1 ∈ e.owned.map (·.wire) := by
  intro kv hkv
  obtain ⟨⟨k, v⟩, hv, hkv'⟩ := List.mem_map.mp hkv
  rw [← hkv']
  exact e.values_owned (k, v) hv

/-- **The freshness rule, on the wire**: no rendered pair is named by the
base. An extension cannot send `state`, `code_challenge` or
`authorization_details` over the base's own. -/
theorem Ext.render_fresh {base : List String} (e : Ext base) {k : String} (hk : k ∈ base) :
    ∀ kv ∈ e.render, kv.1 ≠ k := by
  intro kv hkv he
  exact e.fresh kv.1 (e.render_keys kv hkv) (he ▸ hk)

/-- …stated as the filter a caller uses: filtering the rendered pairs by a
base name leaves nothing. -/
theorem Ext.render_filter_base {base : List String} (e : Ext base) {k : String}
    (hk : k ∈ base) : e.render.filter (fun kv => kv.1 == k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro kv hkv
  have hne := e.render_fresh hk kv hkv
  simp [hne]

/-- Rendered names are distinct (from `values_nodup`). -/
theorem Ext.render_nodup {base : List String} (e : Ext base) :
    (e.render.map (·.1)).Nodup := by
  have h : e.render.map (·.1) = e.values.map (·.1) := by
    simp [Ext.render]
  rw [h]; exact e.values_nodup

/-- **A rendered name is never a base name**: the freshness rule read off the
rendered list, which is what a request builder's disjointness proof uses. -/
theorem Ext.render_names_fresh {base : List String} (e : Ext base) {x : String}
    (hx : x ∈ e.render.map (·.1)) : x ∉ base := by
  obtain ⟨kv, hkv, hkv'⟩ := List.mem_map.mp hx
  exact e.fresh _ (hkv' ▸ e.render_keys kv hkv)

/-- **An extension contributes nothing to a base key's reading**: any
`filterMap` whose function answers `none` for another name reads nothing from
the rendered list when the name asked for is a base name. -/
theorem Ext.render_filterMap_of_base {base : List String} (e : Ext base) {k : String}
    (hk : k ∈ base) {α : Type} (g : String × String → Option α)
    (hg : ∀ kv, kv.1 ≠ k → g kv = Option.none) : e.render.filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro kv hkv
  exact hg kv (e.render_fresh hk kv hkv)

/-- A value `render` produced is a `percentEncode` output — what a caller's
"this value is delimited safely" proof discharges its value case with. -/
theorem Ext.render_value {base : List String} (e : Ext base) {kv : String × String}
    (h : kv ∈ e.render) : ∃ s, kv.2 = percentEncode s := by
  obtain ⟨⟨k, v⟩, _, hkv⟩ := List.mem_map.mp h
  rw [← hkv]
  exact ⟨v, rfl⟩

/-- **A rendered pair carries no delimiter**: the key is unreserved by the
type, the value is `percentEncode`d, whose output has none of
`&`, `=`, `#`, `?`, `/`, `\` or a space (`Url.percentEncodeStr_no_delims`). -/
theorem Ext.render_no_delims {base : List String} (e : Ext base) :
    (∀ kv ∈ e.render, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    ∧ ∀ kv ∈ e.render, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList := by
  refine ⟨?_, ?_⟩
  · intro kv hkv
    have hmem := e.render_keys kv hkv
    have hc : ∀ n ∈ e.owned, '&' ∉ n.wire.toList ∧ '=' ∉ n.wire.toList ∧ '#' ∉ n.wire.toList :=
      fun n _ => n.no_delims
    obtain ⟨n, hn, hw⟩ := List.mem_map.mp hmem
    rw [← hw]
    exact hc n hn
  · intro kv hkv
    obtain ⟨⟨k, v⟩, _, hkv'⟩ := List.mem_map.mp hkv
    rw [← hkv']
    have h1 : '&' ∉ (percentEncode v).toList := by
      intro hm
      unfold percentEncode at hm
      exact (Url.percentEncodeStr_no_delims v.toUTF8 '&' hm).1 rfl
    have h2 : '#' ∉ (percentEncode v).toList := by
      intro hm
      unfold percentEncode at hm
      exact (Url.percentEncodeStr_no_delims v.toUTF8 '#' hm).2.2.1 rfl
    exact ⟨h1, h2⟩

/-! ## Reading an extension's own parameter back -/

/-- The occurrences of `n` in a parameter list, in order. -/
def occurrences (ps : List (String × String)) (n : ParamName) : List (String × String) :=
  ps.filter fun kv => kv.1 == n.wire

/-- **The one way an extension reads its own parameter**: absent, exactly one
occurrence, or a refusal. A repeated parameter is refused rather than resolved
(HTTP parameter pollution, the same attack shape as a duplicate JSON key). -/
def read_once (ps : List (String × String)) (n : ParamName) : Except String (Option String) :=
  match occurrences ps n with
  | [] => .ok none
  | [kv] => .ok (some kv.2)
  | _ => .error s!"parameter {n.wire} appears more than once"

/-- Every occurrence is under the name asked for. -/
theorem occurrences_key {ps : List (String × String)} {n : ParamName} :
    ∀ kv ∈ occurrences ps n, kv.1 = n.wire := by
  intro kv hkv
  rw [occurrences, List.mem_filter] at hkv
  simpa using hkv.2

/-- **What an accepted value was read from**: exactly one occurrence, with that
value. -/
theorem read_once_some {ps : List (String × String)} {n : ParamName} {v : String}
    (h : read_once ps n = .ok (some v)) : occurrences ps n = [(n.wire, v)] := by
  cases hocc : occurrences ps n with
  | nil => simp [read_once, hocc] at h
  | cons kv rest =>
    cases rest with
    | cons kv' rest' => simp [read_once, hocc] at h
    | nil =>
      obtain ⟨k, w⟩ := kv
      simp [read_once, hocc] at h
      have hk : k = n.wire := by
        have := occurrences_key (n := n) (kv := (k, w)) (by rw [hocc]; simp)
        simpa using this
      subst hk
      rw [← h]

/-- A name that occurs no time reads as absent — never as a value. -/
theorem read_once_none {ps : List (String × String)} {n : ParamName}
    (h : occurrences ps n = []) : read_once ps n = .ok none := by
  simp [read_once, h]

/-- **A repeated parameter is refused**, not resolved. -/
theorem read_once_repeated {ps : List (String × String)} {n : ParamName} {v w : String}
    {rest : List (String × String)} (h : occurrences ps n = (n.wire, v) :: (n.wire, w) :: rest) :
    ∃ msg, read_once ps n = .error msg := by
  simp only [read_once, h]
  exact ⟨_, rfl⟩

/-! ## `read_once`, with teeth: the counter is the first-wins lookup -/

/-- A reader of one owned parameter, as an implementation. -/
abbrev ParamReader := List (String × String) → ParamName → Except String (Option String)

/-- **The property**: an accepted value came from exactly one occurrence. -/
def ReadsOnce (r : ParamReader) : Prop :=
  ∀ ps n v, r ps n = .ok (some v) → occurrences ps n = [(n.wire, v)]

/-- **The lookup the base has always used** (`Oauth.lookupParam`): the first
occurrence wins and a repeat is silently resolved. `lookupParam_firstWins`
(`Oauth.Rfc6749`) is the equation that makes this counter literally the
base's own reader. -/
def firstWins (ps : List (String × String)) (n : ParamName) : Except String (Option String) :=
  .ok ((ps.find? fun kv => kv.1 == n.wire).map Prod.snd)

theorem read_once_readsOnce : ReadsOnce read_once :=
  fun _ _ _ h => read_once_some h

/-- **"Refused, not resolved", with teeth.** The counter is first-wins: on
`?details=a&details=b` it resolves `a`, and the property refuses it, because
the occurrences are not one pair. -/
def readOnceSpec (n : ParamName) : Formality.Spec ParamReader where
  prop := ReadsOnce
  impl := read_once
  satisfies := read_once_readsOnce
  counter := firstWins
  rejects := by
    intro h
    have hacc : firstWins [(n.wire, "a"), (n.wire, "b")] n = .ok (some "a") := by
      simp [firstWins]
    have hocc := h _ _ _ hacc
    have hlen : (occurrences [(n.wire, "a"), (n.wire, "b")] n).length = 2 := by
      simp [occurrences]
    rw [hocc] at hlen
    simp at hlen

end Oauth
