-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- `Json.Text` brings formality-rfc8259's printer with its `@[csimp]` fast path
-- and its round-trip lemmas; nothing here or below is a `Lean*` module.
--: this module itself needs only `Rfc8259.ValueFastEq` of it,
-- privately (fl-needless: 2377 needlessImport findings ride on this edge). It
-- stays public until its re-export's one user outside this package,
-- `NdugueoPerf.Run` (it names `Json.decodeText`), imports `Json.Text` itself.
public import Json.Text
-- The pretty printer and its `@[csimp]` (the linear `Fast.pretty`), which
-- must be in scope where `jsonPretty` is compiled.
public import Rfc8259.Pretty
-- `jsonText`, the total compact printer: formality-parse's since.
public import Rfc8259.JsonText
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

--: Ndugueo's run-time closure is Lean-free. Every module that
-- writes a JSON body reaches it through here, not through `Lean.Json`.
#lean_free_at_runtime

public section
@[expose] section

/-!
# The text of a JSON body

Every JSON body Ndugueo sends — a route's output, a refusal, the OpenAPI
document — is a `Rfc8259.JsonValue` written by formality-rfc8259's printer
(`JsonValue.print`, compiled to its fast twin by a proved `@[csimp]`). The
printer it replaced was `Lean.Json.compress`, which put all of `Lean` in every
server's start-up.

## What changed on the wire, and what did not

The printer is compact, as `compress` was. Three differences, none of which a
JSON reader can see (RFC 8259 §4, §7):

* **member order** is the order the value holds — a derived type's field
  order — where `Lean.Json` (a `TreeMap`) sorted names;
* **three control characters** are escaped by their short forms (`\t`, `\b`,
  `\f`), where Lean wrote `\u0009`, `\u0008`, `\u000c`;
* **a fraction** is written from its exact `Decimal` (`1.50` stays `1.50`;
  no exponent form).

## Total, and honest about depth

`JsonValue.print` declines (`none`) a value nested deeper than the parser's
bound (`defaultMaxDepth`, 512) — the text would be refused by our own reader.
A response is not read back by us, so `jsonText` writes such a value anyway, at
its own depth (`print? (depth v) v`, which succeeds: `print?_isSome_of_depth_le`)
rather than substituting `null` (`printD`'s fallback, which would send a body
that says something else). `jsonText_eq_print` says the fast path is the
printer's text whenever the printer has one.

**`jsonText` is formality-parse's** (`Rfc8259.jsonText`,
`Rfc8259/JsonText.lean`) since: it was written here and moved down
unchanged. Until this module re-exported it as `Ndugueo.jsonText`;
the alias is gone, and every caller (Ndugueo's own modules included) names it
`Rfc8259.jsonText` or opens it from there, so the name says which layer
owns the bytes. This module still imports it publicly, so an importer of
Ndugueo has it in scope.
-/

namespace Ndugueo

open Rfc8259 (JsonValue)

/-! ## For a human: pretty text

(The canonical order an identity is rendered in, `sortedObj`, is the API
model's canonical form, `ApiCompat.sortedObj`.)

`jsonPretty` is for a document a person reads or reviews in a diff — the served
`/openapi.json`, a committed snapshot. It is formality-rfc8259's
`JsonValue.pretty` (`Rfc8259/Pretty.lean`): a container that fits on its line
(80 columns, counting its indentation and its member name) is written on it, as
`{"a": 1, "b": [2, 3]}`; one that does not is broken, one member or item per
line, indented two spaces.

Until the printer was written here, and it was quadratic: it built
the whole flat text of every container to decide whether it fit, at every
level (measured on the Worker port: `/openapi.json` 3.5× slower). The definition
moved to formality-parse unchanged, as the specification, so the bytes are the
same by construction; what runs is its linear twin, `Fast.pretty`, proved equal
by `@[csimp] JsonValue.pretty_eq_fast`. The read-back law
(`JsonValue.parse_pretty`) is stated there, beside the compact printer's. -/

/-- **A JSON value as text for a human**: what fits on a line is on it. -/
def jsonPretty (v : JsonValue) : String := JsonValue.pretty v

/-- **The member `k` of `v`, or `null`** — for reading a document the
framework wrote (a suite, a tool): `memberD (memberD doc "paths") "/x"`. An
absent member and a `null` one read alike, which is right for navigation and
wrong for a decoder; a decoder is `Json.decode`. (`Lean.Json.getObjValD`'s
place, for the code that used it.) -/
def memberD (v : JsonValue) (k : String) : JsonValue := (v.lookup k).getD .null

/-- The first entry of each name, in order: what an object's members must be,
since a JSON object names each member once (RFC 8259 §4; `json-unique-names`). -/
def firstByName {α : Type} (kvs : List (String × α)) : List (String × α) :=
  kvs.foldl (fun acc (k, v) => if acc.any (·.1 == k) then acc else acc ++ [(k, v)]) []

/-- **`firstByName` names each member once.** -/
theorem firstByName_nodup {α : Type} (kvs : List (String × α)) :
    ((firstByName kvs).map (·.1)).Nodup := by
  suffices h : ∀ (l acc : List (String × α)), (acc.map (·.1)).Nodup →
      ((l.foldl (fun acc (k, v) => if acc.any (·.1 == k) then acc else acc ++ [(k, v)]) acc).map
        (·.1)).Nodup from h kvs [] List.nodup_nil
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons p rest ih =>
    intro acc h
    apply ih
    obtain ⟨k, v⟩ := p
    by_cases hk : acc.any (·.1 == k) = true
    · simp only [hk, ite_true]; exact h
    · simp only [hk, Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb; subst hb; subst hab
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hk
      obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp ha
      exact hk _ hm rfl

/-- **On members that already name each member once, `firstByName` is the
identity** — so a document whose names are distinct is sent as it was built,
in its own order. -/
theorem firstByName_of_nodup {α : Type} {kvs : List (String × α)}
    (h : (kvs.map (·.1)).Nodup) : firstByName kvs = kvs := by
  suffices g : ∀ (l acc : List (String × α)), ((acc ++ l).map (·.1)).Nodup →
      l.foldl (fun acc (k, v) => if acc.any (·.1 == k) then acc else acc ++ [(k, v)]) acc = acc ++ l from
    g kvs [] h
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons p rest ih =>
    intro acc hn
    obtain ⟨k, v⟩ := p
    have hk : acc.any (·.1 == k) = false := by
      have hn' := hn
      rw [List.map_append, List.map_cons] at hn'
      have hnot := (List.nodup_append.mp hn').2.2
      rw [Bool.eq_false_iff]
      intro hacc
      obtain ⟨q, hq, hqk⟩ := List.any_eq_true.mp hacc
      exact hnot q.1 (List.mem_map_of_mem hq) k (by simp) (by simpa using hqk)
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ite_false]
    rw [ih (acc ++ [(k, v)]) (by simpa using hn)]
    simp

/-- An object of string members: the shape of every framework refusal body
(`{"error": "…", "message": "…"}`). -/
def strObj (ms : List (String × String)) : JsonValue :=
  .obj (ms.map fun (k, v) => (k, .str v))

/-- **An object of string members is two levels deep** — the shape a refusal
body (`Oauth.ResourceServer.challengeResponse`) has, and the bound a transport needs to
put it in a message (`Mcp.Message`). -/
theorem strObj_depth (ms : List (String × String)) : (strObj ms).depth ≤ 2 := by
  unfold strObj
  simp only [Rfc8259.JsonValue.depth]
  have h : Rfc8259.JsonValue.depthMembers
      (ms.map fun kv => (kv.1, Rfc8259.JsonValue.str kv.2)) ≤ 1 :=
    Rfc8259.JsonValue.depthMembers_le_of (by
      intro kv hkv
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hkv
      simp [Rfc8259.JsonValue.depth])
  omega

end Ndugueo
