-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route

public section
@[expose] section

/-!
# Typed query parameters

## The defect this closes

A `GET` route's parameters were read with string literals:

```lean
ctx.query.find? (fun (k, _) => k == "provider")
```

Nothing checks that `"provider"` is a parameter the route accepts. Nothing
notices when it is renamed. It does not appear in the OpenAPI document, so the
generated docs are wrong in a way no test detects. And a typo compiles, returns
`none`, and reads as "absent" — so the failure is silent *and* permissive.

That is the schema and the handler agreeing by convention, which is the
compromise this framework exists to refuse. It survived because `GET` routes
had nowhere to put their input: `Route`'s `In` is decoded from the *body*, and
a browser cannot send one.

## The fix, and why it is this shape

Query parameters are decoded through the **same `ApiType`** as a body. A route
declares

```lean
structure LoginParams where
  provider : Option String
  login_hint : Option String
  deriving ApiType
```

and gets the parser, the JSON Schema and the OpenAPI entry from that one
declaration — the property the framework already has for bodies, extended to
the one input that could not use it.

`queryToJson` is the bridge: it turns `?a=1&b=x` into `{"a":"1","b":"x"}` so
the existing decoder does the work. That means **every value arrives as a
string**, which is honest rather than convenient: a query string has no types,
and a field wanting a `Nat` must say so with a decoder that parses one. Pretending
`?n=1` is a number is how `?n=1e999` becomes a surprise.

**This bridge is the query's alone.** It was the form body's too until
2026-11-23: `decodeFormBody` fell back to it for an input with no
form, which read `body=good&body=evil` as `body=good` (first of a repeated key,
`queryToJson_first_wins`) — a value a proxy, a WAF or the page's own script
might read as `evil`. A `.form` route now must have a form
(`Route.formTyped`), whose decoder refuses the repeat.

## Since (2026-10-17): the query IS the route's input

The paragraphs above describe `decodeQuery`, which a handler calls itself. A
route on a bodyless method (`Method.bodyless`: GET, HEAD, DELETE) now declares
its query as its typed input `In`, and the FRAMEWORK decodes it
(`AnyRoute.decodeInput` → `decodeQueryInput`): `In` is named once, and the
parser, the JSON Schema, the OpenAPI `in: query` parameters
(`AnyRoute.queryInputParams`, `toOperation_query_input`) and the API surface's
request shape (`Api.Endpoint.requestReader`: the decoder alone) all come from
it. A declared parameter given twice is refused (`decodeQueryInput_refuses_repeat`);
unknown parameters are ignored; nothing is coerced, and the API gate names a
query field that is not a string (`Api.Endpoint.queryProblems`).
`RequestContext.query` remains, raw, for the one honest use: a protocol that
must see the exact pairs (an OAuth callback detecting duplicates itself).

## What this does not do

It does not make a *missing* parameter a type error — `Option` fields still
decode to `none`. Making presence mandatory is the route's business: declare
the field non-`Option` and the decode fails, which is the framework reporting a
bad request rather than a handler discovering it later.
-/

namespace Ndugueo

open Rfc8259 (JsonValue)

-- `queryFields` and `queryToJson` are defined in `Ndugueo.Route` because
-- `AnyRoute.decodeQueryInput` (that module) reaches them; the theorems about
-- them stay here. Since 2026-11-23 this bridge is the QUERY's
-- alone: a form body is decoded only by the form the input carries
-- (`ApiType.fromForm?`, `AnyRoute.decodeFormBody`), never through
-- `queryToJson`.

/-- **Legacy**: decode query parameters inside a handler. Superseded by a
bodyless route's typed input (`AnyRoute.decodeInput`, `decodeQueryInput`),
which the framework decodes, refuses a repeated declared parameter for, and
publishes in the OpenAPI document and the API surface from the same `In`.
First occurrence wins here (`queryToJson_first_wins`).

Returns the framework's own error on a bad decode, so a malformed query is a
400 from the framework rather than a handler's problem. -/
def decodeQuery (α : Type) [ApiType α] (q : Array (String × String))
    : Except FrameworkError α :=
  match Json.decode (α := α) (queryToJson q) with
  | .error e => .error (FrameworkError.schemaViolation (toString e))
  | .ok a => .ok a

end Ndugueo

namespace Ndugueo

open Rfc8259 (JsonValue)

-- `queryParamsOf`, `queryNames` and `decodeQueryInput` are defined in
-- `Ndugueo.Route`, beside `decodeBody`, because `AnyRoute.run` and
-- `AnyRoute.toOperation` reach them. The theorems are here.

/-! ## Query input: where it comes from -/

/-- A bodyless route's input is decoded from the query string. -/
theorem decodeInput_bodyless (In : Type) [ApiType In] {m : Method} (fmt : BodyFormat)
    (ht : fmt = .form → (ApiType.fromForm? (α := In)).isSome = true)
    (req : RawRequest) (h : m.bodyless = true) :
    AnyRoute.decodeInput In m fmt ht req = decodeQueryInput In req.query := by
  simp [AnyRoute.decodeInput, h]

/-- Every other route's, from the body, as its format says. -/
theorem decodeInput_body (In : Type) [ApiType In] {m : Method} (fmt : BodyFormat)
    (ht : fmt = .form → (ApiType.fromForm? (α := In)).isSome = true)
    (req : RawRequest) (h : m.bodyless = false) :
    AnyRoute.decodeInput In m fmt ht req = AnyRoute.decodeBody In fmt ht req.body := by
  simp [AnyRoute.decodeInput, h]

/-- **A bodyless route's input does not depend on the body** — whatever bytes
arrive after the header. The mutation this pins is the defect it fixes: a GET
decoding its input from the body, which a browser cannot send. -/
theorem decodeInput_ignores_body (In : Type) [ApiType In] {m : Method} (fmt : BodyFormat)
    (ht : fmt = .form → (ApiType.fromForm? (α := In)).isSome = true)
    (req : RawRequest) (b : String) (h : m.bodyless = true) :
    AnyRoute.decodeInput In m fmt ht { req with body := b } =
      AnyRoute.decodeInput In m fmt ht req := by
  simp [AnyRoute.decodeInput, h]

/-- **A declared parameter given twice is refused** — for every query type and
every query. -/
theorem decodeQueryInput_refuses_repeat (In : Type) [ApiType In] (q : Array (String × String))
    (n : String) (hn : n ∈ queryNames In) (hr : 1 < (q.toList.filter (·.1 == n)).length) :
    ∃ e, decodeQueryInput In q = .error e := by
  unfold decodeQueryInput
  have hm : n ∈ repeatedParams (queryNames In) q := by
    simp only [repeatedParams, List.mem_filter, decide_eq_true_eq]
    exact ⟨hn, hr⟩
  cases h : repeatedParams (queryNames In) q with
  | nil => rw [h] at hm; cases hm
  | cons k _ => exact ⟨_, rfl⟩

/-- An undeclared parameter may repeat: nothing reads it. -/
theorem repeatedParams_undeclared (names : List String) (q : Array (String × String))
    (n : String) (hn : n ∉ names) : n ∉ repeatedParams names q := by
  simp only [repeatedParams, List.mem_filter, not_and]
  exact fun h => absurd h hn

/-! ## What the decoder guarantees -/

/-- An empty query is an empty object, so every `Option` field decodes to
`none` rather than to an error. The property that keeps `?`-less URLs working. -/
theorem queryToJson_empty : queryToJson #[] = .obj [] := rfl

/-- **The first duplicate wins**, and it is stated rather than inherited from a
fold's direction. `?a=1&a=2` yields `1`.

Worth pinning because a query string may legally repeat a key with no agreed
meaning, and "which one wins" is exactly the unstated detail two
implementations disagree about -- the same class of ambiguity that
`Rfc9112.framing` exists to reject in headers. -/
theorem queryToJson_first_wins (k v w : String) :
    queryToJson #[(k, v), (k, w)] = .obj [(k, .str v)] := by
  simp [queryToJson, queryFields]

/-- A single pair round-trips to the object a decoder expects. -/
theorem queryToJson_single (k v : String) :
    queryToJson #[(k, v)] = .obj [(k, .str v)] := rfl

/-! ## No coercion — the property, and why it is pinned rather than left implicit

`queryToJson` emits `.str` for every value, unconditionally. That is stated
in the header above as a design choice; these theorems make it a **constraint on
later implementations**, and the reason is a security finding from a different
implementation of this framework.

An independent review of a sibling implementation, sweeping all Unicode
codepoints 0..0x10FFFF, found two defects that both existed only because that
implementation *did* coerce query values to JSON types:

* **Non-injective coercion (LOW).** A JSON parser skips surrounding
  whitespace, so `?a= true` became the boolean `true` while `?a=true` also did.
  The coerced value was not a function of the wire bytes. At a trust boundary an
  attacker choosing between spellings that land on one value is the entire shape
  of a smuggling bug.
* **Value erasure that passed schema validation (HIGH).** A key whose values
  could not be looked up produced an empty **array**, and `{"tags":[]}` is a
  valid `List String` — so a query-scoped filter, owner or tag could be *erased*
  while every schema check still passed. A validator that can be talked out of
  seeing a value is worse than no validator, because the route believes it was
  checked.

Neither defect can occur here, and not by luck: the first needs a parse step
this function does not have, and the second needs an array-valued branch it does
not have either. `queryToJson_values_are_strings` says so.

**The point is what happens next.** Coercion is a standing ergonomic
temptation — someone will want `?id=1` to decode into a `Nat` field. If they add
it, this theorem breaks, and they are forced to preserve injectivity (and the
no-empty-array property) while doing it rather than rediscovering both findings.
That converts a fixed bug in another branch into a rule this one cannot silently
lose.

**Where the property is stated, and why there.** `queryFields` is the member
list the object is built from, and the property is stated there, where it is
provable by induction on the fold and where breaking it is exactly what adding
coercion would do. Since the object IS that list (`JsonValue.obj`);
over `Lean.Json` it was a `Std.TreeMap.Raw` built by `mkObj`, which is why the
statement was put on the list in the first place. -/

/-- `queryToJson` is the object of those fields. Definitional, and stated so
the theorem below is visibly about the value the function returns rather than
about a helper that might drift from it. -/
theorem queryToJson_eq_obj_fields (q : Array (String × String)) :
    queryToJson q = .obj (queryFields q) := rfl

/-- **Every value is a string.** No query value is ever coerced to a number,
boolean, null, array or object — for any input.

This is the injectivity guarantee in its strongest available form: `.str` is
injective, so distinct wire values stay distinct JSON values. It is also what
makes the empty-array bypass unrepresentable: an array is not a `.str`, so
no value this function emits can be one. -/
theorem queryToJson_values_are_strings (q : Array (String × String)) :
    ∀ p ∈ queryFields q, ∃ s, p.2 = JsonValue.str s := by
  -- The invariant holds of the initial accumulator (vacuously) and is preserved
  -- by each step, since a step either keeps the accumulator or appends exactly
  -- one `.str` pair. Generalised over the accumulator so the induction goes
  -- through.
  suffices h : ∀ (l : List (String × String)) (acc : List (String × JsonValue)),
      (∀ p ∈ acc, ∃ s, p.2 = JsonValue.str s) →
      ∀ p ∈ l.foldl (init := acc) (fun acc (k, v) =>
          if acc.any (fun (k', _) => k' == k) then acc else acc ++ [(k, JsonValue.str v)]),
        ∃ s, p.2 = JsonValue.str s from
    h q.toList [] (by intro p hp; exact absurd hp (by simp))
  intro l
  induction l with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    intro acc hacc p hp
    apply ih _ _ _ hp
    -- The step preserves the invariant in both branches: it either keeps the
    -- accumulator, or appends exactly one pair whose value is a `.str`.
    show ∀ r ∈ (if acc.any (fun q => q.1 == k) then acc
                else acc ++ [(k, JsonValue.str v)]), ∃ s, r.2 = JsonValue.str s
    by_cases hdup : (acc.any (fun q => q.1 == k)) = true
    · rw [ite_eq_left hdup]; exact hacc
    · rw [ite_eq_right hdup]
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hacc r hr
      · have hr' : r = (k, JsonValue.str v) := by simpa using hr
        exact ⟨v, by rw [hr']⟩

end Ndugueo
