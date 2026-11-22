-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.Query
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
# Where a URI reference points — the part of resolution that picks the origin

A `Location` header, an `href`, a `redirect_uri`: each is a **URI reference**
(RFC 3986 §4.1) that a browser resolves against the URL of the response or page
it came from. Most of what resolution does is path arithmetic. One decision in it
is a security decision, and this module states only that one:

> **does the result keep the base's origin, or can the reference name another?**

That is the whole content of an *open redirect* (RFC 9700 §4.11): a site that
answers with a `Location` it took from a query parameter, where the parameter
named another origin.

## The two documents, and why both

**RFC 3986 §5.2.2** decides it for a conforming parser: the target takes the
base's authority exactly when the reference has **no scheme** (§3.1:
`ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"`) and **does not begin with
`//`** (§4.2, a *network-path reference*).

**Browsers do not run RFC 3986.** They run the WHATWG URL Standard's basic URL
parser (§4.4), which first rewrites the input in three ways that each move an
attack past a check written against RFC 3986 alone:

1. leading C0 controls and spaces are stripped — `" //evil.com"`;
2. every ASCII tab and newline is **removed**, anywhere — `"/\t/evil.com"`
   becomes `"//evil.com"`;
3. for a *special* scheme (`http`, `https`, …) a backslash is a slash —
   `"/\\evil.com"` is a network-path reference to `evil.com`.

So `browserNormalize` applies those three rewrites, and `keepsOrigin` asks
RFC 3986's two questions of the result. Each rewrite is the reason a historical
open-redirect check failed; a model that left one out would be the model the
attack was designed against.

## What this is, honestly

`keepsOrigin s = true` is a **sufficient** condition, not a characterisation:

* any scheme at all is treated as leaving the origin, although WHATWG resolves
  `https:/x` against an `https` base relatively. Conservative, and nothing here
  needs the exception.
* trailing C0/space stripping (also §4.4) is not modelled. It removes characters
  only at the end, and neither question looks past the first `:` or the first
  two characters, so it cannot turn a `false` into a `true`. Argued, not proved.
* it models the *special-scheme* parser. A non-special base (`file:`, a custom
  scheme) does not treat `\` as `/`; the model is then still sound, merely
  stricter than necessary.

It is a model of the browser, and its adequacy is a claim about software outside
this repository. The honest form of that claim is the one above: each rewrite is
cited, and the conservative choices only ever make the predicate refuse more.
-/

namespace Url
open Parse

/-! ## The browser's rewrites (WHATWG URL §4.4) -/

/-- A C0 control or space: U+0000 to U+0020. Stripped from the front.
`@[expose]`d: part of the browser model `keepsOrigin` is defined by; see
`keepsOrigin`. -/
@[expose] def isC0OrSpace (c : Char) : Bool := c.toNat ≤ 0x20

/-- ASCII tab or newline: removed from anywhere in the input.
`@[expose]`d: part of the browser model `keepsOrigin` is defined by; see
`keepsOrigin`. -/
@[expose] def isTabOrNewline (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r'

/-- What a browser does to a reference before it decides where it points.

Order as in the standard: strip the leading C0-or-space run, remove every tab
and newline, and read `\` as `/` (the special-scheme rule).
`@[expose]`d: part of the browser model `keepsOrigin` is defined by; see
`keepsOrigin`. -/
@[expose] def browserNormalize (s : List Char) : List Char :=
  ((s.dropWhile isC0OrSpace).filter (fun c => !isTabOrNewline c)).map
    (fun c => if c == '\\' then '/' else c)

/-! ## RFC 3986's two questions -/

/-- RFC 3986 §3.1 `scheme` characters after the first.
`@[expose]`d: part of the browser model `keepsOrigin` is defined by; see
`keepsOrigin`. -/
@[expose] def isSchemeChar (c : Char) : Bool := c.isAlphanum || c == '+' || c == '-' || c == '.'

/-- Does the reference begin with a scheme (`ALPHA *(scheme-char) ":"`)?
`@[expose]`d: part of the browser model `keepsOrigin` is defined by; see
`keepsOrigin`. -/
@[expose] def hasScheme : List Char → Bool
  | c :: rest => c.isAlpha && (rest.dropWhile isSchemeChar).head? == some ':'
  | [] => false

/-- Does the reference begin `//` — RFC 3986 §4.2's network-path reference,
which brings an authority of its own?
`@[expose]`d: part of the browser model `keepsOrigin` is defined by; see
`keepsOrigin`. -/
@[expose] def hasAuthority : List Char → Bool
  | '/' :: '/' :: _ => true
  | _ => false

/-- **Resolving `s` against any `http`/`https` base keeps the base's origin.**

Both questions are asked of the browser-normalised form, so `"/\\evil.com"`,
`"/\t/evil.com"` and `" //evil.com"` are all refused, as is everything with a
scheme (`javascript:`, `https://evil.com`). See the module header for why this
is sufficient and not necessary.
`@[expose]`d: a specification, not a worker. It is the model of a browser
(WHATWG URL §4.4, RFC 3986 §5.2.2) that RFC 9700 §4.11's open-redirect rule is
stated against: `isLocalPath_keepsOrigin` and every client's
no-open-redirector theorem quote it, and clients decide it of literal
references (the attack vectors above, a conformance report's). Its body, and
the rewrites it calls, are its meaning. -/
@[expose] def keepsOrigin (s : String) : Bool :=
  let t := browserNormalize s.toList
  !hasScheme t && !hasAuthority t

/-- The attack every naive check misses, as concrete values. -/
example : keepsOrigin "//evil.com" = false := by decide
example : keepsOrigin "/\\evil.com" = false := by decide
example : keepsOrigin "/\t/evil.com" = false := by decide
example : keepsOrigin " //evil.com" = false := by decide
example : keepsOrigin "javascript:alert(1)" = false := by decide
example : keepsOrigin "https://evil.com/" = false := by decide
example : keepsOrigin "/listings?id=7" = true := by decide
example : keepsOrigin "/" = true := by decide

/-- **A leading C0 control or space changes nothing** (WHATWG URL §4.4: the
basic URL parser strips "any leading C0 control or space" — U+0000 to
U+0020, not only the space). So `"\x00//evil.com"` points where `"//evil.com"`
does, and is refused with it. Stated over every such character, so a model
that strips only the space is refuted by NUL. -/
theorem keepsOrigin_cons_c0OrSpace (c : Char) (s : String) (hc : c.toNat ≤ 0x20) :
    keepsOrigin (String.ofList (c :: s.toList)) = keepsOrigin s := by
  have h : isC0OrSpace c = true := by simp [isC0OrSpace, hc]
  simp only [keepsOrigin, browserNormalize, String.toList_ofList, List.dropWhile_cons, h,
    ite_true]

/-- **What the browser decides on holds no tab, no newline and no backslash**
(WHATWG URL §4.4: remove "all ASCII tab or newline" — U+0009, U+000A,
U+000D — and, for a special scheme, read `\` as `/`). Stated on the
characters themselves, not through `isTabOrNewline`, so a model that forgets
one of them is refuted. -/
theorem browserNormalize_chars (s : List Char) :
    ∀ c ∈ browserNormalize s, c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '\\' := by
  intro c hc
  simp only [browserNormalize, List.mem_map, List.mem_filter] at hc
  obtain ⟨d, ⟨_, hd⟩, rfl⟩ := hc
  by_cases hb : d = '\\'
  · subst hb; decide
  · have hd' : d ≠ '\t' ∧ d ≠ '\n' ∧ d ≠ '\r' := by
      simp only [isTabOrNewline, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq] at hd
      exact ⟨hd.1.1, hd.1.2, hd.2⟩
    simp only [beq_iff_eq, hb, ite_false]
    exact ⟨hd'.1, hd'.2.1, hd'.2.2, hb⟩

/-- **The sufficient condition, in the form callers use.** A reference that
starts with one `/`, followed by a character that is not `/`, `\`, a tab or a
newline (or by nothing at all), keeps the origin — whatever comes after.

This is what lets a renderer that controls only its first two characters (an
HTML link builder, a `LocalPath`) prove `keepsOrigin` without knowing anything
about the rest of its output. -/
theorem keepsOrigin_of_head (s : String) (rest : List Char)
    (hs : s.toList = '/' :: rest)
    (hd : ∀ d ∈ rest.head?, d ≠ '/' ∧ d ≠ '\\' ∧ isTabOrNewline d = false) :
    keepsOrigin s = true := by
  unfold keepsOrigin browserNormalize
  rw [hs]
  have hdrop : ('/' :: rest).dropWhile isC0OrSpace = '/' :: rest := by
    simp [isC0OrSpace]
  rw [hdrop]
  cases rest with
  | nil => simp [hasScheme, hasAuthority, isTabOrNewline]
  | cons d ds =>
    obtain ⟨h1, h2, h3⟩ := hd d (by simp)
    have hslash : isTabOrNewline '/' = false := by decide
    simp only [List.filter_cons, hslash, h3, Bool.not_false, ite_true, List.map_cons]
    have hd' : (if (d == '\\') = true then '/' else d) = d := by
      simp [beq_iff_eq, h2]
    rw [hd']
    have ha : (if ('/' == '\\') = true then '/' else '/') = '/' := by simp
    rw [ha]
    simp only [hasScheme, hasAuthority]
    cases d <;> simp_all [Char.isAlpha, Char.isUpper, Char.isLower]

/-! ## The query, as the wire carries it

RFC 3986 §3.4: the query is what follows the first `?` and precedes the first
`#`. Split on `&`, each piece at its first `=` — the shape every authorization
server reads an authorization request in (RFC 6749 §4.1.1, Appendix B).

**Not decoded.** These are the keys and values exactly as sent. A clause about
what a request *carries* is a clause about the wire, and decoding would let two
spellings of one parameter disagree with what a server sees. -/

/-- The query component of a reference, if it has one.
`@[expose]`d: part of the reading of a query that `paramValues` is; see
`paramValues`. -/
@[expose] def queryOf (s : List Char) : Option (List Char) :=
  match s.dropWhile (· != '?') with
  | '?' :: q => some (q.takeWhile (· != '#'))
  | _ => none

/-- One `key=value` piece, split at its first `=`. A piece with no `=` is a key
with the empty value.
`@[expose]`d: part of the reading of a query that `paramValues` is; see
`paramValues`. -/
@[expose] def splitParam (seg : List Char) : String × String :=
  (String.ofList (seg.takeWhile (· != '=')), String.ofList ((seg.dropWhile (· != '=')).drop 1))

/-- Every parameter of the reference's query, in order, undecoded.
`@[expose]`d: part of the reading of a query that `paramValues` is; see
`paramValues`. -/
@[expose] def queryParams (s : String) : List (String × String) :=
  match queryOf s.toList with
  | none => []
  | some q => (q.splitOn '&').map splitParam

/-- Every value carried for `key`, in order. A parameter sent twice appears
twice — RFC 6749 §3.1: "Request and response parameters MUST NOT be included
more than once", so a clause wanting *the* value asks for a one-element list.
`@[expose]`d: a specification, not a worker. It is the wire's reading of a
query (RFC 3986 §3.4, RFC 6749 Appendix B) that RFC 9700 conformance clauses
are stated in ("a redirect off the site carries exactly one
`response_type`"); clients decide those clauses of literal references, so the
reading, down to `queryOf`, is their meaning. Rendering a query (`joinParams`)
is a worker, reached through `queryParams_render`. -/
@[expose] def paramValues (s : String) (key : String) : List String :=
  (queryParams s).filterMap fun (k, v) => if k == key then some v else none

example : paramValues "/x" "a" = [] := by decide


/-! ## Rendering a query, and reading it back

`joinParams` is the one way this tree writes `k=v&k=v`. `queryParams_render` is
its inverse law against `queryParams` above: the parameters a server reads off
`base ++ "?" ++ joinParams ps` are exactly `ps` — provided the base has no `?`
or `#` of its own and no key or value carries a delimiter. A builder that puts
its values through `percentEncodeStr` gets the delimiter hypotheses for free
(`percentEncodeStr_no_delims`), which is the whole reason to percent-encode. -/

/-- `k=v` pieces joined with `&`. Keys and values are written as given: encode
them first. -/
def joinParams (ps : List (String × String)) : String :=
  "&".intercalate (ps.map fun (k, v) => k ++ "=" ++ v)

/-- **What a percent-encoded value cannot contain**: any delimiter of a URI
reference or a query. A corollary of `percentEncodeStr_chars`. -/
theorem percentEncodeStr_no_delims (b : ByteArray) (c : Char) (hc : c ∈ (percentEncodeStr b).toList) :
    c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '#' ∧ c ≠ '?' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ ' ' := by
  obtain ⟨_, h⟩ := percentEncodeStr_chars b c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro he; subst he; revert h; decide)

private theorem takeWhile_all {α} (p : α → Bool) :
    ∀ (l : List α), (∀ c ∈ l, p c = true) → l.takeWhile p = l
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.takeWhile_cons, ite_eq_left (h c (by simp))]
    rw [takeWhile_all p cs (fun d hd => h d (by simp [hd]))]

private theorem dropWhile_all {α} (p : α → Bool) :
    ∀ (l : List α), (∀ c ∈ l, p c = true) → l.dropWhile p = []
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.dropWhile_cons, ite_eq_left (h c (by simp))]
    exact dropWhile_all p cs (fun d hd => h d (by simp [hd]))

private theorem mem_intercalate1 {α} {s c : α} :
    ∀ {ls : List (List α)}, c ∈ [s].intercalate ls → c = s ∨ ∃ l ∈ ls, c ∈ l
  | [], h => by simp at h
  | [l], h => by rw [List.intercalate_singleton] at h; exact Or.inr ⟨l, by simp, h⟩
  | l :: l' :: rest, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨l, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate1 h with h | ⟨m, hm, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hc⟩

private theorem splitParam_kv (k v : String) (hk : '=' ∉ k.toList) :
    splitParam (k ++ "=" ++ v).toList = (k, v) := by
  unfold splitParam
  have hkall : ∀ c ∈ k.toList, (c != '=') = true := by
    intro c hc; simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hk hc
  have ht : (k.toList ++ '=' :: v.toList).takeWhile (· != '=') = k.toList := by
    rw [List.takeWhile_append, takeWhile_all _ _ hkall, ite_eq_left rfl, List.takeWhile_cons]; simp
  have hd : (k.toList ++ '=' :: v.toList).dropWhile (· != '=') = '=' :: v.toList := by
    rw [List.dropWhile_append, dropWhile_all _ _ hkall]; simp
  simp only [String.toList_append]
  rw [show ("=" : String).toList = ['='] by rfl, List.append_assoc, List.singleton_append, ht, hd]
  simp [String.ofList_toList]

/-- The rendered query, as characters: the pieces joined by `&`. -/
private theorem joinParams_toList (ps : List (String × String)) :
    (joinParams ps).toList
      = ['&'].intercalate (ps.map fun (kv : String × String) => (kv.1 ++ "=" ++ kv.2).toList) := by
  unfold joinParams
  rw [String.toList_intercalate]
  simp [List.map_map, Function.comp_def]

/-- A rendered query has no `#`, when no key or value has one. -/
private theorem joinParams_noHash (ps : List (String × String))
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) :
    ∀ c ∈ (joinParams ps).toList, (c != '#') = true := by
  intro c hc; rw [joinParams_toList] at hc
  simp only [bne_iff_ne, ne_eq]
  rcases mem_intercalate1 hc with h | ⟨l, hl, hcl⟩
  · subst h; decide
  · simp only [List.mem_map] at hl
    obtain ⟨⟨k, v⟩, hkv, rfl⟩ := hl
    simp only [String.toList_append, List.mem_append] at hcl
    intro he; subst he
    have h1 := (hk _ hkv).2.2; have h2 := (hv _ hkv).2
    rcases hcl with (h | h) | h
    · exact h1 h
    · revert h; decide
    · exact h2 h

/-- A rendered query, split back at `&` and each piece at its first `=`, is
the list it was rendered from. -/
private theorem split_joinParams (ps : List (String × String)) (hne : ps ≠ [])
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) :
    ((joinParams ps).toList.splitOn '&').map splitParam = ps := by
  rw [joinParams_toList, List.splitOn_intercalate]
  · simp only [List.map_map]
    conv => rhs; rw [← List.map_id ps]
    apply List.map_congr_left
    intro ⟨k, v⟩ hkv
    exact splitParam_kv k v (hk _ hkv).2.1
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨⟨k, v⟩, hkv, rfl⟩ := hl
    simp only [String.toList_append, List.mem_append]
    have h1 := (hk _ hkv).1; have h2 := (hv _ hkv).1
    intro h; rcases h with (h | h) | h
    · exact h1 h
    · revert h; decide
    · exact h2 h
  · simpa using hne

/-- **The inverse law: the parameters read back are the parameters written.** -/
theorem queryParams_render (base : String) (ps : List (String × String))
    (hne : ps ≠ [])
    (hbase : '?' ∉ base.toList)
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) :
    queryParams (base ++ "?" ++ joinParams ps) = ps := by
  have hbaseAll : ∀ c ∈ base.toList, (c != '?') = true := by
    intro c hc; simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hbase hc
  unfold queryParams queryOf
  rw [String.toList_append, String.toList_append,
    show ("?" : String).toList = ['?'] by rfl, List.append_assoc, List.singleton_append,
    List.dropWhile_append, dropWhile_all _ _ hbaseAll]
  simp only [List.isEmpty_nil, ite_true, List.dropWhile_cons, bne_self_eq_false,
    Bool.false_eq_true, ite_false]
  rw [takeWhile_all _ _ (joinParams_noHash ps hk hv)]
  exact split_joinParams ps hne hk hv

/-! ## Adding parameters to a reference that may already have a query

RFC 6749 §3.1: an authorization endpoint "MAY include an
`application/x-www-form-urlencoded` formatted (per Appendix B) query component
([RFC3986] Section 3.4), which MUST be retained when adding additional query
parameters"; §3.1.2 says the same of a redirection endpoint. OIDC Discovery
1.0 §3: the authorization endpoint "MAY contain port, path, and query
parameter components".

`appendParams s ps` is that operation, once, for every caller: the reference
`s` is kept **byte for byte** as a prefix of the result
(`appendParams_retains`), and what a server splitting the query reads is the
reference's own parameters followed by `ps` (`queryParams_appendParams`). The
three shapes of `s`:

| `s` | result |
|---|---|
| no `?` | `s ++ "?" ++ joinParams ps` |
| ends in `?` (an empty query) | `s ++ joinParams ps` |
| a non-empty query `q` | `s ++ "&" ++ joinParams ps` |

The middle row is why `existingParams` is not `queryParams`: an empty query
has no parameters (WHATWG URL §5.1, `application/x-www-form-urlencoded`
parsing, skips an empty sequence), while the split reading `queryParams`
reports one empty piece for it. Writing `s ++ "&" ++ …` there would send a
stray empty parameter; writing `s ++ "?" ++ …` would send a second `?`.

What this does **not** decide: whether a name in `ps` is already among `s`'s
(RFC 6749 §3.1, "MUST NOT be included more than once"). That needs the
parameters' *decoded* names and a list of names the caller will send, so it is
the caller's: a protocol layer that knows which names its requests carry. -/

/-- **The parameters a reference already carries**, as the wire's split
reading (`queryParams`) sees them — none for no query and none for an empty
one.
`@[expose]`d: part of the reading `queryParams_appendParams` is stated in;
clients decide it of literal endpoints. -/
@[expose] def existingParams (s : String) : List (String × String) :=
  match queryOf s.toList with
  | none => []
  | some [] => []
  | some q => (q.splitOn '&').map splitParam

/-- …which is `queryParams` except for an empty query. -/
theorem existingParams_eq (s : String) (h : queryOf s.toList ≠ some []) :
    existingParams s = queryParams s := by
  unfold existingParams queryParams
  cases hq : queryOf s.toList with
  | none => rfl
  | some q =>
    cases q with
    | nil => exact absurd hq h
    | cons c cs => rfl

private theorem queryOf_cons_ne (c : Char) (l : List Char) (hc : c ≠ '?') :
    queryOf (c :: l) = queryOf l := by
  unfold queryOf
  rw [List.dropWhile_cons]
  simp [hc]

private theorem queryOf_cons_q (l : List Char) :
    queryOf ('?' :: l) = some (l.takeWhile (· != '#')) := by
  unfold queryOf; simp

/-- No query: no `?` at all. -/
private theorem not_mem_of_queryOf_none :
    ∀ (l : List Char), queryOf l = none → '?' ∉ l
  | [], _ => by simp
  | c :: l, h => by
    by_cases hc : c = '?'
    · subst hc; rw [queryOf_cons_q] at h; cases h
    · rw [queryOf_cons_ne c l hc] at h
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact hc hm.symm
      · exact not_mem_of_queryOf_none l h hm

/-- **Appending after a query**: in a reference with no `#`, whatever follows
the reference's query extends it, up to the next `#`. -/
private theorem queryOf_append :
    ∀ (l m q : List Char), '#' ∉ l → queryOf l = some q →
      queryOf (l ++ m) = some (q ++ m.takeWhile (· != '#'))
  | [], _, _, _, h => by simp [queryOf] at h
  | c :: l, m, q, hl, h => by
    by_cases hc : c = '?'
    · subst hc
      rw [queryOf_cons_q] at h
      have hall : ∀ a ∈ l, (a != '#') = true := by
        intro a ha; simp only [bne_iff_ne, ne_eq]; intro he; subst he
        exact hl (List.mem_cons_of_mem _ ha)
      rw [takeWhile_all _ _ hall] at h
      cases h
      rw [List.cons_append, queryOf_cons_q, List.takeWhile_append_of_pos hall]
    · rw [queryOf_cons_ne c l hc] at h
      rw [List.cons_append, queryOf_cons_ne c _ hc]
      exact queryOf_append l m q (fun hm => hl (List.mem_cons_of_mem _ hm)) h

/-- …and a reference with no query gets one where its `?` is added. -/
private theorem queryOf_append_none :
    ∀ (l m : List Char), queryOf l = none →
      queryOf (l ++ '?' :: m) = some (m.takeWhile (· != '#'))
  | [], m, _ => by simp [queryOf_cons_q]
  | c :: l, m, h => by
    by_cases hc : c = '?'
    · subst hc; rw [queryOf_cons_q] at h; cases h
    · rw [queryOf_cons_ne c l hc] at h
      rw [List.cons_append, queryOf_cons_ne c _ hc]
      exact queryOf_append_none l m h

/-- A reference with no `?` carries no parameters. -/
theorem existingParams_of_bare (s : String) (h : '?' ∉ s.toList) : existingParams s = [] := by
  have hall : ∀ c ∈ s.toList, (c != '?') = true := by
    intro c hc; simp only [bne_iff_ne, ne_eq]; intro he; subst he; exact h hc
  unfold existingParams queryOf
  rw [dropWhile_all _ _ hall]

/-- **Add parameters to a reference, retaining its query** (RFC 6749 §3.1,
§3.1.2). The reference is written as given; the parameters as given (encode
them first). -/
def appendParams (s : String) (ps : List (String × String)) : String :=
  match queryOf s.toList with
  | none => s ++ "?" ++ joinParams ps
  | some [] => s ++ joinParams ps
  | some _ => s ++ "&" ++ joinParams ps

/-- **The reference is retained byte for byte**: it is a prefix of the result,
whatever its shape. -/
theorem appendParams_retains (s : String) (ps : List (String × String)) :
    ∃ t, appendParams s ps = s ++ t := by
  unfold appendParams
  cases queryOf s.toList with
  | none => exact ⟨"?" ++ joinParams ps, by rw [String.append_assoc]⟩
  | some q =>
    cases q with
    | nil => exact ⟨joinParams ps, rfl⟩
    | cons _ _ =>
      exact ⟨"&" ++ joinParams ps, by
        show s ++ "&" ++ joinParams ps = _; rw [String.append_assoc]⟩

/-- **What a server reads after the parameters are added**: the reference's own
parameters, in order, then `ps`, in order — when the reference has no fragment
and no key or value of `ps` carries a delimiter (true of anything put through
`percentEncodeStr`, `percentEncodeStr_no_delims`). -/
theorem queryParams_appendParams (s : String) (ps : List (String × String))
    (hne : ps ≠ [])
    (hs : '#' ∉ s.toList)
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) :
    queryParams (appendParams s ps) = existingParams s ++ ps := by
  have hJ := joinParams_noHash ps hk hv
  have hsplit := split_joinParams ps hne hk hv
  unfold appendParams existingParams queryParams
  cases hq : queryOf s.toList with
  | none =>
    simp only [List.nil_append, String.toList_append,
      show ("?" : String).toList = ['?'] by rfl, List.append_assoc, List.singleton_append]
    rw [queryOf_append_none _ _ hq, takeWhile_all _ _ hJ]
    exact hsplit
  | some q =>
    cases q with
    | nil =>
      simp only [List.nil_append, String.toList_append]
      rw [queryOf_append _ _ _ hs hq, List.nil_append, takeWhile_all _ _ hJ]
      exact hsplit
    | cons c cs =>
      simp only [String.toList_append, show ("&" : String).toList = ['&'] by rfl,
        List.append_assoc, List.singleton_append]
      rw [queryOf_append _ _ _ hs hq]
      simp only [List.takeWhile_cons, bne_iff_ne, ne_eq, show ('&' : Char) ≠ '#' by decide,
        not_false_eq_true, ite_true]
      rw [takeWhile_all _ _ hJ, List.splitOn_append_cons_self, List.map_append, hsplit]

end Url
