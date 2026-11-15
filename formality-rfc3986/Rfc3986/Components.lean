-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Grammar
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Rfc3986.Grammar

/-!
# `Rfc3986.Components` — the five components (§3), recomposed (§5.3) and split (Appendix B)

> The generic URI syntax consists of a hierarchical sequence of components
> referred to as the scheme, authority, path, query, and fragment. (§3)

`Components` is that sequence, as §5.2 uses it: each component *defined* or
*undefined* (`Option`), except the path, which *"is never undefined, though
it may be empty"* (§5.2.1). The authority is kept in its three
subcomponents (§3.2: `[ userinfo "@" ] host [ ":" port ]`).

* `Components.Valid` — every component is in its Appendix A language, and
  the path is in the alternative the grammar allows next to what is there:
  `path-abempty` after an authority, otherwise `path-absolute` /
  `path-rootless` / `path-empty` in a URI (`hier-part`) and
  `path-absolute` / `path-noscheme` / `path-empty` in a relative reference
  (`relative-part`). Decidable, by the grammar's recognizer.
* `Components.toChars` — §5.3's recomposition, line for line.
* `Components.split` — Appendix B's decomposition, written as the
  delimiters it looks for (`#`, then `?`, then a `:` before any `/`, then
  `//`), with the authority split at `@` and at the port's `:`.

What is proved about them is in `Rfc3986.Reference`: `Components.split` inverts
`Components.toChars` on valid components, and a string is in the language of
`URI-reference` exactly when it is the recomposition of valid components.
-/

public section

namespace Rfc3986

open Grammar

/-- `s` is in the language of `a`, when there is an `s` (an undefined
component is in every language: there is nothing to check).

`@[expose]`d: a specification — `Components.Valid` is stated through it, and
its two equations are its meaning. -/
@[expose] def OptLang (a : Abnf) : Option String → Prop
  | none => True
  | some s => a.Lang s.toList

/-- The authority's subcomponents (§3.2): `[ userinfo "@" ] host [ ":" port ]`.
`port` is the digits as written (possibly empty: `http://h:/` has an empty,
defined port), so that recomposition gives back the same string. -/
structure Authority where
  userinfo : Option String := none
  host : String
  port : Option String := none
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation (`by kernel_decide`, `decide`) unfolds it.

/-- The five components of §3, as §5.2 uses them. -/
structure Components where
  scheme : Option String := none
  authority : Option Authority := none
  path : String := ""
  query : Option String := none
  fragment : Option String := none
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation (`by kernel_decide`, `decide`) unfolds it.

/-! ## Validity: the grammar, component by component -/

structure Authority.Valid (a : Authority) : Prop where
  userinfo : OptLang Grammar.userinfo a.userinfo
  host : Grammar.host.Lang a.host.toList
  port : OptLang Grammar.port a.port

/-- The path alternatives Appendix A allows, given whether a scheme and an
authority are present: `hier-part` (a URI) or `relative-part` (a relative
reference).

`@[expose]`d: RFC data — Appendix A's choice of path rule, a value of the
grammar like the rules it picks between; `formality-oauth`'s `Oauth.Identifier`
unfolds it (`simp only [Rfc3986.pathRule]`) to state which rule a path must
meet. -/
@[expose] def pathRule (hasScheme hasAuthority : Bool) : Abnf :=
  if hasAuthority then pathAbempty
  else if hasScheme then pathAbsolute ⫽ pathRootless ⫽ pathEmpty
  else pathAbsolute ⫽ pathNoscheme ⫽ pathEmpty

theorem pathRule_wf : ∀ s a, (pathRule s a).WF = true := by decide

/-- Components that a URI reference can have: each in its Appendix A
language, the path in the alternative its neighbours allow. -/
structure Components.Valid (r : Components) : Prop where
  scheme : OptLang Grammar.scheme r.scheme
  authority : ∀ a, r.authority = some a → a.Valid
  path : (pathRule r.scheme.isSome r.authority.isSome).Lang r.path.toList
  query : OptLang Grammar.query r.query
  fragment : OptLang Grammar.fragment r.fragment

/-! ### Deciding validity (by the recognizer)

**Exposed: the decision procedure for a literal** — `optAccepts`,
`Authority.check`, `Components.check`; see `Abnf`'s recognizer for the clients
(`Oauth.RedirectUri.ofLiteral` and the other literal constructors admit a
string by kernel evaluation of `Uri.parse?`, which runs these). -/

/-- `OptLang`, decided. -/
@[expose] def optAccepts (a : Abnf) : Option String → Bool
  | none => true
  | some s => a.accepts s.toList

theorem optAccepts_iff {a : Abnf} (hw : a.WF = true) (o : Option String) :
    optAccepts a o = true ↔ OptLang a o := by
  cases o with
  | none => simp [optAccepts, OptLang]
  | some s => exact Abnf.accepts_iff hw

@[expose] def Authority.check (a : Authority) : Bool :=
  optAccepts Grammar.userinfo a.userinfo && Grammar.host.accepts a.host.toList
    && optAccepts Grammar.port a.port

theorem Authority.check_iff (a : Authority) : a.check = true ↔ a.Valid := by
  simp only [check, Bool.and_eq_true, optAccepts_iff userinfo_wf, optAccepts_iff port_wf,
    Abnf.accepts_iff host_wf]
  exact ⟨fun ⟨⟨u, h⟩, p⟩ => ⟨u, h, p⟩, fun ⟨u, h, p⟩ => ⟨⟨u, h⟩, p⟩⟩

instance : DecidablePred Authority.Valid := fun a => decidable_of_iff _ a.check_iff

@[expose] def Components.check (r : Components) : Bool :=
  optAccepts Grammar.scheme r.scheme
    && (match r.authority with | none => true | some a => a.check)
    && (pathRule r.scheme.isSome r.authority.isSome).accepts r.path.toList
    && optAccepts Grammar.query r.query
    && optAccepts Grammar.fragment r.fragment

theorem Components.check_iff (r : Components) : r.check = true ↔ r.Valid := by
  have hauth : (match r.authority with | none => true | some a => a.check) = true ↔
      ∀ a, r.authority = some a → a.Valid := by
    cases r.authority with
    | none => simp
    | some a => simp [Authority.check_iff]
  simp only [check, Bool.and_eq_true, optAccepts_iff scheme_wf, optAccepts_iff query_wf,
    optAccepts_iff fragment_wf, Abnf.accepts_iff (pathRule_wf _ _), hauth]
  exact ⟨fun ⟨⟨⟨⟨s, a⟩, p⟩, q⟩, f⟩ => ⟨s, a, p, q, f⟩, fun ⟨s, a, p, q, f⟩ => ⟨⟨⟨⟨s, a⟩, p⟩, q⟩, f⟩⟩

instance : DecidablePred Components.Valid := fun r => decidable_of_iff _ r.check_iff

/-! ## §5.3 Component Recomposition

**Exposed: an RFC procedure, its reference implementation** (FP-3xbcfa5m;
Kasper's rule for a procedural standard: expose the reference, hide a fast
one, relate them). §5.3 is written as pseudo-code, and `Components.toChars` is
that pseudo-code line for line; there is no second, faster printer to hide.
`delimited`, `Authority.toChars`, `schemePart`, `authorityPart`,
`Components.toChars`, `Components.recompose` (and the `toString`s in
`Reference`) are exposed because clients reason through or evaluate the
recomposition: `formality-oauth`'s `Oauth.HttpsIdentifier.toString_split` and
`Oauth.HttpsIdentifier.canonicalString_eq_iff` unfold it, its
`Oauth.resourceMatches_upper` / `Oauth.resourceMatches_path_case` evaluate it
`by kernel_decide`; `formality-http-client`'s `HttpClient.Endpoint` and
`HttpClient.OriginForm` unfold it
(`simp [Uri.toString, toChars, schemePart, authorityPart, delimited]`);
`Uri.pathAndQuery`, which the dereference examples of `formality-tls` and
`formality-mcp` evaluate, is built from `delimited`. Measured by hiding them
and rebuilding the dependents. The unfolding clients could cite equations
instead; the kernel-evaluating ones could not. -/

/-- The delimiter and the component, when it is defined; nothing when it is
not (§5.3: *"if defined(query) then append "?" … append query"*). -/
@[expose] def delimited (c : Char) : Option String → List Char
  | some s => c :: s.toList
  | none => []

/-- `[ userinfo "@" ] host [ ":" port ]` -/
@[expose] def Authority.toChars (a : Authority) : List Char :=
  (match a.userinfo with | some u => u.toList ++ ['@'] | none => [])
    ++ a.host.toList ++ delimited ':' a.port

/-- `scheme ":"`, when there is a scheme. -/
@[expose] def schemePart : Option String → List Char
  | some s => s.toList ++ [':']
  | none => []

/-- `"//" authority`, when there is an authority. -/
@[expose] def authorityPart : Option Authority → List Char
  | some a => '/' :: '/' :: a.toChars
  | none => []

/-- §5.3, line for line:

```
result = ""
if defined(scheme) then append scheme to result; append ":" to result;
if defined(authority) then append "//" to result; append authority to result;
append path to result;
if defined(query) then append "?" to result; append query to result;
if defined(fragment) then append "#" to result; append fragment to result;
return result;
``` -/
@[expose] def Components.toChars (r : Components) : List Char :=
  schemePart r.scheme ++ authorityPart r.authority ++ r.path.toList
    ++ delimited '?' r.query ++ delimited '#' r.fragment

/-- §5.3's recomposition, as a string. -/
@[expose] def Components.recompose (r : Components) : String := String.ofList r.toChars

/-! ## Appendix B: splitting a reference at its delimiters

**Exposed: the decision procedure for a literal** — `cut`, `splitHostPort`,
`Authority.split`, `splitScheme`, `splitHier`, `Components.split` are what
`Uri.parse?` runs; see `Abnf`'s recognizer for the clients that admit literals
by kernel evaluation. -/

/-- Everything before the first `d`, and everything after it (`none` when
there is no `d`). -/
@[expose] def cut (d : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: s => if c = d then ([], some s) else ((c :: (cut d s).1), (cut d s).2)

/-- `host [ ":" port ]`: an IP-literal runs to its `]`; any other host to
the first `:` (neither a reg-name nor an IPv4 address contains one). -/
@[expose] def splitHostPort : List Char → Option (List Char × Option (List Char))
  | '[' :: t =>
    match cut ']' t with
    | (inner, some []) => some ('[' :: inner ++ [']'], none)
    | (inner, some (':' :: p)) => some ('[' :: inner ++ [']'], some p)
    | _ => none
  | hp => some ((cut ':' hp).1, (cut ':' hp).2)

/-- `[ userinfo "@" ] host [ ":" port ]`: the userinfo runs to the first `@`
(none of the three subcomponents contains one). -/
@[expose] def Authority.split (a : List Char) : Option Authority :=
  let (ui, hp) : Option (List Char) × List Char :=
    match cut '@' a with
    | (u, some h) => (some u, h)
    | (h, none) => (none, h)
  (splitHostPort hp).map fun (h, p) =>
    { userinfo := ui.map String.ofList, host := String.ofList h, port := p.map String.ofList }

/-- The scheme is everything before the first `:`, if no `/` comes first
(Appendix B: `^(([^:/?#]+):)?`; the `?` and `#` are already cut off). -/
@[expose] def splitScheme (s : List Char) : Option (List Char) × List Char :=
  match cut ':' s with
  | (pre, some post) => if '/' ∈ pre then (none, s) else (some pre, post)
  | (_, none) => (none, s)

/-- After the scheme: `"//" authority path` or a path. The authority runs to
the first `/`. -/
@[expose] def splitHier : List Char → Option (Option Authority × List Char)
  | '/' :: '/' :: ap =>
    match cut '/' ap with
    | (a, rest) => (Authority.split a).map fun auth => (some auth, rest.elim [] ('/' :: ·))
  | p => some (none, p)

/-- Appendix B's five components: fragment after the first `#`, query after
the first `?` before it, scheme before a first `:` that no `/` precedes,
authority after a leading `//` up to the next `/`. `none` only when an
authority has an unterminated IP-literal or junk after it; everything else
is judged by `Valid`. -/
@[expose] def Components.split (s : List Char) : Option Components :=
  let (bf, frag) := cut '#' s
  let (bq, query) := cut '?' bf
  let (scheme, rest) := splitScheme bq
  (splitHier rest).map fun (auth, path) =>
    { scheme := scheme.map String.ofList, authority := auth, path := String.ofList path,
      query := query.map String.ofList, fragment := frag.map String.ofList }

end Rfc3986
