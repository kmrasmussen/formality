-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Syntax
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Syntax

/-!
# `Rfc3986.Reference` — URI references, URIs, absolute URIs and relative references, parsed once

The four kinds of identifier RFC 3986 names, each a type whose values are
valid by construction (parse, don't validate):

| type | RFC 3986 | rule (Appendix A) | what it adds to `UriReference` |
|---|---|---|---|
| `UriReference` | §4.1 URI reference | `URI-reference` | — |
| `Uri` | §3 URI | `URI` | a scheme |
| `AbsoluteUri` | §4.3 absolute URI | `absolute-URI` | a scheme, no fragment |
| `RelativeRef` | §4.2 relative reference | `relative-ref` | no scheme |

Each has `parse? : String → Option _` and `toString`, and four theorems say
the parser is exactly the grammar:

* `toString_parse?` — what parses renders back to the same string;
* `parse?_toString` — rendering then parsing gives the same value;
* `parse?_isSome_iff` — a string parses **iff** it is in the rule's language
  (soundness and completeness against Appendix A);
* `lang_toString` — every value renders into the rule's language.

The components are reached through accessors (`scheme`, `authority`,
`path`, `query`, `fragment`; `host`, `Authority.port?` on an authority). A value is
built from components by `UriReference.ofComponents?` (decided) or by
supplying the validity proof directly.
-/

public section

namespace Rfc3986

open Grammar Abnf

/-- A URI reference (§4.1): `URI-reference = URI / relative-ref`, as valid
components. -/
structure UriReference where
  toComponents : Components
  valid : toComponents.Valid

namespace UriReference

instance : DecidableEq UriReference := fun a b =>
  decidable_of_iff (a.toComponents = b.toComponents) (by cases a; cases b; simp)

/-! **Exposed, in this file: the parsers and the printers.** `parse?` (here,
on `Uri` and on `AbsoluteUri`) with the subtype steps `ofComponents?`,
`Uri.ofReference?`, `AbsoluteUri.ofUri?`, and `Authority.hostKind` below, are
the decision procedure clients run in the kernel to admit a literal (a
redirect URI, an issuer or resource identifier, a request target written in
a specification; `Abnf`'s recognizer has the account). The three `toString`s
are §5.3's recomposition under each type's name (`Components`' §5.3 section
has the account and the clients).
`RelativeRef`'s `ofReference?`, `parse?` and `toString` and
`Uri.withoutFragment` are hidden: no client needs their bodies (measured by
hiding them and rebuilding the dependents). -/

/-- The value with these components, if they are valid. -/
@[expose] def ofComponents? (r : Components) : Option UriReference :=
  if h : r.Valid then some ⟨r, h⟩ else none

/-- Parse a URI reference: Appendix B's split, then every component judged by
its Appendix A rule. -/
@[expose] def parse? (s : String) : Option UriReference :=
  (Components.split s.toList).bind ofComponents?

/-- §5.3's recomposition. -/
@[expose] def toString (u : UriReference) : String := u.toComponents.recompose

instance : ToString UriReference := ⟨toString⟩

theorem toList_toString (u : UriReference) : u.toString.toList = u.toComponents.toChars := by
  simp [toString, Components.recompose, String.toList_ofList]

theorem parse?_eq_some {s : String} {u : UriReference} :
    parse? s = some u ↔ Components.split s.toList = some u.toComponents := by
  unfold parse? ofComponents?
  constructor
  · intro h
    cases e : Components.split s.toList with
    | none => simp [e] at h
    | some r =>
      simp only [e, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h
  · intro h
    simp [h, u.valid]

/-- What parses renders back to the same string. -/
theorem toString_parse? {s : String} {u : UriReference} (h : parse? s = some u) : u.toString = s := by
  rw [← String.toList_inj, toList_toString]
  exact Components.toChars_split (parse?_eq_some.mp h)

/-- Rendering then parsing gives the same value. -/
theorem parse?_toString (u : UriReference) : parse? u.toString = some u := by
  rw [parse?_eq_some, toList_toString]
  exact Components.split_toChars u.valid

/-- Every value renders into the language of `URI-reference`. -/
theorem lang_toString (u : UriReference) : URIreference.Lang u.toString.toList := by
  rw [toList_toString]; exact u.valid.lang

/-- **The parser accepts exactly the language of `URI-reference`.** -/
theorem parse?_isSome_iff {s : String} : (parse? s).isSome ↔ URIreference.Lang s.toList := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    rw [← toString_parse? hu]; exact lang_toString u
  · intro h
    obtain ⟨r, hv, e⟩ := Components.exists_of_lang h
    have : parse? s = some ⟨r, hv⟩ := by
      rw [parse?_eq_some, ← e]; exact Components.split_toChars hv
    simp [this]

/-- Two values are equal when they render equally: the string *is* the value. -/
theorem toString_injective {u v : UriReference} (h : u.toString = v.toString) : u = v := by
  have := parse?_toString u
  rw [h, parse?_toString v] at this
  exact (Option.some.inj this).symm

/-! ### The components

`@[expose]`d: each accessor is a name for the projection
`u.toComponents.x`, and dependents rely on the two being the same term
(a soundness proof of a redirect-URI classifier is stated through them). An
alias is interface. -/

@[expose] def scheme (u : UriReference) : Option String := u.toComponents.scheme
@[expose] def authority (u : UriReference) : Option Authority := u.toComponents.authority
@[expose] def path (u : UriReference) : String := u.toComponents.path
@[expose] def query (u : UriReference) : Option String := u.toComponents.query
@[expose] def fragment (u : UriReference) : Option String := u.toComponents.fragment

/-! ### What the accessors are

Two laws, quantified over every reference, tie the accessors to the string:
**recomposing them (§5.3) gives the string back** (`toString_accessors`), and
**they are the only valid reading of it** — any five valid components that
recompose to the string a reference was parsed from are its accessors
(`accessors_unique`). Between them an accessor cannot drift: one that
answered a default, or a neighbour's component, recomposes to a different
string. -/

/-- The five accessors, as components. -/
theorem components_accessors (u : UriReference) :
    u.toComponents = ⟨u.scheme, u.authority, u.path, u.query, u.fragment⟩ := (rfl)

/-- **A reference is its accessors, recomposed** (§5.3). -/
theorem toString_accessors (u : UriReference) :
    u.toString.toList = schemePart u.scheme ++ authorityPart u.authority ++ u.path.toList
      ++ delimited '?' u.query ++ delimited '#' u.fragment := by
  rw [toList_toString, components_accessors]; rfl

/-- **…so the string a reference was parsed from is its accessors, recomposed.** -/
theorem parse?_accessors {s : String} {u : UriReference} (h : parse? s = some u) :
    s.toList = schemePart u.scheme ++ authorityPart u.authority ++ u.path.toList
      ++ delimited '?' u.query ++ delimited '#' u.fragment := by
  rw [← toString_parse? h, toString_accessors]

/-- **The accessors are the one valid reading of the string**: any valid
components that recompose to it are the accessors. -/
theorem accessors_unique {s : String} {u : UriReference} (h : parse? s = some u) {r : Components}
    (hv : r.Valid) (hr : r.toChars = s.toList) :
    r = ⟨u.scheme, u.authority, u.path, u.query, u.fragment⟩ := by
  have h1 := Components.split_toChars hv
  rw [hr, parse?_eq_some.mp h] at h1
  rw [← components_accessors]; exact (Option.some.inj h1).symm

/-- Two references with the same accessors are the same reference. -/
theorem ext_accessors {u v : UriReference} (hs : u.scheme = v.scheme) (ha : u.authority = v.authority)
    (hp : u.path = v.path) (hq : u.query = v.query) (hf : u.fragment = v.fragment) : u = v := by
  apply toString_injective
  rw [← String.toList_inj, toString_accessors, toString_accessors, hs, ha, hp, hq, hf]

end UriReference

/-- A URI (§3): a URI reference with a scheme. -/
structure Uri extends UriReference where
  scheme_isSome : toComponents.scheme.isSome

/-- An absolute URI (§4.3): a URI without a fragment — what a base URI must
be (§5.1, §5.2.1) and what RFC 6749 §3.1.2 requires of a redirection
endpoint. -/
structure AbsoluteUri extends Uri where
  fragment_none : toComponents.fragment = none

/-- A relative reference (§4.2): a URI reference without a scheme. -/
structure RelativeRef extends UriReference where
  scheme_none : toComponents.scheme = none

namespace Uri

instance : DecidableEq Uri := fun a b =>
  decidable_of_iff (a.toComponents = b.toComponents) (by
    obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp)

/-- A URI reference that has a scheme. -/
@[expose] def ofReference? (u : UriReference) : Option Uri :=
  if h : u.toComponents.scheme.isSome then some ⟨u, h⟩ else none

@[expose] def parse? (s : String) : Option Uri := (UriReference.parse? s).bind ofReference?

@[expose] def toString (u : Uri) : String := u.toUriReference.toString
instance : ToString Uri := ⟨toString⟩

/-- The scheme, which a URI always has. `@[expose]`d: an alias, the reference's
scheme with the proof that it is defined, like `UriReference.scheme` below. -/
@[expose] def scheme (u : Uri) : String := u.toComponents.scheme.get u.scheme_isSome

/-- **A URI's scheme is its reference's scheme**, which is defined. -/
theorem scheme_eq (u : Uri) : u.toUriReference.scheme = some u.scheme := by
  simp [scheme, UriReference.scheme]

/-- **The string a URI was parsed from begins with its scheme and `:`** (§3:
*"scheme ":" hier-part"*). -/
theorem parse?_scheme {s : String} {u : Uri} (h : parse? s = some u) :
    ∃ rest, s.toList = u.scheme.toList ++ ':' :: rest := by
  have hr : UriReference.parse? s = some u.toUriReference := by
    unfold parse? ofReference? at h
    cases e : UriReference.parse? s with
    | none => simp [e] at h
    | some r =>
      simp only [e, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h
  refine ⟨authorityPart u.authority ++ u.path.toList ++ delimited '?' u.query ++ delimited '#' u.fragment, ?_⟩
  rw [UriReference.parse?_accessors hr, scheme_eq]
  simp [schemePart]

theorem toString_parse? {s : String} {u : Uri} (h : parse? s = some u) : u.toString = s := by
  unfold parse? ofReference? at h
  cases e : UriReference.parse? s with
  | none => simp [e] at h
  | some r =>
    simp only [e, Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact UriReference.toString_parse? e
    · simp at h

theorem parse?_toString (u : Uri) : parse? u.toString = some u := by
  simp [parse?, toString, UriReference.parse?_toString, ofReference?, u.scheme_isSome]

theorem lang_toString (u : Uri) : URI.Lang u.toString.toList := by
  rw [toString, UriReference.toList_toString]; exact u.valid.lang_URI u.scheme_isSome

/-- **`Uri.parse?` accepts exactly the language of `URI`.** -/
theorem parse?_isSome_iff {s : String} : (parse? s).isSome ↔ URI.Lang s.toList := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    rw [← toString_parse? hu]; exact lang_toString u
  · intro h
    obtain ⟨r, hv, hs, e⟩ := Components.exists_of_lang_URI h
    have : parse? s = some ⟨⟨r, hv⟩, hs⟩ := by
      have hp : UriReference.parse? s = some ⟨r, hv⟩ := by
        rw [UriReference.parse?_eq_some, ← e]; exact Components.split_toChars hv
      simp [parse?, hp, ofReference?, hs]
    simp [this]

end Uri

namespace AbsoluteUri

instance : DecidableEq AbsoluteUri := fun a b =>
  decidable_of_iff (a.toComponents = b.toComponents) (by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := a; obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := b; simp)

/-- A URI without a fragment. -/
@[expose] def ofUri? (u : Uri) : Option AbsoluteUri :=
  if h : u.toComponents.fragment = none then some ⟨u, h⟩ else none

@[expose] def parse? (s : String) : Option AbsoluteUri := (Uri.parse? s).bind ofUri?

@[expose] def toString (u : AbsoluteUri) : String := u.toUri.toString
instance : ToString AbsoluteUri := ⟨toString⟩

theorem toString_parse? {s : String} {u : AbsoluteUri} (h : parse? s = some u) : u.toString = s := by
  unfold parse? ofUri? at h
  cases e : Uri.parse? s with
  | none => simp [e] at h
  | some r =>
    simp only [e, Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Uri.toString_parse? e
    · simp at h

theorem parse?_toString (u : AbsoluteUri) : parse? u.toString = some u := by
  simp [parse?, toString, Uri.parse?_toString, ofUri?, u.fragment_none]

theorem lang_toString (u : AbsoluteUri) : absoluteURI.Lang u.toString.toList := by
  rw [toString, Uri.toString, UriReference.toList_toString]
  exact u.valid.lang_absoluteURI u.scheme_isSome u.fragment_none

/-- **`AbsoluteUri.parse?` accepts exactly the language of `absolute-URI`.** -/
theorem parse?_isSome_iff {s : String} : (parse? s).isSome ↔ absoluteURI.Lang s.toList := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    rw [← toString_parse? hu]; exact lang_toString u
  · intro h
    obtain ⟨r, hv, hs, hf, e⟩ := Components.exists_of_lang_absoluteURI h
    have hp : UriReference.parse? s = some ⟨r, hv⟩ := by
      rw [UriReference.parse?_eq_some, ← e]; exact Components.split_toChars hv
    have : parse? s = some ⟨⟨⟨r, hv⟩, hs⟩, hf⟩ := by
      simp [parse?, Uri.parse?, hp, Uri.ofReference?, hs, ofUri?, hf]
    simp [this]

end AbsoluteUri

/-- §5.1: *"If the base URI is obtained from a URI reference, then that
reference must be converted to absolute form and stripped of any fragment
component prior to its use as a base URI."* — the stripping. -/
def Uri.withoutFragment (u : Uri) : AbsoluteUri :=
  ⟨⟨⟨{ u.toComponents with fragment := none },
    ⟨u.valid.scheme, u.valid.authority, u.valid.path, u.valid.query, trivial⟩⟩, u.scheme_isSome⟩, rfl⟩

theorem Uri.withoutFragment_components (u : Uri) :
    u.withoutFragment.toComponents = { u.toComponents with fragment := none } := (rfl)

/-- **The absolute URI with its query removed** — scheme, authority and path,
nothing else. An absolute URI has no fragment, so this is the URI "without
query and fragment parts" that RFC 9449 §4.2 defines a DPoP proof's "htu" to
be. Valid by construction: dropping a component never leaves the grammar
(an absent query is in `OptLang` trivially, and the path rule reads only
whether a scheme and an authority are present). -/
@[expose] def AbsoluteUri.withoutQuery (u : AbsoluteUri) : AbsoluteUri :=
  ⟨⟨⟨{ u.toComponents with query := none },
    ⟨u.valid.scheme, u.valid.authority, u.valid.path, trivial, u.valid.fragment⟩⟩, u.scheme_isSome⟩,
    u.fragment_none⟩

theorem AbsoluteUri.withoutQuery_components (u : AbsoluteUri) :
    u.withoutQuery.toComponents = { u.toComponents with query := none } := (rfl)

namespace RelativeRef

instance : DecidableEq RelativeRef := fun a b =>
  decidable_of_iff (a.toComponents = b.toComponents) (by
    obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp)

def ofReference? (u : UriReference) : Option RelativeRef :=
  if h : u.toComponents.scheme = none then some ⟨u, h⟩ else none

def parse? (s : String) : Option RelativeRef := (UriReference.parse? s).bind ofReference?

def toString (u : RelativeRef) : String := u.toUriReference.toString
instance : ToString RelativeRef := ⟨toString⟩

theorem toString_parse? {s : String} {u : RelativeRef} (h : parse? s = some u) : u.toString = s := by
  unfold parse? ofReference? at h
  cases e : UriReference.parse? s with
  | none => simp [e] at h
  | some r =>
    simp only [e, Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact UriReference.toString_parse? e
    · simp at h

theorem parse?_toString (u : RelativeRef) : parse? u.toString = some u := by
  simp [parse?, toString, UriReference.parse?_toString, ofReference?, u.scheme_none]

theorem lang_toString (u : RelativeRef) : relativeRef.Lang u.toString.toList := by
  rw [toString, UriReference.toList_toString]; exact u.valid.lang_relativeRef u.scheme_none

/-- **`RelativeRef.parse?` accepts exactly the language of `relative-ref`.** -/
theorem parse?_isSome_iff {s : String} : (parse? s).isSome ↔ relativeRef.Lang s.toList := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    rw [← toString_parse? hu]; exact lang_toString u
  · intro h
    obtain ⟨r, hv, hs, e⟩ := Components.exists_of_lang_relativeRef h
    have hp : UriReference.parse? s = some ⟨r, hv⟩ := by
      rw [UriReference.parse?_eq_some, ← e]; exact Components.split_toChars hv
    have : parse? s = some ⟨⟨r, hv⟩, hs⟩ := by simp [parse?, hp, ofReference?, hs]
    simp [this]

end RelativeRef

/-! ## The authority's subcomponents (§3.2.2, §3.2.3) -/

/-- What a host is (§3.2.2): *"The host subcomponent of authority is
identified by an IP literal encapsulated within square brackets, an IPv4
address in dotted-decimal form, or a registered name."* -/
inductive HostKind where
  | ipLiteral
  | ipv4
  | regName
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation (`by kernel_decide`, `decide`) unfolds it.

/-- §3.2.2: *"If host matches the rule for IPv4address, then it should be
considered an IPv4 address literal and not a reg-name."* -/
@[expose] def Authority.hostKind (a : Authority) : HostKind :=
  if IPliteral.accepts a.host.toList then .ipLiteral
  else if IPv4address.accepts a.host.toList then .ipv4
  else .regName

theorem Authority.hostKind_ipv4 (a : Authority) :
    a.hostKind = .ipv4 ↔ (IPv4address.Lang a.host.toList ∧ ¬ IPliteral.Lang a.host.toList) := by
  unfold Authority.hostKind
  rw [← Abnf.accepts_iff IPv4address_wf, ← Abnf.accepts_iff IPliteral_wf]
  repeat' split
  all_goals simp_all

theorem Authority.hostKind_ipLiteral (a : Authority) :
    a.hostKind = .ipLiteral ↔ IPliteral.Lang a.host.toList := by
  unfold Authority.hostKind
  rw [← Abnf.accepts_iff IPliteral_wf]
  repeat' split
  all_goals simp_all

/-- A valid authority's host that is neither an IP literal nor an IPv4
address is a reg-name. -/
theorem Authority.hostKind_regName {a : Authority} (h : a.Valid) (hk : a.hostKind = .regName) :
    regName.Lang a.host.toList ∧ ¬ IPv4address.Lang a.host.toList := by
  unfold Authority.hostKind at hk
  rw [← Abnf.accepts_iff IPv4address_wf]
  split at hk
  · simp at hk
  · split at hk
    · simp at hk
    · rename_i h1 h2
      refine ⟨?_, h2⟩
      rcases h.host with h' | h' | h'
      · exact absurd ((Abnf.accepts_iff IPliteral_wf).mpr h') h1
      · exact absurd ((Abnf.accepts_iff IPv4address_wf).mpr h') h2
      · exact h'

/-- The port as a number (§3.2.3: *"The port subcomponent of authority is
designated by an optional port number in decimal"*); `none` when there is no
port or it is empty (*"URI producers and normalizers should omit the port
component and its ":" delimiter if port is empty"*).

`@[expose]`d: `Uri.dereference` reads the port through it, and dereference
examples evaluate that `by kernel_decide` (see `Dereference`). -/
@[expose] def Authority.port? (a : Authority) : Option Nat :=
  match a.port with
  | none => none
  | some p => if p.isEmpty then none else p.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 |> some

end Rfc3986
