-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Oauth.Rfc.Rfc6750 -- shake: keep
public import Oauth.Rfc.Rfc6750

public section
@[expose] section

/-!
# `Oauth.Scope` — scope tokens and scope sets, as refined types (RFC 6749 §3.3)

RFC 6749 §3.3 and Appendix A.4:

    scope       = scope-token *( SP scope-token )
    scope-token = 1*NQCHAR
    NQCHAR      = %x21 / %x23-5B / %x5D-7E

"The strings are defined by the authorization server … [their] order does not
matter, and each space-delimited string adds an additional access range."

## Why a refined type

A scope was a `String`, and a list of scopes a `List String`. Then
`["openid admin"]` is a list of ONE scope which the wire turns into TWO (an
audit, 2026-10-18). Here `ScopeToken` carries the proof that its text is
`1*NQCHAR`, so it contains no space (`ScopeToken.no_space`): a value that would
split on the wire has no inhabitant. `ScopeSet` is a list of tokens WITHOUT
REPEATS (§3.3 is a set; a repeated token is refused by `parse` rather than
silently collapsed — a declared Formality strengthening, the same rule the RAR
registry applies to a repeated member).

## The wire

`ScopeSet.render` joins with single spaces; `ScopeSet.parse` splits on EVERY
space, so a leading, trailing or doubled space produces an empty piece, which
is not a scope token, and is refused. `parse_render` is the round trip for
every non-empty set. The empty set has no rendering — a `scope` parameter or
claim that is present is non-empty; absence is how "no scopes" is said.

The space-splitting is `Oauth.splitWords.go` WITHOUT the filter
`splitWords` applies: RFC 6750's reader is lenient about repeated spaces
because it reads challenges other servers wrote; this parser reads requests
and claims this stack decides on, and is strict.

**Not yet converted** (proposed follow-up): the relying-party side still says
`List String` — `OAuthConfig.scopes`, `Rfc8707`, `Rfc6750.BearerChallenge.scope`,
and the `scopes_supported` of `Rfc8414`/`Rfc9728`.
-/

namespace Oauth

/-- RFC 6749 Appendix A: `NQCHAR = %x21 / %x23-5B / %x5D-7E`. Excludes space,
`"` and `\`, and everything outside printable ASCII. -/
def nqChar (c : Char) : Bool := c == '!' || ('#' ≤ c && c ≤ '[') || (']' ≤ c && c ≤ '~')

/-- `scope-token = 1*NQCHAR`, on characters. -/
def isScopeToken (w : List Char) : Bool := !w.isEmpty && w.all nqChar

/-- **A scope token**: a string with the proof that it is `1*NQCHAR`. -/
structure ScopeToken where
  val : String
  ok : isScopeToken val.toList = true

theorem ScopeToken.ext : ∀ {a b : ScopeToken}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : DecidableEq ScopeToken := fun a b =>
  if h : a.val = b.val then isTrue (ScopeToken.ext h) else isFalse fun e => h (e ▸ rfl)

instance : Repr ScopeToken := ⟨fun t _ => repr t.val⟩
instance : ToString ScopeToken := ⟨ScopeToken.val⟩

/-- Check a string. The only way to build a token from runtime data. -/
def ScopeToken.mk? (s : String) : Option ScopeToken :=
  if h : isScopeToken s.toList = true then some ⟨s, h⟩ else none

theorem ScopeToken.mk?_val {s : String} {t : ScopeToken} (h : ScopeToken.mk? s = some t) : t.val = s := by
  unfold ScopeToken.mk? at h
  split at h
  · cases h; rfl
  · cases h

/-- **A scope token contains no space** — so one token is one scope on the
wire, always. -/
theorem ScopeToken.no_space (t : ScopeToken) : ' ' ∉ t.val.toList := by
  intro hm
  have h := t.ok
  simp only [isScopeToken, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 ' ' hm
  revert this; decide

theorem ScopeToken.nonempty (t : ScopeToken) : t.val.toList ≠ [] := by
  intro he
  have h := t.ok
  simp [isScopeToken, he] at h

/-- **Regression (the 2026-10-18 audit): `"openid admin"` is not a scope.** As
a `List String` element it was one scope that the wire made two. -/
theorem openid_admin_not_a_token : ScopeToken.mk? "openid admin" = none := by decide

/-- **`offline_access`** — the scope a client asks an AUTHORIZATION SERVER for to
get a refresh token (defined by OpenID Connect Core 1.0 §11; the MCP
authorization spec's §refresh-tokens uses it for OAuth too). Here, in the
protocol layer both sides share, because both sides have a rule about it:
the AS grants it, and a
protected resource SHOULD NOT advertise it (MCP §refresh-tokens:
"refresh tokens are not a resource requirement";
a resource server's metadata never offers it). Only the name is
OIDC's; nothing of OIDC is imported. -/
def offlineAccess : ScopeToken := ⟨"offline_access", by decide⟩

/-! ## Sets -/

/-- **A set of scope tokens**: a list without repeats. The order is the order
of the request and is kept (so `parse_render` is an equation), but no decision
in this stack depends on it — membership is the only question asked. -/
structure ScopeSet where
  toList : List ScopeToken
  nodup : toList.Nodup

theorem ScopeSet.ext : ∀ {a b : ScopeSet}, a.toList = b.toList → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : DecidableEq ScopeSet := fun a b =>
  if h : a.toList = b.toList then isTrue (ScopeSet.ext h) else isFalse fun e => h (e ▸ rfl)

instance : Repr ScopeSet := ⟨fun s _ => repr s.toList⟩

def ScopeSet.empty : ScopeSet := ⟨[], List.nodup_nil⟩

instance : EmptyCollection ScopeSet := ⟨ScopeSet.empty⟩

instance : Membership ScopeToken ScopeSet := ⟨fun s t => t ∈ s.toList⟩

instance (t : ScopeToken) (s : ScopeSet) : Decidable (t ∈ s) :=
  inferInstanceAs (Decidable (t ∈ s.toList))

theorem ScopeSet.mem_def {t : ScopeToken} {s : ScopeSet} : t ∈ s ↔ t ∈ s.toList := Iff.rfl

theorem ScopeSet.not_mem_empty (t : ScopeToken) : t ∉ (∅ : ScopeSet) := by
  show t ∉ ([] : List ScopeToken); simp

/-- Build a set from a list, refusing repeats. -/
def ScopeSet.ofList? (ts : List ScopeToken) : Option ScopeSet :=
  if h : ts.Nodup then some ⟨ts, h⟩ else none

/-- Add a token, keeping the set a set: a token already present changes
nothing. Order: new tokens go AFTER the existing ones. -/
def ScopeSet.insert (t : ScopeToken) (s : ScopeSet) : ScopeSet :=
  if h : t ∈ s.toList then s
  else ⟨s.toList ++ [t], List.nodup_append.mpr ⟨s.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun a ha b hb => by simp at hb; subst hb; exact fun e => h (e ▸ ha)⟩⟩

theorem ScopeSet.mem_insert {t u : ScopeToken} {s : ScopeSet} : u ∈ s.insert t ↔ u = t ∨ u ∈ s := by
  unfold ScopeSet.insert
  split
  · rename_i h; constructor
    · exact Or.inr
    · rintro (rfl | hu); exact h; exact hu
  · show u ∈ s.toList ++ [t] ↔ _
    simp [ScopeSet.mem_def, or_comm]

/-- **The set of a list's tokens**, repeats collapsed, first occurrence's order —
for collecting what several effects need (e.g. every scope an operation's
footprint is missing, named in ONE `insufficient_scope` challenge). Total,
unlike `ofList?`: collapsing repeats is the intended meaning here. -/
def ScopeSet.ofList (ts : List ScopeToken) : ScopeSet := ts.foldl (fun s t => s.insert t) ∅

theorem ScopeSet.mem_ofList {t : ScopeToken} {ts : List ScopeToken} : t ∈ ScopeSet.ofList ts ↔ t ∈ ts := by
  unfold ScopeSet.ofList
  suffices ∀ (acc : ScopeSet), t ∈ ts.foldl (fun s t => s.insert t) acc ↔ t ∈ acc ∨ t ∈ ts by
    rw [this]; simp [ScopeSet.not_mem_empty]
  induction ts with
  | nil => intro acc; simp
  | cons u us ih =>
    intro acc
    rw [List.foldl_cons, ih, ScopeSet.mem_insert, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-! ### Inclusion — "not originally granted" (RFC 6749 §3.3, §6)

`S ⊆ T`: every token of `S` is in `T`. RFC 6749 asks this at the token
endpoint's refresh (§6: "The requested scope MUST NOT include any scope not
originally granted by the resource owner"). Like every decision on a
`ScopeSet` it is membership only — the order of `toList` plays no part — and
it is a decided preorder (`subset_refl`, `subset_trans`). It is the LITERAL
relation the RFC states; an application's scope hierarchy
(`Authz.ScopeOrder`) answers a different question and never stands in for it. -/

/-- **`S ⊆ T`: every scope in `S` is in `T`.** -/
protected def ScopeSet.Subset (S T : ScopeSet) : Prop := ∀ t ∈ S, t ∈ T

instance : HasSubset ScopeSet := ⟨ScopeSet.Subset⟩

theorem ScopeSet.subset_def {S T : ScopeSet} : S ⊆ T ↔ ∀ t ∈ S, t ∈ T := Iff.rfl

instance (S T : ScopeSet) : Decidable (S ⊆ T) :=
  inferInstanceAs (Decidable (∀ t ∈ S.toList, t ∈ T))

theorem ScopeSet.subset_refl (S : ScopeSet) : S ⊆ S := fun _ h => h

theorem ScopeSet.subset_trans {S T U : ScopeSet} (h₁ : S ⊆ T) (h₂ : T ⊆ U) : S ⊆ U :=
  fun t h => h₂ t (h₁ t h)

theorem ScopeSet.empty_subset (S : ScopeSet) : (∅ : ScopeSet) ⊆ S :=
  fun t h => absurd h (ScopeSet.not_mem_empty t)

/-- The scope strings, for documents that carry `List String` (`scopes_supported`). -/
def ScopeSet.strings (s : ScopeSet) : List String := s.toList.map (·.val)

/-- **The wire form**: tokens joined by single spaces. -/
def ScopeSet.render (s : ScopeSet) : String :=
  String.ofList (joinWords (s.toList.map (·.val.toList)))

/-- Why a `scope` value was refused. Every case is RFC 6749's `invalid_scope`
(at the authorization endpoint) or a malformed claim (in a token). -/
inductive ScopeError where
  /-- Present but empty. -/
  | empty
  /-- A piece that is not `1*NQCHAR` — including the empty piece a doubled,
  leading or trailing space produces. -/
  | badToken (piece : String)
  | repeated (token : String)
  deriving DecidableEq, Repr

def ScopeError.describe : ScopeError → String
  | .empty => "scope is empty"
  | .badToken p => s!"\"{p}\" is not a scope token (RFC 6749 §3.3)"
  | .repeated t => s!"scope {t} appears more than once"

/-- One piece of the split. -/
def tokenOf (w : List Char) : Except ScopeError ScopeToken :=
  if h : isScopeToken w = true then .ok ⟨String.ofList w, by rw [String.toList_ofList]; exact h⟩
  else .error (.badToken (String.ofList w))

/-- The first repeated token, if any. -/
def firstRepeat : List ScopeToken → Option ScopeToken
  | [] => none
  | t :: ts => if t ∈ ts then some t else firstRepeat ts

theorem firstRepeat_none : ∀ {ts : List ScopeToken}, firstRepeat ts = none ↔ ts.Nodup
  | [] => by simp [firstRepeat]
  | t :: ts => by
    unfold firstRepeat
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h, firstRepeat_none]

/-- A list of tokens as a set, refusing the first repeat. -/
def ScopeSet.ofTokens (ts : List ScopeToken) : Except ScopeError ScopeSet :=
  match h : firstRepeat ts with
  | some t => .error (.repeated t.val)
  | none => .ok ⟨ts, firstRepeat_none.mp h⟩

/-- **Parse a `scope` value, strictly.** -/
def ScopeSet.parse (s : String) : Except ScopeError ScopeSet :=
  if s.toList = [] then .error .empty else
  match (splitWords.go s.toList []).mapM tokenOf with
  | .error e => .error e
  | .ok ts => ScopeSet.ofTokens ts

theorem tokenOf_val (t : ScopeToken) : tokenOf t.val.toList = .ok t := by
  unfold tokenOf
  rw [dite_eq_left t.ok]
  congr 1
  exact ScopeToken.ext String.ofList_toList

theorem mapM_tokenOf (ts : List ScopeToken) :
    (ts.map (·.val.toList)).mapM tokenOf = .ok ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, List.mapM_cons, tokenOf_val, ih]; rfl

theorem ScopeSet.ofTokens_toList (s : ScopeSet) : ScopeSet.ofTokens s.toList = .ok s := by
  unfold ScopeSet.ofTokens
  split
  · rename_i t h
    rw [firstRepeat_none.mpr s.nodup] at h; cases h
  · rfl

theorem joinWords_ne_nil : ∀ {ws : List (List Char)}, ws ≠ [] → (∀ w ∈ ws, w ≠ []) →
    joinWords ws ≠ []
  | [], h, _ => absurd rfl h
  | [w], _, hw => by simpa [joinWords] using hw w (by simp)
  | w :: _ :: _, _, _ => by simp [joinWords]

/-- **The round trip**: every non-empty scope set parses back from its
rendering — every token, in order, and nothing else. -/
theorem ScopeSet.parse_render (s : ScopeSet) (hne : s.toList ≠ []) : ScopeSet.parse s.render = .ok s := by
  have hws : splitWords.go (joinWords (s.toList.map (·.val.toList))) [] =
      s.toList.map (·.val.toList) := by
    apply go_join
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨t, _, rfl⟩ := hw
      exact t.no_space
    · simpa using hne
  have hj : joinWords (s.toList.map (·.val.toList)) ≠ [] :=
    joinWords_ne_nil (by simpa using hne) (by
      intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨t, _, rfl⟩ := hw
      exact t.nonempty)
  unfold ScopeSet.parse ScopeSet.render
  rw [String.toList_ofList, ite_eq_right hj, hws, mapM_tokenOf]
  exact ScopeSet.ofTokens_toList s

/-! ### The parser's strictness, pinned -/

#guard (ScopeSet.parse "openid email").toOption.map ScopeSet.strings == some ["openid", "email"]
#guard ScopeSet.parse "" matches .error .empty
#guard ScopeSet.parse "a  b" matches .error (.badToken "")
#guard ScopeSet.parse " a" matches .error (.badToken "")
#guard ScopeSet.parse "a " matches .error (.badToken "")
#guard ScopeSet.parse "a a" matches .error (.repeated "a")
#guard ScopeSet.parse "a\"b" matches .error (.badToken _)
#guard ScopeSet.parse "caf\u00e9" matches .error (.badToken _)

end Oauth
