-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import AuthHeaders.WwwAuthenticate -- shake: keep
public import AuthHeaders.WwwAuthenticate
public import Oauth.Rfc.Rfc6749Abnf
public meta import Oauth.Rfc.Rfc6749Abnf -- shake: keep (the `#guard` vectors evaluate `nqsChar`)
import Std.Data.String.ToNat

public section
@[expose] section

/-!
# RFC 6750 §3 — the `Bearer` challenge (with RFC 9728 §5.1's `resource_metadata`)

What a resource server says when it refuses a request, and what a client reads
from the refusal. One type, `BearerChallenge`, rendered by the resource server
(an MCP server's protected endpoint) and read by the client
(an MCP client's discovery), through one header codec
(`AuthHeaders.WwwAuthenticate`, round trip proved) — so `read_render` makes "the
challenge the server sent is the challenge the client acted on" a theorem
rather than two parsers agreeing.

## The three errors and their statuses (§3.1)

| `error` | status | meaning |
|---|---|---|
| `invalid_request` | 400 | malformed request |
| `invalid_token` | 401 | expired, revoked, malformed, or for someone else |
| `insufficient_scope` | 403 | the token is fine; it does not cover this request |
| *(none)* | 401 | no credential at all (§3.1: "SHOULD NOT include an error code") |

`BearerChallenge.status` is that table, so the status and the `error` value
cannot be chosen separately. A `401` carrying `insufficient_scope` — the
mismatch a hand-written refusal produces — has no representation.

## `resource_metadata` (RFC 9728 §5.1)

The URL of the protected-resource metadata document. MCP 2026-07-28 makes it
the client's first step ("Extract resource_metadata URL from WWW-Authenticate").

## Strict in what we produce

§3: `error_description` and `scope` "MUST NOT include characters outside the
set %x20-21 / %x23-5B / %x5D-7E" — no `"`, no `\`, no control characters.
`render` drops any such character rather than emitting a header that
violates the RFC; `read_render` then holds for every challenge whose fields
are already within the set (`BearerChallenge.Clean`), which is every challenge
this tree builds.
-/

namespace Oauth

open AuthHeaders.WwwAuthenticate (Challenge Param Body)

/-- The `error` attribute (§3.1), plus extension codes a peer may send. -/
inductive BearerError where
  | invalidRequest
  | invalidToken
  | insufficientScope
  /-- RFC 9470 §3: the token is fine, the authentication behind it is not —
  too weak (`acr_values`) or too old (`max_age`). -/
  | insufficientUserAuthentication
  /-- An error code §3.1 and RFC 9470 §3 do not define. Read, never produced here. -/
  | other (code : String)
  deriving DecidableEq, Repr

def BearerError.wire : BearerError → String
  | .invalidRequest => "invalid_request"
  | .invalidToken => "invalid_token"
  | .insufficientScope => "insufficient_scope"
  | .insufficientUserAuthentication => "insufficient_user_authentication"
  | .other c => c

def BearerError.ofWire (s : String) : BearerError :=
  if s = "invalid_request" then .invalidRequest
  else if s = "invalid_token" then .invalidToken
  else if s = "insufficient_scope" then .insufficientScope
  else if s = "insufficient_user_authentication" then .insufficientUserAuthentication
  else .other s

/-- A Bearer challenge. -/
structure BearerChallenge where
  /-- RFC 9728 §5.1: where the protected-resource metadata is. -/
  resourceMetadata : Option String
  /-- §3: the scope the request needs (space-delimited on the wire). -/
  scope : List String
  error : Option BearerError
  errorDescription : Option String
  /-- RFC 9470 §3 `acr_values`: the authentication context classes the
  resource accepts, in order of preference (space-delimited on the wire). -/
  acrValues : List String := []
  /-- RFC 9470 §3 `max_age`: the allowable seconds since the last active
  authentication. -/
  maxAge : Option Nat := none
  deriving DecidableEq, Repr

/-- **§3.1's status table**: the status a refusal carrying this challenge is
sent with. -/
def BearerChallenge.status (c : BearerChallenge) : Nat :=
  match c.error with
  | none => 401
  | some .invalidRequest => 400
  | some .invalidToken => 401
  | some .insufficientScope => 403
  | some .insufficientUserAuthentication => 401
  | some (.other _) => 401

/-! ## Rendering -/

-- §3's character set for `error_description` and `scope`
-- (`%x20-21 / %x23-5B / %x5D-7E`) is RFC 6749 Appendix A's `NQSCHAR`,
-- `Oauth.nqsChar` (`Oauth.Rfc.Rfc6749Abnf`). Also every character of a URL.

/-- Keep only §3's characters. -/
def clean (s : String) : List Char := s.toList.filter nqsChar

/-- A scope token: non-empty, no space (§3.3 of RFC 6749: `scope-token = 1*NQCHAR`). -/
def scopeTokenOk (s : String) : Bool := !s.isEmpty && s.toList.all fun c => nqsChar c && c != ' '

/-- Join words with single spaces. -/
def joinWords : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: ws => w ++ ' ' :: joinWords ws

/-- Split on single spaces (the inverse of `joinWords` on space-free,
non-empty words). Empty pieces from repeated spaces are dropped. -/
def splitWords (l : List Char) : List (List Char) :=
  (go l []).filter (!·.isEmpty)
where
  go : List Char → List Char → List (List Char)
    | [], acc => [acc.reverse]
    | ' ' :: cs, acc => acc.reverse :: go cs []
    | c :: cs, acc => go cs (c :: acc)

/-- The challenge's parameters, in a fixed order, each present only when set. -/
def BearerChallenge.params (c : BearerChallenge) : List Param :=
  (match c.resourceMetadata with
    | some u => [⟨"resource_metadata".toList, clean u⟩] | none => [])
  ++ (if c.scope.isEmpty then []
      else [⟨"scope".toList, joinWords (c.scope.map clean |>.filter (!·.isEmpty))⟩])
  ++ (match c.error with
    | some e => [⟨"error".toList, clean e.wire⟩] | none => [])
  ++ (match c.errorDescription with
    | some d => [⟨"error_description".toList, clean d⟩] | none => [])
  ++ (if c.acrValues.isEmpty then []
      else [⟨"acr_values".toList, joinWords (c.acrValues.map clean |>.filter (!·.isEmpty))⟩])
  ++ (match c.maxAge with
    | some m => [⟨"max_age".toList, (toString m).toList⟩] | none => [])

def BearerChallenge.toChallenge (c : BearerChallenge) : Challenge :=
  ⟨"Bearer".toList, .params c.params⟩

/-- The `WWW-Authenticate` value a resource server sends. -/
def BearerChallenge.render (c : BearerChallenge) : String :=
  AuthHeaders.WwwAuthenticate.render [c.toChallenge]

/-! ## Reading -/

/-- Read the one Bearer challenge in a parsed header. `none` when there is no
Bearer challenge, or more than one (which one is meant is then a guess). -/
def BearerChallenge.ofChallenges (cs : List Challenge) : Option BearerChallenge :=
  match cs.filter (·.isScheme "Bearer") with
  | [b] =>
    some { resourceMetadata := b.param? "resource_metadata"
           scope := ((b.param? "scope").map fun s => (splitWords s.toList).map String.ofList).getD []
           error := (b.param? "error").map BearerError.ofWire
           errorDescription := b.param? "error_description"
           acrValues := ((b.param? "acr_values").map fun s => (splitWords s.toList).map String.ofList).getD []
           maxAge := (b.param? "max_age").bind String.toNat? }
  | _ => none

/-- Read a `WWW-Authenticate` header value. -/
def BearerChallenge.read (header : String) : Option BearerChallenge :=
  match AuthHeaders.WwwAuthenticate.parse header with
  | .ok cs => BearerChallenge.ofChallenges cs
  | .error _ => none

/-! ## The round trip -/

/-- Every field already within §3's character set, scopes valid tokens, and an
error code that is not an extension spelled like a defined one. -/
def BearerChallenge.Clean (c : BearerChallenge) : Prop :=
  (∀ u, c.resourceMetadata = some u → u.toList.all nqsChar = true) ∧
  (∀ s ∈ c.scope, scopeTokenOk s = true) ∧
  (∀ d, c.errorDescription = some d → d.toList.all nqsChar = true) ∧
  (∀ e, c.error = some e → e.wire.toList.all nqsChar = true ∧ BearerError.ofWire e.wire = e) ∧
  (∀ s ∈ c.acrValues, scopeTokenOk s = true)

theorem clean_of_all {s : String} (h : s.toList.all nqsChar = true) : clean s = s.toList := by
  unfold clean; exact List.filter_eq_self.mpr (by simpa using h)

theorem nqs_isQChar {c : Char} (h : nqsChar c = true) : AuthHeaders.WwwAuthenticate.isQChar c = true := by
  have hr : ' ' ≤ c ∧ c ≤ '~' := by
    simp only [nqsChar, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((rfl | rfl) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨Char.le_trans (by decide) h1, Char.le_trans h2 (by decide)⟩
    · exact ⟨Char.le_trans (by decide) h1, h2⟩
  simp [AuthHeaders.WwwAuthenticate.isQChar, hr.1, hr.2]

theorem clean_qchars (s : String) : (clean s).all AuthHeaders.WwwAuthenticate.isQChar = true := by
  unfold clean
  rw [List.all_eq_true]
  intro c hc
  exact nqs_isQChar (List.mem_filter.mp hc).2

theorem go_word (w t acc : List Char) (hw : ' ' ∉ w) :
    splitWords.go (w ++ t) acc = splitWords.go t (w.reverse ++ acc) := by
  induction w generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ ' ' := fun h => hw (h ▸ List.mem_cons_self ..)
    have hcs : ' ' ∉ cs := fun h => hw (List.mem_cons_of_mem _ h)
    show splitWords.go (c :: (cs ++ t)) acc = _
    rw [splitWords.go.eq_3 _ _ _ hc, ih _ hcs]
    simp

theorem go_join (ws : List (List Char)) (hw : ∀ w ∈ ws, ' ' ∉ w) (hne : ws ≠ []) :
    splitWords.go (joinWords ws) [] = ws := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    have hw0 := hw w (by simp)
    cases rest with
    | nil =>
      show splitWords.go w [] = [w]
      have := go_word w [] [] hw0
      simp only [List.append_nil] at this
      rw [this]; simp [splitWords.go]
    | cons w' rest' =>
      show splitWords.go (w ++ ' ' :: joinWords (w' :: rest')) [] = _
      rw [go_word _ _ _ hw0, splitWords.go]
      simp only [List.append_nil, List.reverse_reverse]
      rw [ih (fun x hx => hw x (by simp [hx])) (by simp)]

theorem splitWords_join (ws : List (List Char)) (hw : ∀ w ∈ ws, ' ' ∉ w ∧ w ≠ []) :
    splitWords (joinWords ws) = ws := by
  cases ws with
  | nil => rfl
  | cons w rest =>
    unfold splitWords
    rw [go_join _ (fun x hx => (hw x hx).1) (by simp)]
    apply List.filter_eq_self.mpr
    intro x hx; simpa using (hw x hx).2

theorem joinWords_all (ws : List (List Char)) (p : Char → Bool) (hs : p ' ' = true)
    (hw : ∀ w ∈ ws, w.all p = true) : (joinWords ws).all p = true := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    cases rest with
    | nil => simpa [joinWords] using hw w (by simp)
    | cons w' rest' =>
      simp only [joinWords, List.all_append, List.all_cons, hs, Bool.true_and, Bool.and_eq_true]
      exact ⟨hw w (by simp), ih (fun x hx => hw x (by simp [hx]))⟩

theorem scopeTokenOk_clean {s : String} (h : scopeTokenOk s = true) :
    clean s = s.toList ∧ ' ' ∉ s.toList ∧ s.toList ≠ [] := by
  simp only [scopeTokenOk, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨clean_of_all (by rw [List.all_eq_true]; intro c hc; exact (h.2 c hc).1), ?_, ?_⟩
  · intro hm; exact (h.2 ' ' hm).2 rfl
  · intro hn
    have : s = "" := String.toList_eq_nil_iff.mp hn
    subst this; simp at h

theorem scope_words (sc : List String) (h : ∀ s ∈ sc, scopeTokenOk s = true) :
    (sc.map clean).filter (!·.isEmpty) = sc.map String.toList := by
  induction sc with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨hc, _, hne⟩ := scopeTokenOk_clean (h s (by simp))
    simp only [List.map_cons, List.filter_cons, hc]
    have : (!s.toList.isEmpty) = true := by simpa using hne
    rw [ite_eq_left this, ih (fun x hx => h x (by simp [hx]))]

/-- A decimal numeral is within §3's character set (every digit is). -/
theorem digits_nqs (m : Nat) : (Nat.toDigits 10 m).all nqsChar = true := by
  rw [List.all_eq_true]
  intro c hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  simp only [nqsChar, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨Char.le_trans (by decide) hd.1, Char.le_trans hd.2 (by decide)⟩)

theorem params_wf (c : BearerChallenge) :
    ∀ p ∈ c.params, p.WF := by
  intro p hp
  unfold BearerChallenge.params at hp
  simp only [List.mem_append] at hp
  rcases hp with ((((h | h) | h) | h) | h) | h
  · split at h <;> simp at h; subst h; exact ⟨by simp only []; decide, clean_qchars _⟩
  · split at h; · simp at h
    simp at h; subst h
    refine ⟨by simp only []; decide, joinWords_all _ _ (by decide) ?_⟩
    intro w hw
    simp only [List.mem_filter, List.mem_map] at hw
    obtain ⟨⟨s, _, rfl⟩, _⟩ := hw
    exact clean_qchars s
  · split at h <;> simp at h; subst h; exact ⟨by simp only []; decide, clean_qchars _⟩
  · split at h <;> simp at h; subst h; exact ⟨by simp only []; decide, clean_qchars _⟩
  · split at h; · simp at h
    simp at h; subst h
    refine ⟨by simp only []; decide, joinWords_all _ _ (by decide) ?_⟩
    intro w hw
    simp only [List.mem_filter, List.mem_map] at hw
    obtain ⟨⟨s, _, rfl⟩, _⟩ := hw
    exact clean_qchars s
  · split at h <;> simp at h; subst h
    refine ⟨by simp only []; decide, ?_⟩
    rw [List.all_eq_true]; intro c hc
    exact nqs_isQChar (List.all_eq_true.mp (digits_nqs _) c hc)

theorem params_noRepeats (c : BearerChallenge) :
    AuthHeaders.WwwAuthenticate.noRepeats c.params = true := by
  obtain ⟨rm, sc, er, ed, av, ma⟩ := c
  unfold BearerChallenge.params
  cases rm <;> cases er <;> cases ed <;> cases ma <;> by_cases hs : sc.isEmpty <;> by_cases ha : av.isEmpty <;>
    simp [hs, ha, AuthHeaders.WwwAuthenticate.noRepeats, AuthHeaders.WwwAuthenticate.sameName] <;> decide

theorem toChallenge_wf (c : BearerChallenge) : c.toChallenge.WF :=
  ⟨by simp only [BearerChallenge.toChallenge]; decide, c.params, rfl, params_wf c, params_noRepeats c⟩

/-- **The round trip**: the challenge a resource server renders is the challenge
a client reads back — every field, for every clean challenge. -/
theorem read_render (c : BearerChallenge) (hc : c.Clean) : BearerChallenge.read c.render = some c := by
  unfold BearerChallenge.read BearerChallenge.render
  rw [AuthHeaders.WwwAuthenticate.parse_render [c.toChallenge] (by simp)
    (by intro x hx; simp at hx; subst hx; exact toChallenge_wf c)]
  obtain ⟨hrm, hsc, hed, her, hav⟩ := hc
  obtain ⟨rm, sc, er, ed, av, ma⟩ := c
  have hscope : sc ≠ [] → (splitWords (joinWords ((sc.map clean).filter (!·.isEmpty)))).map String.ofList = sc := by
    intro _
    rw [scope_words sc hsc, splitWords_join]
    · simp
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      obtain ⟨_, h1, h2⟩ := scopeTokenOk_clean (hsc s hs)
      exact ⟨h1, h2⟩
  have hacr : av ≠ [] → (splitWords (joinWords ((av.map clean).filter (!·.isEmpty)))).map String.ofList = av := by
    intro _
    rw [scope_words av hav, splitWords_join]
    · simp
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      obtain ⟨_, h1, h2⟩ := scopeTokenOk_clean (hav s hs)
      exact ⟨h1, h2⟩
  have hma : ∀ m : Nat, String.toNat? (String.ofList (toString m).toList) = some m := fun m => by
    rw [String.ofList_toList]; exact Nat.toNat?_repr m
  have hrm' : ∀ u, rm = some u → String.ofList (clean u) = u := fun u h => by
    rw [clean_of_all (hrm u h), String.ofList_toList]
  have hed' : ∀ u, ed = some u → String.ofList (clean u) = u := fun u h => by
    rw [clean_of_all (hed u h), String.ofList_toList]
  have her' : ∀ e, er = some e → BearerError.ofWire (String.ofList (clean e.wire)) = e := fun e h => by
    rw [clean_of_all (her e h).1, String.ofList_toList, (her e h).2]
  cases rm <;> cases er <;> cases ed <;> cases ma <;> by_cases hs : sc = [] <;> by_cases ha : av = [] <;>
    simp (config := {decide := true}) [BearerChallenge.ofChallenges, BearerChallenge.toChallenge,
      BearerChallenge.params, AuthHeaders.WwwAuthenticate.Challenge.param?,
      AuthHeaders.WwwAuthenticate.Challenge.isScheme, AuthHeaders.WwwAuthenticate.sameName,
      AuthHeaders.WwwAuthenticate.lowerAscii, hs, ha] <;>
    simp_all

/-! ## What every rendered challenge is (RFC 6750 §3)

Stated over `BearerChallenge.params`, the one list `render` prints, for every
challenge — not only clean ones. -/

/-- **§3: "All challenges defined by this specification MUST use the auth-scheme
value \"Bearer\"."** -/
theorem BearerChallenge.toChallenge_scheme (c : BearerChallenge) :
    c.toChallenge.scheme = "Bearer".toList := rfl

/-- **§3: the scheme "MUST be followed by one or more auth-param values"** — so
any challenge naming its metadata (every one an RFC 9728 resource sends) has a
parameter. The type alone does not carry it: a challenge with every field
empty renders as a bare `Bearer`, which is why the resource server's guard
always sets `resourceMetadata` (`Oauth.ResourceServer.admit_challenge_params`). -/
theorem BearerChallenge.params_ne_nil_of_resourceMetadata {c : BearerChallenge} {u : String}
    (h : c.resourceMetadata = some u) : c.params ≠ [] := by
  unfold BearerChallenge.params; simp [h]

/-- **RFC 6749 §7.2: an error code is carried in a parameter named `error`.**
A challenge that names an error carries that code, under that exact name, in
its parameters — so a client told of the failure finds the code under the name
the RFC fixes (§3.1's own wire spellings, cleaned to §3's character set). -/
theorem BearerChallenge.params_error {c : BearerChallenge} {e : BearerError}
    (h : c.error = some e) : ⟨"error".toList, clean e.wire⟩ ∈ c.params := by
  unfold BearerChallenge.params
  rw [h]
  simp [List.mem_append]

/-- `clean` keeps only §3's characters. -/
theorem clean_nqs (s : String) : (clean s).all nqsChar = true := by
  unfold clean; rw [List.all_eq_true]; intro c hc; exact (List.mem_filter.mp hc).2

/-- **§3's character sets, for every challenge**: every parameter value is
within `%x20-21 / %x23-5B / %x5D-7E` — the set §3 fixes for `error` and
`error_description`, and, with `%x20` the delimiter, for `scope` (and every
character of a URL, for `resource_metadata`). Whatever a caller puts in a
field, the rendered value cannot carry a `"`, a `\` or a control character. -/
theorem BearerChallenge.params_charset (c : BearerChallenge) :
    ∀ p ∈ c.params, p.value.all nqsChar = true := by
  intro p hp
  unfold BearerChallenge.params at hp
  simp only [List.mem_append] at hp
  rcases hp with ((((h | h) | h) | h) | h) | h
  · split at h <;> simp at h; subst h; exact clean_nqs _
  · split at h; · simp at h
    simp at h; subst h
    refine joinWords_all _ _ (by decide) ?_
    intro w hw
    simp only [List.mem_filter, List.mem_map] at hw
    obtain ⟨⟨s, _, rfl⟩, _⟩ := hw
    exact clean_nqs s
  · split at h <;> simp at h; subst h; exact clean_nqs _
  · split at h <;> simp at h; subst h; exact clean_nqs _
  · split at h; · simp at h
    simp at h; subst h
    refine joinWords_all _ _ (by decide) ?_
    intro w hw
    simp only [List.mem_filter, List.mem_map] at hw
    obtain ⟨⟨s, _, rfl⟩, _⟩ := hw
    exact clean_nqs s
  · split at h <;> simp at h; subst h; exact digits_nqs _

/-- **The only parameters a challenge can carry**: `resource_metadata`, `scope`,
`error`, `error_description`, and RFC 9470 §3's `acr_values` and `max_age`. So the options §3 leaves open are declined by
construction — no `realm` (§3: "MAY be included") and no `error_uri` (§3: "MAY
include") — and the rules conditional on them (`realm` at most once; an
`error_uri` is a URI-reference) have no subject. -/
theorem BearerChallenge.params_names (c : BearerChallenge) :
    ∀ p ∈ c.params, p.name ∈ ["resource_metadata".toList, "scope".toList,
      "error".toList, "error_description".toList, "acr_values".toList, "max_age".toList] := by
  intro p hp
  unfold BearerChallenge.params at hp
  simp only [List.mem_append] at hp
  rcases hp with ((((h | h) | h) | h) | h) | h
  · split at h <;> simp at h; subst h; simp
  · split at h; · simp at h
    simp at h; subst h; simp
  · split at h <;> simp at h; subst h; simp
  · split at h <;> simp at h; subst h; simp
  · split at h; · simp at h
    simp at h; subst h; simp
  · split at h <;> simp at h; subst h; simp

/-! ## Vectors -/

#guard ({ resourceMetadata := some "https://mcp.example.com/.well-known/oauth-protected-resource"
          scope := ["files:read"], error := none, errorDescription := none } : BearerChallenge).render
  == "Bearer resource_metadata=\"https://mcp.example.com/.well-known/oauth-protected-resource\", scope=\"files:read\""
-- A description carrying a quote is cleaned rather than sent in violation of §3.
#guard ({ resourceMetadata := none, scope := [], error := some .invalidToken
          errorDescription := some "bad \"token\"" } : BearerChallenge).render
  == "Bearer error=\"invalid_token\", error_description=\"bad token\""
#guard (BearerChallenge.read "Bearer error=\"insufficient_scope\", scope=\"a b\"").map (·.status) == some 403
#guard (BearerChallenge.read "Bearer error=\"insufficient_scope\", scope=\"a  b\"").map (·.scope) == some ["a", "b"]
#guard (BearerChallenge.read "Basic realm=\"x\"") == none
-- RFC 9470 §3's two examples, read: the class, then the age.
#guard (BearerChallenge.read "Bearer error=\"insufficient_user_authentication\", error_description=\"A different authentication level is required\", acr_values=\"myACR\"").map
  (fun c => (c.status, c.acrValues, c.maxAge)) == some (401, ["myACR"], none)
#guard (BearerChallenge.read "Bearer error=\"insufficient_user_authentication\", error_description=\"More recent authentication is required\", max_age=\"5\"").map
  (fun c => (c.status, c.acrValues, c.maxAge)) == some (401, [], some 5)
-- …and rendered, in RFC 9470's own order of attributes.
#guard ({ resourceMetadata := none, scope := [], error := some .insufficientUserAuthentication
          errorDescription := some "A different authentication level is required", acrValues := ["myACR"] } : BearerChallenge).render
  == "Bearer error=\"insufficient_user_authentication\", error_description=\"A different authentication level is required\", acr_values=\"myACR\""
#guard (BearerChallenge.read "Bearer realm=\"a\", Bearer realm=\"b\"") == none
#guard (BearerChallenge.read "Bearer").map (·.status) == some 401

end Oauth
