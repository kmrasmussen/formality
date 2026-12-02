-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.WireFields
public import KernelDecide
public meta import KernelDecide
import all Ndugueo.ResponseFields
import all Ndugueo.Reads
import all Ndugueo.Error
import all Ndugueo.Diagnostics
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Ndugueo.Route
import all Ndugueo.Status
import all Ndugueo.WireFields
import all Ndugueo.Event
import all Std.Http.Internal.Char
import all Std.Http.Internal.String
import all Std.Http.Internal.LowerCase
import all Std.Http.Data.Headers.Value
import all Std.Http.Data.Headers.Name
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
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
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.CspTheory` — what a `Content-Security-Policy` this framework writes looks like on the wire

`CspPolicy.headerValue` (`Ndugueo.SecurityHeaders`) renders a page's policy
and its framing into the one `Content-Security-Policy` value a response
carries. Every response carries one since 2026-11-14 (`WireResponse.lines`),
under a policy chosen by a route, by an app for its static files
(`App.staticSecurity`), or by the framework, so "the renderer writes what
the grammar allows, for every policy" is a property of every response — and
the static files' half of it is under a policy the app chose, which no
kernel-decided literal covers. These are the theorems.

## What is proved, for every policy and framing

* `cspValue_chars` — **every character of the value is one of**
  `A–Z a–z 0–9 - ' + / = ;` **and space**. So:
  * `cspValue_no_comma` — **no `,`**. CSP3 §3.1 makes the header a
    comma-separated list of policies (`1#serialized-policy`); a comma would
    split ours into two, each enforced on its own. There is exactly one.
  * no CR, LF, NUL or other control character: nothing to split the response
    or the header with.
* `cspValue_valid` — **a field value** (RFC 9110 §5.5) as it stands: every
  character field content, the first and last visible. So the line is sent as
  written (`ResponseSecurity.lines_exact`), never refused or trimmed by
  `Std.Http` — the property `WireResponse.Disciplined.exact` needs of a
  static file, whose policy is the app's.
* `CspSource.render_chars` — **a source expression is one token**: it holds no
  space and no `;`, so it cannot end its directive or start another. The
  digest's base64 (`Rfc4648.mem_encode`) is the reason a `'sha256-…'` source
  is one: its characters are the alphabet's and `=`, exactly CSP3 §2.3.1's
  `base64-value`.
* `directiveName_chars` — **a directive name is CSP3 §2.3's
  `directive-name`**, `1*( ALPHA / DIGIT / "-" )`, lower case.

## What is not proved here

* **That a browser parses the value into exactly our directives** (CSP3
  §2.2.1, "parse a serialized CSP"). The character classes above are what that
  algorithm splits on — `;` between directives, ASCII whitespace inside one —
  so the parse is determined, and the tokens are ours; the round trip as an
  equation (`parse (render p) = p`) is not stated. Recorded as a gap in
  the standards catalogue's CSP3 matrix.
* **What the browser does with it.** Enforcement is the user agent's.
-/

namespace Ndugueo
namespace CspTheory

/-! ## Character classes -/

/-- A character of a source expression: `CspSource.render` writes only these
— `0–9`, `A–Z`, `a–z`, `'`, `-`, `+`, `/`, `=` — by code point. -/
def sourceChar (c : Char) : Bool :=
  let n := c.toNat
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)
    || n == 39 || n == 45 || n == 43 || n == 47 || n == 61

/-- A character of a directive name: CSP3 §2.3's `ALPHA / DIGIT / "-"`, in
lower case — `a–z`, `0–9`, `-`. -/
def nameChar (c : Char) : Bool :=
  let n := c.toNat
  (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 45

/-- A character of a value `headerValue` writes: a source or name character,
the space between tokens (32), the `;` between directives (59). -/
def valueChar (c : Char) : Bool :=
  sourceChar c || nameChar c || c.toNat == 32 || c.toNat == 59

private theorem toNat_le {a c : Char} (h : a ≤ c) : a.toNat ≤ c.toNat :=
  UInt32.le_iff_toNat_le.mp h

/-- Every value character is a visible ASCII character other than `,` (44),
or a space. -/
theorem valueChar_ascii (c : Char) (h : valueChar c = true) :
    (33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 44) ∨ c.toNat = 32 := by
  simp only [valueChar, sourceChar, nameChar, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  omega

/-- Every value character is field content (RFC 9110 §5.5), and none is `,`. -/
theorem valueChar_fieldContent (c : Char) (h : valueChar c = true) :
    Internal.Char.fieldContent c = true ∧ c ≠ ',' := by
  have hc := valueChar_ascii c h
  refine ⟨?_, ?_⟩
  · simp only [Internal.Char.fieldContent, Internal.Char.fieldVchar, Internal.Char.vchar,
      Bool.or_eq_true, decide_eq_true_eq]
    rcases hc with ⟨h1, h2, -⟩ | h
    · left
      exact ⟨UInt32.le_iff_toNat_le.mpr (by simpa using h1),
        UInt32.le_iff_toNat_le.mpr (by simpa using h2)⟩
    · right
      have : c = ' ' := Char.toNat_inj.mp h
      subst this; rfl
  · rintro rfl
    rcases hc with ⟨-, -, h⟩ | h
    · exact h rfl
    · cases h

/-! ## Source expressions -/

/-- **Each base64 character is a source character**: the 64 of RFC 4648's
Table 1, as `Rfc4648.encodeString` writes them. Decided over the table. -/
theorem base64_sourceChar :
    ∀ i, i < 64 → sourceChar (Char.ofNat (Rfc4648.Alphabet.base64.enc i).toNat) = true := by
  kernel_decide

theorem pad_sourceChar : sourceChar (Char.ofNat Rfc4648.pad.toNat) = true := by kernel_decide

/-- The base64 of any digest is source characters only (RFC 4648 §4's
alphabet and `=`; `Rfc4648.mem_encodeString`, the law formality-rfc4648 states
for it, so this proof needs no body of that package:). -/
theorem encodeString_base64_chars (d : ByteArray) :
    ∀ c ∈ (Rfc4648.encodeString .base64 d).toList, sourceChar c = true := by
  have table : ∀ c ∈ Rfc4648.Encoding.base64.scheme.alphabet.chars, sourceChar c = true := by
    kernel_decide
  intro c hc
  rcases Rfc4648.mem_encodeString .base64 d c hc with h | rfl
  · exact table c h
  · kernel_decide

/-- **A source expression is one token**: no space, no `;`, no `,` —
whatever the digest. -/
theorem CspSource.render_chars (s : CspSource) : ∀ c ∈ s.render.toList, sourceChar c = true := by
  cases s with
  | none_ => kernel_decide
  | self_ => kernel_decide
  | sha256 d =>
    intro c hc
    simp only [CspSource.render, String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · revert c; kernel_decide
    · exact encodeString_base64_chars d c hc
    · revert c; kernel_decide

/-! ## Directive names -/

/-- **A directive name is `1*( ALPHA / DIGIT / "-" )`, lower case**, and its
first character a letter. -/
theorem directiveName_chars (d : CspDirective) :
    (∀ c ∈ d.name.toList, nameChar c = true) ∧ ∃ c cs, d.name.toList = c :: cs ∧ c.isLower = true := by
  cases d <;> exact ⟨by kernel_decide, _, _, rfl, by kernel_decide⟩

theorem frameAncestors_chars :
    (∀ c ∈ frameAncestorsName.toList, nameChar c = true) ∧
      ∃ cs, frameAncestorsName.toList = 'f' :: cs :=
  ⟨by kernel_decide, _, rfl⟩

/-- **An empty source list is the directive's name alone** — CSP3 §2.3's
"The value MAY be empty", written as `directive-name` with no
`required-ascii-whitespace` after it. -/
theorem directiveText_nil (n : String) : cspDirectiveText n [] = n := by
  simp [cspDirectiveText]

/-- **Every rendered policy ends with the framing's `frame-ancestors`**, after
the page's own directives: `frame-ancestors` has one source, the framing, and
is in every `Content-Security-Policy` this framework writes. -/
theorem headerValue_frameAncestors (p : CspPolicy) (f : Framing) :
    ∃ pre, p.headerValue f = pre ++ cspDirectiveText frameAncestorsName f.ancestors :=
  ⟨_, rfl⟩

/-! ## The value -/

private theorem valueChar_of_source {c : Char} (h : sourceChar c = true) : valueChar c = true := by
  simp [valueChar, h]

private theorem valueChar_of_name {c : Char} (h : nameChar c = true) : valueChar c = true := by
  simp [valueChar, h]

/-- One directive's text, from a name of name characters: value characters. -/
theorem directiveText_chars (n : String) (ss : List CspSource)
    (hn : ∀ c ∈ n.toList, nameChar c = true) :
    ∀ c ∈ (cspDirectiveText n ss).toList, valueChar c = true := by
  intro c hc
  simp only [cspDirectiveText, String.toList_append, String.toList_join, List.mem_append,
    List.mem_flatMap, List.mem_map] at hc
  rcases hc with hc | ⟨_, ⟨s, _, rfl⟩, hc⟩
  · exact valueChar_of_name (hn c hc)
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · have : c = ' ' := by simpa using hc
      subst this; rfl
    · exact valueChar_of_source (CspSource.render_chars s c hc)

/-- **Every character of a rendered policy is a value character**, for every
policy and framing. -/
theorem headerValue_chars (p : CspPolicy) (f : Framing) :
    ∀ c ∈ (p.headerValue f).toList, valueChar c = true := by
  intro c hc
  simp only [CspPolicy.headerValue, String.toList_append, String.toList_join, List.mem_append,
    List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨_, ⟨⟨d, ss⟩, _, rfl⟩, hc⟩ | hc
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · exact directiveText_chars _ _ (directiveName_chars d).1 c hc
    · revert c; kernel_decide
  · exact directiveText_chars _ _ frameAncestors_chars.1 c hc

/-- The framing's directive, whichever framing: `frame-ancestors 'none'` or
`frame-ancestors 'self'`, so its last character is `'`. -/
theorem frameAncestorsText_last (f : Framing) :
    (cspDirectiveText frameAncestorsName f.ancestors).toList.getLast? = some '\'' := by
  cases f <;> kernel_decide

/-- **The first character of a rendered policy is a letter**: the first
directive's name's, or `frame-ancestors`'s `f`. -/
theorem headerValue_head (p : CspPolicy) (f : Framing) :
    (p.headerValue f).toList.head?.any Char.isLower = true := by
  unfold CspPolicy.headerValue
  cases hd : p.directives with
  | nil =>
    obtain ⟨cs, hcs⟩ := frameAncestors_chars.2
    simp [cspDirectiveText, String.toList_append, hcs]
  | cons x xs =>
    obtain ⟨d, ss⟩ := x
    obtain ⟨c, cs, hcs, hl⟩ := (directiveName_chars d).2
    simp [cspDirectiveText, String.toList_append, String.toList_join, hcs, hl]

/-- **No `,` in any `Content-Security-Policy` value this framework writes**:
the header is one `serialized-policy` (CSP3 §3.1's `1#serialized-policy`,
split on commas), for every policy and framing. -/
theorem cspValue_no_comma (s : ResponseSecurity) : ',' ∉ s.cspValue.toList := by
  intro h
  exact (valueChar_fieldContent ',' (headerValue_chars _ _ ',' h)).2 rfl

/-- **The value is a field value as it stands** (RFC 9110 §5.5): every
character field content, the first and the last visible. -/
theorem cspValue_valid (s : ResponseSecurity) : Header.IsValidHeaderValue s.cspValue := by
  unfold ResponseSecurity.cspValue
  refine ⟨?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro c hc
    exact (valueChar_fieldContent c (headerValue_chars _ _ c hc)).1
  · have hh := headerValue_head (s.csp.getD {}) s.framing
    cases hc : ((s.csp.getD {}).headerValue s.framing).toList.head? with
    | none => rfl
    | some c =>
      rw [hc] at hh
      simp only [Option.any_some, Char.isLower, Bool.and_eq_true, decide_eq_true_eq] at hh
      simp only [Option.map_some, Option.getD_some, Internal.Char.fieldVchar, Internal.Char.vchar,
        decide_eq_true_eq]
      obtain ⟨h1, h2⟩ := hh
      have := toNat_le h1; have := toNat_le h2
      exact ⟨UInt32.le_iff_toNat_le.mpr (by simp at *; omega),
        UInt32.le_iff_toNat_le.mpr (by simp at *; omega)⟩
  · unfold CspPolicy.headerValue
    rw [String.toList_append, List.getLast?_append, frameAncestorsText_last]
    rfl

/-! ## Every security line is sent as written -/

private theorem fieldExact_of_valid' (n v : String)
    (hn : Header.IsValidHeaderName n.toLower ∧ Internal.IsLowerCase n.toLower)
    (hv : Header.IsValidHeaderValue v) : fieldExact (n, v) = true := by
  unfold fieldExact exactField?
  dsimp only
  split <;> (try split) <;> first | rfl | contradiction

/-- **Every line of a response's security is sent exactly as written**, for
every policy: the four names are tokens in lower case, `X-Frame-Options`,
`Referrer-Policy` and `nosniff` are literals, and the policy is a field value
(`cspValue_valid`). So `WireResponse.head` drops none of them and changes
none — whatever policy an app gives its static files. -/
theorem ResponseSecurity.lines_exact (s : ResponseSecurity) : ∀ f ∈ s.lines, fieldExact f = true := by
  intro f hf
  unfold ResponseSecurity.lines at hf
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hf
  rcases hf with rfl | rfl | hf
  · cases s.framing <;> kernel_decide
  · exact fieldExact_of_valid' _ _ (by kernel_decide) (cspValue_valid s)
  · rcases hf with hf | hf
    · cases h : s.referrer with
      | none => simp [h] at hf
      | some r =>
        simp only [h, Option.map_some, Option.toList_some, List.mem_singleton] at hf
        subst hf
        cases r <;> kernel_decide
    · have : f = (xContentTypeOptionsFieldName, nosniffValue) := by simpa using hf
      subst this
      kernel_decide

end CspTheory
end Ndugueo
