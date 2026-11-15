-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Path
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Rfc3986.Path

/-!
# `Rfc3986.Percent` — percent-encoding (§2.1, §2.4, §2.5)

> A percent-encoded octet is encoded as a character triplet, consisting of
> the percent character "%" followed by the two hexadecimal digits
> representing that octet's numeric value. (§2.1)

* `encode keep bytes` — every octet becomes its triplet, except those that
  are ASCII characters `keep` allows (never `%`, §2.4: *"the percent
  character … must itself be percent-encoded"*). Hex digits are upper case
  (§2.1: *"URI producers and normalizers should use uppercase hexadecimal
  digits for all percent-encodings"*).
* `encodeText` — §2.5 for text: UTF-8 first, then every octet that is not
  an unreserved character is encoded (*"then only those octets that do not
  correspond to characters in the unreserved set should be
  percent-encoded"*).
* `decode` — the inverse: a triplet is its octet (either hex case, §2.1:
  *"The uppercase hexadecimal digits 'A' through 'F' are equivalent to the
  lowercase digits 'a' through 'f'"*), any other ASCII character its own
  octet; a `%` not followed by two hex digits, or a non-ASCII character,
  is refused.

Proved: `decode_encode` (decoding undoes encoding, whatever `keep` is);
`encode_unreserved_lang` — text encoded by `encodeText` is in the language
of every component that admits `*( unreserved / pct-encoded )`: a segment,
a query, a fragment, a userinfo, a reg-name (`*_of_unreservedPct`).

`decode` is many-to-one (`%41`, `%61`… no: `%41` and `'A'` both decode to the
octet 0x41) and has no inverse; that is §2.4's warning (*"Implementations
must not percent-encode or decode the same string more than once"*), and why
the library compares components only after normalization (§6.2.2.2), never
by re-encoding a decoded value.
-/

public section

namespace Rfc3986.Percent

open Grammar Abnf

/-! **What this file exposes, and why** (FP-3xbcfa5m; each measured by hiding
it and rebuilding the dependents).

* RFC data: `hexDigit`, `hexVal` (§2.1's hexadecimal digits, as tables) and
  `isUnreserved` (§2.3's set, as a test) — not implementations; clients
  decide facts over them (`formality-url`'s `Url.Query`, `formality-html`'s
  `Html.LocalPath`).
* §2.1's percent-encoding, the procedure (there is one, nothing faster to
  hide): `triplet`, `encode`, `encodeText`. `ndugueo-project`'s
  `Ndugueo.PipelineTheory` evaluates `encode` by `decide` (a Location header's
  `next=%2F…`, through `formality-url`'s `Url.percentEncodeStr`);
  `formality-html`'s `Html.encode_ascii` / `Html.encodeText_ascii` unfold
  `encode` and `encodeText` (the first is `encode_kept` below, which it could
  cite; the second needs "an ASCII string's UTF-8 is its characters", which
  nothing here states).
* `decode`: `ndugueo-project`'s `Ndugueo.PathNorm` evaluates it (its
  `Ndugueo.dispatchPathSpec` counter decodes every escape) `by kernel_decide`.

Hidden: `textOfOctets?`, `decodeText`, `unreservedPct`, `isSubDelim`,
`isFragmentChar`, `fragmentChar`. -/

/-- One upper-case hexadecimal digit (0–15). -/
@[expose] def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- The value of a hexadecimal digit, either case. -/
@[expose] def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else none

/-- `%` and the octet's two hexadecimal digits. -/
@[expose] def triplet (b : UInt8) : List Char := ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- Percent-encode `bytes`, leaving unencoded the ASCII characters `keep`
allows — but never `%`. -/
@[expose] def encode (keep : Char → Bool) (bytes : List UInt8) : List Char :=
  bytes.flatMap fun b =>
    if b.toNat < 128 ∧ keep (Char.ofNat b.toNat) = true ∧ Char.ofNat b.toNat ≠ '%' then [Char.ofNat b.toNat]
    else triplet b

/-- Decode a percent-encoded string to its octets. -/
@[expose] def decode : List Char → Option (List UInt8)
  | [] => some []
  | c :: rest =>
    if c = '%' then
      match rest with
      | h :: l :: rest' =>
        match hexVal h, hexVal l, decode rest' with
        | some x, some y, some r => some ((16 * x + y).toUInt8 :: r)
        | _, _, _ => none
      | _ => none
    else if c.toNat < 128 then (decode rest).map (c.toNat.toUInt8 :: ·) else none

/-! ## The unreserved set (§2.3) -/

/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`, as a test. -/
@[expose] def isUnreserved (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')
    || c == '-' || c == '.' || c == '_' || c == '~'

/-- §2.5: text as UTF-8, every octet that is not an unreserved character
percent-encoded. -/
@[expose] def encodeText (s : String) : String := String.ofList (encode isUnreserved s.toUTF8.toList)

/-! ## Laws -/

theorem hexVal_hexDigit : ∀ n : Fin 16, hexVal (hexDigit n.val) = some n.val := by decide

theorem hexDigit_accepts : ∀ n : Fin 16, HEXDIG.accepts [hexDigit n.val] = true := by decide

theorem hexDigit_lang (n : Fin 16) : HEXDIG.Lang [hexDigit n.val] :=
  (Abnf.accepts_iff (by decide)).mp (hexDigit_accepts n)

theorem triplet_lang (b : UInt8) : pctEncoded.Lang (triplet b) := by
  have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h2 : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  exact ⟨['%'], _, rfl, (lang_ch (by decide)).mpr rfl, [_], [_], rfl,
    hexDigit_lang ⟨_, h1⟩, hexDigit_lang ⟨_, h2⟩⟩

theorem decode_triplet (b : UInt8) (rest : List Char) {r : List UInt8} (h : decode rest = some r) :
    decode (triplet b ++ rest) = some (b :: r) := by
  have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h2 : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have e1 := hexVal_hexDigit ⟨_, h1⟩
  have e2 := hexVal_hexDigit ⟨_, h2⟩
  have hb : (16 * (b.toNat / 16) + b.toNat % 16).toUInt8 = b := by
    rw [Nat.div_add_mod]; exact UInt8.ofNat_toNat
  simp only [triplet, List.cons_append, List.nil_append, decode, ite_true, e1, e2, h, hb]

/-- §2.1: the triplets' hex digits are upper case. -/
theorem hexDigit_upper : ∀ n : Fin 16, hexDigit n.val ∈ "0123456789ABCDEF".toList := by decide

/-- §2.4: the octet of `%` itself, as data, is always `%25`. -/
theorem encode_percent (keep : Char → Bool) : encode keep [37] = "%25".toList := by
  simp [encode, triplet]; decide

/-- The code point of an ASCII byte's character is the byte. -/
theorem toNat_ofNat_ascii : ∀ n : Fin 128, (Char.ofNat n.val).toNat = n.val := by decide

theorem decode_plain {c : Char} (rest : List Char) (hc : c ≠ '%') (hlt : c.toNat < 128) :
    decode (c :: rest) = (decode rest).map (c.toNat.toUInt8 :: ·) := by
  conv => lhs; unfold decode
  simp [hc, hlt]

theorem decode_encode (keep : Char → Bool) (bytes : List UInt8) :
    decode (encode keep bytes) = some bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    simp only [encode, List.flatMap_cons] at ih ⊢
    split
    · rename_i h
      obtain ⟨hlt, -, hne⟩ := h
      have hc : (Char.ofNat b.toNat).toNat = b.toNat := toNat_ofNat_ascii ⟨_, hlt⟩
      simp only [List.cons_append, List.nil_append]
      rw [decode_plain _ hne (by rw [hc]; exact hlt), ih, hc]
      simp only [Option.map_some]
      rw [show b.toNat.toUInt8 = b from UInt8.ofNat_toNat]
    · exact decode_triplet b _ ih

/-- `isUnreserved` is the `Grammar.unreserved` rule. -/
theorem isUnreserved_lang {c : Char} (h : isUnreserved c = true) : unreserved.Lang [c] := by
  simp only [isUnreserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | rfl) | rfl) | rfl) | rfl
  · exact Or.inl (Or.inl ⟨c, rfl, h1, h2⟩)
  · exact Or.inl (Or.inr ⟨c, rfl, h1, h2⟩)
  · exact Or.inr (Or.inl ⟨c, rfl, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Off ASCII, a comparison with an ASCII character is false. The class
bounds below are proved with these, by evaluation rather than by case
analysis on the class's shape, so the class's characterization (`isSubDelim_iff`, `isFragmentChar_iff`) is what judges a change
to its body (a case split on the body's shape would break first and hide
which property refused it — FP-esz6zspk's scan, 2026-11-15). -/
theorem beq_off_ascii {c d : Char} (hc : 128 ≤ c.toNat) (hd : d.toNat < 128) : (c == d) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hc; omega

theorem le_off_ascii {c d : Char} (hc : 128 ≤ c.toNat) (hd : d.toNat < 128) : decide (c ≤ d) = false := by
  simp only [decide_eq_false_iff_not]; intro h; have : c.toNat ≤ d.toNat := Char.le_def.mp h; omega

-- The Bool lemmas are a fixed set, some unused on the real body, so that a
-- mutated body still evaluates (see `beq_off_ascii`).
set_option linter.unusedSimpArgs false in
theorem isUnreserved_ascii {c : Char} (h : isUnreserved c = true) : c.toNat < 128 :=
  Classical.byContradiction fun hn => by
    have hc : 128 ≤ c.toNat := by omega
    simp (disch := first | exact hc | decide) only [isUnreserved, beq_off_ascii, le_off_ascii,
      Bool.and_false, Bool.or_false, Bool.false_or] at h
    all_goals simp_all

/-- **`isUnreserved` is `unreserved`** (§2.3): the class is no smaller than the
rule, so `encode isUnreserved` (the core of `encodeText`) leaves every
unreserved character as itself (`encode_unreserved`). -/
theorem isUnreserved_iff (c : Char) : isUnreserved c = true ↔ unreserved.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isUnreserved_ascii) (by decide) c

/-- `*( unreserved / pct-encoded )`: what `encodeText` produces. -/
def unreservedPct : Abnf := star (unreserved ⫽ pctEncoded)

/-- **Encoded text is unreserved characters and triplets.** -/
theorem encode_unreserved_lang (bytes : List UInt8) : unreservedPct.Lang (encode isUnreserved bytes) := by
  induction bytes with
  | nil => exact lang_star_nil
  | cons b bs ih =>
    simp only [encode, List.flatMap_cons] at ih ⊢
    apply star_append _ ih
    split
    · rename_i h
      exact star_of (Or.inl (isUnreserved_lang h.2.1))
    · exact star_of (Or.inr (triplet_lang b))

theorem encodeText_lang (s : String) : unreservedPct.Lang (encodeText s).toList := by
  simp only [encodeText, String.toList_ofList]
  exact encode_unreserved_lang _

theorem decode_encodeText (s : String) : decode (encodeText s).toList = some s.toUTF8.toList := by
  simp only [encodeText, String.toList_ofList]
  exact decode_encode _ _

/-! ### …is in the language of every component that admits it -/

theorem segment_of_unreservedPct {x : List Char} (h : unreservedPct.Lang x) : segment.Lang x :=
  star_mono (a := unreserved ⫽ pctEncoded) (b := pchar)
    (fun _ hy => Or.elim hy Or.inl (fun hy => Or.inr (Or.inl hy))) h

theorem query_of_unreservedPct {x : List Char} (h : unreservedPct.Lang x) : Grammar.query.Lang x :=
  star_mono (a := unreserved ⫽ pctEncoded) (b := pchar ⫽ ch '/' ⫽ ch '?')
    (fun _ hy => Or.elim hy (fun hy => Or.inl (Or.inl hy)) (fun hy => Or.inl (Or.inr (Or.inl hy)))) h

theorem fragment_of_unreservedPct {x : List Char} (h : unreservedPct.Lang x) : Grammar.fragment.Lang x :=
  query_of_unreservedPct h

theorem userinfo_of_unreservedPct {x : List Char} (h : unreservedPct.Lang x) : Grammar.userinfo.Lang x :=
  star_mono (a := unreserved ⫽ pctEncoded) (b := unreserved ⫽ pctEncoded ⫽ subDelims ⫽ ch ':')
    (fun _ hy => Or.elim hy Or.inl (fun hy => Or.inr (Or.inl hy))) h

theorem regName_of_unreservedPct {x : List Char} (h : unreservedPct.Lang x) : regName.Lang x :=
  star_mono (a := unreserved ⫽ pctEncoded) (b := unreserved ⫽ pctEncoded ⫽ subDelims)
    (fun _ hy => Or.elim hy Or.inl (fun hy => Or.inr (Or.inl hy))) h

theorem unreservedPct_no_slash {x : List Char} (h : unreservedPct.Lang x) : '/' ∉ x :=
  Lang.not_mem h (by decide)

/-! ## What `encode` emits -/

theorem isUnreserved_hexDigit : ∀ n : Fin 16, isUnreserved (hexDigit n.val) = true := by decide

/-- Every character `encode` writes is an ASCII one `keep` allows (never
`%`), a `%`, or an upper-case hex digit. -/
theorem mem_encode {keep : Char → Bool} {bs : List UInt8} {d : Char} (h : d ∈ encode keep bs) :
    (d.toNat < 128 ∧ keep d = true ∧ d ≠ '%') ∨ d = '%' ∨ ∃ n : Fin 16, d = hexDigit n.val := by
  simp only [encode, List.mem_flatMap] at h
  obtain ⟨b, -, hb⟩ := h
  split at hb
  · rename_i hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact Or.inl ⟨by rw [toNat_ofNat_ascii ⟨_, hc.1⟩]; exact hc.1, hc.2.1, hc.2.2⟩
  · simp only [triplet, List.mem_cons, List.not_mem_nil, or_false] at hb
    have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    have h2 : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    rcases hb with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨_, h1⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨_, h2⟩, rfl⟩)

/-- **Every character of encoded text is unreserved or `%`** — so it is
never a delimiter of any component (`gen-delims`, `sub-delims`). -/
theorem encodeText_chars (s : String) : ∀ d ∈ (encodeText s).toList, isUnreserved d = true ∨ d = '%' := by
  intro d hd
  simp only [encodeText, String.toList_ofList] at hd
  rcases mem_encode hd with ⟨-, h, -⟩ | h | ⟨n, rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (isUnreserved_hexDigit n)

/-! ## What `encode` leaves alone (§2.3, §2.4)

> For consistency, URI producers and normalizers should use uppercase
> hexadecimal digits … (§2.1)
>
> URIs that differ in the replacement of an unreserved character with its
> corresponding percent-encoded US-ASCII octet are equivalent … they should
> not be created by URI producers (§2.3)

`decode_encode` holds of *every* `keep`, including the one that keeps
nothing: an encoder that percent-encodes every octet round-trips perfectly
and produces exactly the URIs §2.3 says not to create. What rules it out is
the converse direction, stated here: a character `keep` allows is written as
itself. With `isUnreserved_iff` it says `encodeText`'s encoder leaves every
unreserved character alone; with `isFragmentChar_iff`, that a fragment
character is never encoded. -/

/-- `encode` works byte by byte. -/
theorem encode_append (keep : Char → Bool) (x y : List UInt8) :
    encode keep (x ++ y) = encode keep x ++ encode keep y := by
  simp [encode, List.flatMap_append]

/-- **A character `keep` allows is written as itself**: ASCII, kept, not `%`. -/
theorem encode_kept {keep : Char → Bool} {cs : List Char}
    (h : ∀ c ∈ cs, c.toNat < 128 ∧ keep c = true ∧ c ≠ '%') :
    encode keep (cs.map fun c => c.toNat.toUInt8) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hlt, hk, hp⟩ := h c (by simp)
    have hb : (c.toNat.toUInt8).toNat = c.toNat := UInt8.toNat_ofNat_of_lt' (by change c.toNat < 256; omega)
    have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    simp only [List.map_cons]
    rw [show c.toNat.toUInt8 :: cs.map (fun c => c.toNat.toUInt8)
        = [c.toNat.toUInt8] ++ cs.map (fun c => c.toNat.toUInt8) from rfl,
      encode_append, ih (fun d hd => h d (by simp [hd]))]
    simp [encode, hb, hc, hlt, hk, hp]

/-- **§2.3: unreserved characters are not percent-encoded.** -/
theorem encode_unreserved {cs : List Char} (h : ∀ c ∈ cs, unreserved.Lang [c]) :
    encode isUnreserved (cs.map fun c => c.toNat.toUInt8) = cs :=
  encode_kept fun c hc => by
    have hu := (isUnreserved_iff c).mpr (h c hc)
    exact ⟨isUnreserved_ascii hu, hu, fun hp => by subst hp; exact absurd hu (by decide)⟩

/-! ## Text (§7.3)

> Note, however, that the "%00" percent-encoding (NUL) may require special
> handling and should be rejected if the application is not expecting to
> receive raw data within a component. (§7.3)

`decode` is the raw-data decoder: any octets. A caller that asks for *text*
is not expecting raw data, so `textOfOctets?` — the one conversion from
decoded octets to text — refuses octet 0, as well as octets that are not
UTF-8. -/

/-- Decoded octets as text: UTF-8, and never containing octet 0. -/
def textOfOctets? (bs : List UInt8) : Option String :=
  if (0 : UInt8) ∈ bs then none else String.fromUTF8? ⟨bs.toArray⟩

/-- A component decoded to text (§2.5: UTF-8), `%00` refused (§7.3). -/
def decodeText (s : String) : Option String := (decode s.toList).bind textOfOctets?

/-- **§7.3: octet 0 is never text.** -/
theorem textOfOctets?_nul {bs : List UInt8} (h : (0 : UInt8) ∈ bs) : textOfOctets? bs = none := by
  simp [textOfOctets?, h]

/-- **§7.3: a component whose decoding contains octet 0 has no text.** -/
theorem decodeText_nul {s : String} {bs : List UInt8} (hd : decode s.toList = some bs)
    (h : (0 : UInt8) ∈ bs) : decodeText s = none := by
  simp [decodeText, hd, textOfOctets?_nul h]

/-- Decoding is per triplet: well-formed parts decode to their octets side
by side. -/
theorem decode_append : ∀ (n : Nat) (p : List Char), p.length ≤ n → ∀ (q : List Char) {x y : List UInt8},
    decode p = some x → decode q = some y → decode (p ++ q) = some (x ++ y)
  | _, [], _, q, x, y, hx, hy => by simp [decode] at hx; subst hx; simpa using hy
  | 0, _ :: _, hn, _, _, _, _, _ => by simp at hn
  | n + 1, c :: rest, hn, q, x, y, hx, hy => by
    by_cases hc : c = '%'
    · subst hc
      match rest, hn, hx with
      | h :: l :: r, hn, hx =>
        simp only [decode, ite_true] at hx
        cases eh : hexVal h <;> cases el : hexVal l <;> cases er : decode r <;> simp [eh, el, er] at hx
        subst hx
        have := decode_append n r (by simp at hn; omega) q er hy
        simp [decode, eh, el, this]
      | [], _, hx => simp [decode] at hx
      | [_], _, hx => simp [decode] at hx
    · have hx' := hx
      unfold decode at hx'
      simp only [hc, ite_false] at hx'
      by_cases hlt : c.toNat < 128
      · simp only [hlt, ite_true] at hx'
        cases er : decode rest <;> simp [er] at hx'
        subst hx'
        have := decode_append n rest (by simp at hn; omega) q er hy
        rw [List.cons_append, decode_plain _ hc hlt, this]
        rfl
      · simp [hlt] at hx'

/-- **`%00` anywhere in a well-formed component: no text.** -/
theorem decodeText_pct00 (pre post : String) {a b : List UInt8} (ha : decode pre.toList = some a)
    (hb : decode post.toList = some b) : decodeText (pre ++ "%00" ++ post) = none := by
  have h00 : decode "%00".toList = some [0] := by decide +kernel
  have h1 := decode_append _ pre.toList (Nat.le_refl _) _ ha h00
  have h2 := decode_append _ (pre.toList ++ "%00".toList) (Nat.le_refl _) _ h1 hb
  refine decodeText_nul (bs := a ++ [0] ++ b) ?_ (by simp)
  rw [String.toList_append, String.toList_append]
  exact h2

/-! ## The fragment rule (§3.5), for whatever is carried in one

> fragment = *( pchar / "/" / "?" ) (§3.5)

A format that puts its own syntax in a fragment (RFC 6901 §6: a JSON Pointer
"encoding it into octets using UTF-8, while percent-encoding those characters
not allowed by the fragment rule") percent-encodes exactly the octets that
are not a fragment character. `isFragmentChar` is that set, as a test; it is
the `Grammar.fragment` rule's body minus `pct-encoded` (`isFragmentChar_lang`), and
what `encode isFragmentChar` writes is a fragment (`encode_fragment_lang`).
Added 2026-11-12 for formality-parse's `Parse.Rfc6901` (FP-c86c59zs). -/

/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`,
as a test. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' ||
    c == '+' || c == ',' || c == ';' || c == '='

-- The Bool lemmas are a fixed set, some unused on the real body, so that a
-- mutated body still evaluates (see `beq_off_ascii`).
set_option linter.unusedSimpArgs false in
theorem isSubDelim_ascii {c : Char} (h : isSubDelim c = true) : c.toNat < 128 :=
  Classical.byContradiction fun hn => by
    have hc : 128 ≤ c.toNat := by omega
    simp (disch := first | exact hc | decide) only [isSubDelim, beq_off_ascii,
      Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or] at h
    all_goals simp_all

/-- **`isSubDelim` is `sub-delims`** (§2.2). -/
theorem isSubDelim_iff (c : Char) : isSubDelim c = true ↔ subDelims.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isSubDelim_ascii) (by decide) c

/-- A character the `Grammar.fragment` rule admits as itself: `Grammar.pchar` (but for
`pct-encoded`), `/` or `?`. -/
def isFragmentChar (c : Char) : Bool :=
  isUnreserved c || isSubDelim c || c == ':' || c == '@' || c == '/' || c == '?'

/-- One character of a fragment: `pchar / "/" / "?"`. -/
def fragmentChar : Abnf := pchar ⫽ ch '/' ⫽ ch '?'

theorem fragmentChar_wf : fragmentChar.WF = true := by decide

/-- Every ASCII character `isFragmentChar` admits is matched by the rule, by
the kernel over all 128. -/
theorem isFragmentChar_accepts : ∀ n : Fin 128, isFragmentChar (Char.ofNat n.val) = true →
    fragmentChar.accepts [Char.ofNat n.val] = true := by decide

/-- **`isFragmentChar` is the fragment rule's character set** (on the ASCII
characters `encode` keeps). -/
theorem isFragmentChar_lang (n : Fin 128) (h : isFragmentChar (Char.ofNat n.val) = true) :
    fragmentChar.Lang [Char.ofNat n.val] :=
  (Abnf.accepts_iff fragmentChar_wf).mp (isFragmentChar_accepts n h)

-- The Bool lemmas are a fixed set, some unused on the real body, so that a
-- mutated body still evaluates (see `beq_off_ascii`).
set_option linter.unusedSimpArgs false in
theorem isFragmentChar_ascii {c : Char} (h : isFragmentChar c = true) : c.toNat < 128 :=
  Classical.byContradiction fun hn => by
    have hc : 128 ≤ c.toNat := by omega
    have hu : isUnreserved c = false := by
      cases e : isUnreserved c
      · rfl
      · exact absurd (isUnreserved_ascii e) hn
    have hs : isSubDelim c = false := by
      cases e : isSubDelim c
      · rfl
      · exact absurd (isSubDelim_ascii e) hn
    simp (disch := first | exact hc | decide) only [isFragmentChar, hu, hs, beq_off_ascii,
      Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or] at h
    all_goals simp_all

/-- **`isFragmentChar` is a one-character fragment** (§3.5) — both ways: what
it admits is a fragment (the direction `encode_fragment_lang` needs), and what
a fragment admits as one character it admits, so `encode isFragmentChar`
leaves every such character as itself (`encode_fragment_keeps`) — the
reading RFC 6901 §6 relies on. -/
theorem isFragmentChar_iff (c : Char) : isFragmentChar c = true ↔ Grammar.fragment.Lang [c] :=
  singleton_iff_of_ascii (by decide) (by decide) (fun _ => isFragmentChar_ascii) (by decide) c

/-- …equally, the rule `fragmentChar` it was written against. -/
theorem isFragmentChar_iff_fragmentChar (c : Char) : isFragmentChar c = true ↔ fragmentChar.Lang [c] :=
  singleton_iff_of_ascii fragmentChar_wf (by decide) (fun _ => isFragmentChar_ascii) (by decide) c

/-- `%` is not a fragment character, so `encode` never meets the case its
`≠ '%'` guard excludes. -/
theorem isFragmentChar_percent : isFragmentChar '%' = false := by decide

/-- **A fragment character is never encoded** (RFC 6901 §6 encodes only
*"those characters not allowed by the fragment rule"*). -/
theorem encode_fragment_keeps {cs : List Char} (h : ∀ c ∈ cs, Grammar.fragment.Lang [c]) :
    encode isFragmentChar (cs.map fun c => c.toNat.toUInt8) = cs :=
  encode_kept fun c hc => by
    have hf := (isFragmentChar_iff c).mpr (h c hc)
    exact ⟨isFragmentChar_ascii hf, hf, fun hp => by subst hp; exact absurd hf (by decide)⟩

/-- **What `encode isFragmentChar` writes is a fragment.** -/
theorem encode_fragment_lang (bytes : List UInt8) : Grammar.fragment.Lang (encode isFragmentChar bytes) := by
  induction bytes with
  | nil => exact lang_star_nil
  | cons b bs ih =>
    simp only [encode, List.flatMap_cons] at ih ⊢
    apply star_append _ ih
    split
    · rename_i h
      exact star_of (isFragmentChar_lang ⟨_, h.1⟩ h.2.1)
    · exact star_of (Or.inl (Or.inr (Or.inl (triplet_lang b))))

end Rfc3986.Percent
