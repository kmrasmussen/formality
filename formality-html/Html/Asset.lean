-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Url
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-
# `Html.Asset` — a stylesheet or a script the site serves itself

`Html.Document` inlines one fixed stylesheet, admitted by its SHA-256 under
`style-src 'sha256-…'`. That is right for the authorization pages (no route
to serve, nothing to fetch) and wrong for a site with its own look: a Worker
module cannot compute SHA-256 (`formality-crypto`'s `standard.sha256` is a
noncomputable specification and `Crypto.sha256` is OpenSSL), so a site had to
write the digest down by hand, and could not bring its own stylesheet at all.

An `Asset` is the other answer: bytes that are a Lean value, served by the app
itself at a path computed from the value, and linked from the
page by the same value (`Html.SiteDocument`). The policy is then `style-src
'self'` / `script-src 'self'` — no hash, so no SHA-256 anywhere.

## The URL: a fixed path, and the content's fingerprint in the query

`/assets/<name>.css?v=<fingerprint>`. The fingerprint is FNV-1a (64 bit) of
the content's UTF-8 bytes, as 16 hex digits.

**Why a fingerprint at all.** An asset changes only with a deploy, so it should
be cached for as long as a cache likes (`Cache-Control: max-age=31536000,
immutable`, RFC 8246) — but a fixed URL cached that way pins every returning
reader to the stylesheet of the day they first came, for a year. The standard
answer (Rails' asset pipeline, webpack's `[contenthash]`) is a URL that names
the bytes: a new stylesheet is a new URL. The site layer sends `immutable`
only to a request whose `v` IS the fingerprint of the bytes it sends, so an
immutable URL denotes one content.

**Why in the query, not the path.** A route's path is compared by the kernel
wherever an app is written (`App.routesDistinct`, `mkLink`: `decide +kernel`).
A path holding the fingerprint would make the kernel hash the stylesheet —
`formality-html/Html/Document.lean` measured the kernel's `String.toList`
exceeding its recursion depth at ~1700 characters. In the query, the route's
path is `/assets/<name>.css`, a few characters, and the fingerprint is computed
only at run time (once per asset: `Asset.fingerprint` is a cached thunk).

**The link and the route are one path, by a theorem.** The page links
`Url.path relPath` (percent-encoded, like every path); the route is registered
at `servedAt = "/" ++ relPath`, written without the encoder so that the kernel
can compute it (in a `module`, it cannot unfold the encoder: core does not
expose `List.utf8Encode`). `Asset.href_toString` proves they agree for every
asset: a name is unreserved ASCII, which RFC 3986 §2.3's encoder leaves alone.

**Why FNV-1a and not SHA-256.** It is not a security property. Nothing trusts
the fingerprint: an attacker who could choose a colliding stylesheet could
deploy the app. It needs only to change when the content changes, which a
64-bit hash does except with probability ~2⁻⁶⁴ per deploy. FNV-1a is ten lines
of pure Lean, total, computable in a Worker and checked against the published
test vectors (`Html.Test.Site`); SHA-256 is unavailable there, which is the
gap this module exists to avoid. Lean's own `String.hash` is `opaque` (an
`@[extern]` with no Lean definition): nothing can be proved about it, and its
values are not specified across versions. CLAUDE.md's "never reimplement" rule
is about primitives a reputable library provides: no Lean library provides a
specified non-cryptographic hash.

TheoDD-comment-required: not provable — "a different stylesheet gets a
  different fingerprint" is false for some pair (64 bits), and the probability
  statement is outside the logic. What is stated instead is the half that is
  about our code: an immutable response's URL names the fingerprint of the
  bytes in it.
-/

namespace Html

/-! ## FNV-1a, 64 bit -/

/-- The FNV-1a 64-bit offset basis (Fowler–Noll–Vo, IETF draft
`draft-eastlake-fnv`, §2). -/
def fnvOffset64 : UInt64 := 0xcbf29ce484222325

/-- The FNV 64-bit prime, 2⁴⁰ + 2⁸ + 0xb3. -/
def fnvPrime64 : UInt64 := 0x100000001b3

/-- **FNV-1a, 64 bit**: for each byte, xor it in, then multiply by the prime
(mod 2⁶⁴). Total, and pure. -/
def fnv1a64 (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * fnvPrime64) fnvOffset64

/-- A 64-bit value as exactly 16 hex digits (upper case, RFC 3986's
`Rfc3986.Percent.hexDigit`), most significant first. -/
def hex64 (x : UInt64) : String :=
  String.ofList ((List.range 16).reverse.map fun i => Rfc3986.Percent.hexDigit ((x.toNat >>> (4 * i)) % 16))

/-! ## Names and kinds -/

/-- The characters an asset's name may contain: lower-case letters, digits and
`-`. All are RFC 3986 `unreserved`, so `Url.path` percent-encodes none of them
and the path a browser requests is the path the route is registered at. -/
def isAssetNameChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-'

/-- **An asset's name**: non-empty, in `isAssetNameChar`'s alphabet. -/
structure AssetName where
  name : String
  valid : (name.toList.all isAssetNameChar && !name.isEmpty) = true

/-- A name from a literal, checked by the kernel where it is written. -/
abbrev AssetName.ofLit (s : String)
    (h : (s.toList.all isAssetNameChar && !s.isEmpty) = true := by kernel_decide) : AssetName :=
  ⟨s, h⟩

/-- What an asset is to a page: how the page links it, the extension of its
path, and the media type and the CSP directive that admit it. -/
inductive AssetKind where
  /-- `<link rel="stylesheet">`, `.css`, `text/css`, `style-src`. -/
  | stylesheet
  /-- `<script src>`, `.js`, `text/javascript`, `script-src`. -/
  | script
  deriving DecidableEq, Repr

/-- The extension the path ends in. -/
def AssetKind.extension : AssetKind → String
  | .stylesheet => ".css"
  | .script => ".js"

/-- The query parameter the fingerprint travels in. Spelled once: the page's
link and the route's own query field are pinned to it. -/
def Asset.versionParam : String := "v"

/-- The fingerprint of a content, as it appears in the URL. -/
def fingerprintOf (content : String) : String := hex64 (fnv1a64 content.toUTF8)

/-- A thunk made from `f` yields `f ()` (restated here because this package
does not depend on the web framework, whose core states it). -/
theorem thunk_get_mk' {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-! ## Percent-encoding leaves an asset's path alone

A page links an asset through `Url.path` — percent-encoded, like every path —
and the route is registered at `servedAt`, which the kernel must be able to
compute (`App.routesDistinct`, `mkLink`: `decide +kernel`), so it is written
without the encoder. That the two are the same string is `Asset.href_toString`,
proved for every asset from the lemmas below: an asset's path is two segments
of unreserved ASCII, which RFC 3986 §2.3's encoder leaves alone.

`ByteArray.toList_eq` and `encodeText_ascii` are not about pages. They belong
lower — the first in Lean core (`ByteArray.toList` has no lemma relating it to
`data.toList` in v4.35.0), the second in formality-rfc3986 beside
`encodeText`. Each is stated here because the move would take it out of this
package's footprint, and neither package is the one this file is about. -/


theorem ByteArray.toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    rw [ih]
    have hs : b.size = b.data.toList.length := by rw [Array.length_toList]; rfl
    have hi : i < b.data.toList.length := hs ▸ h
    have hg : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      rw [getElem!_pos b.data i (by rw [← Array.length_toList]; exact hi)]
      exact (Array.getElem_toList (h := hi)).symm
    rw [List.drop_eq_getElem_cons hi, hg, List.reverse_cons, List.append_assoc]
    rfl
  | case2 i r h =>
    have hs : b.size = b.data.toList.length := by rw [Array.length_toList]; rfl
    have : b.data.toList.length ≤ i := by omega
    rw [List.drop_eq_nil_of_le this, List.append_nil]

theorem ByteArray.toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, ByteArray.toList_loop]; rfl

/-- An ASCII character's UTF-8 encoding is its code. -/
theorem utf8EncodeChar_ascii (c : Char) (h : c.toNat < 128) :
    String.utf8EncodeChar c = [c.val.toUInt8] := by
  apply String.utf8EncodeChar_eq_singleton
  rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
  exact Nat.le_of_lt_succ h

theorem toUInt8_toNat_ascii (c : Char) (h : c.toNat < 128) : c.val.toUInt8.toNat = c.toNat := by
  rw [UInt32.toNat_toUInt8]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem toUTF8_toList_ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.toUTF8.toList = s.toList.map (fun c => c.val.toUInt8) := by
  rw [ByteArray.toList_eq, String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode,
    List.toList_data_toByteArray]
  generalize s.toList = cs at h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, utf8EncodeChar_ascii c (h c (List.mem_cons_self ..)),
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    rfl

theorem encode_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) :
    Rfc3986.Percent.encode Rfc3986.Percent.isUnreserved (cs.map fun c => c.val.toUInt8) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have hb := toUInt8_toNat_ascii c hc.1
    have hp : c ≠ '%' := by rintro rfl; simp [Rfc3986.Percent.isUnreserved] at hc
    have ih' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    unfold Rfc3986.Percent.encode at ih' ⊢
    rw [List.map_cons, List.flatMap_cons, ih', hb, Char.ofNat_toNat]
    split
    · rfl
    · rename_i hn; exact absurd (And.intro hc.1 (And.intro hc.2 hp)) hn

theorem encodeText_ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) :
    Rfc3986.Percent.encodeText s = s := by
  unfold Rfc3986.Percent.encodeText
  rw [toUTF8_toList_ascii s (fun c hc => (h c hc).1), encode_ascii _ h, String.ofList_toList]


theorem isAssetNameChar_ok (c : Char) (h : isAssetNameChar c = true) :
    (c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) ∧ c ≠ '/' := by
  simp only [isAssetNameChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases h with (⟨_, h2⟩ | ⟨_, h2⟩) | rfl
    · have h3 : c.val.toNat ≤ 122 := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)
      show c.val.toNat < 128; omega
    · have h3 : c.val.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)
      show c.val.toNat < 128; omega
    · decide
  · simp only [Rfc3986.Percent.isUnreserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases h with (h | h) | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
  · rintro rfl
    rcases h with (⟨h1, _⟩ | ⟨h1, h2⟩) | h
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h (by decide)

theorem pathSegments_two (d r : String) (hd : '/' ∉ d.toList) (hr : '/' ∉ r.toList) :
    pathSegments (d ++ "/" ++ r) = [d, r] := by
  unfold pathSegments
  have e : (d ++ "/" ++ r).toList = ['/'].intercalate [d.toList, r.toList] := by
    simp [List.intercalate]
  rw [e, List.splitOn_intercalate '/' (by simp [hd, hr]) (by simp)]
  simp

theorem percentEncodePath_plain (d r : String)
    (hd : ∀ c ∈ d.toList, (c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) ∧ c ≠ '/')
    (hr : ∀ c ∈ r.toList, (c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) ∧ c ≠ '/')
    (hdn : d ≠ "") (hrn : r ≠ "") :
    percentEncodePath (d ++ "/" ++ r) = d ++ "/" ++ r := by
  unfold percentEncodePath
  rw [pathSegments_two d r (fun h => (hd '/' h).2 rfl) (fun h => (hr '/' h).2 rfl)]
  have ed : percentEncode d = d := encodeText_ascii d (fun c hc => (hd c hc).1)
  have er : percentEncode r = r := encodeText_ascii r (fun c hc => (hr c hc).1)
  simp [ed, er, hdn, hrn, joinSlash]

/-- **A stylesheet or script whose bytes are a Lean value.** -/
structure Asset where
  kind : AssetKind
  name : AssetName
  /-- The bytes served, as text (UTF-8). -/
  content : String
  /-- The content's fingerprint, computed at most once per asset value (a
  thunk), and by its type exactly `fingerprintOf content`. The default's proof is `thunk_get_mk'`, never `rfl`: `rfl` at the
  field would make the elaborator evaluate the hash by `whnf`. -/
  fingerprintCache : { t : Thunk String // t.get = fingerprintOf content } :=
    ⟨Thunk.mk fun _ => fingerprintOf content, thunk_get_mk' _⟩

/-- A stylesheet asset. -/
def Asset.stylesheet (name : AssetName) (content : String) : Asset :=
  { kind := .stylesheet, name, content }

/-- A script asset. -/
def Asset.script (name : AssetName) (content : String) : Asset :=
  { kind := .script, name, content }

/-- The asset's fingerprint. -/
def Asset.fingerprint (a : Asset) : String := a.fingerprintCache.val.get

theorem Asset.fingerprint_eq (a : Asset) : a.fingerprint = fingerprintOf a.content :=
  a.fingerprintCache.property

/-- The path below the root, without its leading `/`: `assets/<name><ext>`. -/
def Asset.relPath (a : Asset) : String := "assets" ++ "/" ++ (a.name.name ++ a.kind.extension)

/-- **Where the asset is served**: the path a route is registered at. Written
without the percent-encoder, so the kernel computes it where an app is checked
(`App.routesDistinct`); `Asset.href_toString` proves it is the path the page
links. -/
def Asset.servedAt (a : Asset) : String := "/" ++ a.relPath

/-- **What the page links**: the path, and the fingerprint as `v`. -/
def Asset.href (a : Asset) : Url := .path a.relPath [(Asset.versionParam, a.fingerprint)]

private theorem extension_ok (k : AssetKind) :
    ∀ c ∈ k.extension.toList, (c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) ∧ c ≠ '/' := by
  have h : ∀ e : String, e.toList.all (fun c => decide (c.toNat < 128) && Rfc3986.Percent.isUnreserved c &&
      c != '/') = true →
      ∀ c ∈ e.toList, (c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) ∧ c ≠ '/' := by
    intro e he c hc
    have := List.all_eq_true.mp he c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    exact ⟨⟨this.1.1, this.1.2⟩, this.2⟩
  cases k
  · exact h _ (by kernel_decide)
  · exact h _ (by kernel_decide)

/-- **The page's link is the served path, with the version.** For every asset:
the percent-encoder leaves `relPath` alone (two segments of unreserved ASCII),
so a browser following the link requests exactly `servedAt`. -/
theorem Asset.href_toString (a : Asset) :
    a.href.toString = withQuery a.servedAt [(Asset.versionParam, a.fingerprint)] := by
  have hn : ∀ c ∈ (a.name.name ++ a.kind.extension).toList,
      (c.toNat < 128 ∧ Rfc3986.Percent.isUnreserved c = true) ∧ c ≠ '/' := by
    intro c hc
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · have hv := a.name.valid
      simp only [Bool.and_eq_true] at hv
      exact isAssetNameChar_ok c (List.all_eq_true.mp hv.1 c hc)
    · exact extension_ok a.kind c hc
  have hne : a.name.name ++ a.kind.extension ≠ "" := by
    intro h
    have := congrArg String.length h
    cases hk : a.kind <;> simp [AssetKind.extension, hk] at this
  have hp : percentEncodePath a.relPath = a.relPath :=
    percentEncodePath_plain "assets" _ (fun c hc => by
      have := List.all_eq_true.mp (show "assets".toList.all (fun c => decide (c.toNat < 128) &&
        Rfc3986.Percent.isUnreserved c && c != '/') = true by kernel_decide) c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
      exact ⟨⟨this.1.1, this.1.2⟩, this.2⟩) hn (by kernel_decide) hne
  simp only [Asset.href, Url.toString, Asset.servedAt, hp]

#print axioms Asset.href_toString
#print axioms encodeText_ascii
#print axioms ByteArray.toList_eq

end Html
