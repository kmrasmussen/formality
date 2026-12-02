-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Normalize
public import Spec
public meta import Spec
import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# Normalise, then match — the path the dispatcher routes by

RFC 9110 §4.2.3: "Two HTTP URIs that are equivalent after normalization (using
any method) can be assumed to identify the same resource, and any HTTP
component MAY perform normalization. As a result, distinct resources SHOULD
NOT be identified by HTTP URIs that are equivalent after normalization (using
any method defined in Section 6.2 of [URI])."

The rule (2026-11-09): **normalise, then match.** Until then the dispatcher
compared the request path with each route's path as strings, so `/notes`,
`/n%6Ftes` and `/a/../notes` were three different resources to it — the first
a route, the other two a 404 — though they are one URI to everything that
normalises (a cache, a proxy, a browser's history).

`dispatchPath` is RFC 3986 §6.2.2 on the path, formality-rfc3986's
`Normalize.normPath`, in the RFC's order:

1. **case** (§6.2.2.1): a percent-encoding's hex digits upper case (`%2f` is
   `%2F`); the path's other characters are case-sensitive and left alone;
2. **percent-encoding** (§6.2.2.2): a triplet that encodes an *unreserved*
   character is that character (`%6F` is `o`, `%7E` is `~`) — and only those;
3. **dot segments** (§6.2.2.3): `.` and `..` removed (`remove_dot_segments`).

The authority is not the dispatcher's: the default port and the host's case
are `Ndugueo.Deployment`'s origin gate, which runs before dispatch, and
`classify` reads the method and this path only.

## The security edge: an encoded slash is not a separator

`%2F` encodes `/`, which is *reserved*, so step 2 leaves it a triplet (upper
cased): `/a%2Fb` is one segment, never the two of `/a/b`
(`dispatchPath_encoded_slash`). That is RFC 3986's own rule, and the one that
matters for routing: a normaliser that decoded every triplet ("just
percent-decode the path") would let `/files%2F..%2Fadmin` become segments and
then dot segments — the path-traversal and routing-confusion class. Stated
over every path: `pctNorm_count_slash` — percent normalisation never changes
the number of `/`, so no separator is ever created from an encoding; and
`dispatchPathSpec`, whose `counter` is exactly that decode-everything
normaliser, refuted.

## Dot segments are refused (2026-11-10)

Until 2026-11-10 dot segments were removed here, after decoding, as §6.2.2
orders it: `/public/%2E%2E/admin` dispatched as `/admin`. Ndugueo was
consistent with itself and inconsistent with any front proxy or CDN that
applies a path rule to the *raw* path, or normalises differently: the proxy
sees `/public/…`, Ndugueo serves `/admin`, and an access rule is bypassed —
the path-confusion class.

The rule: **a request path holding a dot segment, `.` or `..`,
written plainly or percent-encoded in either case, is answered `400` before
routing** (`Ndugueo.classify`, `Dispatch.nonNormalPath`). A conforming client
resolves dot segments before it sends a request (RFC 3986 §5.2.4, applied by
§5.2.2 to every reference it resolves), so this refuses no conforming client.
It is a Formality strengthening: RFC 9110 §4.2.3 lets a server normalise; we
refuse instead, which narrows what is served and never contradicts the RFC.

## Encoded unreserved characters are refused too (2026-11-10)

The dot-segment refusal left one disagreement inside a segment: the
dispatcher decoded an encoded unreserved character (§6.2.2.2), so `/%6Dcp`
was routed as `/mcp` while a proxy matching raw bytes saw `/%6Dcp`. The
decision, the same day: **a request path holding a percent-encoded
unreserved character (ALPHA, DIGIT, `-`, `.`, `_`, `~`) is answered `400`
too.** RFC 3986 §2.3: such octets "should not be created by URI producers".
Encodings of reserved and non-ASCII octets stay legal, and `%2F` stays inside
its segment.

**One predicate**, because the two refusals are one rule — *route only a
path that is already its own normal form*: formality-rfc3986's
`Normalize.normalUpToCase`, whose meaning is `normalUpToCase_iff` — §6.2.2
changes the path by nothing but the case of a hex digit. `pathNonNormal` is
its negation on the request path; the dispatcher and `serveStatic` refuse by
it.

What it buys, stated: `acceptPath_key` — the key an accepted path is routed by
is the raw path with its hex digits upper-cased, and nothing else
(`acceptPath_upToHexCase`: same characters, same positions, a hex digit at
most in the other case). A front matching raw bytes, folding only that case,
and the dispatcher agree on every routed path. `normalFormSpec`'s counter is
the dot-only refusal of the morning (`acceptPathDotsOnly`), refuted by
`/%6Dcp`. The one normalisation left is hex case in reserved and non-ASCII
encodings (`/a%2fb` is `/a%2Fb`), deliberately.
-/

namespace Ndugueo

open Rfc3986 Rfc3986.Normalize Rfc3986.Percent

/-- **The path the dispatcher matches**: RFC 3986 §6.2.2 on the request
path — hex case, unreserved characters decoded, dot segments removed. -/
def dispatchPath (raw : String) : String := String.ofList (normPath raw.toList)

/-- **RFC 9110 §4.2.3: equivalent paths are one path to the dispatcher.** -/
theorem dispatchPath_congr {p q : String} (h : normPath p.toList = normPath q.toList) :
    dispatchPath p = dispatchPath q := by
  simp only [dispatchPath, h]

/-- Normalising a normal path changes nothing (for a path whose every `%`
begins a triplet — every path `Std.Http` admits: it refuses an invalid
percent-encoding). -/
theorem dispatchPath_idem {p : String} (h : pctWF p.toList = true) :
    dispatchPath (dispatchPath p) = dispatchPath p := by
  simp only [dispatchPath, String.toList_ofList, normPath_idem h]

/-! ## No separator from an encoding -/

-- `pctNorm_count_slash` (percent normalisation never creates or removes a `/`)
-- and its two lemmas moved to formality-rfc3986 (`Rfc3986.Normalize`) on
-- 2026-11-10: they are facts about §6.2.2.2, and the dot-segment refusal below
-- needs them there (`Rfc3986.Normalize.pctNorm_splitOn`).

/-- An encoded slash stays encoded (upper cased): `/a%2fb` is the one segment
`a%2Fb`, never `/a/b`. -/
theorem dispatchPath_encoded_slash :
    dispatchPath "/a%2fb" = "/a%2Fb" ∧ dispatchPath "/a%2Fb" ≠ dispatchPath "/a/b" := by
  kernel_decide

/-- The other two steps, on examples: an encoded unreserved character is the
character, and dot segments are removed (after decoding, §6.2.2's order).
`dispatchPath` is the RFC's normal form and keeps doing both; since
2026-11-10 the dispatcher refuses such a path before it asks (`acceptPath`,
`classify_nonNormalPath`), so on what it routes only hex case remains
(`dispatchPath_of_accepted`). -/
theorem dispatchPath_examples :
    dispatchPath "/n%6Ftes" = "/notes" ∧ dispatchPath "/a/../notes" = "/notes" ∧
    dispatchPath "/public/%2E%2E/admin" = "/admin" ∧ dispatchPath "/%7euser" = "/~user" := by
  kernel_decide

/-! ## The property, with teeth -/

/-- Decode every percent-encoding, reserved or not — the plausible shortcut
("just percent-decode the path before matching"), and the one that turns
`%2F` into a separator. -/
def decodeAll (raw : String) : String :=
  match Percent.decode raw.toList with
  | some bs => String.ofList (bs.map fun b => Char.ofNat b.toNat)
  | none => raw

/-- What a dispatch key must do: identify equivalent paths (§4.2.3), and keep
an encoded slash inside its segment. -/
def RoutesByNormalPath (key : String → String) : Prop :=
  (∀ p q : String, normPath p.toList = normPath q.toList → key p = key q) ∧
  key "/a%2Fb" ≠ key "/a/b"

/-- **`dispatchPath` is a dispatch key; decoding everything is not.** The
counter is the shortcut a person takes on purpose — percent-decode, then
match — and it makes `/a%2Fb` the route `/a/b`. (The exact match the
dispatcher used before 2026-11-09 fails the first conjunct instead:
`exact_match_splits_equivalent`.) -/
def dispatchPathSpec : Formality.Spec (String → String) where
  prop := RoutesByNormalPath
  impl := dispatchPath
  satisfies := ⟨fun _ _ h => dispatchPath_congr h, dispatchPath_encoded_slash.2⟩
  counter := decodeAll
  rejects := fun h => h.2 (by kernel_decide)

/-- The dispatcher before 2026-11-09 matched the raw path: two equivalent
paths, two keys. -/
theorem exact_match_splits_equivalent : ¬ RoutesByNormalPath id := by
  intro h
  have := h.1 "/n%6Ftes" "/notes" (by kernel_decide)
  exact absurd this (by decide)

/-! ## Paths normalisation would change are refused -/

/-- **The request path holds a dot segment**: a raw segment that, percent-
normalised on its own, is `.` or `..` (`Rfc3986.Normalize.hasDotSegment_iff`).
One of the two causes of `pathNonNormal`; kept by name for the refusal of the
morning of 2026-11-10 (`acceptPathDotsOnly`), the counter below. -/
def pathHasDotSegment (raw : String) : Bool := hasDotSegment raw.toList

/-- **The request path is not its own normal form**: RFC 3986 §6.2.2 would
change it by more than the case of a hex digit — it holds a dot segment,
plain or encoded, or a percent-encoded unreserved character
(`Rfc3986.Normalize.normalUpToCase_iff`). The one definition the dispatcher
and the static-file server refuse by. -/
def pathNonNormal (raw : String) : Bool := !normalUpToCase raw.toList

theorem pathNonNormal_eq_false_iff {p : String} :
    pathNonNormal p = false ↔ normPath p.toList = pctCase p.toList := by
  simp only [pathNonNormal, Bool.not_eq_false', normalUpToCase_iff]

theorem pathNonNormal_of_dotSegment {p : String} (h : pathHasDotSegment p = true) :
    pathNonNormal p = true := by
  simp only [pathHasDotSegment] at h
  simp [pathNonNormal, normalUpToCase, h]

theorem pathNonNormal_of_encodedUnreserved {p : String} (h : hasEncodedUnreserved p.toList = true) :
    pathNonNormal p = true := by
  simp [pathNonNormal, normalUpToCase, h]

/-- **What the dispatcher routes by, or a refusal**: `none` for a path that is
not its own normal form (answered `400`), else its normal form — which is then
the raw path with its hex digits upper-cased (`acceptPath_key`). `classify`
factors through it (`classify_eq_nonNormalPath_iff`, `classify_congr`). -/
def acceptPath (raw : String) : Option String :=
  if pathNonNormal raw then none else some (dispatchPath raw)

theorem acceptPath_eq_none_iff {p : String} : acceptPath p = none ↔ pathNonNormal p = true := by
  unfold acceptPath; split <;> simp_all

theorem acceptPath_eq_some {p k : String} (h : acceptPath p = some k) :
    pathNonNormal p = false ∧ k = dispatchPath p := by
  unfold acceptPath at h; split at h
  · cases h
  · simp_all

/-- **Accepted exactly when already normal**: a path is routed (not refused)
iff RFC 3986 §6.2.2 changes it by nothing but hex case. So the refusal
refuses no path a conforming producer creates (§2.3: encoded unreserved
characters "should not be created by URI producers"; §5.2.4: dot segments
are resolved before a request is sent), and nothing else. -/
theorem acceptPath_isSome_iff {p : String} :
    (acceptPath p).isSome = true ↔ normPath p.toList = pctCase p.toList := by
  rw [← pathNonNormal_eq_false_iff]
  unfold acceptPath; split <;> simp_all

/-- **On an accepted path, normalisation is hex case alone**: nothing is
decoded and no segment is removed. -/
theorem dispatchPath_of_accepted {p : String} (h : pathNonNormal p = false) :
    dispatchPath p = String.ofList (pctCase p.toList) := by
  simp only [dispatchPath, pathNonNormal_eq_false_iff.mp h]

/-- **The routing key of an accepted path is the raw path, hex digits upper
cased** — and nothing else. -/
theorem acceptPath_key {p k : String} (h : acceptPath p = some k) :
    k = String.ofList (pctCase p.toList) := by
  obtain ⟨hn, rfl⟩ := acceptPath_eq_some h
  exact dispatchPath_of_accepted hn

/-- **The property that closes the proxy mismatch.** The routing key of an
accepted path and the raw path are the same characters at the same
positions, except that a hex digit may be the same digit in the other case
(and by `pctCase`'s definition only a triplet's digits are touched — a
triplet that, the path being accepted, encodes a reserved or non-ASCII
octet). Nothing is decoded, inserted, removed or moved: a front that matches
the raw request path byte for byte, folding only the case of percent-encoding
hex digits, sees the path the dispatcher routes. -/
theorem acceptPath_upToHexCase {p k : String} (h : acceptPath p = some k) :
    UpToHexCase k.toList p.toList := by
  rw [acceptPath_key h, String.toList_ofList]
  exact pctCase_upToHexCase p.toList.length p.toList (Nat.le_refl _)

/-- **A path written with upper-case hex digits is routed by itself**, byte
for byte. -/
theorem acceptPath_eq_self {p k : String} (h : acceptPath p = some k)
    (hc : pctCase p.toList = p.toList) : k = p := by
  rw [acceptPath_key h, hc, String.ofList_toList]

/-- The segments, as before: an accepted path's routing key has exactly the
raw path's segments, each percent-normalised (here: hex case) on its own. -/
theorem acceptPath_splitOn {p k : String} (h : acceptPath p = some k) :
    k.toList.splitOn '/' = (p.toList.splitOn '/').map (pctNorm false) := by
  obtain ⟨hd, rfl⟩ := acceptPath_eq_some h
  have hd' : hasDotSegment p.toList = false := by
    simp only [pathNonNormal, normalUpToCase, Bool.not_not, Bool.or_eq_false_iff] at hd
    exact hd.2
  simp only [dispatchPath, String.toList_ofList, normPath_splitOn hd']

/-! ### With teeth -/

/-- **The refusal of the morning of 2026-11-10**: dot segments only. An
encoded unreserved character was still decoded, so `/%6Dcp` routed as
`/mcp`. -/
def acceptPathDotsOnly (raw : String) : Option String :=
  if pathHasDotSegment raw then none else some (dispatchPath raw)

/-- What a front must do to agree with a proxy that matches raw bytes: route
an accepted path by the raw path up to hex case, and accept every path that
is already its own normal form up to hex case — so it refuses no conforming
producer's path. -/
def ProxyFaithful (front : String → Option String) : Prop :=
  (∀ p k, front p = some k → k = String.ofList (pctCase p.toList)) ∧
  (∀ p, normPath p.toList = pctCase p.toList → (front p).isSome = true)

/-- `/%6Dcp` holds no dot segment. -/
theorem mcp_encoded_no_dotSegment : pathHasDotSegment "/%6Dcp" = false := by
  kernel_decide

/-- `/%6Dcp` normalises to `/mcp`, which is not `/%6Dcp`: decoding an
unreserved character changes the routed bytes. -/
theorem mcp_encoded_decoded : dispatchPath "/%6Dcp" ≠ String.ofList (pctCase "/%6Dcp".toList) := by
  kernel_decide

/-- **Refusing what normalisation would change keeps the routed path the raw
path; refusing dot segments alone does not.** The counter is the earlier
rule — dot segments refused, an encoded unreserved character still decoded
— and `/%6Dcp` refutes it: no dot segment, so it is accepted and routed as
`/mcp`, while a proxy
matching raw bytes saw `/%6Dcp`. The second conjunct rules out the other
wrong answer, refusing everything (or anything a conforming producer
sends). -/
def normalFormSpec : Formality.Spec (String → Option String) where
  prop := ProxyFaithful
  impl := acceptPath
  satisfies := ⟨fun _ _ h => acceptPath_key h, fun _ h => acceptPath_isSome_iff.mpr h⟩
  counter := acceptPathDotsOnly
  rejects := fun h => mcp_encoded_decoded
    (h.1 "/%6Dcp" (dispatchPath "/%6Dcp") (by simp [acceptPathDotsOnly, mcp_encoded_no_dotSegment]))

/-- The dispatcher of 2026-11-09 (normalise, then match, refusing nothing)
fails the property on the same path. -/
theorem normalise_and_dispatch_not_faithful : ¬ ProxyFaithful (fun p => some (dispatchPath p)) :=
  fun h => mcp_encoded_decoded (h.1 "/%6Dcp" (dispatchPath "/%6Dcp") rfl)

/-- The spellings, kernel-checked: dot segments and encoded unreserved
characters are refused; reserved and non-ASCII encodings, in either hex case,
an encoded slash, a double encoding and a dot inside a segment are not. -/
theorem pathNonNormal_examples :
    pathNonNormal "/public/%2E%2E/admin" = true ∧ pathNonNormal "/a/../b" = true ∧
    pathNonNormal "/%6Dcp" = true ∧ pathNonNormal "/%7E" = true ∧ pathNonNormal "/%7euser" = true ∧
    pathNonNormal "/a/.b/c" = false ∧ pathNonNormal "/a%2Fb" = false ∧ pathNonNormal "/a%2fb" = false ∧
    pathNonNormal "/%C3%A9" = false ∧ pathNonNormal "/a/%252E%252E/b" = false ∧
    pathNonNormal "/.well-known/x" = false := by
  kernel_decide

end Ndugueo
