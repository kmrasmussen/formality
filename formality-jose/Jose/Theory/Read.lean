-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import KernelDecide
public import Crypto.Es256Key
public import Jose.Rfc.Rfc7519
public import Crypto.P256
public import Jose.Json
public import Parse.Distinct
public import Rfc4648.Encoding
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Jose.Json
import all Jose.Rfc.Rfc7519

public section

/-!
# `Jose.Theory.Read` — what the relying party's reader accepts

The first part of `Jose.Theory` — the JSON reader's duplicate rule, what
`parseJwt` accepts, and the compact serialization's three segments — split
out on 2026-11-14, every name unchanged and still in namespace
`Jose.Theory`, because the producer (`Jose.Rfc.Rfc7515.Sign`) proves its
read-back with these and must not import the rest: `Jose.Theory` imports the
native verifier and OpenSSL's HMAC (its HS256 counter), which a Worker's
module cannot link. `Jose.Theory` imports this module.
-/

/-! ## What is exposed here, and why

The P-256 witness `witnessEcX`, `witnessEcY`, `witnessEcKey`: a fixed test
point, whose value is its meaning — other proofs (this package's and its
dependents') decide facts of its octets. -/

namespace Jose.Theory

open Jose

/-! ## The JSON reader's duplicate rule -/

/-- **The first occurrence wins.** `JsonValue.lookup`'s docstring promised this
theorem by name for a long time before it existed; here it is. (Which one wins
never decides a security question — `Oidc.hasDuplicateSecurityClaim` rejects a
duplicated security claim outright — but a stated rule should be a proved one.) -/
theorem lookup_first_wins (k : String) (v : JsonValue) (rest : List (String × JsonValue)) :
    (JsonValue.obj ((k, v) :: rest)).lookup k = some v := by
  simp [JsonValue.lookup, JsonValue.lookup.go]

/-! ### Distinct names: the JOSE rule, and why it closes the differential

RFC 7515 §4 / §10.12, RFC 7517 §4 / §5 and RFC 7519 §4 each say: "MUST either
reject … with duplicate … names or use a JSON parser that returns only the
lexically last duplicate member name". The readers take the first branch;
these theorems say that the first branch is the second one's equal on every
object they accept — so a first-wins `lookup` there is no differential. -/

/-- `duplicateName?` decides distinctness: `none` exactly when no name repeats. -/
theorem firstRepeated_eq_none_iff (ns : List String) :
    Parse.firstRepeated ns = none ↔ ns.Nodup :=
  Parse.firstRepeated_eq_none_iff ns

theorem duplicateName?_eq_none_iff (v : JsonValue) : v.duplicateName? = none ↔ v.names.Nodup := by
  rw [Rfc8259.JsonValue.duplicateName?_eq]; exact firstRepeated_eq_none_iff v.names

private theorem lookupLast_go_absent (key : String) :
    ∀ fs : List (String × JsonValue), key ∉ fs.map (·.1) → JsonValue.lookupLast.go key fs = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [JsonValue.lookupLast.go, lookupLast_go_absent key rest h.2]
    have : (k == key) = false := by simp; exact fun e => h.1 e.symm
    simp [this]

private theorem lookup_go_eq_lookupLast_go (key : String) :
    ∀ fs : List (String × JsonValue), (fs.map (·.1)).Nodup →
      JsonValue.lookup.go key fs = JsonValue.lookupLast.go key fs
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [JsonValue.lookup.go, JsonValue.lookupLast.go]
    by_cases hk : k = key
    · subst hk
      rw [lookupLast_go_absent k rest h.1]
      simp
    · rw [lookup_go_eq_lookupLast_go key rest h.2]
      have : (k == key) = false := by simpa [beq_iff_eq] using hk
      cases JsonValue.lookupLast.go key rest <;> simp [this]

/-- **On distinct names, first-wins is last-wins.** The value `lookup` returns
from an object whose names do not repeat is the one ECMAScript 5.1 §15.12's
reading returns — so no peer reading the same object by the RFCs' second branch
can see another value. -/
theorem lookup_eq_lookupLast {v : JsonValue} (h : v.names.Nodup) (key : String) :
    v.lookup key = v.lookupLast key := by
  cases v with
  | obj fs => exact lookup_go_eq_lookupLast_go key fs (by simpa using h)
  | _ => rfl

/-- **What `readKid` read** (RFC 7515 §4.1.4): absent, or a string — the
`option` it answers is the value the header's `kid` member denotes. -/
theorem readKid_ok {v : JsonValue} {kid : Option String} (h : readKid v = .ok kid) :
    kid = (v.lookup "kid" >>= JsonValue.asString?) := by
  unfold readKid at h
  cases hk : v.lookup "kid" with
  | none =>
    simp only [hk, pure, Except.pure, Except.ok.injEq] at h
    cases h
    simp
  | some k =>
    cases k with
    | str s =>
      simp only [hk, JsonValue.asString?, pure, Except.pure, Except.ok.injEq] at h
      cases h
      simp
    | null => simp [hk, JsonValue.asString?] at h
    | bool b => simp [hk, JsonValue.asString?] at h
    | num n => simp [hk, JsonValue.asString?] at h
    | arr xs => simp [hk, JsonValue.asString?] at h
    | obj fs => simp [hk, JsonValue.asString?] at h

/-- **RFC 7515 §4.1.4: a `kid` that is present is a string.** A `kid` that is
`null`, a number, an array or an object makes the header malformed, and the
reader refuses it (`JwtParseError.kidNotString`) rather than reading it as "no
kid" — which, before 2026-11-19, dropped the malformation and tried every key
of the set. -/
theorem readKid_ok_str {v : JsonValue} {kid : Option String} (h : readKid v = .ok kid)
    {k : JsonValue} (hk : v.lookup "kid" = some k) : ∃ s, k = .str s := by
  unfold readKid at h
  rw [hk] at h
  cases k with
  | str s => exact ⟨s, rfl⟩
  | null => simp [JsonValue.asString?, throw, throwThe, MonadExceptOf.throw] at h
  | bool b => simp [JsonValue.asString?, throw, throwThe, MonadExceptOf.throw] at h
  | num n => simp [JsonValue.asString?, throw, throwThe, MonadExceptOf.throw] at h
  | arr xs => simp [JsonValue.asString?, throw, throwThe, MonadExceptOf.throw] at h
  | obj fs => simp [JsonValue.asString?, throw, throwThe, MonadExceptOf.throw] at h

/-- What `readHeader` accepted: **every object in it names each member once**
(`DeepDistinct`, not merely its own members since 2026-11-19), no `crit`,
`alg` a string — and the header is read off that very object. -/
theorem readHeader_ok {v : JsonValue} {h : JoseHeader} (hr : readHeader v = .ok h) :
    v.DeepDistinct ∧ "crit" ∉ v.names ∧ h.raw = v
      ∧ v.lookup "alg" = some (.str h.alg)
      ∧ h.kid = (v.lookup "kid" >>= JsonValue.asString?)
      ∧ h.typ = (v.lookup "typ" >>= JsonValue.asString?) := by
  unfold readHeader at hr
  by_cases hd : v.DeepDistinct
  · simp only [dite_eq_left hd, bind, Except.bind, pure, Except.pure] at hr
    cases ha : v.lookup "alg" with
    | none => simp [ha, Option.bind] at hr
    | some av =>
      cases av with
      | str a =>
        simp only [ha, Option.bind_some, JsonValue.asString?] at hr
        by_cases hc : "crit" ∈ v.names
        · simp [hc] at hr
        · simp only [hc, List.contains_eq_mem, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hr
          cases hk : readKid v with
          | error e => simp [hk] at hr
          | ok kid =>
            simp only [hk, Except.ok.injEq] at hr
            cases hr
            refine ⟨hd, hc, rfl, ?_, ?_, rfl⟩
            -- the header's algorithm is the one read, by projection
            · simp
            · exact readKid_ok hk
      | _ => simp [ha] at hr
  · simp only [dite_eq_right hd] at hr
    exact absurd hr (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])

/-- **A header `readHeader` accepts has a string `kid`.** -/
theorem readHeader_ok_kid_string {v : JsonValue} {h : JoseHeader} (hr : readHeader v = .ok h)
    {k : JsonValue} (hk : v.lookup "kid" = some k) : ∃ s, k = .str s := by
  unfold readHeader at hr
  by_cases hd : v.DeepDistinct
  · simp only [dite_eq_left hd, bind, Except.bind, pure, Except.pure] at hr
    cases ha : v.lookup "alg" with
    | none => simp [ha, Option.bind] at hr
    | some av =>
      cases av with
      | str a =>
        simp only [ha, Option.bind_some, JsonValue.asString?] at hr
        by_cases hc : "crit" ∈ v.names
        · simp [hc] at hr
        · simp only [hc, List.contains_eq_mem, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hr
          cases hk' : readKid v with
          | error e => simp [hk'] at hr
          | ok kid => exact readKid_ok_str hk' hk
      | _ => simp [ha] at hr
  · simp only [dite_eq_right hd] at hr
    exact absurd hr (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])

/-- What `readClaims` accepted: the object itself, **every object in it naming
each member once** (`DeepDistinct`, the rule RFC 7519 §4 states for the claims
set itself and I-JSON for every object inside it). -/
theorem readClaims_ok {v c : JsonValue} (hr : readClaims v = .ok c) : c = v ∧ v.DeepDistinct := by
  unfold readClaims at hr
  by_cases hd : v.DeepDistinct
  · simp only [dite_eq_left hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
    exact ⟨hr.symm, hd⟩
  · simp only [dite_eq_right hd, bind, Except.bind] at hr
    simp [throw, throwThe, MonadExceptOf.throw] at hr

/-- `parseJwt` is `parseSegments`, then the two JOSE readers. -/
theorem parseJwt_ok {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt) :
    ∃ hv pv, parseSegments t = .ok (hv, pv, jwt.signingInput, jwt.signature)
      ∧ readHeader hv = .ok jwt.header ∧ readClaims pv = .ok jwt.payloadJson := by
  unfold parseJwt at h
  cases hs : parseSegments t with
  | error e => simp [hs, bind, Except.bind] at h
  | ok seg =>
    obtain ⟨hv, pv, si, sg⟩ := seg
    simp only [hs, bind, Except.bind] at h
    cases hh : readHeader hv with
    | error e => simp [hh] at h
    | ok hd =>
      cases hc : readClaims pv with
      | error e => simp [hh, hc] at h
      | ok c =>
        simp only [hh, hc, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨hv, pv, rfl, hh, hc⟩

/-! ### The compact serialization's segments (RFC 7515 §7.1)

What a reader splits a token into, and what `parseSegments` then makes of
the three pieces. Stated for the producer's read-back
(`Jose.Rfc.Rfc7515.Sign`): a token written as three dot-free segments is read
as exactly those segments, so the relying party verifies over the producer's
signing input and signature. -/

/-- **Three dot-free strings joined by `.` split back into exactly those
three** — core's `String.toList_split_intercalate`, at the reader. -/
theorem compactSegments_three {h p s : String} (hh : '.' ∉ h.toList) (hp : '.' ∉ p.toList)
    (hs : '.' ∉ s.toList) : compactSegments (h ++ "." ++ p ++ "." ++ s) = [h, p, s] := by
  have := String.toList_split_intercalate (c := '.') (l := [h, p, s]) (by simp_all)
  simp only [List.cons_ne_nil, ↓reduceIte] at this
  have e : String.intercalate (String.singleton '.') [h, p, s] = h ++ "." ++ p ++ "." ++ s := by
    have : String.singleton '.' = "." := rfl
    simp [this, String.append_assoc]
  rw [e] at this
  exact this

/-- **What `parseSegments` reads from a token of three segments**: the signing
input is the first two joined by `.`, the signature is what the third
decodes to, and the claims set is what the second decodes to, read as UTF-8
and then as JSON. -/
theorem parseSegments_three {t h p s : String} (ht : compactSegments t = [h, p, s])
    {hv pv : JsonValue} {si sg : ByteArray} (hok : parseSegments t = .ok (hv, pv, si, sg)) :
    si = (h ++ "." ++ p).toUTF8 ∧ Rfc4648.decode .base64urlUnpadded s = some sg ∧
      ∃ pb pStr, Rfc4648.decode .base64urlUnpadded p = some pb ∧ String.fromUTF8? pb = some pStr ∧
        Json.parse pStr = some pv := by
  unfold parseSegments at hok
  rw [ht] at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  repeat' (split at hok)
  all_goals first
    | (cases hok; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at hok
       obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
       exact ⟨rfl, by assumption, _, _, by assumption, by assumption, by assumption⟩)

/-- **`parseSegments`, forwards**: a token of three nonempty segments that
decode, as UTF-8, to two JSON objects and signature octets is read as exactly
those — the converse of `parseSegments_three`, for the producer's read-back
(`Jose.Jws.headerReadsBack`). -/
theorem parseSegments_of {t h p s : String} (ht : compactSegments t = [h, p, s])
    (hh : h.isEmpty = false) (hp : p.isEmpty = false) (hs : s.isEmpty = false)
    {hb pb sb : ByteArray} (dh : Rfc4648.decode .base64urlUnpadded h = some hb)
    (dp : Rfc4648.decode .base64urlUnpadded p = some pb)
    (ds : Rfc4648.decode .base64urlUnpadded s = some sb)
    {hStr pStr : String} (uh : String.fromUTF8? hb = some hStr) (up : String.fromUTF8? pb = some pStr)
    {hf pf : List (String × JsonValue)} (jh : Json.parse hStr = some (.obj hf))
    (jp : Json.parse pStr = some (.obj pf)) :
    parseSegments t = .ok (.obj hf, .obj pf, (h ++ "." ++ p).toUTF8, sb) := by
  unfold parseSegments
  rw [ht]
  simp [hh, hp, hs, dh, dp, ds, uh, up, jh, jp, bind, Except.bind, pure, Except.pure]

/-- **RFC 7515 §4 / §10.12, at every depth (since 2026-11-19): every object in
a header `parseJwt` accepts names each Header Parameter once.** -/
theorem parseJwt_header_deep_distinct {t : String} {jwt : UnverifiedJwt}
    (h : parseJwt t = .ok jwt) : jwt.header.raw.DeepDistinct := by
  obtain ⟨hv, -, -, hh, -⟩ := parseJwt_ok h
  obtain ⟨hd, -, hr, -⟩ := readHeader_ok hh
  rw [hr]; exact hd

/-- **RFC 7519 §4, at every depth: every object in a claims set `parseJwt`
accepts names each claim once** — every claim, not only the ones a validator
reads, and not only at the top level (I-JSON, the declared strengthening). -/
theorem parseJwt_claims_deep_distinct {t : String} {jwt : UnverifiedJwt}
    (h : parseJwt t = .ok jwt) : jwt.payloadJson.DeepDistinct := by
  obtain ⟨-, pv, -, -, hc⟩ := parseJwt_ok h
  obtain ⟨he, hd⟩ := readClaims_ok hc
  rw [he]; exact hd

/-- **RFC 7515 §4 / §10.12: every header `parseJwt` accepts names each Header
Parameter once.** The RFC's own level, as a corollary of the deep rule. -/
theorem parseJwt_header_distinct {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt) :
    jwt.header.raw.names.Nodup :=
  (parseJwt_header_deep_distinct h).names_nodup

/-- **RFC 7519 §4: every claims set `parseJwt` accepts names each claim once** —
every claim, not only the ones a validator reads. -/
theorem parseJwt_claims_distinct {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt) :
    jwt.payloadJson.names.Nodup :=
  (parseJwt_claims_deep_distinct h).names_nodup

/-- **RFC 7515 §4.1.4: the `kid` of every header `parseJwt` accepts is a
string** — the reader refuses a header whose `kid` is `null`, a number, an
array or an object instead of reading it as "no kid" (`readHeader_ok_kid_string`,
lifted through `parseJwt`). -/
theorem parseJwt_kid_string {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt)
    {k : JsonValue} (hk : jwt.header.raw.lookup "kid" = some k) : ∃ s, k = .str s := by
  obtain ⟨hv, -, -, hh, -⟩ := parseJwt_ok h
  have hrw : jwt.header.raw = hv := (readHeader_ok hh).2.2.1
  rw [hrw] at hk
  exact readHeader_ok_kid_string hh hk

/-- **The differential closed, for the header**: whatever parameter is looked
up in an accepted header, first-wins and ECMAScript's lexically-last reading
give the same value. -/
theorem parseJwt_header_lexically_last {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt)
    (key : String) : jwt.header.raw.lookup key = jwt.header.raw.lookupLast key :=
  lookup_eq_lookupLast (parseJwt_header_distinct h) key

/-- **…and for the claims.** -/
theorem parseJwt_claims_lexically_last {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt)
    (key : String) : jwt.payloadJson.lookup key = jwt.payloadJson.lookupLast key :=
  lookup_eq_lookupLast (parseJwt_claims_distinct h) key

/-- **RFC 7515 §4.1.11: no header `parseJwt` accepts carries `crit`.** This
package implements no extension, so every `crit` list names one it does not
understand (or is malformed, which §4.1.11 lets a recipient refuse): the JWS is
invalid. The §4 rule "unless listed as a critical Header Parameter, … MUST be
ignored" therefore has no exception left to handle. -/
theorem parseJwt_no_crit {t : String} {jwt : UnverifiedJwt} (h : parseJwt t = .ok jwt) :
    "crit" ∉ jwt.header.raw.names := by
  obtain ⟨hv, -, -, hh, -⟩ := parseJwt_ok h
  obtain ⟨-, hc, hr, -⟩ := readHeader_ok hh
  rw [hr]; exact hc

/-- **Header Parameters other than `alg`, `kid` and `typ` are ignored**
(RFC 7515 §4): two header objects that are both JOSE headers (every object in
them naming each member once, no `crit`) and agree on those three names are
read as the same header, but for the raw object kept beside it. With
`checkSignature_reads_alg_kid`, the verdict cannot depend on any other
parameter. -/
theorem readHeader_congr {v w : JsonValue} {h : JoseHeader} (hv : readHeader v = .ok h)
    (hwd : w.DeepDistinct) (hwc : "crit" ∉ w.names)
    (hk : ∀ n ∈ ["alg", "kid", "typ"], v.lookup n = w.lookup n) :
    readHeader w = .ok { h with raw := w } := by
  obtain ⟨-, -, -, ha, hkid, htyp⟩ := readHeader_ok hv
  rw [hk "alg" (by simp)] at ha
  rw [hk "kid" (by simp)] at hkid
  rw [hk "typ" (by simp)] at htyp
  have hks : ∀ k, w.lookup "kid" = some k → ∃ s, k = .str s := fun k hlook =>
    readHeader_ok_kid_string hv ((hk "kid" (by simp)).trans hlook)
  unfold readHeader
  cases hwk : w.lookup "kid" with
  | none =>
    simp [dite_eq_left hwd, ha, hwc, hkid, htyp, hwk, readKid, bind, Except.bind, pure,
      Except.pure]
  | some kv =>
    obtain ⟨s, rfl⟩ := hks kv hwk
    simp [dite_eq_left hwd, ha, hwc, hkid, htyp, hwk, readKid, JsonValue.asString?, bind,
      Except.bind, pure, Except.pure]

/-! ## A P-256 key that is not the signer's

A real public key whose `x` coordinate's first octet is zero (moved from
`Jose.Theory`). -/

/-- The witness's `x`: `2²⁴⁷ + 1`, whose first octet is zero. -/
@[expose] def witnessEcX : Crypto.P256.Coord :=
  ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], rfl⟩

/-- The witness's `y`: a square root of `x³ − 3x + b` modulo `p`. -/
@[expose] def witnessEcY : Crypto.P256.Coord :=
  ⟨[215, 195, 252, 195, 219, 124, 231, 248, 41, 78, 245, 48, 158, 242, 249, 21,
    150, 152, 51, 18, 85, 225, 160, 133, 182, 51, 202, 211, 200, 225, 19, 73], rfl⟩

/-- The witness's `x`, as an integer: `2²⁴⁷ + 1` — read through
formality-crypto's stated OS2IP (`Coord.val_eq`, `ofBytes_cons`), not its
body. -/
theorem witnessEcX_val : witnessEcX.val = 2 ^ 247 + 1 := by
  simp only [Crypto.P256.Coord.val_eq, witnessEcX, Crypto.BigEndian.ofBytes_cons,
    Crypto.BigEndian.ofBytes_nil, List.length_cons, List.length_nil]
  kernel_decide

/-- The witness's `y`, as an integer. -/
theorem witnessEcY_val : witnessEcY.val =
    97593542143417825038095946175893627038690737024257469025890048685894858249033 := by
  simp only [Crypto.P256.Coord.val_eq, witnessEcY, Crypto.BigEndian.ofBytes_cons,
    Crypto.BigEndian.ofBytes_nil, List.length_cons, List.length_nil]
  kernel_decide

/-- `(witnessEcX, witnessEcY)` is a point of P-256 — decided by the kernel
against `Crypto.P256.OnCurve` itself, the definition every key's `onCurve`
field states, on the coordinates' integer values. P-256 has cofactor 1, so it
is a public key like any other. -/
theorem witnessEc_onCurve : Crypto.P256.OnCurve witnessEcX.val witnessEcY.val := by
  rw [witnessEcX_val, witnessEcY_val]
  kernel_decide

/-- The witness key: a real P-256 public key whose `x` coordinate's first
octet is `0x00` — one key in 256 is like it. -/
@[expose] def witnessEcKey : Crypto.Es256.PublicKey := ⟨witnessEcX, witnessEcY, witnessEc_onCurve⟩

end Jose.Theory

