-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc4648
public meta import Rfc4648 -- shake: keep (the `#guard`s below evaluate the base64 codec at build time)
public import Rfc9110
public meta import Rfc9110 -- shake: keep (the `#guard`s below evaluate RFC 9110's token rules at build time)
-- Proofs here reduce bodies modules do not export (core String/ByteArray,
-- this package's own private helpers): visible to this file only.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString

public section

/-!
# The `Authorization` request header — RFC 9110 §11, RFC 7617, RFC 6750

The value of an `Authorization` header, parsed into a typed credential:

```
credentials = auth-scheme [ 1*SP ( token68 / #auth-param ) ]   ; RFC 9110 §11.4
token68     = 1*( ALPHA / DIGIT / "-" / "." / "_" / "~" / "+" / "/" ) *"="
```

with three schemes understood:

* **`Basic`** (RFC 7617 §2): `token68` is the RFC 4648 §4 base64 of
  `user-id ":" password`, decoded as UTF-8 (§2.1). A `user-id` cannot contain
  `:`, and neither half may contain a control character.
* **`Bearer`** (RFC 6750 §2.1): the `token68` is the token, opaque. (RFC 6750
  calls it `b64token`; the character set is exactly RFC 9110's `token68`.)
* **`DPoP`** (RFC 9449 §7.1, Figure 12): `credentials = "DPoP" 1*SP token68`
  — the same grammar as `Bearer`, for an access token bound to a key. Added
  2026-11-12, the first time a resource server on this stack took it; until
  then a `DPoP` field was `unsupportedScheme`, which RFC 6750 §3.1 answers as
  "no credentials" and which is still how a route that does not declare
  `DPoP` should see it.

Every other scheme is refused with `unsupportedScheme` rather than carried as
an uninterpreted string. A route that wants a third scheme adds a constructor,
and every `match` on `Credentials` is then found by the compiler — a closed
type of schemes rather than a string, at both ends of the wire.

## Strictness, and where it is deliberate

* **The scheme is case-insensitive** (RFC 9110 §11.1: "a case-insensitive
  token"). `basic`, `BASIC` and `Basic` are the same scheme; the *credential*
  bytes after it are not normalised in any way.
* **Separator whitespace is many-to-one**, as in `Rfc6265`: `Basic  x`
  and `Basic x` parse alike. The run of spaces belongs to no credential, so
  collapsing it cannot give one credential two spellings.
* **The credential itself is one-to-one.** For `Basic` that is exactly
  `Rfc4648.Scheme.decode_injective` (formality-rfc4648): padding is required and pad bits must be zero, so
  there is one base64 spelling of a given `user-id:password`. RFC 4648 §3.5
  *permits* a lax decoder here; a credential parser does not take the
  permission, for the reason `Rfc6265`'s header gives — two spellings the
  server cannot tell apart is an authentication bug waiting for someone to
  notice.
* **`#auth-param` credentials are refused**, because neither understood scheme
  uses them. Accepting them for an unknown scheme would mean carrying bytes the
  server has no grammar for.

## Why characters rather than bytes

The input is an `Std.Http.Header.Value`, which `Std.Http` has already decoded
and checked for CR/LF/NUL. Every byte this grammar accepts is ASCII, so a
`List Char` presentation loses nothing, and it is the one where
`String.toList_append` makes the round trip provable without a UTF-8 bridge.
The one place bytes genuinely appear — the base64 payload — is handed to
`Rfc4648` (formality-rfc4648, RFC 4648 §4), which is byte-level.

## What is proved

* `parse_render` — **round trip**: `parse (render c) = .ok c` for every
  credential, both schemes, all inputs.
* `render_injective` — distinct credentials render distinctly (a corollary).
* The structure types make the grammar's side conditions (no `:` in a
  `user-id`, no control characters, a well-formed `token68`) fields rather than
  hopes: a `Credentials` that violates them has no inhabitant.
-/

namespace AuthHeaders.Authorization

/-! ## Character classes -/

/-- The body characters of RFC 9110 §11.2 `token68` (everything but the
trailing `=` run).
`@[expose]`d: RFC 7617 §2 / RFC 6750 §2.1's grammar, which the credential
types' invariants are stated in; clients decide it of literal characters (an
encoded `user-id` holds no `:` and no control). -/
@[expose] def isToken68Char (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
  || c == '-' || c == '.' || c == '_' || c == '~' || c == '+' || c == '/'

/-- `token68 = 1*token68char *"="`.
`@[expose]`d: RFC 7617 §2 / RFC 6750 §2.1's grammar, which the credential
types' invariants are stated in; clients decide it of literal characters (an
encoded `user-id` holds no `:` and no control). -/
@[expose] def isToken68 (l : List Char) : Bool :=
  let body := l.takeWhile isToken68Char
  !body.isEmpty && (l.dropWhile isToken68Char).all (· == '=')

/-- RFC 5234 `CTL`: `%x00-1F / %x7F`. RFC 7617 §2 forbids these in both halves
of a `Basic` credential.
`@[expose]`d: RFC 7617 §2 / RFC 6750 §2.1's grammar, which the credential
types' invariants are stated in; clients decide it of literal characters (an
encoded `user-id` holds no `:` and no control). -/
@[expose] def isCtl (c : Char) : Bool := c.toNat < 32 || c.toNat == 127

/-- ASCII lower-casing, for comparing a scheme name. Only `A`–`Z` move, so
this cannot fold a non-ASCII character onto an ASCII one (which Unicode case
mapping can: `K` KELVIN SIGN lower-cases to `k`).
`@[expose]`d: RFC 7617 §2 / RFC 6750 §2.1's grammar, which the credential
types' invariants are stated in; clients decide it of literal characters (an
encoded `user-id` holds no `:` and no control). -/
@[expose] def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-! ## The typed credential -/

/-- The schemes this module understands. -/
inductive Scheme where
  | basic
  | bearer
  /-- RFC 9449 §7.1: a DPoP-bound access token. -/
  | dpop
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- The canonical spelling, as rendered (RFC 9449 §7.1 writes `DPoP`).
Parsing accepts any case.
`@[expose]`d: the registered scheme names (RFC 9110 §16.4, IANA's registry):
the table is its meaning. -/
@[expose] def Scheme.name : Scheme → String
  | .basic => "Basic"
  | .bearer => "Bearer"
  | .dpop => "DPoP"

/-- A `user-id` in RFC 7617's sense: no `:` (it would end the id early) and no
control character.
`@[expose]`d: RFC 7617 §2 / RFC 6750 §2.1's grammar, which the credential
types' invariants are stated in; clients decide it of literal characters (an
encoded `user-id` holds no `:` and no control). -/
@[expose] def userIdOk (l : List Char) : Bool := l.all fun c => c != ':' && !isCtl c

/-- A `password`: no control character. A `:` is allowed — only the first one
separates.
`@[expose]`d: RFC 7617 §2 / RFC 6750 §2.1's grammar, which the credential
types' invariants are stated in; clients decide it of literal characters (an
encoded `user-id` holds no `:` and no control). -/
@[expose] def passwordOk (l : List Char) : Bool := l.all fun c => !isCtl c

/-- `Basic` credentials, decoded. The side conditions are fields, so an id
containing `:` — which would render to a header that parses back as a
*different* id — cannot be constructed. -/
structure BasicCredentials where
  userId : String
  password : String
  userId_ok : userIdOk userId.toList = true
  password_ok : passwordOk password.toList = true

/-- A bearer token: an RFC 9110 `token68`. Opaque — what it means is the
business of whoever issued it. -/
structure BearerToken where
  value : String
  valid : isToken68 value.toList = true

/-- A bearer token from a string — a token endpoint's `access_token`, a token
file — or `none` if it is not a `token68` and so cannot be presented in an
`Authorization: Bearer` field (RFC 6750 §2.1). The one smart constructor, so a
client that received a string does not re-derive the check. -/
def BearerToken.ofString? (s : String) : Option BearerToken :=
  if h : isToken68 s.toList = true then some ⟨s, h⟩ else none

/-- **A token reads back as itself**: `ofString?` admits every `BearerToken`'s
value, as that token. The round trip a configuration format states. -/
theorem BearerToken.ofString?_self (t : BearerToken) : BearerToken.ofString? t.value = some t := by
  unfold BearerToken.ofString?; simp [t.valid]

theorem BearerToken.ofString?_value {s : String} {t : BearerToken}
    (h : BearerToken.ofString? s = some t) : t.value = s := by
  unfold BearerToken.ofString? at h
  split at h
  · cases h; rfl
  · cases h

/-- A parsed `Authorization` header. -/
inductive Credentials where
  | basic (c : BasicCredentials)
  | bearer (t : BearerToken)
  /-- RFC 9449 §7.1: a DPoP-bound access token. Its grammar is `Bearer`'s
  (`token68`), so it is a `BearerToken` by type; the scheme is what differs,
  and a resource server must know which one the client used (RFC 9449 §7.2:
  a bound token presented as `Bearer` is refused). -/
  | dpop (t : BearerToken)

/-- Which scheme a credential was presented under.
`@[expose]`d: the scheme each credential is sent under: the table is its
meaning. -/
@[expose] def Credentials.scheme : Credentials → Scheme
  | .basic _ => .basic
  | .bearer _ => .bearer
  | .dpop _ => .dpop

/-- Why a header value is not a credential. Reported to the framework, which
decides the status; never echoed to the client verbatim. -/
inductive Error where
  /-- No scheme, or a scheme that is not a `token`. -/
  | badScheme
  /-- A well-formed scheme this module does not understand. -/
  | unsupportedScheme
  /-- A scheme with no credentials after it. -/
  | missingCredentials
  /-- The credentials are not a `token68`. -/
  | badToken68
  /-- `Basic`: not canonical padded base64. -/
  | badBase64
  /-- `Basic`: the decoded bytes are not UTF-8. -/
  | badUtf8
  /-- `Basic`: no `:` separating id from password. -/
  | noColon
  /-- `Basic`: a control character in the id or password. -/
  | controlCharacter
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- RFC 7617 §2's encoding: RFC 4648 §4 base64, padded, Table 1. -/
abbrev basicScheme : _root_.Rfc4648.Scheme := _root_.Rfc4648.Encoding.base64.scheme

/-! ## Rendering -/

/-- A byte as a character. Only ever applied to base64 output, which is ASCII.
`@[expose]`d: the Authorization spelling (RFC 9110 §11.6.2, RFC 7617 §2, RFC
6750 §2.1): the bytes a credential is sent as are the interface; a client
proves what its header carries (no control, a `token68`) and that it reads
back. -/
@[expose] def byteChar (b : UInt8) : Char := Char.ofNat b.toNat

/-- The `token68` for a `user-id` and `password`, unchecked: RFC 4648 §4 base64
of `user-id ":" password`, as characters.

Public so a *client* building a `Basic` header uses the same encoder the server-side parser is proved against, rather than a second
base64. A caller holding values that violate the side conditions (a `:` in the
id) gets a header that parses as a different split — which is why the checked
path is `render` of a `BasicCredentials`.
`@[expose]`d: the Authorization spelling (RFC 9110 §11.6.2, RFC 7617 §2, RFC
6750 §2.1): the bytes a credential is sent as are the interface; a client
proves what its header carries (no control, a `token68`) and that it reads
back. -/
@[expose] def basicToken68Of (userId password : String) : List Char :=
  (basicScheme.encode (userId ++ ":" ++ password).toUTF8.data.toList).map byteChar

/-- The `token68` a `Basic` credential travels as.
`@[expose]`d: the Authorization spelling (RFC 9110 §11.6.2, RFC 7617 §2, RFC
6750 §2.1): the bytes a credential is sent as are the interface; a client
proves what its header carries (no control, a `token68`) and that it reads
back. -/
@[expose] def basicToken68 (c : BasicCredentials) : List Char := basicToken68Of c.userId c.password

/-- Render a credential as an `Authorization` header value.
`@[expose]`d: the Authorization spelling (RFC 9110 §11.6.2, RFC 7617 §2, RFC
6750 §2.1): the bytes a credential is sent as are the interface; a client
proves what its header carries (no control, a `token68`) and that it reads
back. -/
@[expose] def render : Credentials → String
  | .basic c => "Basic " ++ String.ofList (basicToken68 c)
  | .bearer t => "Bearer " ++ t.value
  | .dpop t => "DPoP " ++ t.value

/-! ## Parsing -/

/-- Split `user-id ":" password` at the first colon. -/
def splitColon (l : List Char) : Option (List Char × List Char) :=
  match l.dropWhile (· != ':') with
  | [] => none
  | _ :: rest => some (l.takeWhile (· != ':'), rest)

/-- Decode a `Basic` `token68` into credentials. -/
def parseBasic (payload : List Char) : Except Error BasicCredentials :=
  -- `UInt8.ofNat c.toNat` truncates a character above 0xFF, so on its own this
  -- map would let two characters denote one byte. It never sees one: the only
  -- caller (`parseChars`) has already checked `isToken68 payload`, whose
  -- characters are all ASCII (`token68_ascii`), and on ASCII the map is exact
  -- (`byteChar_ofNat_ascii`) -- which is what `parse_sound` uses to recover the
  -- payload from the decoded bytes.
  match basicScheme.decode (payload.map fun c => UInt8.ofNat c.toNat) with
  | none => .error .badBase64
  | some bytes =>
    match String.fromUTF8? (ByteArray.mk bytes.toArray) with
    | none => .error .badUtf8
    | some s =>
      match splitColon s.toList with
      | none => .error .noColon
      | some (u, p) =>
        if hu : userIdOk u = true then
          if hp : passwordOk p = true then
            .ok { userId := String.ofList u, password := String.ofList p
                , userId_ok := by rw [String.toList_ofList]; exact hu
                , password_ok := by rw [String.toList_ofList]; exact hp }
          else .error .controlCharacter
        else .error .controlCharacter

/-- The scheme, recognised case-insensitively. -/
def schemeOf (l : List Char) : Except Error Scheme :=
  if !Rfc9110.isToken l then .error .badScheme
  else
    let lo := l.map lowerAscii
    if lo == "basic".toList then .ok .basic
    else if lo == "bearer".toList then .ok .bearer
    else if lo == "dpop".toList then .ok .dpop
    else .error .unsupportedScheme

/-- Parse an `Authorization` header value. -/
def parseChars (l : List Char) : Except Error Credentials :=
  let schemePart := l.takeWhile (· != ' ')
  match schemeOf schemePart with
  | .error e => .error e
  | .ok scheme =>
    match l.dropWhile (· != ' ') with
    | [] => .error .missingCredentials
    | _ :: afterSp =>
      let payload := afterSp.dropWhile (· == ' ')
      if hp : isToken68 payload = true then
        match scheme with
        | .bearer =>
          .ok (.bearer ⟨String.ofList payload, by rw [String.toList_ofList]; exact hp⟩)
        | .dpop =>
          .ok (.dpop ⟨String.ofList payload, by rw [String.toList_ofList]; exact hp⟩)
        | .basic =>
          match parseBasic payload with
          | .error e => .error e
          | .ok c => .ok (.basic c)
      else .error .badToken68

/-- Parse an `Authorization` header value. -/
def parse (s : String) : Except Error Credentials := parseChars s.toList

/-! ## Lemmas for the round trip -/

private theorem takeWhile_append_of_all {p : Char → Bool} {xs ys : List Char}
    (h : xs.all p = true) (hy : ∀ y ys', ys = y :: ys' → p y = false) :
    (xs ++ ys).takeWhile p = xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' => simp [hy y ys' rfl]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

private theorem dropWhile_append_of_all {p : Char → Bool} {xs ys : List Char}
    (h : xs.all p = true) : (xs ++ ys).dropWhile p = ys.dropWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

/-- A `token68` does not start with a space, and is non-empty. -/
private theorem token68_head {l : List Char} (h : isToken68 l = true) :
    ∃ c t, l = c :: t ∧ c ≠ ' ' := by
  cases l with
  | nil => simp [isToken68] at h
  | cons c t =>
    refine ⟨c, t, rfl, ?_⟩
    intro hc
    subst hc
    simp [isToken68, List.takeWhile, isToken68Char] at h

private theorem dropWhile_space_token68 {l : List Char} (h : isToken68 l = true) :
    l.dropWhile (· == ' ') = l := by
  obtain ⟨c, t, rfl, hc⟩ := token68_head h
  have hc' : (c == ' ') = false := by simpa using hc
  simp [List.dropWhile, hc']

/-- The scheme names parse back to their schemes. -/
private theorem schemeOf_name (s : Scheme) : schemeOf s.name.toList = .ok s := by
  cases s <;> rfl

private theorem name_no_space (s : Scheme) : s.name.toList.all (· != ' ') = true := by
  cases s <;> decide

/-- Splitting `render` output at the first space recovers the scheme. -/
private theorem split_render (s : Scheme) (rest : List Char) :
    (s.name.toList ++ ' ' :: rest).takeWhile (· != ' ') = s.name.toList ∧
    (s.name.toList ++ ' ' :: rest).dropWhile (· != ' ') = ' ' :: rest := by
  constructor
  · exact takeWhile_append_of_all (name_no_space s) (by intro y ys' h; cases h; decide)
  · rw [dropWhile_append_of_all (name_no_space s)]
    simp [List.dropWhile]

/-! ### The `Basic` payload is a `token68` -/

/-- A byte list shaped like base64 output: alphabet bytes, then `=`s. -/
private def b64Shape (l : List UInt8) : Prop :=
  ∃ body pad, l = body ++ pad ∧ body ≠ [] ∧
    (∀ b ∈ body, ∃ i, i < 64 ∧ b = basicScheme.alphabet.enc i) ∧ (∀ b ∈ pad, b = _root_.Rfc4648.pad)

set_option maxRecDepth 100000 in
private theorem encChar_token68_all :
    (List.range 64).all (fun i => isToken68Char (byteChar (basicScheme.alphabet.enc i))
      && decide ((basicScheme.alphabet.enc i).toNat < 128)) = true := by decide +kernel

private theorem encChar_token68 {i : Nat} (h : i < 64) :
    isToken68Char (byteChar (basicScheme.alphabet.enc i)) = true ∧ (basicScheme.alphabet.enc i).toNat < 128 := by
  have := List.all_eq_true.mp encChar_token68_all i (by simp [List.mem_range]; exact h)
  simpa using this

/-- Base64 output has the shape: the unpadded encoding (alphabet characters,
non-empty for non-empty input), then `=`s (`Rfc4648.Scheme.encode_padded`). -/
private theorem encode_shape (bs : List UInt8) (h : bs ≠ []) : b64Shape (basicScheme.encode bs) := by
  have hp := basicScheme.encode_padded bs
  have hpad : basicScheme.padded = true := rfl
  simp only [hpad, ite_true] at hp
  refine ⟨_, _, hp, ?_, ?_, fun b hb => List.eq_of_mem_replicate hb⟩
  · intro he
    have := congrArg List.length he
    rw [basicScheme.length_unpadded, List.length_nil] at this
    have := _root_.Rfc4648.sig_pos basicScheme.bits_pos (List.length_pos_iff.mpr h)
    omega
  · intro x hx
    rcases basicScheme.unpadded.mem_encode bs x hx with ⟨i, hi, rfl⟩ | ⟨hu, -⟩
    · exact ⟨i, hi, rfl⟩
    · cases hu

private theorem byteChar_pad : byteChar _root_.Rfc4648.pad = '=' := by decide

private theorem pad_not_token68Char : isToken68Char '=' = false := by decide

/-- Base64 output, read as characters, is a `token68`. -/
private theorem shape_token68 {l : List UInt8} (h : b64Shape l) : isToken68 (l.map byteChar) = true := by
  obtain ⟨body, pad, rfl, hne, hbody, hpad⟩ := h
  have hb : (body.map byteChar).all isToken68Char = true := by
    rw [List.all_eq_true]; intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, rfl⟩ := hbody b hb
    exact (encChar_token68 hi).1
  have hpadc : ∀ c ∈ pad.map byteChar, c = '=' := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    rw [hpad b hb, byteChar_pad]
  have ht : (List.map byteChar (body ++ pad)).takeWhile isToken68Char = body.map byteChar := by
    rw [List.map_append]
    apply takeWhile_append_of_all hb
    intro y ys' hys
    have : y ∈ pad.map byteChar := by rw [hys]; exact List.mem_cons_self
    rw [hpadc y this]; exact pad_not_token68Char
  have hd : (List.map byteChar (body ++ pad)).dropWhile isToken68Char = pad.map byteChar := by
    rw [List.map_append, dropWhile_append_of_all hb]
    cases hpm : pad.map byteChar with
    | nil => rfl
    | cons y ys =>
      have : y ∈ pad.map byteChar := by rw [hpm]; exact List.mem_cons_self
      simp [List.dropWhile, hpadc y this, pad_not_token68Char]
  unfold isToken68
  rw [ht, hd]
  have hne' : (body.map byteChar).isEmpty = false := by
    cases body with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [hne', Bool.not_false, Bool.true_and]
  rw [List.all_eq_true]; intro c hc; simp [hpadc c hc]

set_option maxRecDepth 8000 in
private theorem ascii_char_roundtrip :
    (List.range 128).all (fun n => (Char.ofNat n).toNat == n) = true := by decide

/-- Characters of base64 output map back to the bytes. -/
private theorem shape_bytes {l : List UInt8} (h : b64Shape l) :
    (l.map byteChar).map (fun c => UInt8.ofNat c.toNat) = l := by
  obtain ⟨body, pad, rfl, _, hbody, hpad⟩ := h
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (body ++ pad)]
  apply List.map_congr_left
  intro b hb
  have hlt : b.toNat < 128 := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, rfl⟩ := hbody b hb; exact (encChar_token68 hi).2
    · rw [hpad b hb]; decide
  simp only [Function.comp, byteChar, id]
  have hv : (Char.ofNat b.toNat).toNat = b.toNat := by
    have := List.all_eq_true.mp ascii_char_roundtrip b.toNat (by simp [List.mem_range]; exact hlt)
    simpa using this
  rw [hv]; simp

private theorem colon_split (c : BasicCredentials) :
    splitColon (c.userId ++ ":" ++ c.password).toList = some (c.userId.toList, c.password.toList) := by
  have hu : c.userId.toList.all (· != ':') = true := by
    have := c.userId_ok
    simp only [userIdOk, List.all_eq_true, Bool.and_eq_true] at this ⊢
    intro x hx; exact (this x hx).1
  have e : (c.userId ++ ":" ++ c.password).toList = c.userId.toList ++ ':' :: c.password.toList := by
    simp [String.toList_append]
  unfold splitColon
  rw [e, dropWhile_append_of_all hu,
    takeWhile_append_of_all hu (by intro y ys h; cases h; decide)]
  simp [List.dropWhile]

private theorem parseBasic_token (c : BasicCredentials) :
    parseBasic (basicToken68 c) = .ok c := by
  have hne : (c.userId ++ ":" ++ c.password).toUTF8.data.toList ≠ [] := by
    intro h
    have : (c.userId ++ ":" ++ c.password).toUTF8.size = 0 := by
      rw [ByteArray.size, Array.size, h]; rfl
    simp [String.toUTF8_eq_toByteArray, String.size_toByteArray] at this
  have hs := encode_shape _ hne
  unfold parseBasic basicToken68 basicToken68Of
  rw [shape_bytes hs, basicScheme.decode_encode]
  simp only
  have hutf : String.fromUTF8? (ByteArray.mk (c.userId ++ ":" ++ c.password).toUTF8.data.toList.toArray)
      = some (c.userId ++ ":" ++ c.password) := by
    simp only [Array.toArray_toList]
    simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray,
      (c.userId ++ ":" ++ c.password).isValidUTF8, dite_true]
    rfl
  rw [hutf]
  simp only [colon_split, c.userId_ok, c.password_ok, dite_true]
  cases c
  simp [String.ofList_toList]

/-- **Round trip.** Every credential parses back from its rendering. -/
theorem parse_render (c : Credentials) : parse (render c) = .ok c := by
  cases c with
  | bearer t =>
    have e : (render (.bearer t)).toList = Scheme.bearer.name.toList ++ ' ' :: t.value.toList := by
      simp [render, Scheme.name, String.toList_append]
    unfold parse parseChars
    rw [e, (split_render .bearer _).1, (split_render .bearer _).2]
    simp only [schemeOf_name]
    simp only [dropWhile_space_token68 t.valid, t.valid, dite_true]
    cases t
    simp [String.ofList_toList]
  | dpop t =>
    have e : (render (.dpop t)).toList = Scheme.dpop.name.toList ++ ' ' :: t.value.toList := by
      simp [render, Scheme.name, String.toList_append]
    unfold parse parseChars
    rw [e, (split_render .dpop _).1, (split_render .dpop _).2]
    simp only [schemeOf_name]
    simp only [dropWhile_space_token68 t.valid, t.valid, dite_true]
    cases t
    simp [String.ofList_toList]
  | basic c =>
    have e : (render (.basic c)).toList = Scheme.basic.name.toList ++ ' ' :: basicToken68 c := by
      simp [render, Scheme.name, String.toList_append]
    have htok : isToken68 (basicToken68 c) = true := by
      have hne : (c.userId ++ ":" ++ c.password).toUTF8.data.toList ≠ [] := by
        intro h
        have : (c.userId ++ ":" ++ c.password).toUTF8.size = 0 := by
          rw [ByteArray.size, Array.size, h]; rfl
        simp [String.toUTF8_eq_toByteArray, String.size_toByteArray] at this
      exact shape_token68 (encode_shape _ hne)
    unfold parse parseChars
    rw [e, (split_render .basic _).1, (split_render .basic _).2]
    simp only [schemeOf_name]
    simp only [dropWhile_space_token68 htok, htok, dite_true, parseBasic_token]

/-- Distinct credentials render to distinct header values. -/
theorem render_injective {c d : Credentials} (h : render c = render d) : c = d := by
  have := parse_render c
  rw [h, parse_render d] at this
  exact (Except.ok.inj this).symm

/-! ## Strictness: an accepted input IS the rendering of its result

`parse_render` says every credential can be written and read back. The converse
is what makes the parser *strict*: whatever it accepts is the canonical
rendering of what it returns, up to exactly the two liberties the RFCs grant —
the case of the scheme name (RFC 9110 §11.1) and the length of the run of spaces
after it (`1*SP`). In particular there is no second base64 spelling of a `Basic`
credential (`Rfc4648.Scheme.encode_decode`), no alternative UTF-8, and no other `':'`
placement that yields the same id and password. -/

/-- The part of `render c` after the scheme and its space. -/
def renderPayload : Credentials → List Char
  | .basic c => basicToken68 c
  | .bearer t => t.value.toList
  | .dpop t => t.value.toList

theorem render_eq (c : Credentials) :
    (render c).toList = c.scheme.name.toList ++ ' ' :: renderPayload c := by
  cases c <;> simp [render, renderPayload, Credentials.scheme, Scheme.name, String.toList_append]

/-- `token68` characters are ASCII. -/
theorem token68Char_ascii (c : Char) (h : isToken68Char c = true) : c.toNat < 128 := by
  unfold isToken68Char at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | h) | h) | h) | h) | h) | h)
  · have : c.toNat ≤ 122 := h; omega
  · have : c.toNat ≤ 90 := h; omega
  · have : c.toNat ≤ 57 := h; omega
  all_goals (subst h; decide)

/-- Every character of a `token68` is ASCII. -/
theorem token68_ascii {l : List Char} (h : isToken68 l = true) : ∀ c ∈ l, c.toNat < 128 := by
  intro c hc
  have hsplit := List.takeWhile_append_dropWhile (p := isToken68Char) (l := l)
  simp only [isToken68, Bool.and_eq_true] at h
  rw [← hsplit] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact token68Char_ascii c (List.all_eq_true.mp List.all_takeWhile c hc)
  · have := List.all_eq_true.mp h.2 c hc
    simp only [beq_iff_eq] at this; subst this; decide

/-- On ASCII, `byteChar ∘ UInt8.ofNat ∘ Char.toNat` is the identity. -/
theorem byteChar_ofNat_ascii (c : Char) (h : c.toNat < 128) :
    byteChar (UInt8.ofNat c.toNat) = c := by
  have : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp; omega
  simp only [byteChar, this, Char.ofNat_toNat]

private theorem bytes_chars_roundtrip (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) :
    (l.map fun c => UInt8.ofNat c.toNat).map byteChar = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun c hc => byteChar_ofNat_ascii c (h c hc)

private theorem splitColon_sound {l u p : List Char} (h : splitColon l = some (u, p)) :
    l = u ++ ':' :: p := by
  unfold splitColon at h
  split at h
  · cases h
  · rename_i x rest heq
    cases h
    have hsplit := List.takeWhile_append_dropWhile (p := (· != ':')) (l := l)
    rw [heq] at hsplit
    have hx : x = ':' := by
      have := List.head_dropWhile_not (· != ':') (l := l) (by rw [heq]; simp)
      simp only [heq, List.head_cons] at this
      simpa using this
    subst hx
    exact hsplit.symm

/-- A `Basic` payload the parser accepts is the canonical token of what it
returns. -/
theorem parseBasic_sound {payload : List Char} {c : BasicCredentials}
    (htok : isToken68 payload = true) (h : parseBasic payload = .ok c) :
    basicToken68 c = payload := by
  unfold parseBasic at h
  split at h
  · cases h
  · rename_i bytes hdec
    split at h
    · cases h
    · rename_i s hs
      split at h
      · cases h
      · rename_i u p hsp
        split at h
        · split at h
          · cases h
            -- `s` is `u ++ ":" ++ p`, and its bytes are the decoded bytes.
            have hl := splitColon_sound hsp
            have hs_eq : String.ofList u ++ ":" ++ String.ofList p = s := by
              apply String.toList_inj.mp
              simp [String.toList_append, hl]
            have hbytes : s.toUTF8.data.toList = bytes := by
              unfold String.fromUTF8? at hs
              split at hs
              · cases hs; rfl
              · cases hs
            have henc := basicScheme.encode_decode _ hdec
            simp only [basicToken68, basicToken68Of]
            rw [hs_eq, hbytes, henc]
            exact bytes_chars_roundtrip payload (token68_ascii htok)
          · cases h
        · cases h

private theorem schemeOf_sound {l : List Char} {s : Scheme} (h : schemeOf l = .ok s) :
    l.map lowerAscii = s.name.toList.map lowerAscii := by
  unfold schemeOf at h
  split at h
  · cases h
  · simp only at h
    split at h
    · rename_i hb; cases h
      simp only [beq_iff_eq] at hb; rw [hb]; decide
    · split at h
      · rename_i _ hb; cases h
        simp only [beq_iff_eq] at hb; rw [hb]; decide
      · split at h
        · rename_i _ _ hb; cases h
          simp only [beq_iff_eq] at hb; rw [hb]; decide
        · cases h

/-- **Strictness.** Anything `parse` accepts is `render` of its result, up to
the case of the scheme and the number of spaces after it. -/
theorem parse_sound {s : String} {c : Credentials} (h : parse s = .ok c) :
    ∃ sch sp : List Char,
      s.toList = sch ++ ' ' :: (sp ++ renderPayload c)
      ∧ sch.map lowerAscii = c.scheme.name.toList.map lowerAscii
      ∧ sp.all (· == ' ') = true := by
  unfold parse parseChars at h
  simp only at h
  split at h
  · cases h
  · rename_i scheme hsch
    split at h
    · cases h
    · rename_i x afterSp hdrop
      split at h
      · rename_i htok
        have hx : x = ' ' := by
          have := List.head_dropWhile_not (· != ' ') (l := s.toList) (by rw [hdrop]; simp)
          simp only [hdrop, List.head_cons] at this
          simpa using this
        have hl : s.toList = s.toList.takeWhile (· != ' ') ++ ' ' :: afterSp := by
          have := List.takeWhile_append_dropWhile (p := (· != ' ')) (l := s.toList)
          rw [hdrop, hx] at this; exact this.symm
        have ha := List.takeWhile_append_dropWhile (p := (· == ' ')) (l := afterSp)
        have hsp : (afterSp.takeWhile (· == ' ')).all (· == ' ') = true := List.all_takeWhile
        split at h
        · cases h
          refine ⟨s.toList.takeWhile (· != ' '), afterSp.takeWhile (· == ' '), ?_, ?_, hsp⟩
          · conv => lhs; rw [hl]
            simp only [renderPayload, String.toList_ofList]; rw [ha]
          · exact schemeOf_sound hsch
        · cases h
          refine ⟨s.toList.takeWhile (· != ' '), afterSp.takeWhile (· == ' '), ?_, ?_, hsp⟩
          · conv => lhs; rw [hl]
            simp only [renderPayload, String.toList_ofList]; rw [ha]
          · exact schemeOf_sound hsch
        · split at h
          · cases h
          · rename_i b hb
            cases h
            refine ⟨s.toList.takeWhile (· != ' '), afterSp.takeWhile (· == ' '), ?_, ?_, hsp⟩
            · conv => lhs; rw [hl]
              simp only [renderPayload]; rw [parseBasic_sound htok hb, ha]
            · exact schemeOf_sound hsch
      · cases h

/-! ## The character classes, pinned at their edges

The credential halves' classes are definitions; nothing above states where
they stop. A boundary written one off (a `<` for a `≤`) or a clause dropped
changes which credentials are accepted and breaks no round trip, because
`parse` and `render` move together. These pin the classes against RFC 5234
`CTL` and RFC 7617 §2 at the bytes where an off-by-one lives.

TheoDD-comment-required: regression theorem added — `isCtl_edges`,
`userIdOk_colon`, `passwordOk_colon`, found by mutation (the entries that
narrow `passwordOk`, and move `isCtl`'s edges, built cleanly before), and each
fails under its mutation (checked). -/

/-- RFC 5234 `CTL` is `%x00-1F / %x7F`: both ends of the first range, the
byte after it, DEL, and the byte before DEL. -/
theorem isCtl_edges :
    isCtl '\x00' = true ∧ isCtl '\x1f' = true ∧ isCtl ' ' = false
    ∧ isCtl '~' = false ∧ isCtl '\x7f' = true := by decide

/-- RFC 7617 §2: a user-id holds no colon (it ends the user-id)... -/
theorem userIdOk_colon : userIdOk [':'] = false := by decide

/-- ...and a password may hold one (it is everything after the first). -/
theorem passwordOk_colon : passwordOk ['p', ':', 'q'] = true := by decide

/-! ## Vectors, compile-time -/

/-- RFC 7617 §2's example credential. -/
def aladdin : Except Error Credentials := parse "Basic QWxhZGRpbjpvcGVuIHNlc2FtZQ=="

#guard match aladdin with
  | .ok (.basic c) => c.userId == "Aladdin" && c.password == "open sesame"
  | _ => false
-- Scheme is case-insensitive; separator whitespace is many-to-one.
#guard match parse "basic   QWxhZGRpbjpvcGVuIHNlc2FtZQ==" with
  | .ok (.basic c) => c.userId == "Aladdin"
  | _ => false
-- RFC 6750 §2.1's example.
#guard match parse "DPoP Kz~8mXK1EalYznwH-LC-1fBAo.4Ljp~zsPE_NeO.gxU" with   -- RFC 9449 Figure 13
  | .ok (.dpop t) => t.value == "Kz~8mXK1EalYznwH-LC-1fBAo.4Ljp~zsPE_NeO.gxU"
  | _ => false
#guard match parse "dpop x" with   -- the scheme is case-insensitive
  | .ok (.dpop _) => true
  | _ => false
#guard match parse "Bearer mF_9.B5f-4.1JqM" with
  | .ok (.bearer t) => t.value == "mF_9.B5f-4.1JqM"
  | _ => false
/-- Did parsing fail with exactly this error? (`Except` has no `DecidableEq`.) -/
def failsWith (r : Except Error Credentials) (e : Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

-- Refusals.
#guard failsWith (parse "Basic QWxhZGRpbjpvcGVuIHNlc2FtZQ") .badBase64      -- unpadded
#guard failsWith (parse "Basic QWxhZGRpbg==") .noColon
#guard failsWith (parse "Digest username=x") .unsupportedScheme
#guard failsWith (parse "Bearer") .missingCredentials
#guard failsWith (parse "Bearer a b") .badToken68
#guard failsWith (parse "") .badScheme

end AuthHeaders.Authorization
