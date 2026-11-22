-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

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
# The `WWW-Authenticate` response header — RFC 9110 §11.6.1, §11.2, §5.6.4

The other end of the wire from `AuthHeaders.Authorization`. A server that refuses a
request names, in `WWW-Authenticate`, the schemes it would accept and how to
obtain a credential for them:

```
WWW-Authenticate = #challenge                                   ; §11.6.1
challenge        = auth-scheme [ 1*SP ( token68 / #auth-param ) ] ; §11.3
auth-param       = token BWS "=" BWS ( token / quoted-string )  ; §11.2
quoted-string    = DQUOTE *( qdtext / quoted-pair ) DQUOTE      ; §5.6.4
qdtext           = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text
quoted-pair      = "\" ( HTAB / SP / VCHAR / obs-text )
```

It exists because OAuth 2.0 Protected Resource Metadata (RFC 9728 §5.1) and
MCP (2026-07-28, "Authorization Server Discovery") put the client's first
pointer into the authorization world inside this header — `Bearer
resource_metadata="…"` — and MCP clients "MUST be able to parse
`WWW-Authenticate` headers". The resource server renders the header with
`render`, the client reads it with `parse`, and `parse_render` says the two
agree, so a server and a client in this tree cannot disagree about a challenge
the way two independently written header parsers do.

## The grammar's one real ambiguity, and how it is resolved

Commas separate both challenges and the parameters inside one, so in
`Bearer a="1", Basic` the comma after `"1"` could begin a second parameter or a
second challenge. RFC 9110 resolves it by shape: an auth-param is `token BWS
"="`, a challenge starts with a token followed by a space, a comma or the end.
`startsParam` is that test, applied once, in one place.

## Strictness

* **A parameter name appears at most once per challenge** (§11.2: "Each
  parameter name MUST only occur once per challenge"), compared
  case-insensitively. A repeat is refused, not resolved: `resource_metadata`
  given twice is exactly the pollution shape `AuthHeaders.Authorization` refuses for
  credentials, and choosing either copy is choosing for the attacker.
* **Names and schemes are kept as sent**; comparing them is case-insensitive
  (`Challenge.param?`, `Challenge.isScheme`), values are never folded.
* **`render` always quotes values.** Quoting is the one form every value has,
  so it is the form that makes `parse_render` hold for every well-formed value,
  not only the ones that happen to be tokens.
* **`token68` challenges** (`Negotiate abc==`) are parsed — a client must
  survive a server offering several schemes — but not produced, and are outside
  `parse_render`.

## What is proved

* `parse_render`: for every non-empty list of well-formed parameter-form
  challenges (`Challenge.WF`: token scheme, token names, quotable values, no
  repeated name), `parse (render cs) = .ok cs`.
* RFC 9110's rules for the header, one theorem per ledger row: a name once per
  challenge (`parse_noRepeats`, `render_noRepeats`, §11.2); quoted-string as
  data (`QuotedString`, `QUnit`) and `quote_quotedString` (§11.5), quoted-pairs
  only where needed (`escapeUnit_pair_iff`) and read as their octet
  (`unquoteBody_units`, §5.6.4); BWS around `=` removed (`parseParam_bws`) and
  never written (`renderParam_noBWS`, §5.6.3); no empty list element written
  (`render_no_empty_elements`, §5.6.1.1).
-/

namespace AuthHeaders.WwwAuthenticate

open Rfc9110 (isTokenChar isToken)

/-! ## Character classes -/

/-- A character a quoted-string may carry (qdtext ∪ the escapable ones):
HTAB, SP, VCHAR and obs-text. Not a CTL, not above `0xFF`.
`@[expose]`d: RFC 9110 §11's grammar (the challenge and credential syntax),
which the reader and renderer are specified by; clients decide it of literal
characters. -/
@[expose] def isQChar (c : Char) : Bool :=
  c == '\t' || (' ' ≤ c && c ≤ '~') || (Char.ofNat 0x80 ≤ c && c.toNat ≤ 0xFF)

/-- RFC 9110 §5.6.3 whitespace (OWS/BWS/RWS are runs of these).
`@[expose]`d: RFC 9110 §11's grammar (the challenge and credential syntax),
which the reader and renderer are specified by; clients decide it of literal
characters. -/
@[expose] def isWs (c : Char) : Bool := c == ' ' || c == '\t'

/-- RFC 9110 §11.2 `token68` body characters.
`@[expose]`d: RFC 9110 §11's grammar (the challenge and credential syntax),
which the reader and renderer are specified by; clients decide it of literal
characters. -/
@[expose] def isToken68Char (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
  || c == '-' || c == '.' || c == '_' || c == '~' || c == '+' || c == '/'

/-- ASCII lower-casing (only `A`–`Z` move), for case-insensitive comparison.
`@[expose]`d: RFC 9110 §11's grammar (the challenge and credential syntax),
which the reader and renderer are specified by; clients decide it of literal
characters. -/
@[expose] def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Case-insensitive equality of two names.
`@[expose]`d: how §11.1 compares scheme and parameter names
(case-insensitively) — the rule, decided of literal names. -/
@[expose] def sameName (a b : List Char) : Bool := a.map lowerAscii == b.map lowerAscii

/-! ## The values -/

/-- One `auth-param`. The value is held unquoted. -/
structure Param where
  name : List Char
  value : List Char
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- What follows a challenge's scheme. -/
inductive Body where
  | params (ps : List Param)
  | token68 (t : List Char)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- One challenge. -/
structure Challenge where
  scheme : List Char
  body : Body
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- No two parameters share a name, case-insensitively.
`@[expose]`d: part of `Challenge.WF`, the well-formedness the round trip is
stated under. -/
@[expose] def noRepeats : List Param → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !sameName p.name q.name) && noRepeats ps

/-- A parameter `render` can write and `parse` reads back.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Param.WF (p : Param) : Prop := isToken p.name = true ∧ p.value.all isQChar = true

/-- A parameter-form challenge `render` can write and `parse` reads back.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Challenge.WF (c : Challenge) : Prop :=
  isToken c.scheme = true ∧ ∃ ps, c.body = .params ps ∧ (∀ p ∈ ps, p.WF) ∧ noRepeats ps = true

/-! ## Rendering -/

/-- Escape a value's `"` and `\` (quoted-pair).
`@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes a
challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def escape : List Char → List Char
  | [] => []
  | c :: cs => (if c == '"' || c == '\\' then ['\\', c] else [c]) ++ escape cs

/-- `@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes
a challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def quote (v : List Char) : List Char := '"' :: escape v ++ ['"']

/-- `@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes
a challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def renderParam (p : Param) : List Char := p.name ++ '=' :: quote p.value

/-- `@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes
a challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def renderParams : List Param → List Char
  | [] => []
  | [p] => renderParam p
  | p :: ps => renderParam p ++ ',' :: ' ' :: renderParams ps

/-- `@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes
a challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def renderChallenge (c : Challenge) : List Char :=
  c.scheme ++ match c.body with
    | .params [] => []
    | .params ps => ' ' :: renderParams ps
    | .token68 t => ' ' :: t

/-- `@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes
a challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def renderList : List Challenge → List Char
  | [] => []
  | [c] => renderChallenge c
  | c :: cs => renderChallenge c ++ ',' :: ' ' :: renderList cs

/-- A header value, from challenges.
`@[expose]`d: the WWW-Authenticate spelling (RFC 9110 §11.6.1): the bytes a
challenge is sent as are the interface — a server proves its challenge field
is sendable, and decides it of the literal challenges its refusals carry. -/
@[expose] def render (cs : List Challenge) : String := String.ofList (renderList cs)

/-! ## Parsing -/

/-- Why a header value is not a challenge list. Never echoed verbatim. -/
inductive Error where
  | empty
  | malformed
  | repeatedParam
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

def skipWs (l : List Char) : List Char := l.dropWhile isWs

/-- Skip OWS and empty list elements (`#rule` allows `a, , b`). -/
def skipCommaWs (l : List Char) : List Char := l.dropWhile (fun c => isWs c || c == ',')

/-- The body of a quoted-string, after its opening quote. -/
def unquoteBody : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest =>
    if isQChar c then (unquoteBody rest).map fun (v, r) => (c :: v, r) else none
  | c :: rest =>
    if c != '\\' && isQChar c then (unquoteBody rest).map fun (v, r) => (c :: v, r) else none

/-- `token / quoted-string`. -/
def parseValue : List Char → Option (List Char × List Char)
  | '"' :: rest => unquoteBody rest
  | l =>
    let t := l.takeWhile isTokenChar
    if t.isEmpty then none else some (t, l.dropWhile isTokenChar)

/-- `token BWS "=" BWS value`. -/
def parseParam (l : List Char) : Option (Param × List Char) :=
  let n := l.takeWhile isTokenChar
  if n.isEmpty then none else
  match skipWs (l.dropWhile isTokenChar) with
  | '=' :: r => (parseValue (skipWs r)).map fun (v, r') => (⟨n, v⟩, r')
  | _ => none

/-- **The disambiguation**: does a parameter (rather than a challenge) start here? -/
def startsParam (l : List Char) : Bool :=
  !(l.takeWhile isTokenChar).isEmpty && (skipWs (l.dropWhile isTokenChar)).head? == some '='

/-- One or more parameters, separated by commas. Fuel-bounded. Leaves the
comma that begins the next challenge (if any) in the rest. -/
def parseParams : Nat → List Char → Option (List Param × List Char)
  | 0, _ => none
  | f + 1, l => do
    let (p, r) ← parseParam l
    let r1 := skipWs r
    match r1 with
    | ',' :: r2 =>
      let r3 := skipCommaWs r2
      if startsParam r3 then
        let (ps, r4) ← parseParams f r3
        some (p :: ps, r4)
      else some ([p], r1)
    | _ => some ([p], r1)

/-- `token68` and the OWS after it; must be followed by a comma or the end. -/
def parseToken68 (l : List Char) : Option (List Char × List Char) :=
  let body := l.takeWhile isToken68Char
  let rest := l.dropWhile isToken68Char
  let pad := rest.takeWhile (· == '=')
  let after := skipWs (rest.dropWhile (· == '='))
  if body.isEmpty then none
  else match after with
    | [] | ',' :: _ => some (body ++ pad, after)
    | _ => none

/-- One challenge. -/
def parseChallenge (l : List Char) : Except Error (Challenge × List Char) :=
  let s := l.takeWhile isTokenChar
  let r := l.dropWhile isTokenChar
  if s.isEmpty then .error .malformed else
  match r with
  | ' ' :: _ =>
    let r' := skipWs r
    -- A parameter list if one parses here; otherwise `token68` (whose trailing
    -- `=` makes it look like the start of a parameter: `Negotiate abc==`).
    match (if startsParam r' then parseParams (r'.length + 1) r' else none) with
    | some (ps, rest) =>
      if noRepeats ps then .ok (⟨s, .params ps⟩, rest) else .error .repeatedParam
    | none =>
      match r' with
      | [] | ',' :: _ => .ok (⟨s, .params []⟩, r')
      | _ => match parseToken68 r' with
        | some (t, rest) => .ok (⟨s, .token68 t⟩, rest)
        | none => .error .malformed
  | _ => .ok (⟨s, .params []⟩, r)

/-- Challenges until the end. Fuel-bounded. -/
def parseList : Nat → List Char → Except Error (List Challenge)
  | 0, _ => .error .malformed
  | f + 1, l =>
    match skipCommaWs l with
    | [] => .ok []
    | l' => do
      let (c, r) ← parseChallenge l'
      match skipWs r with
      | [] => pure [c]
      | ',' :: r' => do let cs ← parseList f r'; pure (c :: cs)
      | _ => throw .malformed

/-- Parse a `WWW-Authenticate` value. At least one challenge (`1#challenge`
in the response; an empty field says nothing). -/
def parseChars (l : List Char) : Except Error (List Challenge) :=
  match parseList (l.length + 1) l with
  | .ok [] => .error .empty
  | r => r

def parse (s : String) : Except Error (List Challenge) := parseChars s.toList

/-! ## Reading a parsed challenge -/

/-- Is this challenge for `scheme` (case-insensitive)?
`@[expose]`d: §11.1's rule — schemes compare case-insensitively — which a
server decides of the literal challenges its refusals carry. -/
@[expose] def Challenge.isScheme (c : Challenge) (scheme : String) : Bool := sameName c.scheme scheme.toList

/-- A parameter's value, by name (case-insensitive). Unique by `noRepeats`.
`@[expose]`d: §11.2's rule for reading a parameter by name
(case-insensitively); its body is its meaning. -/
@[expose] def Challenge.param? (c : Challenge) (name : String) : Option String :=
  match c.body with
  | .params ps => (ps.find? (fun p => sameName p.name name.toList)).map (String.ofList ·.value)
  | .token68 _ => none

/-! ## The round trip -/

theorem takeWhile_append_stop {p : Char → Bool} {t r : List Char} (ht : t.all p = true)
    (hr : ∀ c, r.head? = some c → p c = false) : (t ++ r).takeWhile p = t := by
  induction t with
  | nil =>
    cases r with
    | nil => rfl
    | cons c cs => simp [hr c rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ht
    simp [ht.1, ih ht.2]

theorem dropWhile_append_stop {p : Char → Bool} {t r : List Char} (ht : t.all p = true)
    (hr : ∀ c, r.head? = some c → p c = false) : (t ++ r).dropWhile p = r := by
  induction t with
  | nil =>
    cases r with
    | nil => rfl
    | cons c cs => simp [hr c rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ht
    simp [ht.1, ih ht.2]

theorem unquoteBody_plain (c : Char) (rest : List Char) (h1 : c ≠ '"') (h2 : c ≠ '\\') :
    unquoteBody (c :: rest) =
      if (c != '\\' && isQChar c) = true then (unquoteBody rest).map (fun (v, r) => (c :: v, r))
      else none := by
  conv => lhs; unfold unquoteBody
  split
  · rename_i heq; cases heq
  · rename_i heq; injection heq with h; exact absurd h h1
  · rename_i heq; injection heq with h; exact absurd h h2
  · rename_i heq; injection heq with ha hb; subst ha; subst hb; rfl

theorem unquoteBody_escape (v r : List Char) (hv : v.all isQChar = true) :
    unquoteBody (escape v ++ '"' :: r) = some (v, r) := by
  induction v with
  | nil => simp [escape, unquoteBody]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    by_cases h : (c == '"' || c == '\\') = true
    · simp only [escape, h, ite_true, List.cons_append, List.nil_append]
      simp [unquoteBody, hv.1, ih hv.2]
    · simp only [escape, h, ite_false, Bool.false_eq_true, List.cons_append, List.nil_append]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
      have hc : (c != '\\' && isQChar c) = true := by simp [h.2, hv.1]
      rw [unquoteBody_plain c _ h.1 h.2, ite_eq_left hc, ih hv.2]
      rfl

theorem tokenChar_ne_eq : isTokenChar '=' = false := by decide
theorem tokenChar_ne_sp : isTokenChar ' ' = false := by decide
theorem tokenChar_ne_comma : isTokenChar ',' = false := by decide

theorem parseParam_render (p : Param) (hp : p.WF) (r : List Char) :
    parseParam (renderParam p ++ r) = some (p, r) := by
  obtain ⟨hn, hv⟩ := hp
  have hnall : p.name.all isTokenChar = true := by
    simp only [isToken, Bool.and_eq_true] at hn; exact hn.2
  have hne : p.name.isEmpty = false := by
    simp only [isToken, Bool.and_eq_true, Bool.not_eq_true'] at hn; exact hn.1
  have hstop : ∀ c, (('=' :: quote p.value ++ r) : List Char).head? = some c →
      isTokenChar c = false := by
    intro c hc; simp at hc; subst hc; decide
  unfold parseParam renderParam
  simp only [List.append_assoc]
  rw [takeWhile_append_stop hnall hstop, dropWhile_append_stop hnall hstop]
  simp only [hne, Bool.false_eq_true, ite_false, skipWs, quote]
  have hws : isWs '=' = false := by decide
  simp only [List.cons_append, List.dropWhile, hws]
  have hws2 : isWs '"' = false := by decide
  simp only [hws2, parseValue, List.append_assoc, List.cons_append, List.nil_append]
  rw [unquoteBody_escape _ _ hv]
  rfl

/-! ### Character facts -/

theorem tok_not_ws {c : Char} (h : isTokenChar c = true) : isWs c = false := by
  cases hc : isWs c
  · rfl
  · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | rfl <;> exact absurd h (by decide)

theorem tok_ne_comma {c : Char} (h : isTokenChar c = true) : c ≠ ',' := by
  rintro rfl; exact absurd h (by decide)

theorem tok_ne_eq {c : Char} (h : isTokenChar c = true) : c ≠ '=' := by
  rintro rfl; exact absurd h (by decide)

theorem token_cons {n : List Char} (h : isToken n = true) :
    ∃ c rest, n = c :: rest ∧ isTokenChar c = true := by
  cases n with
  | nil => simp [isToken] at h
  | cons c rest =>
    simp only [isToken, List.isEmpty_cons, Bool.not_false, List.all_cons, Bool.true_and,
      Bool.and_eq_true] at h
    exact ⟨c, rest, rfl, h.1⟩

theorem token_all {n : List Char} (h : isToken n = true) : n.all isTokenChar = true := by
  simp only [isToken, Bool.and_eq_true] at h; exact h.2

theorem token_ne {n : List Char} (h : isToken n = true) : n.isEmpty = false := by
  simp only [isToken, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

/-- A list starting with a token character is untouched by either skip. -/
theorem skipWs_tok {c : Char} {l : List Char} (h : isTokenChar c = true) :
    skipWs (c :: l) = c :: l := by
  simp [skipWs, List.dropWhile, tok_not_ws h]

theorem skipCommaWs_tok {c : Char} {l : List Char} (h : isTokenChar c = true) :
    skipCommaWs (c :: l) = c :: l := by
  have hc : (c == ',') = false := by simpa using tok_ne_comma h
  simp [skipCommaWs, List.dropWhile, tok_not_ws h, hc]

theorem skipCommaWs_sp_tok {c : Char} {l : List Char} (h : isTokenChar c = true) :
    skipCommaWs (' ' :: c :: l) = c :: l := by
  have : (isWs ' ' || ' ' == ',') = true := by decide
  simp only [skipCommaWs, List.dropWhile, this]
  exact skipCommaWs_tok h

theorem skipWs_comma (l : List Char) : skipWs (',' :: l) = ',' :: l := by
  simp [skipWs, List.dropWhile, isWs]

/-! ### Parameters -/

theorem renderParam_cons {q : Param} (hq : q.WF) :
    ∃ c t, renderParam q = c :: t ∧ isTokenChar c = true := by
  obtain ⟨c, rest, he, hc⟩ := token_cons hq.1
  exact ⟨c, rest ++ '=' :: quote q.value, by simp [renderParam, he], hc⟩

theorem renderParams_cons (q : Param) (qs : List Param) :
    ∃ t, renderParams (q :: qs) = renderParam q ++ t := by
  cases qs with
  | nil => exact ⟨[], by simp [renderParams]⟩
  | cons q' qs' => exact ⟨_, rfl⟩

theorem startsParam_renderParam {q : Param} (hq : q.WF) (t : List Char) :
    startsParam (renderParam q ++ t) = true := by
  have hn := token_all hq.1
  have hstop : ∀ c, (('=' :: quote q.value ++ t) : List Char).head? = some c →
      isTokenChar c = false := by
    intro c hc; simp at hc; subst hc; decide
  unfold startsParam renderParam
  simp only [List.append_assoc]
  rw [takeWhile_append_stop hn hstop, dropWhile_append_stop hn hstop, token_ne hq.1]
  have hws : isWs '=' = false := by decide
  simp [skipWs, hws]

theorem renderParams_length (ps : List Param) (h : ∀ p ∈ ps, p.WF) :
    ps.length ≤ (renderParams ps).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨c, t, he, _⟩ := renderParam_cons (h p (by simp))
    have ih' := ih (fun q hq => h q (by simp [hq]))
    cases ps with
    | nil => simp [renderParams, he]
    | cons p' ps' =>
      simp only [renderParams, he, List.cons_append, List.length_cons, List.length_append] at ih' ⊢
      omega

/-- After the last parameter, the rest does not continue the parameter list.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def EndsParams (r : List Char) : Prop :=
  ∀ r2, skipWs r = ',' :: r2 → startsParam (skipCommaWs r2) = false

theorem parseParams_render (ps : List Param) (hne : ps ≠ []) (hwf : ∀ p ∈ ps, p.WF)
    (r : List Char) (hr : EndsParams r) :
    ∀ f, ps.length ≤ f → parseParams f (renderParams ps ++ r) = some (ps, skipWs r) := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p qs ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hp := hwf p (by simp)
    cases qs with
    | nil =>
      simp only [renderParams, parseParams, bind, Option.bind, parseParam_render p hp r]
      cases h : skipWs r with
      | nil => rfl
      | cons c r2 =>
        by_cases hc : c = ','
        · subst hc; simp [hr r2 h]
        · simp [hc]
    | cons q qs' =>
      have hq := hwf q (by simp)
      obtain ⟨t, ht⟩ := renderParams_cons q qs'
      obtain ⟨c, u, hcu, hc⟩ := renderParam_cons hq
      have hrest : renderParams (q :: qs') ++ r = c :: (u ++ t ++ r) := by
        rw [ht, hcu]; simp
      have hsp : startsParam (renderParams (q :: qs') ++ r) = true := by
        rw [ht, List.append_assoc]; exact startsParam_renderParam hq _
      have hrec := ih (by simp) (fun x hx => hwf x (by simp [hx])) f' (by simp at hf ⊢; omega)
      show parseParams (f' + 1) ((renderParam p ++ ',' :: ' ' :: renderParams (q :: qs')) ++ r)
        = some (p :: q :: qs', skipWs r)
      simp only [List.append_assoc, List.cons_append]
      simp only [parseParams, bind, Option.bind, parseParam_render p hp, skipWs_comma]
      rw [hrest, skipCommaWs_sp_tok hc, ← hrest, hsp]
      simp [hrec]

/-! ### Challenges -/

/-- What may follow a rendered challenge: the end, or the separator before the
next one.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Sep (t : List Char) : Prop := t = [] ∨ ∃ u, t = ',' :: ' ' :: u

theorem startsParam_renderChallenge {c : Challenge} (hc : c.WF) {t : List Char}
    (ht : Sep t) : startsParam (renderChallenge c ++ t) = false := by
  obtain ⟨hs, ps, hb, hwf, _⟩ := hc
  have hsall := token_all hs
  unfold startsParam renderChallenge
  rw [hb]
  cases ps with
  | nil =>
    have hstop : ∀ x, t.head? = some x → isTokenChar x = false := by
      intro x hx
      rcases ht with rfl | ⟨u, rfl⟩
      · simp at hx
      · simp at hx; subst hx; decide
    simp only [List.append_nil]
    rw [takeWhile_append_stop hsall hstop, dropWhile_append_stop hsall hstop, token_ne hs]
    rcases ht with rfl | ⟨u, rfl⟩
    · rfl
    · simp [skipWs, List.dropWhile, isWs]
  | cons p ps' =>
    have hstop : ∀ x, ((' ' :: renderParams (p :: ps')) ++ t).head? = some x →
        isTokenChar x = false := by
      intro x hx; simp at hx; subst hx; decide
    simp only [List.append_assoc]
    rw [takeWhile_append_stop hsall hstop, dropWhile_append_stop hsall hstop, token_ne hs]
    obtain ⟨u, hu⟩ := renderParams_cons p ps'
    obtain ⟨x, v, hxv, hx⟩ := renderParam_cons (hwf p (by simp))
    rw [hu, hxv]
    have hws : isWs ' ' = true := by decide
    simp only [List.cons_append, skipWs, List.dropWhile, hws]
    simp [tok_not_ws hx, tok_ne_eq hx]

/-- What follows a rendered challenge inside a rendered list: the end, or the
separator and the next rendered challenge.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Follows (t : List Char) : Prop :=
  t = [] ∨ ∃ c' u, c'.WF ∧ Sep u ∧ t = ',' :: ' ' :: (renderChallenge c' ++ u)

theorem renderChallenge_cons {c : Challenge} (hc : c.WF) (u : List Char) :
    ∃ x v, renderChallenge c ++ u = x :: v ∧ isTokenChar x = true := by
  obtain ⟨x, rest, he, hx⟩ := token_cons hc.1
  unfold renderChallenge; rw [he]
  exact ⟨x, _, rfl, hx⟩

theorem endsParams_of_follows {t : List Char} (ht : Follows t) : EndsParams t := by
  intro r2 h
  rcases ht with rfl | ⟨c', u, hc', hu, rfl⟩
  · simp [skipWs] at h
  · rw [skipWs_comma] at h
    injection h with _ h; subst h
    obtain ⟨x, v, hxv, hx⟩ := renderChallenge_cons hc' u
    rw [hxv, skipCommaWs_sp_tok hx, ← hxv]
    exact startsParam_renderChallenge hc' hu

theorem skipWs_follows {t : List Char} (ht : Follows t) : skipWs t = t := by
  rcases ht with rfl | ⟨_, _, _, _, rfl⟩
  · rfl
  · exact skipWs_comma _

theorem parseChallenge_render {c : Challenge} (hc : c.WF) {t : List Char} (ht : Follows t) :
    parseChallenge (renderChallenge c ++ t) = .ok (c, t) := by
  obtain ⟨hs, ps, hb, hwf, hnr⟩ := hc
  have hsall := token_all hs
  unfold parseChallenge renderChallenge
  rw [hb]
  cases ps with
  | nil =>
    have hstop : ∀ x, t.head? = some x → isTokenChar x = false := by
      intro x hx
      rcases ht with rfl | ⟨_, _, _, _, rfl⟩
      · simp at hx
      · simp at hx; subst hx; decide
    simp only [List.append_nil]
    rw [takeWhile_append_stop hsall hstop, dropWhile_append_stop hsall hstop, token_ne hs]
    rcases ht with rfl | ⟨_, _, _, _, rfl⟩
    · cases c; simp_all
    · cases c; simp_all
  | cons p ps' =>
    have hstop : ∀ x, ((' ' :: renderParams (p :: ps')) ++ t).head? = some x →
        isTokenChar x = false := by
      intro x hx; simp at hx; subst hx; decide
    simp only [List.append_assoc]
    rw [takeWhile_append_stop hsall hstop, dropWhile_append_stop hsall hstop, token_ne hs]
    obtain ⟨u, hu⟩ := renderParams_cons p ps'
    obtain ⟨x, v, hxv, hx⟩ := renderParam_cons (hwf p (by simp))
    have hskip : skipWs (' ' :: renderParams (p :: ps') ++ t) = renderParams (p :: ps') ++ t := by
      rw [hu, hxv]
      have hws : isWs ' ' = true := by decide
      simp [skipWs, List.dropWhile, hws, tok_not_ws hx]
    have hsp : startsParam (renderParams (p :: ps') ++ t) = true := by
      rw [hu, List.append_assoc]; exact startsParam_renderParam (hwf p (by simp)) _
    have hlen : (p :: ps').length ≤ (renderParams (p :: ps') ++ t).length + 1 := by
      have := renderParams_length (p :: ps') hwf
      simp only [List.length_append] at this ⊢; omega
    have hpp := parseParams_render (p :: ps') (by simp) hwf t (endsParams_of_follows ht) _ hlen
    have hsf := skipWs_follows ht
    cases c; simp_all

theorem renderList_cons (c : Challenge) (cs : List Challenge) (hcs : cs ≠ []) :
    renderList (c :: cs) = renderChallenge c ++ ',' :: ' ' :: renderList cs := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons _ _ => rfl

theorem renderList_head {cs : List Challenge} (hne : cs ≠ []) (hwf : ∀ c ∈ cs, c.WF) :
    ∃ c u, c.WF ∧ Sep u ∧ renderList cs = renderChallenge c ++ u := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs' =>
    by_cases h : cs' = []
    · subst h; exact ⟨c, [], hwf c (by simp), Or.inl rfl, by simp [renderList]⟩
    · exact ⟨c, _, hwf c (by simp), Or.inr ⟨_, rfl⟩, renderList_cons c cs' h⟩

theorem parseList_render (cs : List Challenge) (hne : cs ≠ []) (hwf : ∀ c ∈ cs, c.WF) :
    ∀ f l, cs.length ≤ f → skipCommaWs l = renderList cs → parseList f l = .ok cs := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c cs' ih =>
    intro f l hf hl
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hc := hwf c (by simp)
    by_cases hcs : cs' = []
    · subst hcs
      have hpc := parseChallenge_render hc (t := []) (Or.inl rfl)
      obtain ⟨x, v, hxv, _⟩ := renderChallenge_cons hc []
      simp only [renderList] at hl
      rw [List.append_nil] at hxv hpc
      simp only [parseList, hl, hxv]
      rw [← hxv, hpc]; rfl
    · obtain ⟨c', u, hc', hu, hrl⟩ := renderList_head hcs (fun x hx => hwf x (by simp [hx]))
      have hfol : Follows (',' :: ' ' :: renderList cs') := Or.inr ⟨c', u, hc', hu, by rw [hrl]⟩
      have hpc := parseChallenge_render hc hfol
      obtain ⟨x, v, hxv, _⟩ := renderChallenge_cons hc (',' :: ' ' :: renderList cs')
      rw [renderList_cons c cs' hcs] at hl
      obtain ⟨y, w, hyw, hy⟩ := renderChallenge_cons hc' u
      have hrec := ih hcs (fun x hx => hwf x (by simp [hx])) f' (' ' :: renderList cs')
        (by simp at hf; omega) (by rw [hrl, hyw, skipCommaWs_sp_tok hy])
      simp only [parseList, hl, hxv]
      rw [← hxv, hpc]
      simp [bind, Except.bind, skipWs_comma, hrec]; rfl

theorem renderList_length (cs : List Challenge) (hwf : ∀ c ∈ cs, c.WF) :
    cs.length ≤ (renderList cs).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have ih' := ih (fun x hx => hwf x (by simp [hx]))
    obtain ⟨x, v, hxv, _⟩ := renderChallenge_cons (hwf c (by simp)) []
    rw [List.append_nil] at hxv
    cases cs with
    | nil => simp [renderList, hxv]
    | cons c' cs' =>
      rw [renderList_cons c _ (by simp), hxv]
      simp only [List.cons_append, List.length_cons, List.length_append] at ih' ⊢
      omega

/-- **The round trip.** Every non-empty list of well-formed parameter-form
challenges parses back to itself. So the challenge a resource server renders is
the challenge a client in this tree reads — not "a similar one". -/
theorem parse_render (cs : List Challenge) (hne : cs ≠ []) (hwf : ∀ c ∈ cs, c.WF) :
    parse (render cs) = .ok cs := by
  unfold parse parseChars render
  rw [String.toList_ofList]
  obtain ⟨c, u, hc, _, hrl⟩ := renderList_head hne hwf
  obtain ⟨x, v, hxv, hx⟩ := renderChallenge_cons hc u
  have hskip : skipCommaWs (renderList cs) = renderList cs := by
    rw [hrl, hxv]; exact skipCommaWs_tok hx
  have hlen := renderList_length cs hwf
  rw [parseList_render cs hne hwf _ _ (by omega) hskip]
  cases cs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-! ## RFC 9110's rules for this header, proved about the code above

Each block is one or two of the RFC's requirements (named by their row in a
requirement catalogue, `rfc9110-11.2-1`), stated over `render` and `parse`
themselves — the functions a resource server and a client call. -/

/-! ### §11.2 — a parameter name occurs at most once per challenge (rfc9110-11.2-1)

The recipient half: whatever `parse` returns has no repeated name in any
challenge (a repeat is `.repeatedParam`, never a choice of copy). The sender
half: `Challenge.WF` demands `noRepeats`, and what `render` writes reads back
with it. -/

theorem parseChallenge_noRepeats {l r : List Char} {c : Challenge}
    (h : parseChallenge l = .ok (c, r)) {ps : List Param} (hb : c.body = .params ps) :
    noRepeats ps = true := by
  unfold parseChallenge at h
  by_cases he : (l.takeWhile isTokenChar).isEmpty = true
  · simp [he] at h
  · simp only [he, Bool.false_eq_true, ite_false] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         first | (cases hb; done) | (injection hb with hb; subst hb; first | assumption | rfl))

theorem parseList_noRepeats : ∀ (f : Nat) (l : List Char) (cs : List Challenge),
    parseList f l = .ok cs → ∀ c ∈ cs, ∀ ps, c.body = .params ps → noRepeats ps = true := by
  intro f
  induction f with
  | zero => intro l cs h; simp [parseList] at h
  | succ f ih =>
    intro l cs h
    unfold parseList at h
    split at h
    · cases h; simp
    · cases hc : parseChallenge (skipCommaWs l) with
      | error e => simp [hc, bind, Except.bind] at h
      | ok v =>
        obtain ⟨c, r⟩ := v
        simp only [hc, bind, Except.bind] at h
        have hc1 : ∀ ps, c.body = .params ps → noRepeats ps = true :=
          fun ps hb => parseChallenge_noRepeats hc hb
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simpa using hc1
        · split at h
          · cases h
          · next cs' hl =>
            simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
            intro x hx ps hb
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hc1 ps hb
            · exact ih _ _ hl x hx ps hb
        · cases h

/-- **Recipient: a parsed challenge never carries a parameter name twice**
(case-insensitively). -/
theorem parse_noRepeats {s : String} {cs : List Challenge} (h : parse s = .ok cs) :
    ∀ c ∈ cs, ∀ ps, c.body = .params ps → noRepeats ps = true := by
  unfold parse parseChars at h
  split at h
  · cases h
  · exact parseList_noRepeats _ _ _ h

/-- **Sender: what `render` writes carries each parameter name once per
challenge**, read by the RFC's grammar (`parse`). -/
theorem render_noRepeats (cs : List Challenge) (hne : cs ≠ []) (hwf : ∀ c ∈ cs, c.WF) :
    ∀ c ∈ cs, ∀ ps, c.body = .params ps → noRepeats ps = true :=
  parse_noRepeats (parse_render cs hne hwf)

/-! ### §5.6.4 — quoted-string (rfc9110-5.6.4-1, 5.6.4-2) and §11.5 (rfc9110-11.5-2)

```
quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE
qdtext        = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text
quoted-pair   = "\" ( HTAB / SP / VCHAR / obs-text )
```

The grammar as data (`QUnit`, `QuotedString`), independent of both `quote` and
`unquoteBody`, so the theorems below compare each to the RFC rather than to the
other. -/

/-- `qdtext`: a quoted-string octet that needs no escape.
`@[expose]`d: RFC 9110 §11's grammar (the challenge and credential syntax),
which the reader and renderer are specified by; clients decide it of literal
characters. -/
@[expose] def isQdText (c : Char) : Bool := isQChar c && c != '"' && c != '\\'

/-- One unit of a quoted-string's content. -/
inductive QUnit where
  /-- `qdtext` -/
  | text (c : Char)
  /-- `quoted-pair`: a backslash, then `c` -/
  | pair (c : Char)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- The unit's bytes on the wire.
`@[expose]`d: §5.6.4's quoted-string units, which `QuotedString` is stated in;
their bodies are their meaning. -/
@[expose] def QUnit.wire : QUnit → List Char
  | .text c => [c]
  | .pair c => ['\\', c]

/-- The unit is in the grammar.
`@[expose]`d: §5.6.4's quoted-string units, which `QuotedString` is stated in;
their bodies are their meaning. -/
@[expose] def QUnit.WF : QUnit → Bool
  | .text c => isQdText c
  | .pair c => isQChar c

/-- The octet the unit stands for: for a quoted-pair, the octet after the
backslash (§5.6.4).
`@[expose]`d: §5.6.4's quoted-string units, which `QuotedString` is stated in;
their bodies are their meaning. -/
@[expose] def QUnit.octet : QUnit → Char
  | .text c => c
  | .pair c => c

/-- `s` is a `quoted-string`.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def QuotedString (s : List Char) : Prop :=
  ∃ us : List QUnit, (∀ u ∈ us, u.WF = true) ∧ s = '"' :: (us.flatMap QUnit.wire ++ ['"'])

/-- How `escape` writes one character. -/
def escapeUnit (c : Char) : QUnit := if c == '"' || c == '\\' then .pair c else .text c

theorem escape_eq (v : List Char) : escape v = (v.map escapeUnit).flatMap QUnit.wire := by
  induction v with
  | nil => rfl
  | cons c cs ih =>
    simp only [escape, List.map_cons, List.flatMap_cons, ih, escapeUnit]
    by_cases h : (c == '"' || c == '\\') = true
    · simp only [h, ite_true, QUnit.wire]
    · simp only [h, Bool.false_eq_true, ite_false, QUnit.wire]

theorem escapeUnit_octet (c : Char) : (escapeUnit c).octet = c := by
  unfold escapeUnit; split <;> rfl

theorem escapeUnit_wf {c : Char} (hc : isQChar c = true) : (escapeUnit c).WF = true := by
  unfold escapeUnit
  by_cases h : (c == '"' || c == '\\') = true
  · simp only [h, ite_true, QUnit.WF, hc]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    simp [QUnit.WF, isQdText, hc, h.1, h.2]

/-- **rfc9110-5.6.4-2: a quoted-pair only where it is necessary.** `escape`
writes a quoted-pair for an octet exactly when `qdtext` cannot carry it —
DQUOTE and backslash — and the octet as itself otherwise. -/
theorem escapeUnit_pair_iff {c : Char} (hc : isQChar c = true) :
    escapeUnit c = .pair c ↔ isQdText c = false := by
  unfold escapeUnit
  by_cases h : (c == '"' || c == '\\') = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> decide
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    simp [isQdText, hc, h.1, h.2]

/-- The same, counted: escaping adds exactly one backslash per DQUOTE or
backslash in the value, and none elsewhere. -/
theorem escape_length (v : List Char) :
    (escape v).length = v.length + v.countP (fun c => c == '"' || c == '\\') := by
  induction v with
  | nil => rfl
  | cons c cs ih =>
    simp only [escape, List.length_append, ih, List.countP_cons, List.length_cons]
    by_cases h : (c == '"' || c == '\\') = true
    · simp only [h, ite_true, List.length_cons, List.length_nil]; omega
    · simp only [h, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]; omega

/-- **rfc9110-11.5-2: the sender generates only the quoted-string syntax.**
Every value `quote` writes is a `quoted-string` of the grammar, standing for
the value itself. -/
theorem quote_quotedString {v : List Char} (hv : v.all isQChar = true) :
    ∃ us : List QUnit, (∀ u ∈ us, u.WF = true) ∧ us.map QUnit.octet = v ∧
      quote v = '"' :: (us.flatMap QUnit.wire ++ ['"']) := by
  refine ⟨v.map escapeUnit, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    exact escapeUnit_wf (List.all_eq_true.mp hv c hc)
  · simp [Function.comp_def, escapeUnit_octet]
  · simp [quote, escape_eq]

/-- Every auth-param `render` writes is `name=quoted-string`: the token form of
the value is never produced. -/
theorem renderParam_quoted {p : Param} (hp : p.WF) :
    ∃ q, renderParam p = p.name ++ '=' :: q ∧ QuotedString q := by
  obtain ⟨us, hus, -, hq⟩ := quote_quotedString hp.2
  exact ⟨quote p.value, rfl, us, hus, hq⟩

theorem unquoteBody_pair (c : Char) (rest : List Char) :
    unquoteBody ('\\' :: c :: rest) =
      if isQChar c then (unquoteBody rest).map (fun (v, r) => (c :: v, r)) else none := by
  simp [unquoteBody]

/-- **rfc9110-5.6.4-1: a recipient reads a quoted-pair as the octet after the
backslash.** Over *any* quoted-string of the grammar — not only the ones
`quote` writes, so `\a` reads as `a` too — the value `parseValue` returns is
the sequence of octets the units stand for. -/
theorem unquoteBody_units (us : List QUnit) (hus : ∀ u ∈ us, u.WF = true) (r : List Char) :
    unquoteBody (us.flatMap QUnit.wire ++ '"' :: r) = some (us.map QUnit.octet, r) := by
  induction us with
  | nil => simp [unquoteBody]
  | cons u us ih =>
    have hu := hus u (by simp)
    have ih' := ih (fun x hx => hus x (by simp [hx]))
    cases u with
    | text c =>
      simp only [QUnit.WF, isQdText, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
      obtain ⟨⟨hq, h1⟩, h2⟩ := hu
      simp only [List.flatMap_cons, QUnit.wire, List.cons_append, List.nil_append,
        List.map_cons, QUnit.octet]
      rw [unquoteBody_plain c _ h1 h2, ite_eq_left (by simp [hq, h2]), ih']
      rfl
    | pair c =>
      simp only [QUnit.WF] at hu
      simp only [List.flatMap_cons, QUnit.wire, List.cons_append, List.nil_append,
        List.map_cons, QUnit.octet]
      rw [unquoteBody_pair, ite_eq_left hu, ih']
      rfl

theorem parseValue_quotedString (us : List QUnit) (hus : ∀ u ∈ us, u.WF = true)
    (r : List Char) :
    parseValue ('"' :: (us.flatMap QUnit.wire ++ '"' :: r)) = some (us.map QUnit.octet, r) := by
  simp only [parseValue]
  exact unquoteBody_units us hus r

/-! ### §5.6.3 — bad whitespace around `=` (rfc9110-5.6.3-4, 5.6.3-5)

`auth-param = token BWS "=" BWS ( token / quoted-string )`. -/

theorem skipWs_ws_append {ws : List Char} (h : ws.all isWs = true) (l : List Char) :
    skipWs (ws ++ l) = skipWs l := by
  induction ws with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [skipWs, List.cons_append, List.dropWhile_cons, h.1, ite_true] at ih ⊢
    exact ih h.2

/-- **rfc9110-5.6.3-5: the recipient removes BWS before interpreting the
parameter.** A parameter with any run of SP/HTAB on either side of `=` parses
to exactly what it parses to without them. -/
theorem parseParam_bws (n ws1 ws2 t : List Char) (hn : isToken n = true)
    (h1 : ws1.all isWs = true) (h2 : ws2.all isWs = true) :
    parseParam (n ++ ws1 ++ '=' :: (ws2 ++ t)) = parseParam (n ++ '=' :: t) := by
  have hnall := token_all hn
  have hstop1 : ∀ x, (ws1 ++ '=' :: (ws2 ++ t)).head? = some x → isTokenChar x = false := by
    intro x hx
    cases ws1 with
    | nil => simp at hx; subst hx; decide
    | cons w ws =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx; subst hx
      simp only [List.all_cons, Bool.and_eq_true] at h1
      cases hx : isTokenChar w
      · rfl
      · exact absurd h1.1 (by rw [tok_not_ws hx]; decide)
  have hstop2 : ∀ x, ('=' :: t : List Char).head? = some x → isTokenChar x = false := by
    intro x hx; simp at hx; subst hx; decide
  unfold parseParam
  rw [List.append_assoc, takeWhile_append_stop hnall hstop1, dropWhile_append_stop hnall hstop1,
    takeWhile_append_stop hnall hstop2, dropWhile_append_stop hnall hstop2, skipWs_ws_append h1]
  have heq : isWs '=' = false := by decide
  simp only [token_ne hn, Bool.false_eq_true, ite_false]
  simp only [skipWs, List.dropWhile_cons, heq, Bool.false_eq_true, ite_false]
  rw [show List.dropWhile isWs (ws2 ++ t) = skipWs (ws2 ++ t) from rfl, skipWs_ws_append h2]
  rfl

/-- **rfc9110-5.6.3-4: the sender generates no BWS.** `renderParam` writes the
name (token characters, none of them whitespace), `=`, and the opening quote,
adjacent. -/
theorem renderParam_noBWS {p : Param} (hp : p.WF) :
    (∃ q, renderParam p = p.name ++ '=' :: '"' :: q) ∧ p.name.all (fun c => !isWs c) = true := by
  refine ⟨⟨escape p.value ++ ['"'], rfl⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  simp [tok_not_ws (List.all_eq_true.mp (token_all hp.1) c hc)]

/-! ### §5.6.1.1 — no empty list elements generated (rfc9110-5.6.1.1-1)

`WWW-Authenticate = #challenge` and `#auth-param` are lists; `render` writes
each as its non-empty elements joined by `", "`. -/

theorem renderParam_ne_nil (p : Param) : renderParam p ≠ [] := by
  simp [renderParam]

theorem renderChallenge_ne_nil {c : Challenge} (hc : c.WF) : renderChallenge c ≠ [] := by
  obtain ⟨x, v, hxv, -⟩ := renderChallenge_cons hc []
  rw [List.append_nil] at hxv; rw [hxv]; simp

theorem renderParams_eq (ps : List Param) :
    renderParams ps = [',', ' '].intercalate (ps.map renderParam) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [renderParams]
    | cons q qs =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, ← List.map_cons, ← ih]
      simp [renderParams]

theorem renderList_eq (cs : List Challenge) :
    renderList cs = [',', ' '].intercalate (cs.map renderChallenge) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [renderList]
    | cons d ds =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, ← List.map_cons, ← ih]
      simp [renderList]

/-- **The challenge list `render` writes has no empty element**, and neither has
any challenge's parameter list. -/
theorem render_no_empty_elements (cs : List Challenge) (hwf : ∀ c ∈ cs, c.WF) :
    render cs = String.ofList ([',', ' '].intercalate (cs.map renderChallenge)) ∧
    (∀ c ∈ cs, renderChallenge c ≠ []) ∧
    (∀ c ∈ cs, ∀ ps, c.body = .params ps →
      renderParams ps = [',', ' '].intercalate (ps.map renderParam) ∧ ∀ p ∈ ps, renderParam p ≠ []) :=
  ⟨by rw [render, renderList_eq], fun c hc => renderChallenge_ne_nil (hwf c hc),
   fun _ _ ps _ => ⟨renderParams_eq ps, fun p _ => renderParam_ne_nil p⟩⟩

/-! ### §5.6.1.2 — empty list elements are parsed and ignored (rfc9110-5.6.1.2-1, -2)

A recipient "MUST parse and ignore a reasonable number of empty list elements"
and "MUST accept lists that satisfy" `#element => [ element ] *( OWS "," OWS [
element ] )`. Both list levels skip any run of commas and whitespace through
the one function `skipCommaWs`: before the first challenge and after each
comma between challenges (`parseList`), and after each comma between
parameters (`parseParams`). "Reasonable number": every run, of any length —
the parser is linear (each skipped character is consumed once), so a long run
costs its length and nothing more. -/

/-- `skipCommaWs` erases a prefix of commas and whitespace, whatever follows. -/
theorem skipCommaWs_append {pre : List Char} (hpre : pre.all (fun c => isWs c || c == ',') = true)
    (l : List Char) : skipCommaWs (pre ++ l) = skipCommaWs l := by
  induction pre with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpre
    simp only [skipCommaWs, List.cons_append, List.dropWhile_cons, hpre.1, ite_true] at ih ⊢
    exact ih hpre.2

/-- **Empty elements before a challenge are ignored**: a challenge list read
after any run of commas and whitespace is the list read without it. `parseList`
calls itself after every comma between challenges, so this covers every
position of the list, not only its start. -/
theorem parseList_empty_elements (f : Nat) {pre : List Char}
    (hpre : pre.all (fun c => isWs c || c == ',') = true) (l : List Char) :
    parseList (f + 1) (pre ++ l) = parseList (f + 1) l := by
  simp only [parseList, skipCommaWs_append hpre]

/-- **And between parameters**: after the comma that follows a parameter, the
next parameter is looked for past any run of commas and whitespace. -/
theorem parseParams_empty_elements (f : Nat) (l : List Char) (p : Param) (r : List Char)
    (hp : parseParam l = some (p, r)) {pre : List Char}
    (hpre : pre.all (fun c => isWs c || c == ',') = true) (rest : List Char)
    (hr : skipWs r = ',' :: (pre ++ rest)) :
    parseParams (f + 1) l =
      if startsParam (skipCommaWs rest) then
        (parseParams f (skipCommaWs rest)).map fun (ps, r4) => (p :: ps, r4)
      else some ([p], skipWs r) := by
  simp only [parseParams, hp, Option.bind_eq_bind, Option.bind_some, hr, skipCommaWs_append hpre]
  split
  · cases parseParams f (skipCommaWs rest) <;> rfl
  · rfl

/-! ## Quoted-string characters and repeated names, pinned

`isQChar` and `noRepeats` are definitions whose boundaries the round trip does
not see (the renderer and the reader move together). RFC 9110 §5.6.4 gives the
class (`HTAB / SP / %x21-7E / obs-text`, obs-text being `%x80-FF`); §11.2 says
a parameter name occurs once in a challenge, wherever the repeat stands.

TheoDD-comment-required: regression theorem added — `isQChar_edges`,
`noRepeats_iff`, found by mutation (a class admitting CTLs, one admitting
U+0100, and a `noRepeats` comparing only neighbours all built cleanly before),
and each fails under its mutation (checked). -/

/-- The quoted-string class at its edges: NUL and the C0 controls out, HTAB
and SP in, `~` in, DEL out, `0x80` and `0xFF` in, `0x100` (no byte) out. -/
theorem isQChar_edges :
    isQChar '\x00' = false ∧ isQChar '\x01' = false ∧ isQChar '\x08' = false
    ∧ isQChar '\t' = true ∧ isQChar '\n' = false ∧ isQChar '\x1f' = false
    ∧ isQChar ' ' = true ∧ isQChar '~' = true ∧ isQChar '\x7f' = false
    ∧ isQChar (Char.ofNat 0x80) = true ∧ isQChar (Char.ofNat 0xFF) = true
    ∧ isQChar (Char.ofNat 0x100) = false := by decide

/-- **No name repeats, anywhere**: `noRepeats` holds exactly when every pair of
parameters, not only neighbours, has distinct names (case-insensitively). -/
theorem noRepeats_iff (ps : List Param) :
    noRepeats ps = true ↔ ps.Pairwise (fun p q => sameName p.name q.name = false) := by
  induction ps with
  | nil => simp [noRepeats]
  | cons p ps ih => simp [noRepeats, List.pairwise_cons, ih, List.all_eq_true]

/-! ## Vectors

Concrete headers, evaluated at build time. The first is MCP 2026-07-28's own
example ("Scope Selection Strategy"), the second its insufficient-scope one,
the third RFC 9110 §11.6.1's multi-challenge example. -/

private def ok? {α : Type} : Except Error α → Option α
  | .ok a => some a
  | .error _ => none

private def err? {α : Type} : Except Error α → Option Error
  | .ok _ => none
  | .error e => some e

private def bearerOf (s : String) : Option Challenge :=
  match parse s with
  | .ok cs => cs.find? (·.isScheme "bearer")
  | .error _ => none

#guard (bearerOf "Bearer resource_metadata=\"https://mcp.example.com/.well-known/oauth-protected-resource\", scope=\"files:read\"").bind (·.param? "resource_metadata")
  == some "https://mcp.example.com/.well-known/oauth-protected-resource"
#guard (bearerOf "Bearer error=\"insufficient_scope\", scope=\"files:write\", resource_metadata=\"https://x.example/.well-known/oauth-protected-resource\", error_description=\"File write permission required\"").bind (·.param? "ERROR")
  == some "insufficient_scope"
#guard (ok? (parse "Basic realm=\"simple\", Newauth realm=\"apps\", type=1, title=\"Login to \\\"apps\\\"\"")).map List.length == some 2
#guard (match parse "Newauth realm=\"apps\", type=1, title=\"Login to \\\"apps\\\"\"" with
  | .ok [c] => c.param? "title" == some "Login to \"apps\""
  | _ => false)
-- A token68 challenge beside a Bearer one: survived, not refused.
#guard (bearerOf "Negotiate abc==, Bearer realm=\"r\"").bind (·.param? "realm") == some "r"
-- A parameter given twice (case-insensitively) is refused, not resolved.
#guard err? (parse "Bearer resource_metadata=\"https://a.example/\", Resource_Metadata=\"https://evil.example/\"") == some .repeatedParam
-- Empty list elements and odd whitespace are tolerated (#rule, BWS).
#guard (bearerOf ", ,Bearer   realm = \"r\" ,").bind (·.param? "realm") == some "r"
#guard err? (parse "") == some .empty
#guard err? (parse "Bearer realm=\"unterminated") == some .malformed
-- `realm=` is a well-formed token68, so this is a token68 challenge: no `realm`.
#guard ok? (parse "Bearer realm=") == some [⟨"Bearer".toList, .token68 "realm=".toList⟩]
#guard err? (parse "Bearer realm=\"x\" junk") == some .malformed
-- A bare scheme is a challenge with no parameters.
#guard ok? (parse "Bearer") == some [⟨"Bearer".toList, .params []⟩]
-- A quoted-pair that need not have been one reads as its octet (§5.6.4).
#guard (bearerOf "Bearer realm=\"a\\b\"").bind (·.param? "realm") == some "ab"
-- BWS on both sides of `=`, spaces and tabs (§5.6.3).
#guard (bearerOf "Bearer realm \t= \t\"r\"").bind (·.param? "realm") == some "r"
-- `render` quotes even a token value, and escapes only `"` and `\`.
#guard render [⟨"Bearer".toList, .params [⟨"realm".toList, "a'b".toList⟩, ⟨"x".toList, "\"\\".toList⟩]⟩]
  == "Bearer realm=\"a'b\", x=\"\\\"\\\\\""
-- The renderer's output, read back: quoting and escaping are inverse.
#guard ok? (parse (render [⟨"Bearer".toList, .params [⟨"error_description".toList, "a \"quoted\\ value".toList⟩]⟩]))
  == some [⟨"Bearer".toList, .params [⟨"error_description".toList, "a \"quoted\\ value".toList⟩]⟩]

end AuthHeaders.WwwAuthenticate
