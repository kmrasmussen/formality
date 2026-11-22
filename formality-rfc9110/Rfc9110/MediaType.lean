-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9110
public import Spec
public meta import Spec

public section

/-!
# RFC 9110 §8.3.1 — a media type as RECEIVED

`Rfc9110.MediaType` (in `Rfc9110`) is what this stack SENDS: a closed list of
spellings, each written in exactly one place. This module is the other
direction — what a peer sent us in `Content-Type` — and it exists because the
absence of a reader was being filled at call sites with

```lean
if ct.startsWith "text/event-stream" then …          -- an MCP client, 2026-11
```

which is wrong in both directions at once: `text/event-streamx` is accepted
(a different media type, read as an event stream), and `Text/Event-Stream` is
refused, though §8.3.1 says "the type and subtype tokens are
case-insensitive". A string prefix is not a media type.

TheoDD-comment-required: regression theorem added — `eventStreamSpec`, a
`Formality.Spec` whose `Formality.Spec.counter` is that prefix check, refuted on
`text/event-streamx`; and `prefix_refuses_uppercase`, the other direction.
Mutation table M1–M7 in `tool/mutations.sh`.

## The grammar (RFC 9110 §8.3.1, §5.6.6, §5.6.4, §5.6.3, §5.6.2)

```
media-type      = type "/" subtype parameters
type            = token
subtype         = token
parameters      = *( OWS ";" OWS [ parameter ] )
parameter       = parameter-name "=" parameter-value
parameter-name  = token
parameter-value = ( token / quoted-string )
quoted-string   = DQUOTE *( qdtext / quoted-pair ) DQUOTE
qdtext          = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text
quoted-pair     = "\" ( HTAB / SP / VCHAR / obs-text )
OWS             = *( SP / HTAB )
```

`parse?` accepts exactly this grammar, with no leading or trailing
whitespace: its input is a field VALUE, which §5.5 defines without them (the
message parser strips them, RFC 9112 §5). Whitespace around `=` is refused
(§5.6.6: "Parameters do not allow whitespace (not even 'bad' whitespace)
around the '=' character").

## The value is normalised, so equal media types are equal values

* `type` and `subtype` are lowercased (§8.3.1, case-insensitive);
* parameter names are lowercased (§5.6.6, case-insensitive);
* parameter values are stored unquoted (§5.6.6: "The quoted and unquoted
  values are equivalent"; §5.6.4: a quoted-pair is "replaced by the octet
  following the backslash"). Their case is kept: whether it matters "depend[s]
  on the semantics of the parameter name" (§5.6.6), which this layer does not
  know. `charset?` is the one named accessor, and lowercases, since charset
  names are matched case-insensitively (§8.3.2).

`Received` carries its invariant as a field (`wellFormed … = true`), so a
value that is not the normal form of some media type has no inhabitant, and
`render` always writes a string `parse?` reads back to the same value
(`parse_render`).

## Duplicate parameters are refused — correctness, not a strengthening

RFC 6838 §4.3: *"It is an error for a specific parameter to be specified more
than once."* A conforming sender therefore never sends `charset=a;
Charset=b`, and refusing it costs no conforming peer. It also denies a parser
differential: first-wins and last-wins readers decode one body two ways, and a
charset disagreement is how text becomes markup. The check is on the
lowercased names, so charset and Charset are the same parameter.

The same RFC: "no meaning is attached to the order in which they appear".
`Received` keeps the order as received (it is what `render` writes back);
equality of values is therefore order-sensitive, which is stricter than the
RFC's equivalence. Nothing here compares parameter lists; a caller that does
should compare them as sets.

## obs-text over a `String`

`obs-text` is the octets `%x80-FF`. A `String` holds characters, not octets,
so here every character at or above U+0080 counts as obs-text inside a
quoted-string. That is sound whichever way the field was decoded: as
Latin-1 each character is one such octet; as UTF-8 each is several, every one
of them `%x80-FF`. Outside a quoted-string non-ASCII is never a tchar, so it
is refused, as the grammar says.

## Totality

`scanToken` and `params` are structurally recursive (the latter is a
character-at-a-time machine over `Scan`, every step consuming one character),
so the reader returns `some` or `none` on every input by definition, and the
kernel evaluates it — the vectors below are `decide +kernel`, not `#eval`.
-/

namespace Rfc9110

/-! ## Characters -/

/-- ASCII case folding: A–Z to a–z, every other character unchanged.
Spelled out letter by letter rather than by arithmetic on code points, so
that every fact about it below is a finite case split the kernel checks. It is
meant to be `Char.toLower` (also ASCII-only); that equality is not proved
here — `Char.toLower` computes on `UInt32` code points — and nothing below
depends on it.
`@[expose]`d: RFC 9110's grammar (§5.6.3, §5.6.4), which the normal form's
invariant `wellFormed` is stated in; a literal `Received` decides it. -/
@[expose] def lowerAscii : Char → Char
  | 'A' => 'a' | 'B' => 'b' | 'C' => 'c' | 'D' => 'd' | 'E' => 'e' | 'F' => 'f'
  | 'G' => 'g' | 'H' => 'h' | 'I' => 'i' | 'J' => 'j' | 'K' => 'k' | 'L' => 'l'
  | 'M' => 'm' | 'N' => 'n' | 'O' => 'o' | 'P' => 'p' | 'Q' => 'q' | 'R' => 'r'
  | 'S' => 's' | 'T' => 't' | 'U' => 'u' | 'V' => 'v' | 'W' => 'w' | 'X' => 'x'
  | 'Y' => 'y' | 'Z' => 'z'
  | c => c

/-- `OWS = *( SP / HTAB )`, one character of it.
`@[expose]`d: RFC 9110's grammar (§5.6.3, §5.6.4), which the normal form's
invariant `wellFormed` is stated in; a literal `Received` decides it. -/
@[expose] def isOws (c : Char) : Bool := c == ' ' || c == '\t'

/-- What may follow a backslash in a `quoted-pair`, and so what a value may
hold once unquoted: `HTAB / SP / VCHAR / obs-text` (§5.6.4). Excludes every
control but HTAB — CR, LF and NUL above all — and DEL.
`@[expose]`d: RFC 9110's grammar (§5.6.3, §5.6.4), which the normal form's
invariant `wellFormed` is stated in; a literal `Received` decides it. -/
@[expose] def isQuotable (c : Char) : Bool :=
  c == '\t' || (' ' ≤ c && c ≤ '~') || c.toNat ≥ 0x80

/-- qdtext (§5.6.4): a quotable character other than `"` and `\`, which
must be escaped.
`@[expose]`d: RFC 9110's grammar (§5.6.3, §5.6.4), which the normal form's
invariant `wellFormed` is stated in; a literal `Received` decides it. -/
@[expose] def isQdText (c : Char) : Bool :=
  isQuotable c && c != '"' && c != '\\'

/-- Is this list already in ASCII lower case?
`@[expose]`d: RFC 9110's grammar (§5.6.3, §5.6.4), which the normal form's
invariant `wellFormed` is stated in; a literal `Received` decides it. -/
@[expose] def isFolded (l : List Char) : Bool := l.all fun c => lowerAscii c == c

/-! ### Facts about the characters

Every one is the same argument: a character is either one of the 26 upper-case
letters — a finite set the kernel checks the fact on — or `lowerAscii` leaves
it alone, and the fact is about one character twice. -/

/-- The 26 characters `lowerAscii` moves. -/
def upperLetters : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

theorem lowerAscii_cases (c : Char) : c ∈ upperLetters ∨ lowerAscii c = c := by
  by_cases h : c ∈ upperLetters
  · exact .inl h
  · right; unfold lowerAscii; split <;> first | rfl | exact absurd (by decide) h

theorem lowerAscii_lowerAscii (c : Char) : lowerAscii (lowerAscii c) = lowerAscii c := by
  rcases lowerAscii_cases c with h | h
  · exact (by decide : ∀ c ∈ upperLetters, lowerAscii (lowerAscii c) = lowerAscii c) c h
  · rw [h, h]

theorem isTokenChar_lowerAscii (c : Char) : isTokenChar (lowerAscii c) = isTokenChar c := by
  rcases lowerAscii_cases c with h | h
  · exact (by decide : ∀ c ∈ upperLetters, isTokenChar (lowerAscii c) = isTokenChar c) c h
  · rw [h]

theorem isOws_lowerAscii (c : Char) : isOws (lowerAscii c) = isOws c := by
  rcases lowerAscii_cases c with h | h
  · exact (by decide : ∀ c ∈ upperLetters, isOws (lowerAscii c) = isOws c) c h
  · rw [h]

theorem isQuotable_lowerAscii (c : Char) : isQuotable (lowerAscii c) = isQuotable c := by
  rcases lowerAscii_cases c with h | h
  · exact (by decide : ∀ c ∈ upperLetters, isQuotable (lowerAscii c) = isQuotable c) c h
  · rw [h]

theorem isQdText_lowerAscii (c : Char) : isQdText (lowerAscii c) = isQdText c := by
  rcases lowerAscii_cases c with h | h
  · exact (by decide : ∀ c ∈ upperLetters, isQdText (lowerAscii c) = isQdText c) c h
  · rw [h]

/-- The non-letters the grammar dispatches on are fixed points that nothing
else folds onto. -/
theorem lowerAscii_eq_delim (c : Char) (d : Char)
    (hd : d = '/' ∨ d = ';' ∨ d = '=' ∨ d = '"' ∨ d = '\\') :
    (lowerAscii c = d ↔ c = d) := by
  rcases lowerAscii_cases c with h | h
  · have := (by decide : ∀ c ∈ upperLetters, ∀ d ∈ ['/', ';', '=', '"', '\\'],
      (lowerAscii c = d ↔ c = d)) c h d
    exact this (by rcases hd with h | h | h | h | h <;> subst h <;> decide)
  · rw [h]

theorem not_tchar_ws {c : Char} (h : isTokenChar c = true) : isOws c = false := by
  unfold isOws
  by_cases h1 : c = ' '
  · subst h1; revert h; decide
  by_cases h2 : c = '\t'
  · subst h2; revert h; decide
  simp [h1, h2]

theorem tchar_ne {c : Char} (h : isTokenChar c = true) (d : Char)
    (hd : d = '/' ∨ d = ';' ∨ d = '=' ∨ d = '"' ∨ d = '\\') : c ≠ d := by
  rintro rfl; rcases hd with h' | h' | h' | h' | h' <;> subst h' <;> revert h <;> decide

/-! ## The value -/

/-- The well-formedness of a received media type's normal form: type and
subtype are lowercase tokens; each parameter name is a lowercase token, and
names are pairwise distinct (RFC 6838 §4.3); each value is something a
quoted-string can carry.
`@[expose]`d: the normal form's invariant, a field of `Received`: a literal
`Received` is built with `by decide` on it. -/
@[expose] def wellFormed (type subtype : List Char) (params : List (List Char × List Char)) : Bool :=
  isToken type && isFolded type && isToken subtype && isFolded subtype &&
  params.all (fun p => isToken p.1 && isFolded p.1 && p.2.all isQuotable) &&
  decide (params.map Prod.fst).Nodup

namespace MediaType

/-- A media type as received in `Content-Type`, in normal form: the
type and subtype lowercased, parameter names lowercased, values unquoted.
The invariant is a field, so every `Received` is the reading of some
field value (`parse_render`). -/
structure Received where
  /-- The top-level type, lowercased: text of `Text/HTML`. -/
  type : List Char
  /-- The subtype, lowercased. -/
  subtype : List Char
  /-- `(name, value)` in the order received; names lowercased and distinct,
  values unquoted with their case kept. -/
  params : List (List Char × List Char)
  /-- The normal form's invariant. -/
  wf : wellFormed type subtype params = true

namespace Received

theorem ext' {a b : Received} (h₁ : a.type = b.type) (h₂ : a.subtype = b.subtype)
    (h₃ : a.params = b.params) : a = b := by
  cases a; cases b; simp_all

instance : DecidableEq Received := fun a b =>
  if h : a.type = b.type ∧ a.subtype = b.subtype ∧ a.params = b.params then
    isTrue (ext' h.1 h.2.1 h.2.2)
  else isFalse (fun e => h (e ▸ ⟨rfl, rfl, rfl⟩))

/-- `type "/" subtype`, as characters. -/
def essenceChars (r : Received) : List Char := r.type ++ '/' :: r.subtype

/-- `type/subtype`, lowercase, without parameters: what a dispatch compares. -/
def essence (r : Received) : String := String.ofList r.essenceChars

/-- **Is this the media type the stack names `m`?** Compares essences —
parameters play no part, and case none (the received essence is lowercase
by construction, `m`'s is folded here). The call site names a constructor,
so the spelling `text/event-stream` lives only in `MediaType.essence`. -/
def is (r : Received) (m : MediaType) : Bool :=
  r.essenceChars == m.essence.toList.map lowerAscii

/-- The charset parameter, lowercased: charset names are matched
case-insensitively (§8.3.2). `none` when absent. -/
def charset? (r : Received) : Option String :=
  (r.params.lookup "charset".toList).map fun v => String.ofList (v.map lowerAscii)

end Received

/-! ## The reader -/

/-- Read a `token`, folding its case; stop at the first non-tchar. -/
def scanToken : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r =>
    if isTokenChar c then
      let p := scanToken r
      (lowerAscii c :: p.1, p.2)
    else ([], c :: r)

/-- Where the parameter machine is. Each state is a point in
`*( OWS ";" OWS [ parameter ] )`. -/
inductive Scan where
  /-- At the start of parameters, or right after a complete parameter: the
  input may end here, or continue with `OWS ";"`. -/
  | gap
  /-- Inside the OWS before a `";"`: a `";"` must come (the field value
  has no trailing whitespace). -/
  | ows
  /-- After `";"`: OWS, then an optional parameter. -/
  | semi
  /-- Inside a `parameter-name` (lowercased so far). -/
  | name (acc : List Char)
  /-- Right after `"="`. -/
  | value (name : List Char)
  /-- Inside a token value. -/
  | token (name acc : List Char)
  /-- Inside a quoted-string (the unquoted value so far). -/
  | quoted (name acc : List Char)
  /-- Right after a backslash inside a quoted-string. -/
  | escape (name acc : List Char)

/-- parameters, one character per step. Structurally recursive: every
recursive call is on the tail. -/
def params : Scan → List Char → Option (List (List Char × List Char))
  | .gap, [] => some []
  | .semi, [] => some []
  | .token n v, [] => some [(n, v)]
  | .ows, [] | .name _, [] | .value _, [] | .quoted _ _, [] | .escape _ _, [] => none
  | .gap, c :: r | .ows, c :: r =>
    if isOws c then params .ows r
    else if c = ';' then params .semi r
    else none
  | .semi, c :: r =>
    if isOws c then params .semi r
    else if c = ';' then params .semi r
    else if isTokenChar c then params (.name [lowerAscii c]) r
    else none
  | .name n, c :: r =>
    if c = '=' then params (.value n) r
    else if isTokenChar c then params (.name (n ++ [lowerAscii c])) r
    else none
  | .value n, c :: r =>
    if c = '"' then params (.quoted n []) r
    else if isTokenChar c then params (.token n [c]) r
    else none
  | .token n v, c :: r =>
    if isTokenChar c then params (.token n (v ++ [c])) r
    else if isOws c then (params .ows r).map ((n, v) :: ·)
    else if c = ';' then (params .semi r).map ((n, v) :: ·)
    else none
  | .quoted n v, c :: r =>
    if c = '"' then (params .gap r).map ((n, v) :: ·)
    else if c = '\\' then params (.escape n v) r
    else if isQdText c then params (.quoted n (v ++ [c])) r
    else none
  | .escape n v, c :: r =>
    if isQuotable c then params (.quoted n (v ++ [c])) r
    else none

/-- After `type "/"`: the subtype, then parameters. The parts are checked
against `wellFormed` once more as the value is built — the reader's own
output is the one place the invariant is established, so it is established
by a check rather than by a proof about the machine, and costs a pass over a
few dozen characters. -/
def parseSub (t r : List Char) : Option Received :=
  match params .gap (scanToken r).2 with
  | some ps =>
    if h : wellFormed t (scanToken r).1 ps = true then some ⟨t, (scanToken r).1, ps, h⟩
    else none
  | none => none

/-- `media-type`, over characters. -/
def parseChars (l : List Char) : Option Received :=
  match (scanToken l).2 with
  | c :: r => if c = '/' then parseSub (scanToken l).1 r else none
  | [] => none

/-- **Read a received media type** — the value of a `Content-Type` field.
`none` for anything outside the grammar, and for a repeated parameter. -/
def parse? (s : String) : Option Received := parseChars s.toList

/-! ## The writer -/

/-- A quoted-string's content: `"` and `\` escaped, nothing else (§5.6.4: a
sender SHOULD NOT generate a quoted-pair except where necessary). -/
def quoteBody : List Char → List Char
  | [] => []
  | c :: r => if c = '"' ∨ c = '\\' then '\\' :: c :: quoteBody r else c :: quoteBody r

/-- A value as a token when it is one, else as a quoted-string (§5.6.6:
the two are equivalent; the token is the shorter). -/
def renderValue (v : List Char) : List Char :=
  if isToken v then v else '"' :: quoteBody v ++ ['"']

/-- `; name=value`, the OWS as one SP (§5.6.3: "a sender SHOULD generate the
optional whitespace as a single SP"), the same spelling `MediaType.render`
uses. -/
def renderParam (p : List Char × List Char) : List Char :=
  ';' :: ' ' :: p.1 ++ '=' :: renderValue p.2

def renderParams : List (List Char × List Char) → List Char
  | [] => []
  | p :: ps => renderParam p ++ renderParams ps

namespace Received

/-- The canonical spelling, as characters. -/
def renderChars (r : Received) : List Char :=
  r.type ++ '/' :: (r.subtype ++ renderParams r.params)

/-- The canonical spelling: lowercase essence, `; name=value`, values as
tokens where they can be. -/
def render (r : Received) : String := String.ofList r.renderChars

end Received

/-! ## Round trip: `parse? ∘ render = some` -/

/-- A token followed by something that cannot extend it is read whole. -/
theorem scanToken_append (t rest : List Char)
    (ht : t.all isTokenChar = true) (hf : isFolded t = true)
    (hr : ∀ c r', rest = c :: r' → isTokenChar c = false) :
    scanToken (t ++ rest) = (t, rest) := by
  induction t with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c r' => simp [scanToken, hr c r' rfl]
  | cons c t ih =>
    simp only [List.all_cons, Bool.and_eq_true, isFolded, beq_iff_eq] at ht hf
    have := ih ht.2 (by simpa [isFolded] using hf.2)
    simp [scanToken, ht.1, this, hf.1]

/-- What may follow a parameter's value: the end, or the next `";"`. -/
def Stops (rest : List Char) : Prop := rest = [] ∨ ∃ r', rest = ';' :: r'

theorem stops_renderParams (ps : List (List Char × List Char)) : Stops (renderParams ps) := by
  cases ps with
  | nil => exact .inl rfl
  | cons p ps =>
    exact .inr ⟨' ' :: (p.1 ++ '=' :: (renderValue p.2 ++ renderParams ps)),
      by simp [renderParams, renderParam]⟩

theorem params_name (n acc y : List Char) (hn : n.all isTokenChar = true)
    (hf : isFolded n = true) :
    params (.name acc) (n ++ '=' :: y) = params (.value (acc ++ n)) y := by
  induction n generalizing acc with
  | nil => simp [params]
  | cons c n ih =>
    simp only [List.all_cons, Bool.and_eq_true, isFolded, beq_iff_eq] at hn hf
    have hne : c ≠ '=' := tchar_ne hn.1 '=' (by simp)
    simp [params, hne, hn.1, hf.1, ih (acc ++ [c]) hn.2 (by simpa [isFolded] using hf.2)]

theorem params_token (n acc v rest : List Char) (hv : v.all isTokenChar = true) :
    params (.token n acc) (v ++ rest) = params (.token n (acc ++ v)) rest := by
  induction v generalizing acc with
  | nil => simp
  | cons c v ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp [params, hv.1, ih (acc ++ [c]) hv.2]

theorem params_gap_semi (r : List Char) : params .gap (';' :: r) = params .semi r := by
  simp [params, isOws]

theorem params_token_end (n v rest : List Char) (hs : Stops rest) :
    params (.token n v) rest = (params .gap rest).map ((n, v) :: ·) := by
  rcases hs with rfl | ⟨r', rfl⟩
  · simp [params]
  · simp [params, isOws, isTokenChar]

theorem params_quoted (n acc v rest : List Char) (hv : v.all isQuotable = true) :
    params (.quoted n acc) (quoteBody v ++ '"' :: rest)
      = (params .gap rest).map ((n, acc ++ v) :: ·) := by
  induction v generalizing acc with
  | nil => simp [quoteBody, params]
  | cons c v ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    by_cases hq : c = '"' ∨ c = '\\'
    · rcases hq with rfl | rfl <;>
        simp [quoteBody, params, ih (acc ++ _) hv.2, hv.1]
    · have h1 : c ≠ '"' := fun h => hq (.inl h)
      have h2 : c ≠ '\\' := fun h => hq (.inr h)
      have hqd : isQdText c = true := by simp [isQdText, hv.1, h1, h2]
      simp [quoteBody, params, h1, h2, hqd, ih (acc ++ [c]) hv.2]

theorem params_value (n v rest : List Char) (hv : v.all isQuotable = true) (hs : Stops rest) :
    params (.value n) (renderValue v ++ rest) = (params .gap rest).map ((n, v) :: ·) := by
  unfold renderValue
  by_cases ht : isToken v = true
  · simp only [ht, ite_true]
    simp only [isToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ht
    obtain ⟨hne, hall⟩ := ht
    obtain ⟨d, v', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hd : d ≠ '"' := tchar_ne hall.1 '"' (by simp)
    simp [params, hd, hall.1, params_token n [d] v' rest hall.2, params_token_end _ _ _ hs]
  · simp only [ht, Bool.false_eq_true, ite_false, List.cons_append, List.append_assoc]
    simp [params, params_quoted n [] v rest hv]

theorem params_render (ps : List (List Char × List Char))
    (h : ps.all (fun p => isToken p.1 && isFolded p.1 && p.2.all isQuotable) = true) :
    params .gap (renderParams ps) = some ps := by
  induction ps with
  | nil => simp [renderParams, params]
  | cons p ps ih =>
    obtain ⟨n, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hn, hf⟩, hv⟩, hps⟩ := h
    simp only [isToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
    obtain ⟨hne, hall⟩ := hn
    obtain ⟨c, n', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [isFolded, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hf
    have hc1 : isOws c = false := not_tchar_ws hall.1
    have hc2 : c ≠ ';' := tchar_ne hall.1 ';' (by simp)
    simp only [renderParams, renderParam, List.cons_append, List.append_assoc]
    rw [params_gap_semi]
    simp only [params, isOws, beq_self_eq_true, Bool.true_or, ite_true]
    have hc1' : (c == ' ' || c == '\t') = false := hc1
    simp only [hc1', hc2, hall.1, hf.1, Bool.false_eq_true, ite_false, ite_true]
    rw [params_name n' [c] _ hall.2 (by simpa [isFolded] using hf.2)]
    rw [params_value _ v _ hv (stops_renderParams ps), ih hps]
    simp

/-- **`parse?` reads back what `render` writes**, for every received value:
the normal form is a fixed point, and nothing is lost in either direction. -/
theorem parse_render (r : Received) : parse? r.render = some r := by
  obtain ⟨t, s, ps, wf⟩ := r
  have wf' := wf
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at wf'
  obtain ⟨⟨⟨⟨⟨ht, hft⟩, hs⟩, hfs⟩, hps⟩, _⟩ := wf'
  simp only [isToken, Bool.and_eq_true] at ht hs
  simp only [parse?, Received.render, Received.renderChars, String.toList_ofList, parseChars]
  rw [scanToken_append t _ ht.2 hft (by intro c r' h; cases h; decide)]
  simp only [ite_true, parseSub]
  rw [scanToken_append s _ hs.2 hfs (by
    intro c r' h
    rcases stops_renderParams ps with h' | ⟨r'', h'⟩ <;> rw [h'] at h <;> cases h <;> decide)]
  simp only [params_render ps hps, wf, dite_true]

/-! ## Case: only the case of a letter is folded -/

/-- Fold the case of every value (names and essence are already folded). -/
def foldValues (ps : List (List Char × List Char)) : List (List Char × List Char) :=
  ps.map fun p => (p.1, p.2.map lowerAscii)

/-- A scanner state with its value accumulators folded. -/
def Scan.fold : Scan → Scan
  | .token n v => .token n (v.map lowerAscii)
  | .quoted n v => .quoted n (v.map lowerAscii)
  | .escape n v => .escape n (v.map lowerAscii)
  | .gap => .gap
  | .ows => .ows
  | .semi => .semi
  | .name n => .name n
  | .value n => .value n

theorem scanToken_map (l : List Char) :
    scanToken (l.map lowerAscii) = ((scanToken l).1, (scanToken l).2.map lowerAscii) := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    by_cases h : isTokenChar c = true
    · simp [scanToken, isTokenChar_lowerAscii, h, ih, lowerAscii_lowerAscii]
    · simp [scanToken, isTokenChar_lowerAscii, h]

theorem foldValues_cons (n v : List Char) (ps : List (List Char × List Char)) :
    foldValues ((n, v) :: ps) = (n, v.map lowerAscii) :: foldValues ps := (rfl)

/-- **The parameter machine commutes with folding**: folding the input folds
the values read, and changes nothing else — no accept becomes a refusal or the
reverse. -/
theorem params_map (m : Scan) (l : List Char) :
    params m.fold (l.map lowerAscii) = (params m l).map foldValues := by
  induction l generalizing m with
  | nil => cases m <;> simp [params, Scan.fold, foldValues]
  | cons c r ih =>
    have e1 := lowerAscii_eq_delim c ';' (by simp)
    have e2 := lowerAscii_eq_delim c '=' (by simp)
    have e3 := lowerAscii_eq_delim c '"' (by simp)
    have e4 := lowerAscii_eq_delim c '\\' (by simp)
    -- a value accumulator grows by one character on both sides
    have grow : ∀ (k : List Char → List Char → Scan), (∀ n v, (k n v).fold = k n (v.map lowerAscii)) →
        ∀ n v, params (k n (v.map lowerAscii ++ [lowerAscii c])) (r.map lowerAscii)
          = (params (k n (v ++ [c])) r).map foldValues := by
      intro k hk n v
      have h := ih (k n (v ++ [c]))
      rw [hk, List.map_append, List.map_cons, List.map_nil] at h
      exact h
    -- a parameter completes on both sides
    have done : ∀ (m : Scan), m.fold = m → ∀ n v,
        (params m (r.map lowerAscii)).map ((n, v.map lowerAscii) :: ·)
          = ((params m r).map ((n, v) :: ·)).map foldValues := by
      intro m hm n v
      have h := ih m
      rw [hm] at h
      rw [h]; cases params m r <;> rfl
    cases m with
    | gap | ows =>
      simp only [Scan.fold, List.map_cons, params, isOws_lowerAscii, e1]
      by_cases h1 : isOws c = true
      · simp only [h1, ite_true]; exact ih .ows
      by_cases h2 : c = ';'
      · simp only [h2, ite_true]; exact ih .semi
      · simp [h1, h2]
    | semi =>
      simp only [Scan.fold, List.map_cons, params, isOws_lowerAscii, e1, isTokenChar_lowerAscii,
        lowerAscii_lowerAscii]
      by_cases h1 : isOws c = true
      · simp only [h1, ite_true]; exact ih .semi
      by_cases h2 : c = ';'
      · simp only [h2, ite_true]; exact ih .semi
      by_cases h3 : isTokenChar c = true
      · simp only [h1, h2, h3, ite_true, ite_false, Bool.false_eq_true]
        exact ih (.name [lowerAscii c])
      · simp [h1, h2, h3]
    | name n =>
      simp only [Scan.fold, List.map_cons, params, e2, isTokenChar_lowerAscii,
        lowerAscii_lowerAscii]
      by_cases h1 : c = '='
      · simp only [h1, ite_true]; exact ih (.value n)
      by_cases h3 : isTokenChar c = true
      · simp only [h1, h3, ite_true, ite_false]
        exact ih (.name (n ++ [lowerAscii c]))
      · simp [h1, h3]
    | value n =>
      simp only [Scan.fold, List.map_cons, params, e3, isTokenChar_lowerAscii]
      by_cases h1 : c = '"'
      · simp only [h1, ite_true]; exact ih (.quoted n [])
      by_cases h3 : isTokenChar c = true
      · simp only [h1, h3, ite_true, ite_false]
        exact ih (.token n [c])
      · simp [h1, h3]
    | token n v =>
      simp only [Scan.fold, List.map_cons, params, e1, isTokenChar_lowerAscii, isOws_lowerAscii]
      by_cases h3 : isTokenChar c = true
      · simp only [h3, ite_true]; exact grow Scan.token (fun _ _ => rfl) n v
      by_cases h1 : isOws c = true
      · simp only [h1, h3, ite_true, ite_false, Bool.false_eq_true]; exact done .ows rfl n v
      by_cases h2 : c = ';'
      · simp only [h2, ite_true]; exact done .semi rfl n v
      · simp [h1, h2, h3]
    | quoted n v =>
      simp only [Scan.fold, List.map_cons, params, e3, e4, isQdText_lowerAscii]
      by_cases h1 : c = '"'
      · simp only [h1, ite_true]; exact done .gap rfl n v
      by_cases h2 : c = '\\'
      · simp only [h2, ite_true]; exact ih (.escape n v)
      by_cases h3 : isQdText c = true
      · simp only [h1, h2, h3, ite_true, ite_false]; exact grow Scan.quoted (fun _ _ => rfl) n v
      · simp [h1, h2, h3]
    | escape n v =>
      simp only [Scan.fold, List.map_cons, params, isQuotable_lowerAscii]
      by_cases h3 : isQuotable c = true
      · simp only [h3, ite_true]; exact grow Scan.quoted (fun _ _ => rfl) n v
      · simp [h3]

theorem wellFormed_foldValues (t s : List Char) (ps : List (List Char × List Char)) :
    wellFormed t s (foldValues ps) = wellFormed t s ps := by
  have h1 : (foldValues ps).map Prod.fst = ps.map Prod.fst := by
    simp [foldValues, Function.comp_def]
  have h2 : (foldValues ps).all (fun p => isToken p.1 && isFolded p.1 && p.2.all isQuotable)
      = ps.all (fun p => isToken p.1 && isFolded p.1 && p.2.all isQuotable) := by
    simp [foldValues, List.all_map, Function.comp_def, isQuotable_lowerAscii]
  simp only [wellFormed, h1, h2]

/-- A received value with its parameter values' case folded. -/
def Received.foldValues (r : Received) : Received :=
  ⟨r.type, r.subtype, MediaType.foldValues r.params, by rw [wellFormed_foldValues]; exact r.wf⟩

theorem params_map_gap (l : List Char) :
    params .gap (l.map lowerAscii) = (params .gap l).map foldValues :=
  params_map .gap l

/-- **Folding the input's case folds the values read, and changes nothing
else**: the same inputs are accepted, with the same type, subtype and
parameter names. -/
theorem parseChars_map (l : List Char) :
    parseChars (l.map lowerAscii) = (parseChars l).map Received.foldValues := by
  unfold parseChars
  rw [scanToken_map]
  simp only
  generalize (scanToken l).1 = t
  cases (scanToken l).2 with
  | nil => rfl
  | cons c r =>
    simp only [List.map_cons, lowerAscii_eq_delim c '/' (by simp)]
    by_cases hc : c = '/'
    · simp only [hc, ite_true, parseSub, scanToken_map, params_map_gap]
      cases params .gap (scanToken r).2 with
      | none => rfl
      | some ps =>
        simp only [Option.map_some, wellFormed_foldValues]
        by_cases h : wellFormed t (scanToken r).1 ps = true
        · simp only [h, dite_true, Option.map_some]; rfl
        · simp only [h, dite_false, Option.map_none, Bool.false_eq_true]
    · simp [hc]

/-- ASCII case folding of a whole field value. -/
def foldCase (s : String) : String := String.ofList (s.toList.map lowerAscii)

/-- **`parse?` is case-insensitive where RFC 9110 says the grammar is**: a
field value and its case-folded form are both accepted or both refused, and
read to the same type, subtype and parameter names; only the values' case
is folded. -/
theorem parse_foldCase (s : String) :
    parse? (foldCase s) = (parse? s).map Received.foldValues := by
  simp only [parse?, foldCase, String.toList_ofList, parseChars_map]

/-- **Two field values that differ only in ASCII case name the same media
type** (§8.3.1: "The type and subtype tokens are case-insensitive"):
`Text/Event-Stream` is `text/event-stream`. -/
theorem parse_essence_of_foldCase_eq {s₁ s₂ : String} (h : foldCase s₁ = foldCase s₂) :
    (parse? s₁).map Received.essenceChars = (parse? s₂).map Received.essenceChars := by
  have k : ∀ s, (parse? s).map Received.essenceChars
      = (parse? (foldCase s)).map Received.essenceChars := by
    intro s; rw [parse_foldCase]; cases parse? s <;> rfl
  rw [k s₁, k s₂, h]

/-! ## Dispatch: does a field value name this media type? -/

/-- **Does the `Content-Type` value `field` name the media type `m`?** The
answer a dispatch wants: read the field (`parse?`), compare the essence
(`Received.is`). A field that does not parse names nothing. The call site
names a constructor (`MediaType.eventStream.isNamedBy ct`), never a string. -/
def isNamedBy (m : MediaType) (field : String) : Bool := (parse? field).any (·.is m)

/-- On a well-formed rendering, `isNamedBy` is exactly `is`. -/
theorem isNamedBy_render (m : MediaType) (r : Received) : m.isNamedBy r.render = r.is m := by
  simp [isNamedBy, parse_render]

/-- `isNamedBy` does not see case. -/
theorem isNamedBy_foldCase (m : MediaType) (s : String) : m.isNamedBy (foldCase s) = m.isNamedBy s := by
  simp only [isNamedBy, parse_foldCase]; cases parse? s <;> rfl

/-- What a classifier "is this `Content-Type` an event stream?" must do:
decide on the media type a well-formed field names, and ignore case.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ClassifiesEventStream (d : String → Bool) : Prop :=
  (∀ r : Received, d r.render = r.is .eventStream) ∧ (∀ s, d (foldCase s) = d s)

/-- The classifier an MCP client used until this module existed: a string
prefix. -/
def prefixEventStream (ct : String) : Bool := ct.startsWith "text/event-stream"

/-- `text/event-streamx`: a well-formed media type that is not
`text/event-stream`, and that the prefix accepts. -/
def eventStreamx : Received := ⟨"text".toList, "event-streamx".toList, [], by decide⟩

theorem prefix_accepts_eventStreamx : prefixEventStream eventStreamx.render = true := by
  simp only [prefixEventStream, Received.render, String.startsWith_string_iff,
    String.toList_ofList]
  decide

/-- The prefix is wrong the other way too: §8.3.1's case-insensitivity is
invisible to it. -/
theorem prefix_refuses_uppercase :
    prefixEventStream "Text/Event-Stream" = false ∧
      MediaType.eventStream.isNamedBy "Text/Event-Stream" = true := by
  constructor
  · simp only [prefixEventStream, String.startsWith_string_eq_false_iff]; decide
  · decide +kernel

/-- **The regression `Spec`**: `isNamedBy .eventStream` classifies by media
type; the prefix check an MCP client shipped is refuted on
`text/event-streamx`. -/
def eventStreamSpec : Formality.Spec (String → Bool) where
  prop := ClassifiesEventStream
  impl := MediaType.eventStream.isNamedBy
  satisfies := ⟨isNamedBy_render .eventStream, isNamedBy_foldCase .eventStream⟩
  counter := prefixEventStream
  rejects := fun h => by
    have := (h.1 eventStreamx).symm.trans prefix_accepts_eventStreamx
    revert this; decide +kernel

/-- The function `eventStreamSpec` is about: `isNamedBy .eventStream`. A client
that classifies with it cites this to inherit the Spec. -/
theorem eventStreamSpec_impl : eventStreamSpec.impl = eventStream.isNamedBy := (rfl)

/-! ## The types this stack sends are canonical -/

/-- **Every spelling the stack sends reads back as itself**: `render` of a
named constructor is already the normal form, and it names the constructor.
So the reader and the writer of media types agree, not by convention. -/
theorem parse_render_sent (m : MediaType) (hm : ∀ v, m ≠ .other v) :
    (parse? m.render).map Received.renderChars = some m.render.toList ∧
      m.isNamedBy m.render = true := by
  cases m with
  | other v => exact absurd rfl (hm v)
  | _ => constructor <;> decide +kernel

/-! ## What is refused, and what is not (RFC 9110 §8.3.1's own examples) -/

/-- §8.3.1: "the following media types are equivalent". The first three read
to one value; the fourth differs only in the charset's case, which `charset?`
folds (§8.3.2). -/
theorem rfc9110_examples :
    parse? "Text/HTML;Charset=\"utf-8\"" = parse? "text/html;charset=utf-8" ∧
    parse? "text/html; charset=\"utf-8\"" = parse? "text/html;charset=utf-8" ∧
    (parse? "text/html;charset=UTF-8").bind Received.charset? = some "utf-8" ∧
    (parse? "text/html;charset=utf-8").isSome := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A field value has no trailing whitespace (§5.5), and parameters ends
only after a `";"` — `text/html ` is not a media type. -/
theorem trailing_ows_refused : parse? "text/html " = none := by decide +kernel

/-- §5.6.6: "Parameters do not allow whitespace … around the '=' character". -/
theorem ws_around_eq_refused : parse? "text/html; charset = utf-8" = none := by decide +kernel

/-- RFC 6838 §4.3: "It is an error for a specific parameter to be specified
more than once" — names compared case-insensitively. -/
theorem duplicate_param_refused :
    parse? "text/plain; charset=utf-8; Charset=latin1" = none := by decide +kernel

/-- §8.3: `Content-Type` is a singleton; a combined list is not a media type,
and no member of it is picked. -/
theorem list_refused : parse? "text/html, text/plain" = none := by decide +kernel

/-- A CR inside a quoted-string is neither qdtext nor quotable. -/
theorem quoted_cr_refused : parse? "text/plain; x=\"a\rb\"" = none := by decide +kernel

/-- Empty parameters are grammar (`*( OWS ";" OWS [ parameter ] )`), and
read as nothing. -/
theorem empty_params_accepted :
    parse? "text/html;; ;charset=utf-8;" = parse? "text/html; charset=utf-8" := by
  decide +kernel

/-- A quoted-pair is the character it escapes (§5.6.4), and the value is the
same whether it was quoted or not (§5.6.6). -/
theorem quoted_equals_token :
    parse? "text/plain; a=\"\\b\"" = parse? "text/plain; a=b" := by decide +kernel

end MediaType

end Rfc9110
