-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Std.Http.Data.Headers.Name
public meta import Std.Http.Data.Headers.Value

public import Rfc9112
public import Rfc9110
public meta import Rfc9110 -- shake: keep (the `#guard`s below render an example request at build time)
public meta import Rfc9112 -- shake: keep (likewise: `maxHeaders`)
public import Parse.RoundTrip.Greedy
public import Parse.Bytes.Decimal
public import Std.Http.Data.Headers
public import Parse.Bytes.Theory
public import Parse.Distinct
import all Init.Prelude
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
import Parse.Bytes.Theory
import all Init.Data.Array.Basic

public section

/-!
# Writing an HTTP/1.1 request head, proved to read back

`Rfc9112` answers *how a byte stream divides into messages* for the side
that **reads** them. This module is the side that **writes** one: a request
renderer whose output, fed to this package's own proved request-head parser,
reads back as exactly the request that was rendered — the same method, target
and header fields, and a body framing that is `Content-Length` of the body
actually attached.

## Why the writer belongs here, not in the HTTP client

Every HTTP client in this tree once built its request with string
interpolation:

```lean
s!"GET {path} HTTP/1.1\r\nHost: {authority}\r\n" ++ ...
```

with no check that `path`, the authority, or a header value is free of CR and
LF. A path of `/x HTTP/1.1\r\nEvil: 1\r\n\r\nGET /admin` is then two requests
on one connection — request splitting — and a header value carrying
`\r\nContent-Length: 0` is a second, contradicting framing header — the
request-smuggling shape `framing_rejects_cl_te` and friends exist to reject on
the way in. An audit of 2026-10-20 found four builders in this project's HTTP
clients with that shape, and one that refused CR/LF but still let a caller
pass its own `Content-Length`.

A rule about which bytes may appear on a header line is a byte-level rule, and
byte-level rules live in this package. So
the rule is stated here, once, as types, and every client renders through
`Request.render`.

## What makes the defect unrepresentable

* **Field names** are `Std.Http.Header.Name` — a `token` (RFC 9110 §5.6.2),
  lowercase, with the proof carried in the value.
* **Field values** are `Std.Http.Header.Value` — `field-content` characters
  only, ASCII, no leading or trailing whitespace (RFC 9110 §5.5). CR, LF and
  NUL are not `field-content`, so a value holding one has no inhabitant.
* **The request-target** is `RequestTarget` below: `origin-form` (RFC 9112
  §3.2.1) — a `/`, then path and query characters and well-formed
  percent-encodings. No SP, CR, LF or NUL can be in one, nor a fragment, nor
  any other form (`*`, `http://…`, `host:port`).
* **The method** is `Rfc9110.Method`, a closed inductive.
* **Framing fields** — `Content-Length` and `Transfer-Encoding` — cannot be a
  `Field` at all (`Field.notFraming`); `render` computes `Content-Length` from
  the body it is handed. A caller cannot state a length that disagrees with the
  body, because a caller cannot state a length.

These are the standard library's own validated header types (Lean 4.33,
`Std/Http/Data/Headers/{Name,Value}.lean`), reused rather than reinvented; the
bridge from their character-level predicates to the byte-level predicates the
parser uses is proved below (`name_bytes_ok`, `value_bytes_ok`).

## What is proved

`parseRequestHead_render`: for **every** `Request`, parsing `r.render` with
`parseRequestHead` succeeds and returns the method's bytes, the target's bytes,
HTTP/1.1, the rendered fields in order (each name and value byte-identical, the
name already lowercase so the parser's case-folding changes nothing, the value
already trimmed so its OWS-stripping changes nothing), the framing
`.contentLength b.size` when a body `b` is attached and `.none` when it is not,
and a `bodyStart` at which the rendered bytes continue with exactly `b`
(`render_body`).

No `sorry`, no `native_decide`; the gate's `fl-audit` checks the axioms from the
bodies (not `#print axioms`, which in a `module` reads the exported summary).

## What is not proved, and why

* **That the target is the path and query of the URI the caller meant.**
  Since 2026-11-07 `RequestTarget` is `origin-form` (rfc9112-3.2.1-1), so it
  is the path and query of *some* URI; that it is the caller's is the
  caller's (a client derives it from a parsed RFC 3986 URI). The *parser* still reads any `VCHAR`
  run as a target — what framing needs — and leaves URI syntax to whoever
  routes on it.
* **That the `Host` field is a valid `uri-host`.** Its value is a
  `Header.Value`, so it cannot split the request; whether it names a host is
  the client's business.
* **Bounds are hypotheses carried in the type, not facts about HTTP.** The
  parser caps a head at `maxHeaders` fields and a body at `maxContentLength`
  bytes; a `Request` carries proofs that it is within both
  (`fieldsBound`, `bodyBound`), so a builder that wants a larger request is
  refused at construction rather than rendering bytes its own parser rejects.
-/

namespace Rfc9112
open Parse

open Parse Parse.Parser
open Rfc9110 (isTChar isFieldVChar)

/-! ## The request-target -/

/-- `VCHAR` (`%x21-7E`), over characters: the request-target characters this
renderer emits. A strict subset of what `requestTarget` accepts (which also
admits obs-text bytes `≥ 0x80`): strict in what we produce.
`@[expose]`d: the `origin-form` grammar (RFC 9112 §3.2.1, RFC 3986 §3.3–§3.4),
`RequestTarget`'s invariant — a literal target decides it (`⟨"/jwks", by
decide⟩`), and the grammar is what a client proves its targets against. -/
@[expose] def isTargetChar (c : Char) : Bool := '!' ≤ c && c ≤ '~'

/-- A hexadecimal digit, as a character (RFC 3986 §2.1's `HEXDIG`, either case).
`@[expose]`d: the `origin-form` grammar (RFC 9112 §3.2.1, RFC 3986 §3.3–§3.4),
`RequestTarget`'s invariant — a literal target decides it (`⟨"/jwks", by
decide⟩`), and the grammar is what a client proves its targets against. -/
@[expose] def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A character of `origin-form` outside a percent-encoding: `pchar` (RFC 3986
§3.3: `unreserved / sub-delims / ":" / "@"`) without its `pct-encoded`, plus
the `/` of `absolute-path` and the `?` and `/` of `query` (§3.4). Equivalently:
a `VCHAR` that is none of `" # < > [ \ ] ^ ` { | }` and not `%` — the `VCHAR`s
RFC 3986 does not allow in a path or query.
`@[expose]`d: the `origin-form` grammar (RFC 9112 §3.2.1, RFC 3986 §3.3–§3.4),
`RequestTarget`'s invariant — a literal target decides it (`⟨"/jwks", by
decide⟩`), and the grammar is what a client proves its targets against. -/
@[expose] def isOriginChar (c : Char) : Bool :=
  isTargetChar c && !(c == '"' || c == '#' || c == '<' || c == '>' || c == '[' ||
    c == '\\' || c == ']' || c == '^' || c == '`' || c == '{' || c == '|' || c == '}' ||
    c == '%')

/-- The rest of an `origin-form` after its leading `/`: origin characters and
well-formed `pct-encoded` triplets (`%` and two hex digits).
`@[expose]`d: the `origin-form` grammar (RFC 9112 §3.2.1, RFC 3986 §3.3–§3.4),
`RequestTarget`'s invariant — a literal target decides it (`⟨"/jwks", by
decide⟩`), and the grammar is what a client proves its targets against. -/
@[expose] def originRest : List Char → Bool
  | [] => true
  | '%' :: a :: b :: r => isHexChar a && isHexChar b && originRest r
  | c :: r => isOriginChar c && originRest r

/-- **`origin-form`** (RFC 9112 §3.2.1): `absolute-path [ "?" query ]` —
a `/`, then path and query characters. The fragment (`#`), an empty path, the
`absolute-form` (`http://…`), the `authority-form` and the `asterisk-form`
(`*`) are not in it.
`@[expose]`d: the `origin-form` grammar (RFC 9112 §3.2.1, RFC 3986 §3.3–§3.4),
`RequestTarget`'s invariant — a literal target decides it (`⟨"/jwks", by
decide⟩`), and the grammar is what a client proves its targets against. -/
@[expose] def isOriginForm : List Char → Bool
  | [] => false
  | c :: r => c == '/' && originRest r

/-- **A request-target in `origin-form`** (RFC 9112 §3.2.1: "When making a
request directly to an origin server, other than a CONNECT or server-wide
OPTIONS request …, a client MUST send only the absolute path and query
components of the target URI as the request-target"). This client sends
neither CONNECT nor `OPTIONS *`, so `origin-form` is the only form it has.

Until 2026-11-07 the invariant was "nonempty, every character `VCHAR`": what
framing needs (no SP, CR, LF or NUL can split the request line), but it
admitted `*`, `http://evil/`, `h.example:443`, `/a#frag` and `/a|b` — targets
that are not the path and query of any URI. Now none has an inhabitant
(`isOriginForm`); `vchar` below recovers the old invariant, which is what the
renderer's proof needs.

Built from a literal with `⟨"/jwks", by decide⟩` (the default proof), or from a
runtime string with `RequestTarget.ofString?`. -/
structure RequestTarget where
  value : String
  valid : isOriginForm value.toList = true := by decide

namespace RequestTarget

/-- The smart constructor: `none` for anything that is not `origin-form` — in
particular the empty string, SP, CR, LF, NUL, anything non-ASCII, a fragment,
a malformed percent-encoding, and every form other than `origin-form`.
`@[expose]`d: the smart constructor is its predicate (`isOriginForm`) and
nothing else; clients evaluate it on literal targets, in values and in
kernel-checked vectors. -/
@[expose] def ofString? (s : String) : Option RequestTarget :=
  if h : isOriginForm s.toList = true then some ⟨s, h⟩ else none

instance : ToString RequestTarget := ⟨RequestTarget.value⟩

/-- **Every target starts with `/`: it is `origin-form`, never `*`
(asterisk-form) nor `host:port` (authority-form) nor `http://…`
(absolute-form)** — so RFC 9110 §7.1's "These forms MUST NOT be used with
other methods" (authority-form outside CONNECT, asterisk-form outside
OPTIONS) holds of every request rendered from one, by type: the forms do not
exist here. -/
theorem head_slash (t : RequestTarget) : t.value.toList.head? = some '/' := by
  have h := t.valid
  revert h
  cases t.value.toList with
  | nil => intro h; simp [isOriginForm] at h
  | cons c r =>
    intro h
    simp only [isOriginForm, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1]

end RequestTarget

/-! ## Header fields -/

/-- A request header field: a validated name and value, and **not** one of the
two framing fields. `Content-Length` is computed by `Request.render`;
`Transfer-Encoding` is never sent (the body is always length-delimited). The
proof defaults to `by decide`, so a literal name is checked at compile time. -/
structure Field where
  name : Std.Http.Header.Name
  value : Std.Http.Header.Value
  notFraming : (name.value ≠ "content-length" ∧ name.value ≠ "transfer-encoding") := by decide

namespace Field

/-- A field name from a runtime string. ASCII-lowercased first — field names
are case-insensitive (RFC 9110 §5.1), and lowercase is the form HTTP/2 and /3
require on the wire — then refused unless it is a `token`. **Never trimmed**:
surrounding whitespace is a refusal, not something quietly removed (the
standard library's `Name.ofString?` trims; this does not).
`@[expose]`d: the smart constructor is its predicate and nothing else; clients
evaluate it on literal names and values, in kernel-checked vectors. -/
@[expose] def name? (s : String) : Option Std.Http.Header.Name :=
  let l := s.toLower
  if h : Std.Http.Header.IsValidHeaderName l ∧ Std.Http.Internal.IsLowerCase l then
    some ⟨l, h.1, h.2⟩
  else none

/-- A field value from a runtime string, **exactly**: refused unless every
character is `field-content` and neither end is whitespace. Not trimmed, for
the reason `name?` gives — and because a signed header (SigV4) must be sent as
the bytes that were signed.
`@[expose]`d: the smart constructor is its predicate and nothing else; clients
evaluate it on literal names and values, in kernel-checked vectors. -/
@[expose] def value? (s : String) : Option Std.Http.Header.Value :=
  if h : Std.Http.Header.IsValidHeaderValue s then some ⟨s, h⟩ else none

/-- **`value?` keeps the string it validated**: what it returns is the value
exactly as given, never a trimmed or rewritten one. -/
theorem value?_value {s : String} {v : Std.Http.Header.Value} (h : value? s = some v) :
    v.value = s := by
  unfold value? at h
  split at h
  · cases h; rfl
  · cases h

end Field

#guard (Field.name? "Content-Type").map (·.value) == some "content-type"
#guard (Field.name? "x-amz-date").isSome
#guard (Field.name? " accept").isNone
#guard (Field.name? "a b").isNone
#guard (Field.name? "").isNone
#guard (Field.value? "Bearer abc").isSome
#guard (Field.value? "").isSome
#guard (Field.value? "a\r\nInjected: 1").isNone
#guard (Field.value? "a\nb").isNone
#guard (Field.value? "a\x00b").isNone
#guard (Field.value? " padded").isNone
#guard (Field.value? "é").isNone
#guard (RequestTarget.ofString? "/a?b=c").isSome
#guard (RequestTarget.ofString? "/a b").isNone
#guard (RequestTarget.ofString? "/a\r\nX: y").isNone
#guard (RequestTarget.ofString? "").isNone
#guard (RequestTarget.ofString? "/").isSome
#guard (RequestTarget.ofString? "/a/b;c=d?x=/y?z&w=%41%2f").isSome
#guard (RequestTarget.ofString? "*").isNone
#guard (RequestTarget.ofString? "http://h.example/").isNone
#guard (RequestTarget.ofString? "h.example:443").isNone
#guard (RequestTarget.ofString? "a").isNone
#guard (RequestTarget.ofString? "?q").isNone
#guard (RequestTarget.ofString? "/a#frag").isNone
#guard (RequestTarget.ofString? "/a|b").isNone
#guard (RequestTarget.ofString? "/%zz").isNone
#guard (RequestTarget.ofString? "/%4").isNone

/-! ## The request -/

/-- A request ready to render. The bounds are the parser's own resource limits:
a request outside them would be refused by `parseRequestHead`, so it is refused
here at construction instead (`Request.make?`). One field slot is reserved for
the `Content-Length` that `render` adds. -/
structure Request where
  method : Rfc9110.Method
  target : RequestTarget
  fields : List Field
  /-- `none`: no content and no `Content-Length` (RFC 9110 §8.6). `some b`:
  `Content-Length: b.size` and then `b`. -/
  body : Option ByteArray
  fieldsBound : fields.length < maxHeaders
  bodyBound : ∀ b, body = some b → b.size ≤ maxContentLength
  /-- **Content only where the method anticipates it** (RFC 9110 §9.3.1,
  §9.3.2, §9.3.5, §9.3.8, §8.6): a `GET`, `HEAD`, `DELETE`, `OPTIONS`,
  `CONNECT` or `TRACE` carries no content — not even an empty one, which would
  still send `Content-Length: 0` (§8.6: "A user agent SHOULD NOT send a
  Content-Length header field when the request message does not contain
  content and the method semantics do not anticipate such data"). The SHOULD
  NOTs' exception (an origin server that "has previously indicated … that such
  a request has a purpose") is declined: strict in what we produce. Since
  2026-11-07; before, a builder could attach a body to any method. -/
  contentAllowed : body.isSome = true → method.allowsRequestBody = true

/-- Why `Request.make?` refused. Its derived `DecidableEq` is `@[expose]`d: a
function of the type, which hides nothing. -/
inductive RequestError where
  | tooManyFields (n : Nat)
  | bodyTooLarge (n : Nat)
deriving Repr, @[expose] DecidableEq

instance : ToString RequestError where
  toString
    | .tooManyFields n => s!"{n} header fields; the limit is {maxHeaders - 1}"
    | .bodyTooLarge n => s!"body of {n} bytes; the limit is {maxContentLength}"

/-- The checked constructor. -/
def Request.make? (method : Rfc9110.Method) (target : RequestTarget) (fields : List Field)
    (body : Option ByteArray)
    (contentAllowed : body.isSome = true → method.allowsRequestBody = true := by decide) :
    Except RequestError Request :=
  if hf : fields.length < maxHeaders then
    match hb : body with
    | none => .ok { method, target, fields, body := none, fieldsBound := hf,
                    bodyBound := fun _ h => (by cases h), contentAllowed := fun h => (by cases h) }
    | some b =>
      if hs : b.size ≤ maxContentLength then
        .ok { method, target, fields, body := some b, fieldsBound := hf,
              bodyBound := fun b' h => (by cases h; exact hs)
              contentAllowed := fun _ => contentAllowed (by simp) }
      else .error (.bodyTooLarge b.size)
  else .error (.tooManyFields fields.length)

/-- **`make?` keeps what it was given**: the request it builds has the
method, target, fields and body it was handed — it checks bounds and changes
nothing. -/
theorem Request.make?_fields {m t fs b hc w} (h : Request.make? m t fs b hc = .ok w) :
    w.method = m ∧ w.target = t ∧ w.fields = fs ∧ w.body = b := by
  unfold Request.make? at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, by simp_all⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, by simp_all⟩
      · cases h
  · cases h

/-- **A request whose method anticipates no content is rendered without
any**: the framing the parser reads back is `.none` — no `Content-Length`, no
`Transfer-Encoding`, no body (rfc9110-9.3.1-1, 9.3.2-4, 9.3.5-2, 8.6). By
`contentAllowed`: such a request's `body` is `none`. -/
theorem Request.body_none_of_not_allowed (r : Request) (h : r.method.allowsRequestBody = false) :
    r.body = none := by
  cases hb : r.body with
  | none => rfl
  | some b =>
    have := r.contentAllowed (by rw [hb]; rfl)
    rw [h] at this; cases this

/-! ## Rendering

Built from the same pieces the parser consumes, in the same order, so the
proof below follows the parser clause by clause. -/

/-- A field as the pair of byte strings that go on the wire.
`@[expose]`d: the wire spelling is interface — the bytes a client sends are what
it proves things about. -/
@[expose] def Field.wire (f : Field) : ByteArray × ByteArray :=
  (f.name.value.toUTF8, f.value.value.toUTF8)

/-- The `Content-Length` field for a body of `n` bytes.
`@[expose]`d: the wire spelling is interface — the bytes a client sends are what
it proves things about. -/
@[expose] def contentLengthWire (n : Nat) : ByteArray × ByteArray :=
  ("content-length".toUTF8, (toString n).toUTF8)

/-- Every field line the request carries, in order: the caller's, then the
computed `Content-Length` when there is a body.
`@[expose]`d: the wire spelling is interface — the bytes a client sends are what
it proves things about. -/
@[expose] def Request.wireFields (r : Request) : List (ByteArray × ByteArray) :=
  r.fields.map Field.wire ++
    (match r.body with
     | none => []
     | some b => [contentLengthWire b.size])

/-- The request head: request line, field lines, and the empty line.
`@[expose]`d: the wire spelling is interface — the bytes a client sends are what
it proves things about. -/
@[expose] def Request.head (r : Request) : ByteArray :=
  requestLineBytes r.method.render.toUTF8 r.target.value.toUTF8
    ++ (fieldsBytes r.wireFields ++ crlfB)

/-- **The renderer.** The head, then the body if there is one.
`@[expose]`d: the wire spelling is interface — the bytes a client sends are what
it proves things about. -/
@[expose] def Request.render (r : Request) : ByteArray :=
  r.head ++ r.body.getD ByteArray.empty

/-! ## From the standard library's character predicates to the parser's bytes

`Std.Http.Header.Name` and `Value` state their invariants over `Char`s;
`headerLine` reads bytes. Every character either type admits is ASCII, so each
is its own single UTF-8 byte, and the two predicates can be compared one code
point at a time — 128 cases, checked by the kernel (`decide`), not by
`native_decide`. -/

/-- An ASCII string's bytes are its characters, one byte each. -/
theorem toUTF8_ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.toUTF8.data.toList = s.toList.map (fun c => UInt8.ofNat c.toNat) := by
  have := toUTF8_data_ofList_ascii s.toList (fun c hc => by have := h c hc; omega)
  rwa [String.ofList_toList] at this

/-- `tchar` (the standard library's) admits only ASCII. -/
theorem std_tchar_ascii (c : Char) (h : Std.Http.Internal.Char.tchar c = true) : c.toNat < 128 := by
  simp only [Std.Http.Internal.Char.tchar, Char.isDigit, Char.isAlpha, Char.isUpper,
    Char.isLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h | h
  · split at h <;> first | (subst_vars; decide) | (simp [UInt32.le_iff_toNat_le] at h; omega) | simp at h
  all_goals simp [UInt32.le_iff_toNat_le] at h; omega

/-- `field-content` (the standard library's ASCII-only variant) admits only ASCII. -/
theorem std_fieldContent_ascii (c : Char) (h : Std.Http.Internal.Char.fieldContent c = true) :
    c.toNat < 128 := by
  simp only [Std.Http.Internal.Char.fieldContent, Std.Http.Internal.Char.fieldVchar,
    Std.Http.Internal.Char.vchar, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · simp [Char.le_def, UInt32.le_iff_toNat_le] at h; omega
  · split at h <;> first | (subst_vars; decide) | simp at h

/-- The character-level `tchar` is the parser's byte-level `isTChar`, and a
character `Char.toLower` fixes is a byte `toLowerByte` fixes — on all of ASCII. -/
theorem std_tchar_bytes : ∀ n, n < 128 → Std.Http.Internal.Char.tchar (Char.ofNat n) = true →
    isTChar (UInt8.ofNat n) = true ∧
    ((Char.ofNat n).toLower = Char.ofNat n → toLowerByte (UInt8.ofNat n) = UInt8.ofNat n) := by
  decide

/-- `field-content` characters are `field-vchar / OWS` bytes, and a `field-vchar`
is never OWS — on all of ASCII. -/
theorem std_fieldContent_bytes : ∀ n, n < 128 →
    (Std.Http.Internal.Char.fieldContent (Char.ofNat n) = true →
      (isFieldVChar (UInt8.ofNat n) || isOWS (UInt8.ofNat n)) = true) ∧
    (Std.Http.Internal.Char.fieldVchar (Char.ofNat n) = true → isOWS (UInt8.ofNat n) = false) := by
  decide

/-- `request-target` characters as `RequestTarget` admits them are bytes the
parser's `requestTarget` accepts. -/
theorem targetChar_bytes : ∀ n, n < 128 → isTargetChar (Char.ofNat n) = true →
    isTargetByte (UInt8.ofNat n) = true := by
  decide

/-- A list a map fixes is fixed pointwise. -/
theorem map_eq_self_mem {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, hx => by cases hx
  | a :: t, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact map_eq_self_mem h.2 x hx

/-! ### What the parser needs of a field's bytes -/

/-- **Every `Std.Http.Header.Name` is a name the parser reads back unchanged.** -/
theorem name_bytes_ok (n : Std.Http.Header.Name) : NameOk n.value.toUTF8 := by
  have hv := n.isValidHeaderValue
  simp only [Std.Http.Header.IsValidHeaderName, Std.Http.Internal.isToken,
    decide_eq_true_eq, List.all_eq_true] at hv
  obtain ⟨hne, hall⟩ := hv
  have hlow : ∀ c ∈ n.value.toList, c.toLower = c := by
    have hl := n.isLowerCase
    simp only [Std.Http.Internal.IsLowerCase] at hl
    have := congrArg String.toList hl
    rw [String.toLower, String.toList_map] at this
    exact map_eq_self_mem this
  have hascii : ∀ c ∈ n.value.toList, c.toNat < 128 := fun c hc => std_tchar_ascii c (hall c hc)
  unfold NameOk
  rw [toUTF8_ascii _ hascii]
  refine ⟨?_, ?_⟩
  · simp only [ne_eq, List.map_eq_nil_iff]
    simpa using hne
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have hk := std_tchar_bytes c.toNat (hascii c hc) (by rw [Char.ofNat_toNat]; exact hall c hc)
    exact ⟨hk.1, hk.2 (by rw [Char.ofNat_toNat]; exact hlow c hc)⟩

/-- **Every `Std.Http.Header.Value` is a value the parser reads back unchanged.** -/
theorem value_bytes_ok (v : Std.Http.Header.Value) : ValueOk v.value.toUTF8 := by
  have hv := v.isValidHeaderValue
  simp only [Std.Http.Header.IsValidHeaderValue, List.all_eq_true] at hv
  obtain ⟨hall, hhead, hlast⟩ := hv
  have hascii : ∀ c ∈ v.value.toList, c.toNat < 128 :=
    fun c hc => std_fieldContent_ascii c (hall c hc)
  unfold ValueOk
  rw [toUTF8_ascii _ hascii]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact (std_fieldContent_bytes c.toNat (hascii c hc)).1
      (by rw [Char.ofNat_toNat]; exact hall c hc)
  · intro b hb
    rw [List.head?_map] at hb
    cases hh : v.value.toList.head? with
    | none => rw [hh] at hb; cases hb
    | some c =>
      rw [hh] at hb
      cases hb
      have hc : c ∈ v.value.toList := List.mem_of_mem_head? hh
      rw [hh] at hhead
      exact (std_fieldContent_bytes c.toNat (hascii c hc)).2
        (by rw [Char.ofNat_toNat]; simpa using hhead)
  · intro b hb
    rw [List.getLast?_map] at hb
    cases hh : v.value.toList.getLast? with
    | none => rw [hh] at hb; cases hb
    | some c =>
      rw [hh] at hb
      cases hb
      have hc : c ∈ v.value.toList := List.mem_of_getLast? hh
      rw [hh] at hlast
      exact (std_fieldContent_bytes c.toNat (hascii c hc)).2
        (by rw [Char.ofNat_toNat]; simpa using hlast)

theorem hexChar_targetChar {c : Char} (h : isHexChar c = true) : isTargetChar c = true := by
  simp only [isHexChar, isTargetChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  all_goals exact ⟨Char.le_trans (by decide) h1, Char.le_trans h2 (by decide)⟩

theorem originRest_targetChars (l : List Char) (h : originRest l = true) :
    l.all isTargetChar = true := by
  fun_induction originRest l
  all_goals simp_all only [Bool.and_eq_true, List.all_cons, List.all_nil, isOriginChar]
  all_goals first
    | trivial
    | exact ⟨by decide, hexChar_targetChar h.1.1, hexChar_targetChar h.1.2, by simp_all⟩
    | exact ⟨h.1.1, by simp_all⟩

/-- An `origin-form` target is nonempty and all `VCHAR`. -/
theorem isOriginForm_vchar : ∀ l : List Char, isOriginForm l = true →
    l ≠ [] ∧ l.all isTargetChar = true
  | [], h => by simp [isOriginForm] at h
  | c :: r, h => by
    simp only [isOriginForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hr⟩ := h
    refine ⟨by simp, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by decide, originRest_targetChars r hr⟩

/-- **The old invariant, from the new one**: an `origin-form` target is
nonempty and all `VCHAR` — which is what framing needs. -/
theorem RequestTarget.vchar (t : RequestTarget) :
    t.value.toList ≠ [] ∧ t.value.toList.all isTargetChar = true :=
  isOriginForm_vchar _ t.valid

/-- **Every `RequestTarget` is a target the parser reads back unchanged**:
nonempty, and every byte accepted by `requestTarget`. -/
theorem target_bytes_ok (t : RequestTarget) :
    t.value.toUTF8.data.toList ≠ [] ∧
    ∀ b ∈ t.value.toUTF8.data.toList, isTargetByte b = true := by
  obtain ⟨hne, hall⟩ := t.vchar
  rw [List.all_eq_true] at hall
  have hascii : ∀ c ∈ t.value.toList, c.toNat < 128 := by
    intro c hc
    have := hall c hc
    simp only [isTargetChar, Bool.and_eq_true, decide_eq_true_eq] at this
    simp [Char.le_def, UInt32.le_iff_toNat_le] at this
    omega
  rw [toUTF8_ascii _ hascii]
  refine ⟨by simpa using hne, ?_⟩
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact targetChar_bytes c.toNat (hascii c hc) (by rw [Char.ofNat_toNat]; exact hall c hc)

/-- A method name is a token. Nine cases. -/
theorem method_bytes_ok (m : Rfc9110.Method) :
    m.render.toUTF8.data.toList ≠ [] ∧ ∀ b ∈ m.render.toUTF8.data.toList, isTChar b = true := by
  cases m <;> decide

/-- The `Content-Length` name is a name the parser reads back unchanged. -/
theorem contentLength_name_ok : NameOk "content-length".toUTF8 := by
  unfold NameOk; decide

/-- A byte in `0x30`–`0x39` is a `DIGIT`: the bridge from the grammar-free
decimal facts of `Parse.Bytes.Decimal` to this module's `isDigit`. -/
theorem isDigit_of_range {b : UInt8} (h : 48 ≤ b.toNat ∧ b.toNat ≤ 57) : isDigit b = true := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  exact h

set_option maxRecDepth 8000 in
/-- A digit byte is a `field-vchar` and not OWS. -/
theorem digit_fieldVChar : ∀ b : UInt8,
    (!isDigit b || ((isFieldVChar b || isOWS b) && !isOWS b)) = true :=
  forall_byte _ (by decide)

/-- A decimal rendering is a value the parser reads back unchanged: digits are
`field-vchar`, and none is OWS. -/
theorem digits_value_ok (n : Nat) : ValueOk (toString n).toUTF8 := by
  have hdig : ∀ b ∈ (toString n).toUTF8.data.toList, isDigit b = true :=
    fun b hb => isDigit_of_range (toString_bytes_digit n b hb)
  have hfv : ∀ b, isDigit b = true → (isFieldVChar b || isOWS b) = true ∧ isOWS b = false := by
    intro b hb
    have := digit_fieldVChar b
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  refine ⟨fun b hb => (hfv b (hdig b hb)).1, ?_, ?_⟩
  · intro b hb; exact (hfv b (hdig b (List.mem_of_mem_head? hb))).2
  · intro b hb; exact (hfv b (hdig b (List.mem_of_getLast? hb))).2

/-! ### The framing the parser derives

`framing` sees the caller's fields, none of which is a framing field (the type
says so), and at most one `Content-Length`, which `render` wrote from the body's
own size. -/

theorem nmContentLength_eq : nmContentLength = "content-length".toUTF8 := by
  apply ByteArray.ext; apply Array.toList_inj.mp
  simp only [nmContentLength, nameLit, Array.toList_map]; decide
theorem nmTransferEncoding_eq : nmTransferEncoding = "transfer-encoding".toUTF8 := by
  apply ByteArray.ext; apply Array.toList_inj.mp
  simp only [nmTransferEncoding, nameLit, Array.toList_map]; decide

/-- The two framing names differ. -/
theorem cl_ne_te : bytesEq "content-length".toUTF8 nmTransferEncoding = false := by
  rw [nmTransferEncoding_eq]; unfold bytesEq
  rw [BytesTheory.toList_eq_data_toList, BytesTheory.toList_eq_data_toList]; decide

/-- A caller's field never names a framing field, on the wire. -/
theorem field_not_framing (f : Field) :
    bytesEq (toHeader f.wire).name nmContentLength = false ∧
    bytesEq (toHeader f.wire).name nmTransferEncoding = false := by
  obtain ⟨hcl, hte⟩ := f.notFraming
  simp only [toHeader, Field.wire]
  constructor
  · cases h : bytesEq f.name.value.toUTF8 nmContentLength
    · rfl
    · rw [bytesEq_iff, nmContentLength_eq, String.toUTF8_eq_toByteArray,
        String.toUTF8_eq_toByteArray, String.toByteArray_inj] at h
      exact absurd h hcl
  · cases h : bytesEq f.name.value.toUTF8 nmTransferEncoding
    · rfl
    · rw [bytesEq_iff, nmTransferEncoding_eq, String.toUTF8_eq_toByteArray,
        String.toUTF8_eq_toByteArray, String.toByteArray_inj] at h
      exact absurd h hte

/-- `getAll` skips every field whose name differs. -/
theorem foldl_getAll_skip (nm : ByteArray) :
    ∀ (l : List Header) (acc : Array ByteArray), (∀ h ∈ l, bytesEq h.name nm = false) →
      l.foldl (fun acc h => if bytesEq h.name nm then acc.push h.value else acc) acc = acc
  | [], _, _ => rfl
  | h :: t, acc, hall => by
    rw [List.foldl_cons, ite_eq_right (by rw [hall h (by simp)]; decide)]
    exact foldl_getAll_skip nm t acc (fun x hx => hall x (by simp [hx]))

theorem getAll_none (l : List Header) (nm : ByteArray) (hall : ∀ h ∈ l, bytesEq h.name nm = false) :
    Headers.getAll l.toArray nm = #[] := by
  unfold Headers.getAll
  rw [List.foldl_toArray']
  exact foldl_getAll_skip nm l #[] hall
  rfl

theorem getAll_last (l : List Header) (x : Header) (nm : ByteArray)
    (hall : ∀ h ∈ l, bytesEq h.name nm = false) (hx : bytesEq x.name nm = true) :
    Headers.getAll (l ++ [x]).toArray nm = #[x.value] := by
  unfold Headers.getAll
  rw [List.foldl_toArray', List.foldl_append, foldl_getAll_skip nm l #[] hall]
  simp [hx]
  rfl

/-- The `Content-Length` value `render` writes is the canonical decimal of the
size. -/
theorem canonical_toString (n : Nat) : isCanonicalDecimal (toString n).toUTF8 = true := by
  have hdig : ∀ b ∈ (toString n).toUTF8.data.toList, isDigit b = true :=
    fun b hb => isDigit_of_range (toString_bytes_digit n b hb)
  have hpos := toString_size_pos n
  unfold isCanonicalDecimal
  simp only [Bool.and_eq_true, decide_eq_true_eq, BytesTheory.toList_eq_data_toList,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨hpos, hdig⟩, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hk
  · subst h0; left; decide
  · right
    have h19 := toString_head_range n hk hpos
    rw [getElem!_pos (toString n).toUTF8 0 hpos]
    intro h48
    rw [h48] at h19
    exact absurd h19.1 (by decide)

/-- A canonical decimal is a decimal: what we produce is in what we read. -/
theorem isDecimal_of_canonical {v : ByteArray} (h : isCanonicalDecimal v = true) :
    isDecimal v = true := by
  unfold isCanonicalDecimal at h
  unfold isDecimal
  simp only [Bool.and_eq_true] at h ⊢
  exact h.1

/-- And it reads back as the size: `digitsToNat` inverts `toString`. The fold
is `Parse.foldl_digitBytes_toString`'s, so this is that fact under this
module's name. (Until 2026-11-12 it went through the JSON module's
`digitsToNat_toString` and a 256-case bridge between the two modules' digit
values, `digitVal_sub`.) -/
theorem digitsToNat_toString' (n : Nat) : digitsToNat (toString n).toUTF8 = n := by
  unfold digitsToNat
  rw [BytesTheory.foldl_toList]
  exact foldl_digitBytes_toString n

/-- **The framing of a rendered request with a body is `Content-Length` of
that body's size.** -/
theorem framing_with_body (fs : List Field) (n : Nat) (hn : n ≤ maxContentLength) :
    framing ((fs.map Field.wire ++ [contentLengthWire n]).map toHeader).toArray
      = .ok (.contentLength n) := by
  have hcl := getAll_last ((fs.map Field.wire).map toHeader) (toHeader (contentLengthWire n))
    nmContentLength
    (by intro h hh; simp only [List.map_map, List.mem_map, Function.comp] at hh
        obtain ⟨f, _, rfl⟩ := hh; exact (field_not_framing f).1)
    (by rw [bytesEq_iff, nmContentLength_eq]; rfl)
  have hte := getAll_none ((fs.map Field.wire ++ [contentLengthWire n]).map toHeader)
    nmTransferEncoding
    (by intro h hh
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hh
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨f, _, rfl⟩ := List.mem_map.mp ha
          exact (field_not_framing f).2
        · rw [List.mem_singleton] at ha; subst ha; exact cl_ne_te)
  rw [List.map_append] at hte ⊢
  simp only [List.map_cons, List.map_nil] at hte ⊢
  have h2 := digitsToNat_toString' n
  have hv : (toHeader (contentLengthWire n)).value = (toString n).toUTF8 := rfl
  rw [hv] at hcl
  rw [framing_one_contentLength _ _ hcl (by simpa using hte)
    (isDecimal_of_canonical (canonical_toString n)) (by rw [h2]; exact hn), h2]

/-- And with no body, there is no framing field at all: `.none`. -/
theorem framing_no_body (fs : List Field) :
    framing ((fs.map Field.wire).map toHeader).toArray = .ok .none := by
  have hcl := getAll_none ((fs.map Field.wire).map toHeader) nmContentLength
    (by intro h hh; simp only [List.map_map, List.mem_map, Function.comp] at hh
        obtain ⟨f, _, rfl⟩ := hh; exact (field_not_framing f).1)
  have hte := getAll_none ((fs.map Field.wire).map toHeader) nmTransferEncoding
    (by intro h hh; simp only [List.map_map, List.mem_map, Function.comp] at hh
        obtain ⟨f, _, rfl⟩ := hh; exact (field_not_framing f).2)
  exact framing_none_of_absent _ (by simpa using hcl) (by simpa using hte)

/-! ## The theorem -/

/-- The body framing a request declares.
`@[expose]`d: a specification — what the parser must read back from `render`;
its body is its meaning. -/
@[expose] def Request.framing (r : Request) : BodyFraming :=
  match r.body with
  | none => .none
  | some b => .contentLength b.size

/-- What `parseRequestHead` must return for `r.render`: the method and target
bytes, HTTP/1.1, the wire fields in order, the request's own framing, and the
body starting right after the head.
`@[expose]`d: a specification — what the parser must read back from `render`;
its body is its meaning. -/
@[expose] def Request.expectedHead (r : Request) : RequestHead :=
  { line := { method := r.method.render.toUTF8, target := r.target.value.toUTF8,
              major := 1, minor := 1 }
    headers := (r.wireFields.map toHeader).toArray
    body := r.framing
    bodyStart := r.head.size }

theorem wireFields_ok (r : Request) : ∀ f ∈ r.wireFields, NameOk f.1 ∧ ValueOk f.2 := by
  intro f hf
  unfold Request.wireFields at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨name_bytes_ok g.name, value_bytes_ok g.value⟩
  · cases hb : r.body with
    | none => rw [hb] at hf; cases hf
    | some b =>
      rw [hb, List.mem_singleton] at hf; subst hf
      exact ⟨contentLength_name_ok, digits_value_ok b.size⟩

theorem wireFields_length (r : Request) : r.wireFields.length ≤ maxHeaders := by
  have := r.fieldsBound
  unfold Request.wireFields
  cases r.body <;> simp <;> omega

theorem framing_wireFields (r : Request) :
    framing (r.wireFields.map toHeader).toArray = .ok r.framing := by
  unfold Request.wireFields Request.framing
  cases hb : r.body with
  | none => simpa using framing_no_body r.fields
  | some b => exact framing_with_body r.fields b.size (r.bodyBound b hb)

/-- **A rendered CONNECT frames no content** (RFC 9110 §9.3.6), so the reader's
CONNECT rule (`HeadError.connectContent`) never refuses a rendered request:
a CONNECT cannot carry a body here (`Request.contentAllowed`), so its framing
is `.none`. -/
theorem connect_framing_noContent (r : Request) :
    r.method.render.toUTF8 = methodConnect → r.framing.noContent = true := by
  intro hm
  cases hb : r.body with
  | none => simp [Request.framing, hb, BodyFraming.noContent]
  | some b =>
    have ha := r.contentAllowed (by simp [hb])
    have hc : r.method = .connect := by
      have h1 : r.method.render = Rfc9110.Method.render .connect :=
        String.toByteArray_inj.mp (by simpa [methodConnect] using hm)
      revert h1
      cases r.method <;> decide
    rw [hc] at ha
    exact absurd ha (by decide)

/-- **The rendered request reads back as itself.**

For every `Request` — every method, every target and field list the types
admit, every body within the bound — `parseRequestHead`, the proved RFC 9112
parser this package's servers use, accepts `r.render` and returns exactly
`r.expectedHead`. In particular:

* the request line is one line: the method and target come back
  byte-identical, so no target can carry a second request line;
* the header block is exactly `r.wireFields`, in order: no value can carry a
  line break that the parser would read as a further field;
* the framing is `.contentLength b.size` for the body `b` actually attached, or
  `.none` without one — never a caller's number, never chunked, never the
  ambiguous pair `framing` rejects.

This is about the renderer itself, not a model of it: `Request.render` is the
function an HTTP client sends. -/
theorem parseRequestHead_render (r : Request) :
    parseRequestHead r.render = .ok r.expectedHead := by
  have hL : r.wireFields.map toHeaderL = r.wireFields.map toHeader :=
    List.map_congr_left (fun f hf => by
      simp only [toHeaderL, toHeader, lower_of_nameOk (wireFields_ok r f hf).1])
  have h := parseRequestHead_wire r.method.render.toUTF8 r.target.value.toUTF8 r.wireFields
    (r.body.getD ByteArray.empty) (method_bytes_ok r.method) (target_bytes_ok r.target)
    (fun f hf => ⟨(wireFields_ok r f hf).1.tok, (wireFields_ok r f hf).2⟩)
    (wireFields_length r) (hL ▸ framing_wireFields r) (connect_framing_noContent r)
  rw [hL] at h
  simpa [Request.render, Request.head, Request.expectedHead, ByteArray.append_assoc] using h

/-- **And the body is exactly the bytes attached**: from `bodyStart`, for the
`Content-Length` the parser derived, `r.render` holds `b`. -/
theorem render_body (r : Request) (b : ByteArray) (hb : r.body = some b) :
    r.render.extract r.expectedHead.bodyStart (r.expectedHead.bodyStart + b.size) = b := by
  simp only [Request.render, Request.expectedHead, hb, Option.getD_some]
  exact ByteArray.extract_append_eq_right rfl rfl

/-- **rfc9112-2.2-5: no CRLF before a request, and none after it.** RFC 9112
§2.2: "An HTTP/1.1 user agent MUST NOT preface or follow a request with an
extra CRLF." The rendered bytes begin with the method's first octet — a
`tchar`, so neither CR nor LF — and end exactly where the parser's own framing
of them says the message ends: `bodyStart` (`parseRequestHead_render`) plus the
length the body declares. Nothing precedes the request line and nothing
follows the content. -/
theorem render_no_extra_crlf (r : Request) :
    (∃ b, r.render[0]? = some b ∧ isTChar b = true) ∧
    r.render.size = r.expectedHead.bodyStart + (match r.body with
      | none => 0
      | some b => b.size) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hne, hall⟩ := method_bytes_ok r.method
    have h0 := size_pos_of_ne_nil hne
    have hrl : 0 < (requestLineBytes r.method.render.toUTF8 r.target.value.toUTF8).size := by
      simp only [requestLineBytes, ByteArray.size_append]; omega
    have hhead : 0 < r.head.size := by
      simp only [Request.head, ByteArray.size_append]; omega
    refine ⟨r.method.render.toUTF8[0]'h0, ?_, hall _ (Array.getElem_mem_toList (xs := _) h0)⟩
    rw [Request.render, head_append hhead, Request.head, head_append hrl, requestLineBytes,
      head_append h0]
    simp
  · simp only [Request.render, Request.expectedHead, ByteArray.size_append]
    cases r.body <;> simp

/-- The framing the parser reports is the one the request declares — the
statement `framing_rejects_cl_te` and friends protect on the way in, now
guaranteed on the way out. -/
theorem render_framing (r : Request) :
    (parseRequestHead r.render).map (·.body) = .ok r.framing := by
  rw [parseRequestHead_render]; rfl

/-- **No content where the method anticipates none, on the wire.** Whatever
`Request` is rendered, if its method is not `POST`, `PUT` or `PATCH`, the
parser reads it back as bodiless: no `Content-Length` (not even `0`) and no
content (RFC 9110 §9.3.1, §9.3.2, §9.3.5, §8.6). Holds for every request
because `Request.contentAllowed` leaves no other inhabitant. -/
theorem render_framing_bodiless (r : Request) (h : r.method.allowsRequestBody = false) :
    (parseRequestHead r.render).map (·.body) = .ok .none := by
  rw [render_framing]; simp [Request.framing, r.body_none_of_not_allowed h]

/-! ## Examples, evaluated

The theorem is the guarantee; these show what the bytes look like. -/

private def exampleRequest : Except RequestError Request :=
  Request.make? .post { value := "/token" }
    [{ name := .mk "host", value := .mk "op.example" },
     { name := .mk "content-type", value := .mk "application/x-www-form-urlencoded" }]
    (some "a=b".toUTF8)

#guard (exampleRequest.map (String.fromUTF8! ·.render)).toOption ==
  some ("POST /token HTTP/1.1\r\nhost: op.example\r\n" ++
    "content-type: application/x-www-form-urlencoded\r\ncontent-length: 3\r\n\r\na=b")

#guard ((Request.make? .get { value := "/jwks" } [{ name := .mk "host", value := .mk "h" }] none).map
  (String.fromUTF8! ·.render)).toOption == some "GET /jwks HTTP/1.1\r\nhost: h\r\n\r\n"

/-! ## Axioms

`propext`, `Quot.sound` and `Classical.choice` at most — no `sorryAx`, no
`Lean.ofReduceBool`.

The axiom audit is the gate's `fl-audit`, which computes each declaration's
axioms from the bodies. The `#print axioms` lines that stood here went when this
file became a `module`: inside a module they read Lean's exported axiom
summary, a cache that can under-report. -/

/-! ## The other direction: what the parser refuses

`parseRequestHead_render` says the renderer's output is accepted. Its
counterpart, for **any** writer that lays out a request line and field lines the
same way but lets its fields disagree about framing: the parser refuses the
whole head. This is what a `Formality.Spec` needs to show that the old
builders — which let a caller's `Content-Length` sit beside the computed one —
are rejected by the property the new one satisfies. It is a law of the reader,
so it is stated beside it: `Rfc9112.parseRequestHead_framing_error`. -/

/-! ## Each field named once (RFC 9110 §5.3, row `rfc9110-5.3-3`)

"A sender MUST NOT generate multiple field lines with the same name in a
message … unless that field's definition allows multiple field line values to
be recombined as a comma-separated list." A `Request` does not carry this:
`Request.make?` checks the parser's bounds, not the names, so a field list
naming `accept` twice renders two `accept` lines. A byte-level rule about
what this renderer writes belongs here, so it is stated here, **additively**: a
predicate (`Request.Distinct`, decidable), the shared detector naming the
repeat (`Request.repeatedName?`, `Parse.firstRepeated`), and the theorem that
a distinct request's wire fields — `Content-Length` included — and the head
the parser reads back name each field once (`Request.wireNames_nodup`,
`Request.parsed_names_distinct`). No field of `Request` changes, so no
builder breaks; a client adopts it by requiring `Request.Distinct`.

Names compare as `Std.Http.Header.Name` values, which are lower-case by type
(RFC 9110 §5.1: field names are case-insensitive), so `Accept` and `accept`
are one name here. No list-valued field is excepted: the comma-joined line
means the same as the repetition (§5.3), so a builder loses nothing by
joining, and the predicate here has that reading. -/

/-- The names of a request's own fields, in order (lower-case by type).
`@[expose]`d: a specification — what the parser must read back from `render`;
its body is its meaning. -/
@[expose] def Request.fieldNames (r : Request) : List String := r.fields.map (·.name.value)

/-- **Each field named once** (RFC 9110 §5.3).
`@[expose]`d: a Prop specification — its body is its meaning, and its
`Decidable` instance is the one of `List.Nodup` it unfolds to. -/
@[expose] def Request.Distinct (r : Request) : Prop := r.fieldNames.Nodup

instance (r : Request) : Decidable r.Distinct := inferInstanceAs (Decidable (List.Nodup _))

/-- The first field name the request repeats, if any — the package's one
detector (`Parse.firstRepeated`), for a refusal that names the field. -/
def Request.repeatedName? (r : Request) : Option String := Parse.firstRepeated r.fieldNames

theorem Request.repeatedName?_eq_none_iff (r : Request) : r.repeatedName? = none ↔ r.Distinct :=
  Parse.firstRepeated_eq_none_iff _

/-- **rfc9110-5.3-3, on the wire.** A distinct request's field lines name each
field once: its own fields (distinct names, and distinct strings have distinct
UTF-8 bytes), then the `Content-Length` `render` adds, which no `Field` can be
(`Field.notFraming`). -/
theorem Request.wireNames_nodup (r : Request) (h : r.Distinct) :
    (r.wireFields.map (·.1)).Nodup := by
  have hutf : (r.fields.map (fun f => f.name.value.toUTF8)).Nodup := by
    have := List.Pairwise.map (S := fun a b : ByteArray => a ≠ b) String.toUTF8
      (fun x y hxy e => hxy (String.toByteArray_inj.mp e)) h
    rw [List.Nodup]
    simpa [Request.fieldNames, List.map_map, Function.comp_def] using this
  unfold Request.wireFields
  rw [List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨by simpa [Field.wire, Function.comp_def] using hutf, ?_, ?_⟩
  · split <;> simp
  · intro x hx y hy e
    split at hy
    · cases hy
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, contentLengthWire] at hy
      subst hy; subst e
      obtain ⟨f, -, hfx⟩ := List.mem_map.mp hx
      have hcl : f.name.value = "content-length" := by
        have hb : f.name.value.toByteArray = "content-length".toByteArray := by
          simpa [Function.comp, Field.wire] using hfx
        exact String.toByteArray_inj.mp hb
      exact f.notFraming.1 hcl

/-- **rfc9110-5.3-3, as the parser reads it back**: the head
`parseRequestHead` returns for a distinct request's bytes has each field name
once. -/
theorem Request.parsed_names_distinct (r : Request) (h : r.Distinct) :
    parseRequestHead r.render = .ok r.expectedHead ∧
      (r.expectedHead.headers.toList.map (·.name)).Nodup := by
  refine ⟨parseRequestHead_render r, ?_⟩
  have hw := r.wireNames_nodup h
  simp only [Request.expectedHead, List.map_map]
  simpa [toHeader, Function.comp_def] using hw

/-! ### The policy, with the wrong version it rejects -/

/-- A check a request builder runs on the fields it was handed, before it
renders them. -/
abbrev FieldsCheck := List Field → Bool

/-- **The property**: every request whose fields pass the check names each
field once on the wire. -/
def FieldsCheck.Sound (chk : FieldsCheck) : Prop :=
  ∀ r : Request, chk r.fields = true → (r.wireFields.map (·.1)).Nodup

/-- The check: no field name repeats (`Parse.firstRepeated`). -/
def distinctCheck : FieldsCheck := fun fs => (Parse.firstRepeated (fs.map (·.name.value))).isNone

theorem distinctCheck_sound : distinctCheck.Sound := by
  intro r hr
  apply r.wireNames_nodup
  have : Parse.firstRepeated r.fieldNames = none := by
    simpa [distinctCheck, Request.fieldNames] using hr
  exact (Parse.firstRepeated_eq_none_iff _).mp this

/-- `accept: */*`, a field a caller plausibly passes twice — once by hand and
once from a default. -/
def acceptAll : Field := { name := .mk "accept", value := .mk "*/*" }

/-- A request with `accept` twice: `Request.make?` admits it (bounds only). -/
def acceptTwice : Request :=
  { method := .get, target := ⟨"/", by decide⟩, fields := [acceptAll, acceptAll], body := none,
    fieldsBound := by decide, bodyBound := fun _ h => (by cases h),
    contentAllowed := fun h => (by cases h) }

/-- **`Formality.Spec`: a builder's field check puts no name on the wire
twice** (RFC 9110 §5.3). The counter is the check `Request.make?` runs today
— the bounds and nothing about names — under which `accept` goes out twice. -/
def distinctFieldsSpec : Formality.Spec FieldsCheck where
  prop := FieldsCheck.Sound
  impl := distinctCheck
  satisfies := distinctCheck_sound
  counter := fun _ => true
  rejects := by
    intro h
    have := h acceptTwice rfl
    simp [acceptTwice, Request.wireFields, Field.wire, acceptAll] at this

end Rfc9112
