-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
public import Rfc3986.Percent
-- Proofs here reduce core String/ByteArray bodies, which modules do not export:
-- visible to this file only. This package's own modules are imported plainly:
-- Lake hashes an `import all` target's `.olean.server` (declaration positions)
-- into this file's trace, so every proof edit there would rebuild this file.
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
# Percent-encoding and query strings

This module is a direct response to a **HIGH-severity finding** in a web
framework built on this stack, and to the same defect in Lean's own
`Std.Http.URI.Query`. The
defect is worth stating precisely, because the API below is shaped entirely
around making it *unrepresentable*.

## The bug: encoding is not the inverse of decoding

A query-parameter validator looked up a parameter by calling
`Query.findAll decodedKey`, and `findAll` re-encoded that key internally before
comparing it against the raw, still-encoded bytes stored in the query. So:

```
    ?%6Fwner=victim
```

`%6F` is an over-encoded `o`. Decoding gives the key `owner`, so `owner` showed
up in the list of keys the request supplied. But looking `owner` up re-encoded
it to the *canonical* spelling `owner`, which does not equal the stored bytes
`%6Fwner`, so the lookup matched nothing. Result: `{"owner":[]}` — a
**schema-valid empty array** where an attacker-chosen filter used to be. The
validator saw the key, reported the key, and then quietly dropped its value.

A validator that can be talked out of seeing a value is worse than no validator
at all: the caller believes filtering happened.

The root cause is not a typo. It is that `decode` is **many-to-one**
(`%6F`, `%6f` and `o` all decode to `o`) so it has *no* inverse, and
`encode` is only a *section* of it: `decode (encode b) = b` holds, but
`encode (decode s) = s` is false for every non-canonical `s`. Composing
`encode` after `decode` — which is exactly what "look the key up by re-encoding
it" does — is therefore not the identity, and the mismatch is attacker-chosen.

## The rule this module enforces

> **Decode once, at the boundary. Compare decoded bytes to decoded bytes.
> Never look a key up by re-encoding it.**

`parseQuery` produces `Array (ByteArray × ByteArray)` of **already-decoded**
key/value pairs, and `findFirst?` / `findAll` take a **decoded** key and do a
plain byte-equality test against the decoded stored keys. There is no code path
in this file that encodes anything during a lookup. `percentEncode` exists only
to *build* a query string for output, never to interpret one.

## What we found in `Std.Http.URI` (v4.33.0)

Checked at
the v4.33.0 toolchain's `src/lean/Std/Http/Data/URI/`:

* `Basic.lean:447`  `Query.find? (query) (key : String) := query.findEncoded? (EncodedQueryParam.encode key)`
* `Basic.lean:464`  `Query.findAll (query) (key : String) := query.findAllEncoded (EncodedQueryParam.encode key)`
* `Basic.lean:478`  `Query.contains` — same shape.

`Query` stores `EncodedQueryParam` (i.e. *encoded* bytes), and `findEncoded?`
compares with `x.fst.toByteArray = key.toByteArray` — raw encoded-byte equality.
So `find?`/`findAll`/`contains` are precisely "re-encode the key and compare
encoded bytes". Its own doc comment even claims this "avoids aliasing between
raw and pre-encoded spellings" — it does the opposite: it makes `%6Fwner`
unreachable by the name `owner` that `toDecodedSegments`-style decoding reports.

The other half of the problem is that Std's decoder is **lenient**
(`Encoding.lean:503`, `EncodedQueryString.decode`): on `%zz`, and on a truncated
`%` or `%A` at the end of input, it *pushes the bytes through literally* rather
than failing. So `%zz` and the literal text `%zz` decode to the same string, and
`%2f` / `%2F` / (in a path context) `/` collapse together. Two spellings, one
value, no error — which is the raw material every parser-differential attack is
made of. Std's own `isValidPercentEncoding` (`Encoding.lean:80`) is strict, but
`decode` does not call it.

We are **not** claiming Std is unusable — `EncodedQueryParam` is a genuinely
nice invariant-carrying type, and the encode side is canonical and fine. We are
saying that its *lookup* API composes the two directions in the unsound order,
and that its decoder's leniency removes the one defence (an error) that would
have surfaced the aliasing. This module therefore does not wrap `Std.Http`; it
re-derives the layer with a **strict** decoder and lookups that never encode.

## Design decisions, stated up front

1. **Strict decoding.** `%zz`, `%2`, a trailing `%`, and `%` followed by one hex
   digit at end of input are all **errors**, not literal text. Rationale above:
   leniency is exactly how two spellings map to one value.
2. **Canonical encoding.** `percentEncode` emits **uppercase** hex and encodes
   **everything** outside the RFC 3986 unreserved set `A-Za-z0-9-._~`. One
   spelling per byte string. Canonicity is what makes `decode ∘ encode = id`
   provable, and what makes `percentEncode` injective.
3. **`+` is a mode, not a default.** In `application/x-www-form-urlencoded`,
   `+` means space; in a generic RFC 3986 URI query it is an ordinary literal
   `+`. Guessing is how `a+b` becomes `a b` in one layer and stays `a+b` in the
   next. So the mode is an explicit argument (`PlusMode`), both are offered,
   and there is no default that silently picks for you at the parse level —
   `parseQuery` requires you to say which one you mean.
4. **Duplicates are kept, in order.** Dropping or last-wins-merging duplicate
   keys is another parser-differential: `?a=1&a=2` must not become a value the
   validator and the consumer disagree about.
5. **`k` with no `=` is distinct from `k=`.** Both are representable
   (`Param.value : Option ByteArray`); the flat `(key, value)` view maps a
   missing value to `ByteArray.empty` and is documented as lossy in exactly
   that one respect.
-/

namespace Url
open Parse

open Parse.Parser

/-! ## Hex digits

The digits and their values are `Rfc3986.Percent`'s (formality-rfc3986, the
standards ladder's RFC 3986 rung): `hexVal` reads either case on input (§2.1,
*"The uppercase hexadecimal digits 'A' through 'F' are equivalent to the
lowercase digits 'a' through 'f'"*), `hexDigit` writes upper case. This module
used to carry its own copies (`isHexDigitByte`, `hexVal?`, `hexDigitOf`);
they were deleted 2026-10-30 so there is one percent codec. -/

/-- A byte's hex value, through the library's `hexVal` (a byte above 0x7F is
not a hex digit). -/
@[inline] def byteHexVal (b : UInt8) : Option Nat := Rfc3986.Percent.hexVal (Char.ofNat b.toNat)

/-- Parse one hex digit, returning its value. `Parser true`: it eats a byte. -/
def hexDigit : Parser true UInt8 :=
  Parser.cast rfl
    (satisfy (fun b => (byteHexVal b).isSome) "hex digit" >>== fun b =>
      match byteHexVal b with
      | some v => Parser.pure v.toUInt8
      | none   => Parser.fail (c₁ := false) "hex digit")

/-- Parse `%XX` into the byte it denotes. **Strict**: a `%` not followed by two
hex digits is a parse error here, and (because `percentDecode` commits after a
`%`) that error propagates rather than degrading into literal text. -/
def percentByte : Parser true UInt8 :=
  Parser.inContext
    (Parser.cast rfl
      (byte 0x25 *>> (hexDigit >>== fun hi =>
        Parser.map (fun lo => hi * 16 + lo) hexDigit)))
    "percent-escape"

/-! ## Decoding -/

/-- Bytes that a percent-decoder passes through untouched depend on the context
(a `&` terminates a query pair but is fine inside a path segment), so the
"literal" predicate is a parameter. -/
abbrev Literal := UInt8 → Bool

/-- What `+` means. Never inferred: see design decision 3 above. -/
inductive PlusMode where
  /-- RFC 3986 generic URI query: `+` is an ordinary literal `+`. -/
  | literal
  /-- `application/x-www-form-urlencoded` (HTML form submission, and what every
  browser sends for `GET` forms): `+` decodes to a space, and a literal `+`
  must be written `%2B`. -/
  | space
deriving Repr, @[expose] DecidableEq, Inhabited
-- `@[expose]` on the derived equality: decidable equality is a function of
-- the type, so exposing it hides nothing; clients decide equations of these
-- values (a mode) by evaluation.

/-- One decoded chunk: either an escape, a `+`-as-space, or a literal byte. -/
@[inline] def chunk (lit : Literal) (pm : PlusMode) : Parser true UInt8 :=
  match pm with
  | .literal => Parser.cast rfl (percentByte <||> satisfy lit "unreserved byte")
  | .space   =>
      Parser.cast rfl
        (percentByte
          <||> Parser.map (fun _ => (0x20 : UInt8)) (byte 0x2B)
          <||> satisfy (fun b => lit b && b != 0x2B) "unreserved byte")

/-- Decode a percent-encoded run, stopping at the first byte that is neither a
`%`-escape nor accepted by `lit`. Zero-length is a success (an empty value is a
real thing: `?a=`), hence `Parser false`.

**Strictness lives in `percentByte`, not here.** Because `%` is not in any
sensible `lit`, a malformed escape makes this parser *stop* at the `%` rather
than consume it — and every caller below then hits `%` where it expected `&`,
`=` or end-of-input and reports an error. That is the whole point: there is no
input on which a bad escape silently becomes literal text. `percentDecodeAll`
makes this a hard error directly. -/
def percentDecode (lit : Literal) (pm : PlusMode) : Parser false ByteArray :=
  Parser.map (fun arr => arr.foldl (fun acc b => acc.push b) ByteArray.empty)
    (Parser.many (chunk lit pm))

/-- The RFC 3986 **unreserved** set: `A-Za-z0-9-._~` — `Rfc3986.Percent.isUnreserved`,
on a byte. Everything else must be escaped in canonical form.
`@[expose]`d: the RFC 3986 §2.3 alphabet on a byte: `percentEncode`'s default
`keep`, which statements about the encoder's output quantify over and clients
decide of literal bytes. -/
@[inline, expose] def isUnreserved (b : UInt8) : Bool := Rfc3986.Percent.isUnreserved (Char.ofNat b.toNat)

/-- Bytes allowed *unescaped* inside a query key or value. Deliberately narrow:
the unreserved set, plus the handful of sub-delims real clients emit raw, plus
`+`. `&`, `=`, `%`, `#` and `?` are excluded — they are structural, and
accepting them raw is how `a=b&c` smuggles a second parameter through a
validator that thought it had one value.

`+` (0x2B) is in the set because under `PlusMode.literal` it is an ordinary
character and rejecting `?a=x+y` outright would be wrong for a generic URI
query. Under `PlusMode.space`, `chunk` masks it out of this set *before*
consulting it and handles it separately as a space, so the two modes disagree
about `+` and about nothing else — which is exactly the documented difference
between RFC 3986 and `application/x-www-form-urlencoded`. -/
@[inline] def isQueryLiteral (b : UInt8) : Bool :=
  isUnreserved b || b == 0x21 || b == 0x24 || b == 0x27 || b == 0x28
    || b == 0x29 || b == 0x2A || b == 0x2B || b == 0x2C || b == 0x3A
    || b == 0x3B || b == 0x2F || b == 0x40

/-- Decode a complete byte string, requiring the whole input to be consumed.
This is the strict entry point: `%zz`, `%2`, `%`, and any structural byte left
over all produce an `Error` naming the offset. -/
def percentDecodeAll (b : ByteArray) (lit : Literal := isUnreserved)
    (pm : PlusMode := .literal) : Except Error ByteArray :=
  Parser.parseComplete (percentDecode lit pm) b

/-- `Option`-flavoured wrapper, for stating the round-trip law compactly. -/
def percentDecode? (b : ByteArray) (lit : Literal := isUnreserved)
    (pm : PlusMode := .literal) : Option ByteArray :=
  match percentDecodeAll b lit pm with
  | .ok v => some v
  | .error _ => none

/-! ## Encoding

`Rfc3986.Percent.encode`, on bytes: one canonical spelling per byte string —

* a byte in the `keep` set is emitted as itself (never `%`: the library
  encodes `%` whatever `keep` says, §2.4);
* every other byte becomes `%` followed by **two uppercase hex digits**, always
  two, never lowercase, never omitted for values below 16.

Uppercase-and-always-two is not an aesthetic choice. It is what makes
`percentEncode` injective (`percentEncodeStr_injective`, from the library's
`decode_encode`) — i.e. what lets the theorems at the bottom of this file be
true. -/

/-- The library's encoding of `b`, as characters (all ASCII). -/
def percentEncodeChars (b : ByteArray) (keep : Literal := isUnreserved) : List Char :=
  Rfc3986.Percent.encode (fun c => keep c.toNat.toUInt8) b.data.toList

/-- Canonical percent-encoding of a byte string. Defaults to the RFC 3986
unreserved set, which is the maximally-escaping choice and therefore the one
that is safe in every context (path, query, fragment, form body).

Note it never emits `+`: a space becomes `%20`, which decodes correctly under
**both** `PlusMode`s. If you must produce form-urlencoded output where `+` is
expected, post-process; do not widen this function. -/
def percentEncode (b : ByteArray) (keep : Literal := isUnreserved) : ByteArray :=
  ⟨((percentEncodeChars b keep).map (·.toNat.toUInt8)).toArray⟩

/-- String view of the canonical encoding. -/
def percentEncodeStr (b : ByteArray) (keep : Literal := isUnreserved) : String :=
  String.ofList (percentEncodeChars b keep)

/-- **The encoder is RFC 3986's percent-encoding** (§2.1): the string is
`Rfc3986.Percent.encode` of the bytes, keeping the bytes `keep` keeps. The law
a client evaluates an encoded literal through (`Rfc3986.Percent.encode` is
the standard's own, and exposed), and the one that ties this codec to the
rung below it rather than to its own loop. -/
theorem percentEncodeStr_eq (b : ByteArray) (keep : Literal) :
    percentEncodeStr b keep
      = String.ofList (Rfc3986.Percent.encode (fun c => keep c.toNat.toUInt8) b.data.toList) :=
  (rfl)

/-! ## Query strings -/

/-- One parsed parameter, **already decoded**.

`value = none` records `?flag` (key present, no `=`); `value = some ""` records
`?flag=` (key present, empty value). Collapsing those two is a small
parser-differential of its own — PHP and Rack disagree about it — so we keep
them apart at this layer and let the caller decide. -/
structure Param where
  key   : ByteArray
  value : Option ByteArray
deriving Inhabited

/-- A parsed query: decoded pairs, **in source order, duplicates kept**. -/
abbrev Query := Array Param

/-- Parse one `key`, `key=`, or `key=value`. Consuming: a parameter with an
empty key *and* no `=` is not a parameter, it is a stray `&`, and rejecting it
keeps `many` well-founded and `?a=1&&b=2` an error rather than a guess. -/
def param (pm : PlusMode) : Parser true Param :=
  Parser.cast rfl
    ((percentDecode isQueryLiteral pm >>== fun k =>
      (Parser.optional (byte 0x3D *>> percentDecode isQueryLiteral pm)) >>== fun v =>
        match v with
        | none =>
            -- `k` alone: only a parameter if `k` is non-empty.
            if k.size = 0 then Parser.fail (c₁ := false) "query parameter"
            else Parser.pure { key := k, value := none }
        | some val => Parser.pure { key := k, value := some val })
      |> Parser.cast rfl)
  |>.inContext "query parameter"
  |> fun p => ⟨fun c =>
      -- Re-impose the `true` index honestly: a `Param` always costs ≥1 byte,
      -- since an empty key with no `=` is rejected above and any other shape
      -- contains at least one literal byte or an `=`.
      match p.run c with
      | .ok a rest => if rest.pos > c.pos then .ok a rest
                      else .err { pos := c.pos, expected := "non-empty query parameter" }
      | .err e => .err e⟩

/-- Parse a whole query string (the part **after** `?`, with the `?` already
stripped) into decoded pairs.

`pm` is mandatory — see design decision 3. Use `.space` for a form body or for
a browser-submitted `GET` form; use `.literal` for a generic URI query you will
hand to something that expects RFC 3986 semantics.

An empty input is an empty query, not an error. Anything else that does not
parse — a bad escape, a stray `&`, a raw `?` or `#` — is an `Error` with a byte
offset. There is no lenient mode. -/
def parseQuery (b : ByteArray) (pm : PlusMode) : Except Error Query :=
  if b.size = 0 then .ok #[]
  else Parser.parseComplete (Parser.sepBy1 (param pm) (byte 0x26)) b

/-- Flat `(key, value)` view, mapping a missing value to the empty byte string.
Lossy in exactly one documented way (see `Param`); provided because most callers
genuinely do not care and the alternative is each of them inventing the same
`getD`. -/
def Query.pairs (q : Query) : Array (ByteArray × ByteArray) :=
  q.map fun p => (p.key, p.value.getD ByteArray.empty)

/-- Convenience: parse straight to flat decoded pairs. -/
def parseQueryPairs (b : ByteArray) (pm : PlusMode) :
    Except Error (Array (ByteArray × ByteArray)) :=
  (parseQuery b pm).map Query.pairs

/-! ## `application/x-www-form-urlencoded`

The media type an HTML form POSTs, and what OIDC's `response_mode=form_post`
uses to return an authorization response in a request body rather than a URL.

**It is the query grammar with one difference**, and the difference is the whole
reason this is named separately: `+` means a space. In a generic URI query `+`
is a literal `+` (RFC 3986 §3.4 makes it a sub-delim), so the same bytes decode
to different strings depending on which rule applies. A client that uses the URI
rule on a form body turns `a+b` into `a+b` where the sender meant `a b` — silent
corruption of any value containing a space, which for an OAuth `state` or `code`
means a comparison that fails for no visible reason.

The [WHATWG URL standard](https://url.spec.whatwg.org/#urlencoded-parsing)
defines the parsing; there is no RFC, which is itself worth knowing when looking
for the authority. -/

/-- Parse an `application/x-www-form-urlencoded` body.

`PlusMode.space` is not a default here — it is what the media type *means*. -/
def parseFormBody (b : ByteArray) : Except Error (Array (ByteArray × ByteArray)) :=
  parseQueryPairs b .space

/-- **An empty query has no parameters** — it is not an error. -/
theorem parseQuery_empty (pm : PlusMode) : parseQuery ByteArray.empty pm = .ok #[] := by
  simp [parseQuery]

/-- **An empty form body is the empty form** (no field, no error): a request
that carried no body has no fields to read. -/
theorem parseFormBody_empty : parseFormBody ByteArray.empty = .ok #[] := by
  simp [parseFormBody, parseQueryPairs, parseQuery_empty, Except.map, Query.pairs]


/-! ## Decoded octets as text (RFC 3986 §7.3)

> Note, however, that the "%00" percent-encoding (NUL) may require special
> handling and should be rejected if the application is not expecting to
> receive raw data within a component.

A decoded key or value is octets — raw data, which `Param` keeps. A caller that
wants **text** converts with `text?`, which is `Rfc3986.Percent.textOfOctets?`:
UTF-8, and octet 0 refused (`text?_nul`). A server's query and form decoding
convert through it. -/

/-- Decoded octets as text: UTF-8, never containing octet 0. -/
def text? (b : ByteArray) : Option String := Rfc3986.Percent.textOfOctets? b.data.toList

/-- **§7.3: decoded octets containing `%00`'s octet are not text.** -/
theorem text?_nul {b : ByteArray} (h : (0 : UInt8) ∈ b.data.toList) : text? b = none :=
  Rfc3986.Percent.textOfOctets?_nul h

/-- Decoded pairs as text; a pair whose key or value is not text is dropped. -/
def textPairs (ps : Array (ByteArray × ByteArray)) : Array (String × String) :=
  ps.filterMap fun (k, v) =>
    match text? k, text? v with
    | some ks, some vs => some (ks, vs)
    | _, _ => none

/-- No pairs, no text pairs. -/
@[simp] theorem textPairs_empty : textPairs #[] = #[] := by simp [textPairs]

/-- Every pair `textPairs` keeps is the text of a decoded pair. -/
theorem mem_textPairs {ps : Array (ByteArray × ByteArray)} {k v : String} (h : (k, v) ∈ textPairs ps) :
    ∃ kb vb, (kb, vb) ∈ ps ∧ text? kb = some k ∧ text? vb = some v := by
  simp only [textPairs, Array.mem_filterMap] at h
  obtain ⟨⟨kb, vb⟩, hm, he⟩ := h
  refine ⟨kb, vb, hm, ?_⟩
  split at he
  · rename_i ks vs hk hv
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hk, hv⟩
  · cases he

/-! ## Lookup — on decoded bytes, always

Every function here takes an **already-decoded** key and compares it, byte for
byte, against the already-decoded keys in the parsed query.

None of them calls `percentEncode`. That is the invariant the whole module
exists to hold, and it is why `?%6Fwner=x` and `?owner=x` are indistinguishable
to `findAll (decoded "owner")` — as they must be, since they *are* the same
request as far as the origin server is concerned. The framework's bug and the
`Std.Http.URI.Query.findAll` bug are both "and then it re-encoded the key";
there is no such step to get wrong here.

If you find yourself wanting `findAllEncoded`, the answer is no: decode the
query once, at the boundary, and stay in decoded space. -/

/-- Byte-string equality. `ByteArray`'s `BEq` compares the underlying `Array`,
which is what we want, but we spell it out so the comparison being *structural
on decoded bytes* is visible at the call site. -/
@[inline] def bytesEq (a b : ByteArray) : Bool := a.data == b.data

/-- First value for a decoded key, or `none` if the key is absent.
Distinguishes absent (`none`) from present-without-value (`some none`). -/
def Query.findFirst? (q : Query) (key : ByteArray) : Option (Option ByteArray) :=
  (q.find? fun p => bytesEq p.key key).map Param.value

/-- Every value for a decoded key, **in source order**. Duplicates are the
caller's to reject or fold; silently keeping only one is how `?a=1&a=2` turns
into a disagreement between the validator and the consumer. -/
def Query.findAll (q : Query) (key : ByteArray) : Array (Option ByteArray) :=
  (q.filter fun p => bytesEq p.key key).map Param.value

/-- **Every value for the key, duplicates kept**: a value is in `findAll` exactly
when some parameter carries the key with that value — the second `a` of
`?a=1&a=2` as much as the first. A lookup that kept one would be refuted. -/
theorem Query.mem_findAll (q : Query) (key : ByteArray) (v : Option ByteArray) :
    v ∈ q.findAll key ↔ ∃ p ∈ q, bytesEq p.key key = true ∧ p.value = v := by
  simp [Query.findAll, Array.mem_map, Array.mem_filter, and_assoc]

/-- …and as many values as parameters with the key. -/
theorem Query.size_findAll (q : Query) (key : ByteArray) :
    (q.findAll key).size = (q.filter fun p => bytesEq p.key key).size := by
  simp [Query.findAll]

/-- Is the key present at all? -/
def Query.contains (q : Query) (key : ByteArray) : Bool :=
  q.any fun p => bytesEq p.key key

/-- `findFirst?` flattening "absent" and "present but valueless" to `none`.
Named `?` rather than `!` because it still cannot panic; named *loudly* because
the flattening is exactly the distinction some frameworks lose. -/
def Query.findValue? (q : Query) (key : ByteArray) : Option ByteArray :=
  match q.findFirst? key with
  | some (some v) => some v
  | _ => none

/-- String-keyed conveniences. The `String` is converted to UTF-8 bytes and
compared **as decoded bytes** — it is *not* percent-encoded first. That
sentence is the entire security property of this module. -/
def Query.findAllStr (q : Query) (key : String) : Array (Option ByteArray) :=
  q.findAll key.toUTF8

@[inherit_doc Query.findAllStr]
def Query.findFirstStr? (q : Query) (key : String) : Option (Option ByteArray) :=
  q.findFirst? key.toUTF8

/-! ## Serialisation back out -/

/-- Render decoded pairs back to a canonical query string. Round-tripping a
*parsed* query through this is **not** the identity on bytes — it normalises
`%6F` to `o` and `%2f` to `%2F` — and that is intended: canonicalising is
useful, pretending it was a no-op is not. -/
def renderQuery (q : Query) : ByteArray :=
  q.foldl (init := ByteArray.empty) fun acc p =>
    let acc := if acc.size = 0 then acc else acc.push 0x26
    let acc := acc ++ percentEncode p.key
    match p.value with
    | none => acc
    | some v => (acc.push 0x3D) ++ percentEncode v

/-! ## Laws

### What is true

* `percentEncode` is **injective**, proved outright
  (`percentEncodeStr_injective`, `percentEncode_injective`): the encoder is
  `Rfc3986.Percent.encode`, and the library's decoder undoes it
  (`Rfc3986.Percent.decode_encode`). Before 2026-10-30 this module had its own
  encoder, and injectivity was proved only *given* the round trip
  (`percentEncode_injective_of_roundTrip`, kept below).
* `percentDecode? (percentEncode b) = some b` — the round trip through **this
  module's parser** (`percentDecode`, the decoder `parseQuery` runs inside the
  query grammar, with its literal set and `PlusMode`). Kernel-checked on every
  single byte and a corpus, not proved in general: see "Status of the proofs".

### What is FALSE, stated plainly

`percentEncode (percentDecode s) = s` is **false**, and no amount of care in
this module can make it true, because `percentDecode` is not injective:

* `%6F` and `o` both decode to the single byte `o` (0x6F). Encoding `o` gives
  `o`, so the round trip through `%6F` loses the escape.
* `%2f` and `%2F` both decode to `/` (0x2F). Encoding gives `%2F`, so the
  lowercase spelling is gone.
* Under `PlusMode.space`, `+` and `%20` both decode to a space, and encoding
  gives `%20`.

Three distinct inputs, one output each time. A function that is not injective
has no left inverse; that is not a limitation of our proof effort, it is
arithmetic. **This is exactly the fact the framework's bug and
`Std.Http.URI.Query.findAll` both assume away**, and it is why lookups in this
module never re-encode. `renderQuery` is honestly documented as a
*canonicaliser*, not a round trip.

### Status of the proofs

**Proved**: the encoder's laws (above, and its output alphabet below); the
hex layer is the library's (`Rfc3986.Percent.hexVal_hexDigit`, every nibble
read back; `Rfc3986.Percent.hexDigit_upper`). The repetition underlying
`percentDecode` is formality-parse's to characterise, and it does:
`Parse.Laws`' `ManyRun` and `run_many_eq_ok_iff` state what `many` returns, so
a proof of the parser round trip cites those rather than unfolding
`Parse.Parser.manyAux` (whose body is not exported). This module carried its
own `manyAux_eq`/`_err`/`_ok` unfolding lemmas until 2026-11-15; nothing used
them, and the laws supersede them.

**Not proved: the parser round trip**, `percentDecode_percentEncode`, stated
below and left **commented out, not `sorry`-ed**. The encoder's half is now
the library's (`decode_encode`); what remains is a `Cursor`-level lemma of the
form "a cursor whose remaining bytes are `encode x ++ rest` runs `chunk` to
`x` and leaves a cursor whose remaining bytes are `rest`". The repetition
around it is no longer the obstacle: `Parse.Laws`' `run_many_eq_ok_iff` turns
it into a `ManyRun` over `chunk`, so the missing piece is a fact about `chunk`
alone.

What we do instead is verify it at finitely many inputs: `roundTripsAt` is a
decidable predicate, `roundTrip_all_single_bytes` checks all 256 single-byte
inputs, and `roundTrip_corpus` checks a corpus containing the hostile strings
from the security finding (`Url.QueryKernel`).

These are **kernel-checked** (`decide +kernel`) on the real parser: `manyAux`
is well-founded on a `Nat` measure, which the kernel unrolls
(`WellFounded.Nat.fix`; measured in `Rfc8259.KernelChecked`). They live in a
plain file because the kernel needs `Parse.Core`'s bodies, which a module
importing it does not see. Until
2026-11-05 they were `native_decide`, on the belief that it did not. They are
still finitely many inputs, not the general law. -/

/-- Decidable form of the round-trip law at one concrete input. -/
def roundTripsAt (b : ByteArray) : Bool :=
  match percentDecode? (percentEncode b) with
  | some b' => bytesEq b' b
  | none => false

/-- The round-trip law at every single-byte input. All 256 bytes exercise
every branch of both directions, so this is the interesting case — finitely.
Discharged by `decide +kernel` (`Url.QueryKernel`). -/
def roundTripsOnAllBytes : Bool :=
  (List.range 256).all fun n => roundTripsAt (ByteArray.empty.push n.toUInt8)

/-- The specific inputs from the security finding, plus the classic aliasing
pairs. Each is a decoded key that must survive `encode`-then-`decode`. -/
def roundTripCorpus : List ByteArray :=
  [ "owner".toUTF8, "o".toUTF8, "/".toUTF8, " ".toUTF8, "+".toUTF8
  , "%".toUTF8, "a=b&c".toUTF8, "".toUTF8, "~-._".toUTF8
  , "ÿ".toUTF8, "key with spaces".toUTF8 ]

/-- Whole-corpus check. -/
def roundTripCheck : Bool := roundTripCorpus.all roundTripsAt

/-- The over-encoded key from the bug report decodes to the plain key, and
**lookup by the decoded key finds it**. This is the regression the whole module
exists to prevent; it is a `Bool` you can evaluate, not a comment. -/
def overEncodedKeyIsFound : Bool :=
  match parseQuery "%6Fwner=victim".toUTF8 .literal with
  | .ok q => (q.findAllStr "owner").size == 1
  | .error _ => false

/-- ...and the plain spelling behaves identically. Two spellings, one meaning,
*and the same lookup result* — as opposed to Std's behaviour, where only one of
these two returns a hit. -/
def plainKeyIsFound : Bool :=
  match parseQuery "owner=victim".toUTF8 .literal with
  | .ok q => (q.findAllStr "owner").size == 1
  | .error _ => false

/-- Strictness: a malformed escape is an error, never literal text. -/
def badEscapeRejected : Bool :=
  (parseQuery "a=%zz".toUTF8 .literal).toOption.isNone
    && (parseQuery "a=%2".toUTF8 .literal).toOption.isNone
    && (parseQuery "a=%".toUTF8 .literal).toOption.isNone

/-! ### Injectivity, proved -/

/-- Distinct byte strings have distinct encodings, whatever `keep` is: decoding
(`Rfc3986.Percent.decode_encode`) gives each back. -/
theorem percentEncodeChars_injective {keep : Literal} {x y : ByteArray}
    (h : percentEncodeChars x keep = percentEncodeChars y keep) : x = y := by
  have hx := Rfc3986.Percent.decode_encode (fun c => keep c.toNat.toUInt8) x.data.toList
  have hy := Rfc3986.Percent.decode_encode (fun c => keep c.toNat.toUInt8) y.data.toList
  unfold percentEncodeChars at h
  rw [h, hy] at hx
  obtain ⟨⟨xs⟩⟩ := x
  obtain ⟨⟨ys⟩⟩ := y
  simp only [Option.some.injEq] at hx
  simp [hx]

/-- **`percentEncodeStr` is injective.** -/
theorem percentEncodeStr_injective {keep : Literal} {x y : ByteArray}
    (h : percentEncodeStr x keep = percentEncodeStr y keep) : x = y := by
  apply percentEncodeChars_injective (keep := keep)
  have := congrArg String.toList h
  simpa [percentEncodeStr] using this

/-- **Injectivity of `percentEncode`, given the round trip** — the statement
this module carried before its encoder was the library's; kept, since
`percentEncode_injective` now holds outright. -/
theorem percentEncode_injective_of_roundTrip
    (keep : Literal) (pm : PlusMode)
    (rt : ∀ b : ByteArray, percentDecode? (percentEncode b keep) isUnreserved pm = some b)
    {x y : ByteArray} (h : percentEncode x keep = percentEncode y keep) : x = y := by
  have hx := rt x
  have hy := rt y
  rw [h] at hx
  rw [hx] at hy
  exact Option.some.inj hy

/-
**STATED, NOT PROVED — deliberately left as a comment rather than a `sorry`.**

theorem percentDecode_percentEncode (b : ByteArray) (pm : PlusMode) :
    percentDecode? (percentEncode b isUnreserved) isUnreserved pm = some b

The blocker is the parser half only (see "Status of the proofs"): a
`Cursor`-level lemma that `chunk` reads one encoded byte and advances past it,
composed through `Parse.Laws`' `run_many_eq_ok_iff`. Until then `roundTrip_all_single_bytes` and
`roundTrip_corpus` check it at finitely many inputs (`decide +kernel`).

The converse, `percentEncode (percentDecode s) = s`, is FALSE — see the "What
is FALSE" section above for three counterexamples. It is not stated even as a
comment-theorem, because it should never be believed.
-/


/-! ## The output alphabet

`percentEncode` emits only unreserved bytes, `%`, and upper-case hex digits.
Stated because a *consumer* depends on it: an OAuth client's HTTP Basic
credential puts `percentEncode clientId` before a `':'` in an RFC 7617 credential, which is only
unambiguous if the encoding can never contain a `':'` itself (nor a control
character, which RFC 7617 forbids). -/

/-- The bytes `percentEncode` can emit.
`@[expose]`d: the encoder's output alphabet — a decidable specification
`percentEncodeStr_chars` is stated through; clients decide it over the 128
ASCII bytes (`∀ n < 128, …`) to read off what an encoded value cannot contain.
-/
@[expose] def isEncodedOutput (b : UInt8) : Bool :=
  isUnreserved b || b == 0x25 || (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46)

private theorem hexDigit_output : ∀ n : Fin 16,
    (Rfc3986.Percent.hexDigit n.val).toNat < 128
      ∧ isEncodedOutput (UInt8.ofNat (Rfc3986.Percent.hexDigit n.val).toNat) = true := by
  decide

/-- **Every character `percentEncodeChars` emits is ASCII and an encoded-output
byte** — in particular never `':'` and never a control character. -/
theorem percentEncodeChars_chars (b : ByteArray) :
    ∀ c ∈ percentEncodeChars b, c.toNat < 128 ∧ isEncodedOutput (UInt8.ofNat c.toNat) = true := by
  intro c hc
  rcases Rfc3986.Percent.mem_encode hc with ⟨hlt, hk, -⟩ | rfl | ⟨n, rfl⟩
  · refine ⟨hlt, ?_⟩
    simp only [isEncodedOutput, Bool.or_eq_true]
    exact Or.inl (Or.inl (Or.inl hk))
  · decide
  · exact hexDigit_output n

/-- **Every character of `percentEncodeStr` is ASCII and an encoded-output byte.** -/
theorem percentEncodeStr_chars (b : ByteArray) :
    ∀ c ∈ (percentEncodeStr b).toList,
      c.toNat < 128 ∧ isEncodedOutput (UInt8.ofNat c.toNat) = true := by
  simpa [percentEncodeStr] using percentEncodeChars_chars b

/-- **Every byte `percentEncode` emits is unreserved, `%`, or an upper-case hex
digit.** For every input. -/
theorem percentEncode_bytes (b : ByteArray) :
    ∀ x ∈ (percentEncode b).data.toList, isEncodedOutput x = true := by
  intro x hx
  simp only [percentEncode, List.toList_toArray, List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact (percentEncodeChars_chars b c hc).2

/-- The encoding's bytes are its characters: every one is ASCII. -/
theorem percentEncode_chars_eq (b : ByteArray) (keep : Literal) :
    (percentEncode b keep).data.toList.map (fun x => Char.ofNat x.toNat) = percentEncodeChars b keep := by
  simp only [percentEncode, List.toList_toArray, List.map_map]
  conv => rhs; rw [← List.map_id (percentEncodeChars b keep)]
  apply List.map_congr_left
  intro c hc
  have hlt : c.toNat < 128 := by
    rcases Rfc3986.Percent.mem_encode hc with ⟨hlt, -⟩ | rfl | ⟨n, rfl⟩
    · exact hlt
    · decide
    · exact (hexDigit_output n).1
  have e : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    rw [UInt8.toNat_ofNat']
    omega
  simp only [Function.comp_apply, id, Nat.toUInt8]
  rw [e]
  exact Char.ofNat_toNat c

/-- **`percentEncode` is injective**, for every `keep`. -/
theorem percentEncode_injective {keep : Literal} {x y : ByteArray}
    (h : percentEncode x keep = percentEncode y keep) : x = y := by
  apply percentEncodeChars_injective (keep := keep)
  rw [← percentEncode_chars_eq x keep, ← percentEncode_chars_eq y keep, h]

end Url
