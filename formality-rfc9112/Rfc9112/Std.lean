-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9112
public import Std.Http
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
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section

/-!
# Interoperating with `Std.Http`

`Rfc9112` deliberately defines its own `Headers`, `StatusLine` and
`BodyFraming`. This module converts those into the standard library's types, so
that using the proved parser costs a caller nothing in compatibility.

## Why the types are separate in the first place

It would be simpler to parse straight into `Std.Http.Response.Head`, and the
reason not to is the point of the package.

`Std.Http.Headers` is a `TreeMap` keyed by header name. That is the right shape
for *using* headers and the wrong shape for *deciding framing*, because it
cannot represent the input `framing` exists to reject:

```
Content-Length: 42
Content-Length: 99
```

Two `Content-Length` fields with different values is the canonical request
smuggling primitive — RFC 9112 §6.3 requires rejecting it. Insert both into a
map and one silently wins; the message then means one thing to us and another
to the next hop, which is exactly the disagreement an attacker needs. So the
parser keeps an ordered `Array Header` through the framing decision, where a
duplicate is still visible, and converts to the map only *after* `framing` has
accepted the message.

The conversion is therefore one-directional by design: proved parse first,
convenient representation second. A caller that wants the standard types gets
them; a caller that wants the framing guarantee keeps it either way.

## What does not survive the conversion

`Std.Http.Status` is a closed enumeration of registered codes plus a
`CustomStatus` escape hatch, and `Status.ofCode` returns `Option`. A response
carrying an unregistered code — `HTTP/1.1 099 x` is well-formed under
`3DIGIT` — has no `Status`, so `toStdStatus?` returns `none` rather than
inventing one. Likewise `Version.ofNumber?`: this parser accepts only HTTP/1.0
and HTTP/1.1 (a higher minor digit is read as 1.1, rfc9110-6.2-6), both of which convert, so that `none` is unreachable here — but
it is stated as an `Option` rather than assumed away.
-/

namespace Rfc9112
open Parse

/-- The parsed version as a `Std.Http.Version`. Total for anything this parser
accepts (`httpVersion` returns only `1.0` and `1.1`, `processedVersion_implemented`). -/
def StatusLine.toStdVersion? (sl : StatusLine) : Option Std.Http.Version :=
  Std.Http.Version.ofNumber? sl.major sl.minor

/-- The status code as a `Std.Http.Status`.

`none` for a code the standard library does not know, which is a real
possibility: `3DIGIT` admits codes no registry defines, and inventing a
`Status` for one would be asserting a meaning the wire did not carry. -/
def StatusLine.toStdStatus? (sl : StatusLine) : Option Std.Http.Status :=
  Std.Http.Status.ofCode none sl.status.toUInt16

/-- Our ordered headers as `Std.Http.Headers`.

Applied **after** `framing` has run, so the map's last-wins collapse can no
longer hide a framing disagreement — by then the message has already been
accepted as unambiguous, or rejected.

Field names are already lowercased by `headerLine`, and values already have
their surrounding OWS stripped, so nothing is renormalised here. Bytes that are
not valid UTF-8 are dropped rather than replaced: a header whose name or value
cannot be decoded has no `String` representation to insert, and substituting
U+FFFD would silently change the value. -/
def headersToStd (hs : Headers) : Std.Http.Headers :=
  hs.foldl (init := .empty) fun acc h =>
    match String.fromUTF8? h.name, String.fromUTF8? h.value with
    | some n, some v => acc.insert! n v
    | _, _ => acc

/-- A parsed response head as a `Std.Http.Response.Head`.

`none` when the status code or version has no standard-library counterpart;
see the module docstring. -/
def ResponseHead.toStdHead? (r : ResponseHead) : Option Std.Http.Response.Head := do
  let v ← r.line.toStdVersion?
  let s ← r.line.toStdStatus?
  some { status := s, version := v, headers := headersToStd r.headers }

end Rfc9112
