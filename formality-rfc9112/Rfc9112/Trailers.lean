-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9112.Chunked
public import Rfc9112.Request
import KernelDecide
meta import KernelDecide

public section

/-!
# The trailer section is read — RFC 9112 §7.1 and §7.1.2, proved

> "The chunked transfer coding wraps content in order to transfer it as a
> series of chunks, each with its own size indicator, followed by an OPTIONAL
> trailer section containing trailer fields." (rfc9112-7.1-1)

`Rfc9112.trailerSection` reads the field lines after the last chunk with
the header block's own reader (`headerBlockAux`: CRLF only, no obs-fold, no
space before the colon) and refuses a field `isForbiddenTrailer` names.
`Rfc9112.Chunked.decodeChunked_wire` proved the empty section only; this
module proves the rest:

* `trailerReads_fields`: a trailer section of well-formed field lines — a
  token name, a value of `field-vchar`/OWS with no OWS at either end, at most
  `maxHeaders` of them — none of whose names is forbidden, is read back as
  exactly those fields, names lowercased, in order;
* `decodeChunked_trailers`: so every chunked body with such a section decodes
  to its data **and** its trailer fields — the completeness half of
  rfc9112-7.1-1 for the client, whose one chunked decoder this is
  (the HTTP client's).

What it does not say: that a section holding a forbidden name is refused (that
is `trailerSection`'s second branch, and a refusal, not the OPTIONAL section
the row is about), nor anything about what a caller then does with the fields
(rfc9112-7.1.2-1: the client discards them, a separate row).

The field-line rendering (`fieldsBytes`, `NameTok`, `ValueOk`) and the reader's
run over it (`headerBlock_runs`) are `Rfc9112.Request`'s: a trailer field
line is a header field line (RFC 9112 §7.1.2: "trailer-section = *( field-line
CRLF )"), so the proof is the header block's, reused.
-/

namespace Rfc9112.Trailers
open Parse

open Parse Rfc9112 Rfc9112.Chunked

/-- **A trailer section of well-formed, permitted field lines reads back as
those fields.** -/
theorem trailerReads_fields (fs : List (ByteArray × ByteArray))
    (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2) (hlen : fs.length ≤ maxHeaders)
    (hperm : ∀ f ∈ fs, isForbiddenTrailer (lowerB f.1) = false) :
    TrailerReads (fieldsBytes fs ++ Rfc9112.crlfB) (fs.map toHeaderL).toArray := by
  intro c hs hle
  have hany : ((fs.map toHeaderL).toArray.any fun h => isForbiddenTrailer h.name) = false := by
    simp only [List.any_toArray, List.any_map, List.any_eq_false, Function.comp_apply,
      toHeaderL, Bool.not_eq_true]
    exact hperm
  have hb := headerBlock_runs fs hfs maxHeaders #[] c hlen hs hle
  rw [Array.empty_append] at hb
  exact trailerSection_of_headerBlock hb hany

/-- **rfc9112-7.1-1: the OPTIONAL trailer section is read.** Every chunked body
of well-formed chunks (any well-formed extensions on any chunk), whose trailer
section is well-formed field lines with no forbidden name, decodes to the
concatenation of its data and to exactly those trailer fields — within the
caps `Rfc9112` imposes (`maxChunks`, `maxBodySize`, `maxHeaders`). -/
theorem decodeChunked_trailers (chs : List DataChunk) (last : List ChunkExt)
    (fs : List (ByteArray × ByteArray))
    (hwf : ∀ ch ∈ chs, ch.WF) (hlast : ∀ e ∈ last, e.WF) (hlen : chs.length < maxChunks)
    (hsz : (bodyData chs).size ≤ maxBodySize)
    (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2) (hflen : fs.length ≤ maxHeaders)
    (hperm : ∀ f ∈ fs, isForbiddenTrailer (lowerB f.1) = false) :
    decodeChunked (bodyWireT chs last (fieldsBytes fs ++ Rfc9112.crlfB))
      = .ok { data := bodyData chs, trailers := (fs.map toHeaderL).toArray,
              endPos := (bodyWireT chs last (fieldsBytes fs ++ Rfc9112.crlfB)).size } :=
  decodeChunked_wireT chs last (trailerReads_fields fs hfs hflen hperm) hwf hlast hlen hsz

end Rfc9112.Trailers
