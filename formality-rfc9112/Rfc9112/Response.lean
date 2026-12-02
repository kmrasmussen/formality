-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Std.Http.Data.Headers.Name
public meta import Std.Http.Data.Headers.Value

public import Rfc9112
public import Rfc9112.Request
public import Rfc9112.Unfold
import Rfc9112.Framing
public import Spec
public import Rfc9110
public import Parse.RoundTrip.Greedy
import Parse.Bytes.Decimal
public import Std.Http.Data.Headers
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
import KernelDecide
meta import KernelDecide
import all Init.Data.Array.Basic

public section

/-!
# Reading an HTTP/1.1 response head, proved complete

`Rfc9112.parseResponseHead` is the client's reader (RFC 9112 §4, §5),
and its refusals are theorems in `Rfc9112` (`headerBlockAux_ows`,
`parseResponseHead_no_cr`, `parseResponseHead_http10_no_te`, the framing
family). A refusal says nothing about interoperability: a parser that refuses
*everything* satisfies every one of them. This module is the other half —
**every response head of the grammar's shape is read, as exactly what it
says**:

```
status-line = HTTP-version SP status-code SP [ reason-phrase ] CRLF
```

`statusLine_runs`: for any three digits and any reason phrase of
`HTAB / SP / VCHAR / obs-text` — **including the empty one** (§4: the phrase
is OPTIONAL) — the status line reads back as that code and that phrase.
`parseResponseHead_wire`: for such a status line, any field lines with token
names and `field-content` values, and any framing `framing` accepts, the head
reads back as those fields, that framing and a `bodyStart` just past the empty
line — whatever bytes follow.

The field-line half is `Request.lean`'s (`headerBlock_runs`): request and
response heads share one header-block parser, so they share its proof.

**Folded heads** (RFC 9112 §5.2, rfc9112-5.2-4). `parseResponseHead_folded`:
the same, for field values that carry obs-folds of the grammar
(`Unfold.FoldedValue`) — each value is read **unfolded**, every obs-fold
replaced with as many SP (`Unfold.FoldedValue.unfolded`), and `bodyStart` is
where the body starts in the octets received. `parseResponseHead_wire` is its
case with no fold. `unfoldSpec` is the `Formality.Spec`: its counter is the
reader before 2026-11-11, which refused every folded head.
`parseResponseHead_leading_ows_refused`: whitespace after the status line is
still refused (rfc9112-2.2-9) — it is not an obs-fold.

What is not here: HTTP/1.0 status lines (`HTTP/1.0` is read, but only the 1.1
case is stated — the client never sends 1.0), and field values with interior
obs-text beyond what `ValueOk` admits. Both are statements to add, not gaps in
the parser.
-/

namespace Rfc9112
open Parse

open Parse Parse.Parser
open Rfc9110 (isTChar isFieldVChar)

/-- A status line is its octets before the CRLF, then the CRLF. -/
def statusLinePre (d1 d2 d3 : UInt8) (reason : ByteArray) : ByteArray :=
  versionB ++ (spB ++ (ByteArray.mk #[d1, d2, d3] ++ (spB ++ reason)))

theorem statusLineBytes_eq (d1 d2 d3 : UInt8) (reason : ByteArray) :
    statusLineBytes d1 d2 d3 reason = statusLinePre d1 d2 d3 reason ++ crlfB := by
  simp only [statusLineBytes, statusLinePre, ByteArray.append_assoc]

set_option maxRecDepth 8000 in
theorem digit_not_cr' : ∀ b : UInt8, (!isDigit b || b != CR) = true := forall_byte _ (by decide)

/-- **No CR before a status line's CRLF**: so the status line ends where the
reader and `unfoldObsFold` both say it does. -/
theorem statusLinePre_no_cr {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true) (h2 : isDigit d2 = true)
    (h3 : isDigit d3 = true) {reason : ByteArray}
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true) :
    ∀ x ∈ (statusLinePre d1 d2 d3 reason).data.toList, x ≠ CR := by
  have hd : ∀ d, isDigit d = true → d ≠ CR := fun d hd => by
    have := digit_not_cr' d; simp only [hd, Bool.not_true, Bool.false_or, bne_iff_ne] at this
    exact this
  intro x hx
  simp only [statusLinePre, ByteArray.data_append, Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx | hx | hx | hx
  · revert x; decide
  · revert x; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hd _ h1
    · exact hd _ h2
    · exact hd _ h3
  · revert x; decide
  · exact Unfold.ne_cr_of_value (hr x hx)

/-- **rfc9112-5.2-4: a folded response head is read unfolded.** For an
HTTP/1.1 status line and field lines whose values carry any number of
obs-folds of the grammar (`OWS CRLF RWS`, `Unfold.FoldedValue.WF`), the head
reads back as the same field lines with **each obs-fold replaced by SP** —
one per octet (`Unfold.FoldedValue.unfolded`) — the framing those unfolded
fields assign, and a `bodyStart` just past the empty line *of the octets
received*, whatever follows it. A user agent "MUST replace each received
obs-fold with one or more SP octets prior to interpreting the field value"
(RFC 9112 §5.2): the value interpreted is the unfolded one, and the framing
and every value check (`ValueOk`) are applied to it. -/
theorem parseResponseHead_folded {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true)
    (h2 : isDigit d2 = true) (h3 : isDigit d3 = true) (reason : ByteArray)
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true)
    (fs : List (ByteArray × Unfold.FoldedValue)) (hfs : ∀ f ∈ fs, NameTok f.1 ∧ f.2.WF)
    (hlen : fs.length ≤ maxHeaders) (f : BodyFraming)
    (hf : framing ((Unfold.unfoldFields fs).map toHeaderL).toArray = .ok f) (body : ByteArray) :
    parseResponseHead (statusLineBytes d1 d2 d3 reason ++ (Unfold.foldedFieldsBytes fs ++ crlfB) ++ body)
      = .ok { line := { major := 1, minor := 1, status := statusOf d1 d2 d3, reason := reason }
              headers := ((Unfold.unfoldFields fs).map toHeaderL).toArray, body := f
              bodyStart := (statusLineBytes d1 d2 d3 reason).size
                + (Unfold.foldedFieldsBytes fs ++ crlfB).size } := by
  have hw := Unfold.unfoldObsFold_wire _ (statusLinePre_no_cr h1 h2 h3 hr) fs hfs body
  rw [← statusLineBytes_eq] at hw
  have hsize := Unfold.unfoldObsFold_size
    (statusLineBytes d1 d2 d3 reason ++ (Unfold.foldedFieldsBytes fs ++ crlfB) ++ body)
  rw [hw] at hsize
  simp only [ByteArray.size_append] at hsize
  rw [parseResponseHead_eq, hw, parseResponseHeadAt_wire h1 h2 h3 reason hr (Unfold.unfoldFields fs)
    (fun g hg => by
      simp only [Unfold.unfoldFields, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      exact ⟨(hfs g' hg').1, (hfs g' hg').2.unfolded_ok⟩)
    (by simpa [Unfold.unfoldFields] using hlen) f hf body]
  simp only [ByteArray.size_append] at hsize ⊢
  congr 2
  omega

/-- Field lines with no fold are the plain field lines. -/
theorem foldedFieldsBytes_plain : ∀ fs : List (ByteArray × ByteArray),
    Unfold.foldedFieldsBytes (fs.map fun g => (g.1, ⟨g.2, []⟩)) = fieldsBytes fs
  | [] => rfl
  | g :: fs => by
    simp only [List.map_cons, Unfold.foldedFieldsBytes, fieldsBytes, foldedFieldsBytes_plain fs,
      Unfold.FoldedValue.wire, Unfold.foldsWire, ByteArray.append_empty]

/-- **Every response head of the grammar's shape reads back**: an HTTP/1.1
status line (`statusLine_runs`), field lines with token names and
`field-content` values (lowercase or not), and the empty line — with whatever
bytes follow it. The result is that status line, those fields (names
lowercased), the framing `framing` assigns them, and a `bodyStart` just past
the empty line. The interoperability half of every refusal in
`Rfc9112`: a conforming server's head is not refused.
`parseResponseHead_folded` with no obs-fold. -/
theorem parseResponseHead_wire {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true)
    (h2 : isDigit d2 = true) (h3 : isDigit d3 = true) (reason : ByteArray)
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true)
    (fs : List (ByteArray × ByteArray)) (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2)
    (hlen : fs.length ≤ maxHeaders) (f : BodyFraming)
    (hf : framing (fs.map toHeaderL).toArray = .ok f) (body : ByteArray) :
    parseResponseHead (statusLineBytes d1 d2 d3 reason ++ (fieldsBytes fs ++ crlfB) ++ body)
      = .ok { line := { major := 1, minor := 1, status := statusOf d1 d2 d3, reason := reason }
              headers := (fs.map toHeaderL).toArray, body := f
              bodyStart := (statusLineBytes d1 d2 d3 reason).size + (fieldsBytes fs ++ crlfB).size } := by
  let gs : List (ByteArray × Unfold.FoldedValue) := fs.map fun g => (g.1, ⟨g.2, []⟩)
  have hun : Unfold.unfoldFields gs = fs := by
    simp only [gs, Unfold.unfoldFields, List.map_map]
    conv => rhs; rw [← List.map_id fs]
    apply List.map_congr_left
    intro g _
    simp [Unfold.FoldedValue.unfolded, Unfold.foldsUnfolded]
  have hwire : Unfold.foldedFieldsBytes gs = fieldsBytes fs := foldedFieldsBytes_plain fs
  have := parseResponseHead_folded h1 h2 h3 reason hr gs
    (fun g hg => by
      simp only [gs, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      exact ⟨(hfs g' hg').1, (hfs g' hg').2, by simp, by simp⟩)
    (by simpa [gs] using hlen) f (by rw [hun]; exact hf) body
  rw [hun, hwire] at this
  exact this

/-- **rfc9110-5.4-2: a response head with more than `maxHeaders` field lines is
refused whole**, with `.tooManyHeaders` — the option to discard or truncate
the excess is declined. For an HTTP/1.1 status line and **any** field lines of
the grammar's shape (`NameTok`, `ValueOk`) numbering more than `maxHeaders`,
whatever follows the empty line. The converse of `parseResponseHead_wire`
(which returns every field of a head within the bound, whole): together, no
field line is ever discarded or cut short. -/
theorem parseResponseHead_too_many {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true)
    (h2 : isDigit d2 = true) (h3 : isDigit d3 = true) (reason : ByteArray)
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true)
    (fs : List (ByteArray × ByteArray)) (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2)
    (hlen : maxHeaders < fs.length) (body : ByteArray) :
    parseResponseHead (statusLineBytes d1 d2 d3 reason ++ (fieldsBytes fs ++ crlfB) ++ body)
      = .error .tooManyHeaders := by
  let gs : List (ByteArray × Unfold.FoldedValue) := fs.map fun g => (g.1, ⟨g.2, []⟩)
  have hun : Unfold.unfoldFields gs = fs := by
    simp only [gs, Unfold.unfoldFields, List.map_map]
    conv => rhs; rw [← List.map_id fs]
    apply List.map_congr_left
    intro g _
    simp [Unfold.FoldedValue.unfolded, Unfold.foldsUnfolded]
  have hwire : Unfold.foldedFieldsBytes gs = fieldsBytes fs := foldedFieldsBytes_plain fs
  have hw := Unfold.unfoldObsFold_wire _ (statusLinePre_no_cr h1 h2 h3 hr) gs
    (fun g hg => by
      simp only [gs, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      exact ⟨(hfs g' hg').1, (hfs g' hg').2, by simp, by simp⟩) body
  rw [← statusLineBytes_eq, hun, hwire] at hw
  rw [parseResponseHead_eq, hw]
  let sl := statusLineBytes d1 d2 d3 reason
  let rest := fieldsBytes fs ++ crlfB
  have hrender : sl ++ rest ++ body = sl ++ (rest ++ body) := ByteArray.append_assoc
  let c0 := Cursor.ofByteArray (sl ++ rest ++ body)
  have hs0 : Sees c0 (sl ++ (rest ++ body)) := by rw [← hrender]; exact sees_self _
  have hle0 : c0.pos + (sl ++ (rest ++ body)).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray]; rw [hrender]; omega
  have hle1 : c0.pos + sl.size ≤ c0.input.size := by
    simp only [ByteArray.size_append] at hle0; omega
  have hsl := statusLine_runs h1 h2 h3 reason hr c0 (sees_prefix hs0) hle1
  have hs1 := sees_prefix (sees_suffix hs0 hle0)
  have hle2 : (advCur c0 sl.size hle1).pos + rest.size ≤ (advCur c0 sl.size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle0 ⊢; omega
  exact parseResponseHeadAt_headerBlock_error hsl
    (headerBlock_tooMany fs hfs maxHeaders #[] _ hlen hs1 hle2)

/-- **rfc9112-2.2-9: whitespace after the status line is still refused.** A
head whose first field line begins with SP or HTAB is an error, whatever
follows: the status line's CRLF is never an obs-fold's
(`Unfold.unfoldObsFold_leading_ows`), so the line reaches the reader still
beginning with whitespace, and the reader refuses it (`headerBlockAux_ows`).
The unfolding of 2026-11-11 did not open this. -/
theorem parseResponseHead_leading_ows_refused {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true)
    (h2 : isDigit d2 = true) (h3 : isDigit d3 = true) (reason : ByteArray)
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true) (w : UInt8) (hw : isOWS w = true)
    (rest : ByteArray) :
    (parseResponseHead (statusLineBytes d1 d2 d3 reason ++ ⟨#[w]⟩ ++ rest)).toOption = none := by
  obtain ⟨y, t, heq, hy⟩ :=
    Unfold.unfoldObsFold_leading_ows _ (statusLinePre_no_cr h1 h2 h3 hr) w hw rest
  rw [← statusLineBytes_eq] at heq
  rw [parseResponseHead_eq, heq]
  let sl := statusLineBytes d1 d2 d3 reason
  let T : ByteArray := ⟨(y :: t).toArray⟩
  let c0 := Cursor.ofByteArray (sl ++ T)
  have hs0 : Sees c0 (sl ++ T) := sees_self _
  have hle0 : c0.pos + (sl ++ T).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray]; omega
  have hle1 : c0.pos + sl.size ≤ c0.input.size := by
    simp only [ByteArray.size_append] at hle0; omega
  have hsl := statusLine_runs h1 h2 h3 reason hr c0 (sees_prefix hs0) hle1
  have hsT := sees_suffix hs0 hle0
  have hT0 : 0 < T.size := by simp [T, ByteArray.size]
  have hleT : (advCur c0 sl.size hle1).pos + T.size ≤ (advCur c0 sl.size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle0 ⊢; omega
  obtain ⟨hn, hcur⟩ := curr_of_sees hsT hT0 hleT
  have hT : T[0] = y := rfl
  obtain ⟨e, he⟩ := headerBlockAux_ows (fuel := maxHeaders) (acc := #[]) hn (by rw [hcur, hT]; exact hy)
  rw [parseResponseHeadAt_headerBlock_error hsl he]
  rfl

/-! ### The `Formality.Spec`: a folded head is read, unfolded -/

/-- **A head reader reads every folded head of the grammar unfolded**:
`parseResponseHead_folded`'s statement, over readers. -/
def ReadsFolded (R : ByteArray → Except HeadError ResponseHead) : Prop :=
  ∀ (d1 d2 d3 : UInt8), isDigit d1 = true → isDigit d2 = true → isDigit d3 = true →
    ∀ (reason : ByteArray), (∀ b ∈ reason.data.toList, isReasonByte b = true) →
    ∀ (fs : List (ByteArray × Unfold.FoldedValue)), (∀ f ∈ fs, NameTok f.1 ∧ f.2.WF) →
    fs.length ≤ maxHeaders → ∀ (f : BodyFraming),
    framing ((Unfold.unfoldFields fs).map toHeaderL).toArray = .ok f → ∀ (body : ByteArray),
    R (statusLineBytes d1 d2 d3 reason ++ (Unfold.foldedFieldsBytes fs ++ crlfB) ++ body)
      = .ok { line := { major := 1, minor := 1, status := statusOf d1 d2 d3, reason := reason }
              headers := ((Unfold.unfoldFields fs).map toHeaderL).toArray, body := f
              bodyStart := (statusLineBytes d1 d2 d3 reason).size
                + (Unfold.foldedFieldsBytes fs ++ crlfB).size }

theorem parseResponseHead_readsFolded : ReadsFolded parseResponseHead :=
  fun _ _ _ h1 h2 h3 reason hr fs hfs hlen f hf body =>
    parseResponseHead_folded h1 h2 h3 reason hr fs hfs hlen f hf body

/-- `X-A: a` folded onto ` b`: one field line, one obs-fold (no OWS before the
CRLF, one SP after it). -/
def foldedExample : List (ByteArray × Unfold.FoldedValue) :=
  [("X-A".toUTF8, ⟨"a".toUTF8, [(ByteArray.empty, " ".toUTF8, "b".toUTF8)]⟩)]

theorem foldedExample_wf : ∀ f ∈ foldedExample, NameTok f.1 ∧ f.2.WF := by
  unfold foldedExample NameTok Unfold.FoldedValue.WF Unfold.FoldWF ValueOk; decide

/-- **rfc9112-4-1, the OPTIONAL phrase: a status line with an empty reason
phrase is read** — `HTTP/1.1 204 ` then CRLF — exactly like one with a phrase. -/
theorem statusLine_runs_empty_reason {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true)
    (h2 : isDigit d2 = true) (h3 : isDigit d3 = true) :
    Runs statusLine (statusLineBytes d1 d2 d3 ByteArray.empty)
      { major := 1, minor := 1, status := statusOf d1 d2 d3, reason := ByteArray.empty } :=
  statusLine_runs h1 h2 h3 _ (by simp)

end Rfc9112
