-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9112
public import Parse.RoundTrip.Greedy
public import Spec
import KernelDecide
meta import KernelDecide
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
# Chunk extensions are ignored — RFC 9112 §7.1.1, proved

> "A recipient MUST ignore unrecognized chunk extensions." (rfc9112-7.1.1-1)

`Rfc9112.chunkHeader` reads the bytes between a chunk's size and its CRLF
as one run (no CR, no LF), requires it to be a `chunk-ext` of the grammar
(`isChunkExt`) and discards it. This module proves that this is "ignore":

* the grammar as data (`ChunkExt`, `ExtVal`, `QUnitB`), independent of the
  recogniser, with BWS everywhere the RFC allows it;
* `isChunkExt_wire`: every well-formed extension list is recognised;
* `chunkHeader_runs`: the chunk header reads back as the size alone, whatever
  extensions it carries;
* `decodeChunked_wireZ`: every chunked body of `1*HEXDIG` chunks within the
  caps — leading zeros included — any extensions on any chunk (the last one
  included), a last chunk of any run of `0`s, and any trailer section
  `trailerSection` reads (`TrailerReads`), decodes to the concatenation of its
  data and that section's fields; `decodeChunked_wireT` is its case with the
  last chunk `0`, `decodeChunked_wire` with no trailer field — and so
  (`decodeChunked_ignores_exts`) to the same data as the body without any
  extension.

`decodeChunked_wireZ` is also the completeness half of rfc9112-6.1-1/7.1-2
("a recipient MUST be able to parse the chunked transfer coding"), over the
whole grammar: `chunk-size = 1*HEXDIG`, `last-chunk = 1*("0")`. Until
2026-11-11 it held only of canonical sizes (no leading zero; the last chunk
`0`), because the decoder refused the rest; `sizesSpec` is the
`Formality.Spec` whose counter is that decoder (`decodeChunkedCanonical`). The
trailer sections it covers are `Rfc9112.Trailers.trailerReads_fields`'s:
every section of well-formed, permitted field lines (rfc9112-7.1-1).
-/

namespace Rfc9112.Chunked
open Parse

open Parse Parse.Parser Rfc9112
open Rfc9110 (isTChar isFieldVChar)

/-! ## The grammar, as data -/

/-- One unit of a quoted-string's content (RFC 9110 §5.6.4). -/
inductive QUnitB where
  | text (b : UInt8)
  | pair (b : UInt8)

/-- `@[expose]`d: the wire spelling of a chunked body is interface — the octets
a peer sends, which the decoder's completeness is stated over. -/
@[expose] def QUnitB.wire : QUnitB → List UInt8
  | .text b => [b]
  | .pair b => [0x5C, b]

/-- `@[expose]`d: a Prop specification (or the Bool test one is decided by) —
its body is its meaning. -/
@[expose] def QUnitB.WF : QUnitB → Bool
  | .text b => isQdTextByte b
  | .pair b => isQPairByte b

/-- `chunk-ext-val = token / quoted-string`. -/
inductive ExtVal where
  | token (t : List UInt8)
  | quoted (us : List QUnitB)

/-- `@[expose]`d: the wire spelling of a chunked body is interface — the octets
a peer sends, which the decoder's completeness is stated over. -/
@[expose] def ExtVal.wire : ExtVal → List UInt8
  | .token t => t
  | .quoted us => 0x22 :: (us.flatMap QUnitB.wire ++ [0x22])

/-- `@[expose]`d: a Prop specification (or the Bool test one is decided by) —
its body is its meaning. -/
@[expose] def ExtVal.WF : ExtVal → Prop
  | .token t => t ≠ [] ∧ t.all isTChar = true
  | .quoted us => ∀ u ∈ us, u.WF = true

/-- `BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]`, every BWS
explicit. -/
structure ChunkExt where
  bws1 : List UInt8
  bws2 : List UInt8
  name : List UInt8
  value : Option (List UInt8 × List UInt8 × ExtVal)

/-- `@[expose]`d: the wire spelling of a chunked body is interface — the octets
a peer sends, which the decoder's completeness is stated over. -/
@[expose] def ChunkExt.valueWire : Option (List UInt8 × List UInt8 × ExtVal) → List UInt8
  | none => []
  | some (b3, b4, v) => b3 ++ 0x3D :: (b4 ++ v.wire)

/-- `@[expose]`d: the wire spelling of a chunked body is interface — the octets
a peer sends, which the decoder's completeness is stated over. -/
@[expose] def ChunkExt.wire (e : ChunkExt) : List UInt8 :=
  e.bws1 ++ SEMI :: (e.bws2 ++ (e.name ++ ChunkExt.valueWire e.value))

/-- `@[expose]`d: a Prop specification (or the Bool test one is decided by) —
its body is its meaning. -/
@[expose] def ChunkExt.WF (e : ChunkExt) : Prop :=
  e.bws1.all isOWS = true ∧ e.bws2.all isOWS = true ∧ e.name ≠ [] ∧ e.name.all isTChar = true ∧
  match e.value with
  | none => True
  | some (b3, b4, v) => b3.all isOWS = true ∧ b4.all isOWS = true ∧ v.WF

/-- A `chunk-ext`: the elements, in order.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def extWire (es : List ChunkExt) : List UInt8 := es.flatMap ChunkExt.wire

/-! ## Every well-formed `chunk-ext` is recognised -/

theorem dropOWS_append {ws : List UInt8} (h : ws.all isOWS = true) (l : List UInt8) :
    dropOWS (ws ++ l) = dropOWS l := by
  induction ws with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [dropOWS, List.cons_append, List.dropWhile_cons, h.1, ite_true] at ih ⊢
    exact ih h.2

theorem dropOWS_stop {b : UInt8} (h : isOWS b = false) (l : List UInt8) :
    dropOWS (b :: l) = b :: l := by
  simp [dropOWS, h]

theorem dropWhile_all_append {p : UInt8 → Bool} {t : List UInt8} (h : t.all p = true)
    {l : List UInt8} (hl : ∀ x, l.head? = some x → p x = false) : (t ++ l).dropWhile p = l := by
  induction t with
  | nil => cases l with
    | nil => rfl
    | cons x xs => simp [hl x rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

set_option maxRecDepth 8000 in
theorem tchar_not_ows' : ∀ b : UInt8, (!isTChar b || !isOWS b) = true := forall_byte _ (by decide)
theorem tchar_not_ows {b : UInt8} (h : isTChar b = true) : isOWS b = false := by
  simpa [h] using tchar_not_ows' b
set_option maxRecDepth 8000 in
theorem qdtext_facts' : ∀ b : UInt8, (!isQdTextByte b || (b != 0x22 && b != 0x5C)) = true :=
  forall_byte _ (by decide)
theorem qdtext_facts (b : UInt8) (h : isQdTextByte b = true) :
    (b == 0x22) = false ∧ (b == 0x5C) = false := by
  have := qdtext_facts' b; simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    bne_iff_ne, ne_eq] at this
  exact ⟨by simpa using this.1, by simpa using this.2⟩
set_option maxRecDepth 8000 in
theorem ows_facts' : ∀ b : UInt8, (!isOWS b || (!isTChar b && b != 0x3D && b != CR)) = true :=
  forall_byte _ (by decide)
theorem ows_facts (b : UInt8) (h : isOWS b = true) : isTChar b = false ∧ b ≠ 0x3D ∧ b ≠ CR := by
  have := ows_facts' b; simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem quotedRest_units (us : List QUnitB) (hus : ∀ u ∈ us, u.WF = true) (r : List UInt8) :
    quotedRest (us.flatMap QUnitB.wire ++ 0x22 :: r) = some r := by
  induction us with
  | nil => unfold quotedRest; simp
  | cons u us ih =>
    have hu := hus u (by simp)
    have ih' := ih (fun x hx => hus x (by simp [hx]))
    cases u with
    | text b =>
      simp only [QUnitB.WF] at hu
      obtain ⟨h1, h2⟩ := qdtext_facts b hu
      simp only [List.flatMap_cons, QUnitB.wire, List.cons_append, List.nil_append]
      unfold quotedRest; simp only [h1, h2, hu, Bool.false_eq_true, ite_false, ite_true]
      exact ih'
    | pair b =>
      simp only [QUnitB.WF] at hu
      simp only [List.flatMap_cons, QUnitB.wire, List.cons_append, List.nil_append]
      unfold quotedRest
      simp only [show ((0x5C : UInt8) == 0x22) = false by decide, Bool.false_eq_true, ite_false,
        show ((0x5C : UInt8) == 0x5C) = true by decide, ite_true, hu]
      exact ih'

/-- What may follow an element: the end, or the next element.
`@[expose]`d: a Prop specification (or the Bool test one is decided by) — its
body is its meaning. -/
@[expose] def Follows (rest : List UInt8) : Prop :=
  rest = [] ∨ ∃ (e : ChunkExt) (r : List UInt8), e.WF ∧ rest = e.wire ++ r

theorem follows_head {rest : List UInt8} (h : Follows rest) :
    ∀ x, rest.head? = some x → isTChar x = false ∧ x ≠ 0x3D ∧ x ≠ CR := by
  intro x hx
  rcases h with rfl | ⟨e, r, he, rfl⟩
  · simp at hx
  · cases hb : e.bws1 with
    | nil =>
      simp only [ChunkExt.wire, hb, List.nil_append, List.cons_append, List.head?_cons,
        Option.some.injEq] at hx
      subst hx; decide
    | cons w ws =>
      have hw := he.1
      rw [hb] at hw
      simp only [List.all_cons, Bool.and_eq_true] at hw
      simp only [ChunkExt.wire, hb, List.cons_append, List.head?_cons, Option.some.injEq] at hx
      subst hx
      exact ows_facts _ hw.1

theorem follows_dropOWS {rest : List UInt8} (h : Follows rest) :
    ∀ x, (dropOWS rest).head? = some x → x ≠ 0x3D := by
  intro x hx
  rcases h with rfl | ⟨e, r, he, rfl⟩
  · simp [dropOWS] at hx
  · simp only [ChunkExt.wire, List.append_assoc, List.cons_append] at hx
    rw [dropOWS_append he.1, dropOWS_stop (by decide)] at hx
    simp at hx; subst hx; decide

theorem tchar_ne_dquote {b : UInt8} (h : isTChar b = true) : (b == 0x22) = false := by
  cases hb : b == 0x22
  · rfl
  · have := eq_of_beq hb; subst this; exact absurd h (by decide)

/-- **One well-formed element is recognised**, leaving what follows it. -/
theorem extElem_wire {e : ChunkExt} (he : e.WF) {rest : List UInt8} (hr : Follows rest) :
    extElem (e.wire ++ rest) = some rest := by
  obtain ⟨b1, b2, nm, val⟩ := e
  obtain ⟨h1, h2, hn, hnt, hv⟩ := he
  cases nm with
  | nil => exact absurd rfl hn
  | cons n0 ns =>
  simp only [List.all_cons, Bool.and_eq_true] at hnt
  have hafter : ∀ x, (ChunkExt.valueWire val ++ rest).head? = some x → isTChar x = false := by
    intro x hx
    cases val with
    | none => exact (follows_head hr x (by simpa [ChunkExt.valueWire] using hx)).1
    | some trip =>
      obtain ⟨b3, b4, v⟩ := trip
      cases b3 with
      | nil => simp [ChunkExt.valueWire] at hx; subst hx; decide
      | cons w ws =>
        simp only [ChunkExt.valueWire, List.cons_append, List.head?_cons, Option.some.injEq] at hx
        subst hx
        have h3 := hv.1
        simp only [List.all_cons, Bool.and_eq_true] at h3
        exact (ows_facts _ h3.1).1
  have hd1 : dropOWS (ChunkExt.wire ⟨b1, b2, n0 :: ns, val⟩ ++ rest)
      = SEMI :: (b2 ++ (n0 :: ns ++ (ChunkExt.valueWire val ++ rest))) := by
    simp only [ChunkExt.wire, List.append_assoc, List.cons_append]
    rw [dropOWS_append h1, dropOWS_stop (by decide)]
  have hd2 : dropOWS (b2 ++ (n0 :: ns ++ (ChunkExt.valueWire val ++ rest)))
      = n0 :: (ns ++ (ChunkExt.valueWire val ++ rest)) := by
    rw [dropOWS_append h2]; exact dropOWS_stop (tchar_not_ows hnt.1) _
  have hd3 : (ns ++ (ChunkExt.valueWire val ++ rest)).dropWhile isTChar
      = ChunkExt.valueWire val ++ rest := dropWhile_all_append hnt.2 hafter
  unfold extElem
  rw [hd1]
  simp only [show (SEMI == SEMI) = true from rfl, ite_true]
  rw [hd2]
  simp only [hnt.1, ite_true]
  rw [hd3]
  cases val with
  | none =>
    simp only [ChunkExt.valueWire, List.nil_append]
    cases hdr : dropOWS rest with
    | nil => rfl
    | cons x xs =>
      have hx := follows_dropOWS hr x (by rw [hdr]; rfl)
      have : (x == 0x3D) = false := by simpa using hx
      simp [this]
  | some trip =>
    obtain ⟨b3, b4, v⟩ := trip
    obtain ⟨h3, h4, hvw⟩ := hv
    simp only [ChunkExt.valueWire, List.append_assoc, List.cons_append]
    rw [dropOWS_append h3, dropOWS_stop (by decide)]
    simp only [show ((0x3D : UInt8) == 0x3D) = true from rfl, ite_true]
    rw [dropOWS_append h4]
    cases v with
    | token t =>
      obtain ⟨htne, htt⟩ := hvw
      cases t with
      | nil => exact absurd rfl htne
      | cons t0 ts =>
        simp only [List.all_cons, Bool.and_eq_true] at htt
        simp only [ExtVal.wire, List.cons_append]
        rw [dropOWS_stop (tchar_not_ows htt.1)]
        unfold extValue
        simp only [tchar_ne_dquote htt.1, htt.1, Bool.false_eq_true, ite_false, ite_true]
        rw [dropWhile_all_append htt.2 (fun x hx => (follows_head hr x hx).1)]
    | quoted us =>
      simp only [ExtVal.wire, List.cons_append, List.append_assoc, List.nil_append]
      rw [dropOWS_stop (by decide)]
      unfold extValue
      simp only [show ((0x22 : UInt8) == 0x22) = true from rfl, ite_true]
      exact quotedRest_units us hvw rest

theorem isChunkExt_append {e : ChunkExt} (he : e.WF) {rest : List UInt8} (hr : Follows rest) :
    isChunkExt (e.wire ++ rest) = isChunkExt rest := by
  rw [isChunkExt]
  have hne : (e.wire ++ rest).isEmpty = false := by simp [ChunkExt.wire]
  simp only [hne, Bool.false_eq_true, ite_false]
  split
  · next r h => rw [extElem_wire he hr] at h; cases h; rfl
  · next h => rw [extElem_wire he hr] at h; cases h

/-- **Every well-formed `chunk-ext` is recognised.** -/
theorem isChunkExt_wire (es : List ChunkExt) (hes : ∀ e ∈ es, e.WF) :
    isChunkExt (extWire es) = true := by
  induction es with
  | nil => simp [extWire, isChunkExt]
  | cons e es ih =>
    simp only [extWire, List.flatMap_cons]
    rw [isChunkExt_append (hes e (by simp)) ?_]
    · exact ih (fun x hx => hes x (by simp [hx]))
    · cases es with
      | nil => left; rfl
      | cons e' es' =>
        right
        exact ⟨e', extWire es', hes e' (by simp), by simp [extWire]⟩

/-! ## The chunk header reads back as its size -/

/-- A `chunk-ext` as bytes.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def extBytes (es : List ChunkExt) : ByteArray := ⟨(extWire es).toArray⟩

set_option maxRecDepth 8000 in
theorem extByte_facts : ∀ b : UInt8,
    ((!isOWS b || isChunkExtByte b) && (!isTChar b || isChunkExtByte b) &&
     (!isQdTextByte b || isChunkExtByte b) && (!isQPairByte b || isChunkExtByte b)) = true :=
  forall_byte _ (by decide)

theorem chunkExtByte_of {b : UInt8}
    (h : isOWS b = true ∨ isTChar b = true ∨ isQdTextByte b = true ∨ isQPairByte b = true ∨
      b = SEMI ∨ b = 0x3D ∨ b = 0x22 ∨ b = 0x5C) : isChunkExtByte b = true := by
  have := extByte_facts b
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  rcases h with h | h | h | h | rfl | rfl | rfl | rfl
  · exact h1.resolve_left (by simp [h])
  · exact h2.resolve_left (by simp [h])
  · exact h3.resolve_left (by simp [h])
  · exact h4.resolve_left (by simp [h])
  all_goals decide

theorem all_of_all {p q : UInt8 → Bool} {l : List UInt8} (h : l.all p = true)
    (hq : ∀ b, p b = true → q b = true) : ∀ b ∈ l, q b = true :=
  fun b hb => hq b (List.all_eq_true.mp h b hb)

/-- Every byte of a well-formed `chunk-ext` is one `chunkHeader`'s run takes. -/
theorem extWire_bytes (es : List ChunkExt) (hes : ∀ e ∈ es, e.WF) :
    ∀ b ∈ extWire es, isChunkExtByte b = true := by
  intro b hb
  simp only [extWire, List.mem_flatMap] at hb
  obtain ⟨⟨b1, b2, nm, val⟩, he, hb⟩ := hb
  obtain ⟨h1, h2, -, hnt, hv⟩ := hes _ he
  have ows := fun (l : List UInt8) (hl : l.all isOWS = true) =>
    all_of_all hl (fun x hx => chunkExtByte_of (Or.inl hx))
  simp only [ChunkExt.wire, List.mem_append, List.mem_cons] at hb
  rcases hb with hb | rfl | hb | hb | hb
  · exact ows _ h1 b hb
  · decide
  · exact ows _ h2 b hb
  · exact all_of_all hnt (fun x hx => chunkExtByte_of (Or.inr (Or.inl hx))) b hb
  · cases val with
    | none => simp [ChunkExt.valueWire] at hb
    | some trip =>
      obtain ⟨b3, b4, v⟩ := trip
      obtain ⟨h3, h4, hvw⟩ := hv
      simp only [ChunkExt.valueWire, List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb | hb
      · exact ows _ h3 b hb
      · decide
      · exact ows _ h4 b hb
      · cases v with
        | token t =>
          exact all_of_all hvw.2 (fun x hx => chunkExtByte_of (Or.inr (Or.inl hx))) b hb
        | quoted us =>
          simp only [ExtVal.wire, List.mem_cons, List.mem_append, List.mem_flatMap] at hb
          rcases hb with rfl | ⟨u, hu, hb⟩ | hb
          · decide
          · have huw := hvw u hu
            cases u with
            | text x =>
              simp only [QUnitB.wire, List.mem_singleton] at hb; subst hb
              exact chunkExtByte_of (Or.inr (Or.inr (Or.inl huw)))
            | pair x =>
              simp only [QUnitB.wire, List.mem_cons, List.not_mem_nil,
                or_false] at hb
              rcases hb with rfl | rfl
              · decide
              · exact chunkExtByte_of (Or.inr (Or.inr (Or.inr (Or.inl huw))))
          · simp at hb; subst hb; decide

set_option maxRecDepth 8000 in
theorem ows_not_hex : ∀ b : UInt8, (!isOWS b || !isHexDigit b) = true := forall_byte _ (by decide)

/-- The byte after a chunk size is the extension's first (OWS or `;`) or CR:
never a hex digit, so the size's hex run stops there. -/
theorem afterSize_head (es : List ChunkExt) (hes : ∀ e ∈ es, e.WF) (tail : List UInt8) :
    ∀ x, (extWire es ++ CR :: tail).head? = some x → isHexDigit x = false := by
  intro x hx
  cases es with
  | nil => simp [extWire] at hx; subst hx; decide
  | cons e es' =>
    obtain ⟨b1, b2, nm, val⟩ := e
    have h1 := (hes ⟨b1, b2, nm, val⟩ (by simp)).1
    cases b1 with
    | nil =>
      simp [extWire, ChunkExt.wire] at hx; subst hx; decide
    | cons w ws =>
      simp only [extWire, List.flatMap_cons, ChunkExt.wire, List.cons_append, List.append_assoc,
        List.head?_cons, Option.some.injEq] at hx
      subst hx
      simp only [List.all_cons, Bool.and_eq_true] at h1
      simpa [h1.1] using ows_not_hex w

/-- **The chunk header reads back as its size alone**, whatever well-formed
extensions it carries. -/
theorem chunkHeader_runs (sz : ByteArray) (hsz0 : 0 < sz.size)
    (hhex : ∀ b ∈ sz.data.toList, isHexDigit b = true)
    (es : List ChunkExt) (hes : ∀ e ∈ es, e.WF) :
    Runs chunkHeader (sz ++ extBytes es ++ crlfB) (hexToNat sz) :=
  Rfc9112.chunkHeader_runs sz (extBytes es) hsz0 hhex
    (fun b hb => extWire_bytes es hes b (by simpa [extBytes] using hb))
    (by simpa [extBytes] using isChunkExt_wire es hes)
    (fun x hx => afterSize_head es hes [LF] x (by simpa [extBytes] using hx))

/-! ## Whole chunked bodies decode to their data, extensions ignored -/

/-- One data chunk: its size as sent, its extensions, its data. -/
structure DataChunk where
  size : ByteArray
  exts : List ChunkExt
  data : ByteArray

/-- A chunk the decoder must accept: a size of the grammar, `1*HEXDIG` —
leading zeros included — equal to the data's length, nonempty (a zero size is
the last chunk) and within the per-chunk cap; well-formed extensions. Nothing
bounds the size's *spelling*: `maxChunkSizeDigits` bounds only its significant
digits, which a size within the cap never exceeds (`sigDigits_le_of_WF`).
`@[expose]`d: a Prop specification (or the Bool test one is decided by) — its
body is its meaning. -/
@[expose] def DataChunk.WF (ch : DataChunk) : Prop :=
  0 < ch.size.size ∧ (∀ b ∈ ch.size.data.toList, isHexDigit b = true) ∧
  hexToNat ch.size = ch.data.size ∧ 0 < ch.data.size ∧
  ch.data.size ≤ maxChunkSize ∧ ∀ e ∈ ch.exts, e.WF

/-- A well-formed chunk's size is never refused for its length: its value is
within `maxChunkSize`, so it has at most `maxChunkSizeDigits` significant
digits (`hexToNat_gt_of_sigDigits`). -/
theorem sigDigits_le_of_hex (sz : ByteArray) (hhex : ∀ b ∈ sz.data.toList, isHexDigit b = true)
    (hle : hexToNat sz ≤ maxChunkSize) : ¬ maxChunkSizeDigits < sigDigits sz := fun h =>
  absurd (hexToNat_gt_of_sigDigits sz (by rw [BytesTheory.toList_eq_data_toList]; exact hhex) h)
    (by omega)

/-- `last-chunk = 1*("0") [ chunk-ext ] CRLF`: the last chunk's size is a
nonempty run of `0`s.
`@[expose]`d: a Prop specification (or the Bool test one is decided by) — its
body is its meaning. -/
@[expose] def ZeroRun (z : ByteArray) : Prop := 0 < z.size ∧ ∀ b ∈ z.data.toList, b = 48

theorem ZeroRun.facts {z : ByteArray} (hz : ZeroRun z) :
    (∀ b ∈ z.data.toList, isHexDigit b = true) ∧ ¬ maxChunkSizeDigits < sigDigits z ∧
      hexToNat z = 0 := by
  obtain ⟨_, h0⟩ := hz
  have hdrop : ∀ l : List UInt8, (∀ b ∈ l, b = 48) → l.dropWhile (· == 48) = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.dropWhile_cons, hl a (by simp), BEq.rfl, ite_true]
      exact ih (fun b hb => hl b (by simp [hb]))
  have hfold : ∀ (l : List UInt8), (∀ b ∈ l, b = 48) →
      l.foldl (fun acc b => acc * 16 + hexVal b) 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [hl a (by simp)]
      exact ih (fun b hb => hl b (by simp [hb]))
  refine ⟨fun b hb => by rw [h0 b hb]; decide, ?_, ?_⟩
  · unfold sigDigits
    rw [BytesTheory.toList_eq_data_toList, hdrop _ h0]
    decide
  · unfold hexToNat
    rw [BytesTheory.foldl_toList]
    exact hfold _ h0

/-- `chunk-size [ chunk-ext ] CRLF`.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def headWire (size : ByteArray) (es : List ChunkExt) : ByteArray := size ++ extBytes es ++ crlfB

/-- `last-chunk` with no trailer field, then the final CRLF.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def zeroB : ByteArray := ⟨#[48]⟩

/-- `chunked-body` whose last chunk's size is the run of `0`s `z` and whose
`trailer-part CRLF` is the bytes `tr`: the data chunks, the last chunk `z`
with its extensions, then `tr`.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def bodyWireZ : List DataChunk → ByteArray → List ChunkExt → ByteArray → ByteArray
  | [], z, last, tr => headWire z last ++ tr
  | ch :: chs, z, last, tr =>
    headWire ch.size ch.exts ++ (ch.data ++ (crlfB ++ bodyWireZ chs z last tr))

/-- `chunked-body` with the last chunk `0`.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def bodyWireT (chs : List DataChunk) (last : List ChunkExt) (tr : ByteArray) : ByteArray :=
  bodyWireZ chs zeroB last tr

/-- `chunked-body`, with no trailer fields: the trailer part is the final CRLF
alone.
`@[expose]`d: the wire spelling of a chunked body is interface — the octets a
peer sends, which the decoder's completeness is stated over. -/
@[expose] def bodyWire (chs : List DataChunk) (last : List ChunkExt) : ByteArray :=
  bodyWireT chs last crlfB

/-- **`tr` is a trailer section that reads back as `hs`**: from any cursor that
sees it, `trailerSection` returns `hs` and stops right after `tr`. The chunked
theorems below are stated over any such `tr`; `trailerSection_crlf` is the
empty one, and `Rfc9112.Trailers.trailerReads_fields` every section of
well-formed, permitted field lines.
`@[expose]`d: a Prop specification (or the Bool test one is decided by) — its
body is its meaning. -/
@[expose] def TrailerReads (tr : ByteArray) (hs : Headers) : Prop :=
  ∀ (c : Cursor), Sees c tr → ∀ (hle : c.pos + tr.size ≤ c.input.size),
    trailerSection c = .ok (hs, advCur c tr.size hle)

/-- The content a chunked body carries.
`@[expose]`d: the specification of what a chunked body decodes to — its body is
its meaning. -/
@[expose] def bodyData : List DataChunk → ByteArray
  | [] => ByteArray.empty
  | ch :: chs => ch.data ++ bodyData chs

theorem sees_assoc {c : Cursor} {a b : ByteArray} (h : Sees c (a ++ b)) :
    Sees c a ∧ ∀ hle : c.pos + (a ++ b).size ≤ c.input.size,
      Sees (advCur c a.size (by rw [ByteArray.size_append] at hle; omega)) b :=
  ⟨sees_prefix h, fun hle => sees_suffix h hle⟩

/-- The size's hex run, read by the decoder's first look at a chunk. -/
theorem hexRun (sz : ByteArray) (hsz0 : 0 < sz.size)
    (hhex : ∀ b ∈ sz.data.toList, isHexDigit b = true) (es : List ChunkExt)
    (hes : ∀ e ∈ es, e.WF) (rest : ByteArray) (c : Cursor)
    (hs : Sees c (headWire sz es ++ rest)) (hle : c.pos + (headWire sz es ++ rest).size ≤ c.input.size) :
    ∃ r, (takeWhile1 isHexDigit "hex digit").run c = .ok sz r := by
  have hle1 : c.pos + sz.size ≤ c.input.size := by
    simp only [headWire, ByteArray.size_append] at hle; omega
  refine ⟨_, runsBefore_takeWhile1 isHexDigit "hex digit" sz hsz0 (idx_of_mem hhex) c
    (sees_prefix (b := extBytes es ++ crlfB ++ rest) (sees_congr (by
      simp only [headWire, ByteArray.append_assoc]) hs)) hle1 ?_⟩
  intro x hx
  have hk := hs sz.size (by simp only [headWire, ByteArray.size_append]; have : crlfB.size = 2 := rfl; omega)
  rw [hx, ba_getElem?_list] at hk
  simp only [headWire, ByteArray.data_append, Array.toList_append, List.append_assoc] at hk
  rw [List.getElem?_append_right (by simp),
    show sz.size - sz.data.toList.length = 0 by rw [Array.length_toList]; exact Nat.sub_self _, ← List.head?_eq_getElem?] at hk
  exact afterSize_head es hes (LF :: rest.data.toList) x (by simpa [extBytes, crlfB] using hk.symm)

theorem zeroB_run : ZeroRun zeroB := ⟨by decide, by decide⟩

/-- The empty trailer section reads back as no fields. -/
theorem trailerReads_crlf : TrailerReads crlfB #[] :=
  fun c hs hle => trailerSection_crlf c hs hle

theorem size_bodyWireZ_nil (z : ByteArray) (last : List ChunkExt) (tr : ByteArray) :
    (bodyWireZ [] z last tr).size = (headWire z last).size + tr.size := by
  simp [bodyWireZ, ByteArray.size_append]

/-- **The last chunk**: a run of `0`s, any well-formed extensions, CRLF, and a
trailer section that reads back as `hs` end the body with what was
accumulated, and with `hs` as its trailers. -/
theorem chunkedAux_lastZ {z : ByteArray} (hz : ZeroRun z) (last : List ChunkExt)
    (hlast : ∀ e ∈ last, e.WF)
    {tr : ByteArray} {hs : Headers} (htr : TrailerReads tr hs) (f : Nat)
    (acc : ByteArray) (c : Cursor) (hsc : Sees c (bodyWireZ [] z last tr))
    (hle : c.pos + (bodyWireZ [] z last tr).size ≤ c.input.size) :
    chunkedAux (f + 1) acc c
      = .ok { data := acc, trailers := hs, endPos := c.pos + (bodyWireZ [] z last tr).size } := by
  obtain ⟨hzh, hzs, hzn⟩ := hz.facts
  obtain ⟨r, hr⟩ := hexRun z hz.1 hzh last hlast tr c hsc hle
  have hle1 : c.pos + (headWire z last).size ≤ c.input.size := by
    rw [size_bodyWireZ_nil] at hle; omega
  have hh : chunkHeader.run c = .ok (hexToNat z) (advCur c (headWire z last).size hle1) :=
    chunkHeader_runs z hz.1 hzh last hlast c (sees_prefix hsc) hle1
  have hs2 := sees_suffix hsc hle
  have hle2 : (advCur c (headWire z last).size hle1).pos + tr.size
      ≤ (advCur c (headWire z last).size hle1).input.size := by
    simp only [advCur_pos, advCur_input]; rw [size_bodyWireZ_nil] at hle; omega
  rw [hzn] at hh
  rw [chunkedAux_last hr (by simpa using hzs) hh (htr _ hs2 hle2)]
  simp only [advCur_pos, size_bodyWireZ_nil, Nat.add_assoc]

theorem size_bodyWireZ_cons (ch : DataChunk) (chs : List DataChunk) (z : ByteArray) (last : List ChunkExt)
    (tr : ByteArray) :
    (bodyWireZ (ch :: chs) z last tr).size
      = (headWire ch.size ch.exts).size + (ch.data.size + (crlfB.size + (bodyWireZ chs z last tr).size)) := by
  simp only [bodyWireZ, ByteArray.size_append]

/-- **A chunked body decodes to its data and its trailers**, from any cursor
that sees it: every data chunk is read whatever its extensions, the last chunk
ends the data, and the trailer section is what `trailerSection` reads. -/
theorem chunkedAux_wireZ {z : ByteArray} (hz : ZeroRun z) (last : List ChunkExt) (hlast : ∀ e ∈ last, e.WF)
    {tr : ByteArray} {hs : Headers} (htr : TrailerReads tr hs) :
    ∀ (chs : List DataChunk) (fuel : Nat) (acc : ByteArray) (c : Cursor),
      (∀ ch ∈ chs, ch.WF) → chs.length < fuel → acc.size + (bodyData chs).size ≤ maxBodySize →
      Sees c (bodyWireZ chs z last tr) → c.pos + (bodyWireZ chs z last tr).size ≤ c.input.size →
      chunkedAux fuel acc c = .ok
        { data := acc ++ bodyData chs, trailers := hs, endPos := c.pos + (bodyWireZ chs z last tr).size }
  | [], fuel, acc, c, _, hf, _, hsc, hle => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [chunkedAux_lastZ hz last hlast htr f acc c hsc hle]
    simp [bodyData]
  | ch :: chs, fuel, acc, c, hwf, hf, hsz, hsc, hle => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨h0, hhex, hn, hd0, hdmax, hes⟩ := hwf ch (by simp)
    have hsig := sigDigits_le_of_hex ch.size hhex (by omega)
    have hsize := size_bodyWireZ_cons ch chs z last tr
    have hdsz : (bodyData (ch :: chs)).size = ch.data.size + (bodyData chs).size := by
      simp [bodyData, ByteArray.size_append]
    have hcr : crlfB.size = 2 := rfl
    obtain ⟨r, hr⟩ := hexRun ch.size h0 hhex ch.exts hes _ c hsc hle
    have hle1 : c.pos + (headWire ch.size ch.exts).size ≤ c.input.size := by omega
    have hh : chunkHeader.run c
        = .ok (hexToNat ch.size) (advCur c (headWire ch.size ch.exts).size hle1) :=
      chunkHeader_runs ch.size h0 hhex ch.exts hes c (sees_prefix hsc) hle1
    have hs1 := sees_suffix hsc hle
    have hle1' : (advCur c (headWire ch.size ch.exts).size hle1).pos + ch.data.size
        ≤ (advCur c (headWire ch.size ch.exts).size hle1).input.size := by
      simp only [advCur_pos, advCur_input]; omega
    have ht := runs_take ch.data _ (sees_prefix hs1) hle1'
    have hs2 := sees_suffix hs1 (by simp only [advCur_pos, advCur_input, ByteArray.size_append]; omega)
    have hle2 : (advCur (advCur c (headWire ch.size ch.exts).size hle1) ch.data.size hle1').pos
        + crlfB.size ≤ (advCur (advCur c (headWire ch.size ch.exts).size hle1) ch.data.size
          hle1').input.size := by
      simp only [advCur_pos, advCur_input]; omega
    have hc := crlf_runs _ (sees_prefix hs2) hle2
    have hs3 := sees_suffix hs2 (by simp only [advCur_pos, advCur_input, ByteArray.size_append]; omega)
    have ih := chunkedAux_wireZ hz last hlast htr chs f (acc ++ ch.data) _
      (fun x hx => hwf x (by simp [hx])) (by simp at hf; omega)
      (by rw [ByteArray.size_append]; omega) hs3
      (by simp only [advCur_pos, advCur_input]; omega)
    rw [hn] at hh
    rw [chunkedAux_data hr (by simpa using hsig) hh (by omega) (by omega) (by omega) ht hc, ih]
    congr 2
    · simp [bodyData, ByteArray.append_assoc]
    · simp only [advCur_pos]; omega

/-- **rfc9112-7.1-1, 7.1.1-1, 6.1-1/7.1-2: every chunked body of the grammar
decodes** — `1*HEXDIG` sizes, leading zeros included; any well-formed
extensions on any chunk, the last one included; a last chunk of any run of
`0`s; and any trailer section that `trailerSection` reads — to the
concatenation of its data and to that section's fields, within the caps
`Rfc9112` imposes (`maxChunks`, `maxBodySize`). -/
theorem decodeChunked_wireZ (chs : List DataChunk) {z : ByteArray} (hz : ZeroRun z)
    (last : List ChunkExt)
    {tr : ByteArray} {hs : Headers} (htr : TrailerReads tr hs)
    (hwf : ∀ ch ∈ chs, ch.WF) (hlast : ∀ e ∈ last, e.WF) (hlen : chs.length < maxChunks)
    (hsz : (bodyData chs).size ≤ maxBodySize) :
    decodeChunked (bodyWireZ chs z last tr)
      = .ok { data := bodyData chs, trailers := hs, endPos := (bodyWireZ chs z last tr).size } := by
  rw [decodeChunked_eq, chunkedAux_wireZ hz last hlast htr chs maxChunks ByteArray.empty _ hwf hlen
    (by simpa using hsz) (fun k hk => by simp) (by simp)]
  simp

/-- `decodeChunked_wireZ` with the last chunk `0`. -/
theorem decodeChunked_wireT (chs : List DataChunk) (last : List ChunkExt)
    {tr : ByteArray} {hs : Headers} (htr : TrailerReads tr hs)
    (hwf : ∀ ch ∈ chs, ch.WF) (hlast : ∀ e ∈ last, e.WF) (hlen : chs.length < maxChunks)
    (hsz : (bodyData chs).size ≤ maxBodySize) :
    decodeChunked (bodyWireT chs last tr)
      = .ok { data := bodyData chs, trailers := hs, endPos := (bodyWireT chs last tr).size } :=
  decodeChunked_wireZ chs zeroB_run last htr hwf hlast hlen hsz

/-- **rfc9112-7.1.1-1 (and 6.1-1/7.1-2 for bodies without trailers): every
chunked body of well-formed chunks — any well-formed extensions on any chunk,
the last one included — decodes to the concatenation of its data**, within the
caps `Rfc9112` imposes (`maxChunks`, `maxBodySize`). The case of
`decodeChunked_wireT` with an empty trailer section. -/
theorem decodeChunked_wire (chs : List DataChunk) (last : List ChunkExt)
    (hwf : ∀ ch ∈ chs, ch.WF) (hlast : ∀ e ∈ last, e.WF) (hlen : chs.length < maxChunks)
    (hsz : (bodyData chs).size ≤ maxBodySize) :
    decodeChunked (bodyWire chs last)
      = .ok { data := bodyData chs, trailers := #[], endPos := (bodyWire chs last).size } :=
  decodeChunked_wireT chs last trailerReads_crlf hwf hlast hlen hsz

theorem bodyData_noExts (chs : List DataChunk) :
    bodyData (chs.map fun ch => { ch with exts := [] }) = bodyData chs := by
  induction chs with
  | nil => rfl
  | cons ch chs ih => simp only [List.map_cons, bodyData, ih]

/-- **The extensions are ignored**: a body decodes to the same data with its
extensions as with none at all. -/
theorem decodeChunked_ignores_exts (chs : List DataChunk) (last : List ChunkExt)
    (hwf : ∀ ch ∈ chs, ch.WF) (hlast : ∀ e ∈ last, e.WF) (hlen : chs.length < maxChunks)
    (hsz : (bodyData chs).size ≤ maxBodySize) :
    (decodeChunked (bodyWire chs last)).map (·.data)
      = (decodeChunked (bodyWire (chs.map fun ch => { ch with exts := [] }) [])).map (·.data) := by
  have hwf' : ∀ ch ∈ chs.map (fun ch => { ch with exts := [] }), ch.WF := by
    intro ch hch
    obtain ⟨ch0, hch0, rfl⟩ := List.mem_map.mp hch
    obtain ⟨a, b, c, d, e, -⟩ := hwf ch0 hch0
    exact ⟨a, b, c, d, e, by simp⟩
  have hdata := bodyData_noExts chs
  rw [decodeChunked_wire chs last hwf hlast hlen hsz,
    decodeChunked_wire _ [] hwf' (by simp) (by simpa using hlen) (by rw [hdata]; exact hsz), hdata]
  rfl

/-! ## Every size of the grammar is read: the `Formality.Spec`

`chunk-size = 1*HEXDIG` and `last-chunk = 1*("0") [ chunk-ext ] CRLF`
(RFC 9112 §7.1). A recipient "MUST be able to parse the chunked transfer
coding" (§6.1, rfc9112-6.1-1; §7.1, rfc9112-7.1-2). Until 2026-11-11 the
decoder accepted only canonical sizes — no leading zero, the last chunk `0`
alone — and refused the rest; that refusal contradicted the MUST, so it could
not be a declared strengthening, and it was fixed.
`decodeChunkedCanonical` is that decoder, kept as the counter. -/

/-- **A decoder reads every chunked body of the grammar**: the statement of
`decodeChunked_wireZ`, over decoders.
`@[expose]`d: a Prop specification (or the Bool test one is decided by) — its
body is its meaning. -/
@[expose] def DecodesGrammar (dec : ByteArray → Except ChunkError ChunkedBody) : Prop :=
  ∀ (chs : List DataChunk) (z : ByteArray), ZeroRun z → ∀ (last : List ChunkExt) (tr : ByteArray)
    (hs : Headers), TrailerReads tr hs → (∀ ch ∈ chs, ch.WF) → (∀ e ∈ last, e.WF) →
    chs.length < maxChunks → (bodyData chs).size ≤ maxBodySize →
    dec (bodyWireZ chs z last tr)
      = .ok { data := bodyData chs, trailers := hs, endPos := (bodyWireZ chs z last tr).size }

theorem decodeChunked_decodesGrammar : DecodesGrammar decodeChunked :=
  fun chs _ hz last _ _ htr hwf hlast hlen hsz => decodeChunked_wireZ chs hz last htr hwf hlast hlen hsz

/-- Canonical hex: nonempty, all hex digits, and no leading `0` unless the
value is exactly `"0"` — what the decoder accepted until 2026-11-11. -/
def isCanonicalHex (bs : ByteArray) : Bool :=
  bs.size > 0 && bs.toList.all isHexDigit && (bs.size == 1 || bs[0]! != 48)

/-- **The decoder as it was until 2026-11-11**: `chunkedAux` with the
canonical-hex check in place of the significant-digit bound, so `05` and a
last chunk `000` are `badChunkSize`. The counter of `sizesSpec`; nothing
calls it. -/
def chunkedAuxCanonical (fuel : Nat) (acc : ByteArray) (c : Cursor) :
    Except ChunkError ChunkedBody :=
  match fuel with
  | 0 => .error .tooManyChunks
  | fuel + 1 =>
    match (takeWhile1 isHexDigit "hex digit").run c with
    | .err _ => if c.hasNext then .error (.badChunkSize c.pos) else .error .truncated
    | .ok szBytes _ =>
      if !isCanonicalHex szBytes then .error (.badChunkSize c.pos)
      else
        match chunkHeader.run c with
        | .err _ => .error (.badChunkSize c.pos)
        | .ok n rest =>
          if n = 0 then
            match trailerSection rest with
            | .error e => .error e
            | .ok (tr, rest') => .ok { data := acc, trailers := tr, endPos := rest'.pos }
          else if n > maxChunkSize then .error (.chunkTooLarge c.pos szBytes)
          else if acc.size + n > maxBodySize then .error .bodyTooLarge
          else
            match (Parser.take n).run rest with
            | .err _ => .error .truncated
            | .ok d rest' =>
              match crlf.run rest' with
              | .err _ => .error (.missingChunkCRLF rest'.pos)
              | .ok _ rest'' => chunkedAuxCanonical fuel (acc ++ d) rest''

def decodeChunkedCanonical (b : ByteArray) : Except ChunkError ChunkedBody :=
  chunkedAuxCanonical maxChunks ByteArray.empty (Cursor.ofByteArray b)

/-- `05` / `hello`: a chunk whose size has a leading zero. -/
def leadingZeroChunk : DataChunk :=
  { size := "05".toUTF8, exts := [], data := "hello".toUTF8 }

theorem leadingZeroChunk_wf : leadingZeroChunk.WF := by
  refine ⟨by decide, by decide, by kernel_decide, by decide, by kernel_decide, by simp [leadingZeroChunk]⟩

end Rfc9112.Chunked
