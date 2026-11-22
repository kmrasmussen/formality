-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9112
public import Rfc9112.Request
import Parse.Bytes.Theory
import all Init.Data.ByteArray.Basic

public section

/-!
# obs-fold replaced with SP — RFC 9112 §5.2, specified and proved

> "A user agent that receives an obs-fold in a response message that is not
> within a "message/http" container MUST replace each received obs-fold with
> one or more SP octets prior to interpreting the field value."
> (rfc9112-5.2-4)

`Rfc9112.unfoldObsFold` (the implementation the client runs, before
`parseResponseHead` reads a head) walks indices of a `ByteArray`. Its
specification, and the proof that it meets it, are in `Rfc9112` beside it
(its body is not exported):

* `headL`/`fieldsL` — the replacement over `List UInt8`, written to be read:
  the status line as received; then in each field line, a whitespace run that
  holds a CRLF followed by SP or HTAB (`obs-fold = OWS CRLF RWS`) becomes as
  many SP; the empty line ends the head, and everything after it is the body,
  as received.
* `unfoldObsFold_data` — the implementation is the specification.
* `unfoldObsFold_size` — the replacement keeps every octet's offset.

This module states what the specification does:

* `fieldsL_line`, `fieldsL_fold`, `fieldsL_eol`, `fieldsL_end` — what one
  field line, one obs-fold, the end of a line and the end of the head do; and
  `headL_wire`, over a head of field lines whose values carry any number of
  obs-folds (`FoldedValue`): the result is the same head with each value
  unfolded (`FoldedValue.unfolded`) and the body untouched. With
  `parseResponseHead_wire`'s reader, that is `parseResponseHead_folded`
  (`Rfc9112/Response.lean`).
-/

namespace Rfc9112.Unfold
open Parse

open Parse Rfc9112
open Rfc9110 (isTChar isFieldVChar)

/-! ## What one field line, one obs-fold and the end of the head do -/

/-- A run of OWS joins the whitespace run. -/
theorem fieldsL_ows (ws : List UInt8) (f : Bool) (rest : List UInt8) :
    ∀ o : List UInt8, (∀ x ∈ o, isOWS x = true) → fieldsL ws f (o ++ rest) = fieldsL (ws ++ o) f rest
  | [], _ => by simp
  | x :: o, h => by
    rw [List.cons_append, fieldsL, ite_eq_left (h x (by simp)),
      fieldsL_ows (ws ++ [x]) f rest o (fun y hy => h y (by simp [hy]))]
    simp

set_option maxRecDepth 8000 in
theorem cr_not_ows : isOWS CR = false := by decide

/-- Octets with no CR, ending in a non-OWS octet, are written as received, and
the run before them as received too (when it holds no obs-fold). -/
theorem fieldsL_run (rest : List UInt8) :
    ∀ (x : List UInt8) (ws : List UInt8), x ≠ [] → (∀ y ∈ x, y ≠ CR) →
      (∀ y, x.getLast? = some y → isOWS y = false) →
      fieldsL ws false (x ++ rest) = ws ++ x ++ fieldsL [] false rest
  | [], _, h, _, _ => absurd rfl h
  | y :: x, ws, _, hcr, hlast => by
    rw [List.cons_append, fieldsL]
    by_cases hy : isOWS y = true
    · rw [ite_eq_left hy]
      cases x with
      | nil =>
        have := hlast y (by simp)
        rw [hy] at this; cases this
      | cons z x =>
        rw [fieldsL_run rest (z :: x) (ws ++ [y]) (by simp) (fun w hw => hcr w (by simp [hw]))
          (fun w hw => hlast w (by rw [List.getLast?_cons_cons]; exact hw))]
        simp
    · rw [ite_eq_right hy]
      have hc : ¬(y == CR && (x ++ rest).head? == some LF) = true := by
        simp [hcr y (by simp)]
      rw [ite_eq_right hc]
      simp only [flushL, Bool.false_eq_true, ite_false]
      cases x with
      | nil => simp
      | cons z x =>
        rw [fieldsL_run rest (z :: x) [] (by simp) (fun w hw => hcr w (by simp [hw]))
          (fun w hw => hlast w (by rw [List.getLast?_cons_cons]; exact hw))]
        simp

/-- Octets with no CR, beginning and ending in a non-OWS octet, end the
whitespace run before them (written as SP if it held an obs-fold) and are
written as received. -/
theorem fieldsL_part (ws : List UInt8) (f : Bool) (rest : List UInt8) (y : UInt8)
    (x : List UInt8) (hy : isOWS y = false) (hcr : ∀ z ∈ y :: x, z ≠ CR)
    (hlast : ∀ z, (y :: x).getLast? = some z → isOWS z = false) :
    fieldsL ws f ((y :: x) ++ rest) = flushL ws f ++ (y :: x) ++ fieldsL [] false rest := by
  rw [List.cons_append, fieldsL, ite_eq_right (by simp [hy])]
  have hc : ¬(y == CR && (x ++ rest).head? == some LF) = true := by
    simp [hcr y (by simp)]
  rw [ite_eq_right hc]
  cases x with
  | nil => simp
  | cons z x =>
    rw [fieldsL_run rest (z :: x) [] (by simp) (fun w hw => hcr w (by simp [hw]))
      (fun w hw => hlast w (by rw [List.getLast?_cons_cons]; exact hw))]
    simp

/-- `fieldsL_part`, for a nonempty list. -/
theorem fieldsL_part' (ws : List UInt8) (f : Bool) (rest p : List UInt8) (hp0 : p ≠ [])
    (hhead : ∀ z, p.head? = some z → isOWS z = false) (hcr : ∀ z ∈ p, z ≠ CR)
    (hlast : ∀ z, p.getLast? = some z → isOWS z = false) :
    fieldsL ws f (p ++ rest) = flushL ws f ++ p ++ fieldsL [] false rest := by
  cases p with
  | nil => exact absurd rfl hp0
  | cons y x => exact fieldsL_part ws f rest y x (hhead y rfl) hcr hlast

/-- **An obs-fold**: CRLF then SP or HTAB joins the whitespace run, which is
now one to be written as SP. -/
theorem fieldsL_fold (ws : List UInt8) (f : Bool) (d : UInt8) (rest : List UInt8)
    (hd : isOWS d = true) :
    fieldsL ws f (CR :: LF :: d :: rest) = fieldsL (ws ++ [CR, LF]) true (d :: rest) := by
  rw [fieldsL, ite_eq_right (by simp [cr_not_ows]), ite_eq_left (by simp),
    ite_eq_left (by simp [hd])]
  rfl

/-- An obs-fold whose RWS is `r`: the CRLF and `r` join the run. -/
theorem fieldsL_fold' (ws : List UInt8) (f : Bool) (r X : List UInt8) (hr0 : r ≠ [])
    (hr : ∀ x ∈ r, isOWS x = true) :
    fieldsL ws f (CR :: LF :: (r ++ X)) = fieldsL (ws ++ [CR, LF] ++ r) true X := by
  cases r with
  | nil => exact absurd rfl hr0
  | cons d r =>
    rw [List.cons_append, fieldsL_fold ws f d _ (hr d (by simp)), ← List.cons_append,
      fieldsL_ows _ true X _ hr]

/-- What follows a field line's CRLF: the rest of the message as received if
it is the empty line, else the next field line.
`@[expose]`d: the specification of what a folded value is read as — its body is
its meaning. -/
@[expose] def afterLine (R : List UInt8) : List UInt8 :=
  if R.take 2 == [CR, LF] then R else fieldsL [] false R

/-- **The end of a field line** (CRLF, then no SP or HTAB): the whitespace run
is written, then the CRLF, then what follows it. -/
theorem fieldsL_crlf (ws : List UInt8) (f : Bool) (d : UInt8) (R : List UInt8)
    (hd : isOWS d = false) :
    fieldsL ws f (CR :: LF :: d :: R) = flushL ws f ++ CR :: LF :: afterLine (d :: R) := by
  rw [fieldsL, ite_eq_right (by simp [cr_not_ows]), ite_eq_left (by simp),
    ite_eq_right (by simp [hd])]
  unfold afterLine
  cases ht : (List.take 2 (d :: R) == [CR, LF]) <;> simp only [List.tail_cons, ht, ↓reduceIte, Bool.false_eq_true]

/-! ## A head of folded field lines -/

/-- `n` SP octets.
`@[expose]`d: the wire spelling of a folded head is interface — the octets a
peer sends, which the reader's law is stated over. -/
@[expose] def spaces (n : Nat) : ByteArray := ⟨Array.replicate n SP⟩

/-- A field value as a server may fold it: `first`, then for each obs-fold
`(ows, rws, part)` the octets `ows CRLF rws part`. -/
structure FoldedValue where
  first : ByteArray
  folds : List (ByteArray × ByteArray × ByteArray)

/-- The folds, on the wire.
`@[expose]`d: the wire spelling of a folded head is interface — the octets a
peer sends, which the reader's law is stated over. -/
@[expose] def foldsWire : List (ByteArray × ByteArray × ByteArray) → ByteArray
  | [] => ByteArray.empty
  | (o, r, p) :: t => o ++ (crlfB ++ (r ++ (p ++ foldsWire t)))

/-- The folds, unfolded: each obs-fold as many SP as it had octets.
`@[expose]`d: the specification of what a folded value is read as — its body is
its meaning. -/
@[expose] def foldsUnfolded : List (ByteArray × ByteArray × ByteArray) → ByteArray
  | [] => ByteArray.empty
  | (o, r, p) :: t => spaces (o.size + 2 + r.size) ++ (p ++ foldsUnfolded t)

/-- `@[expose]`d: the wire spelling of a folded head is interface — the octets a
peer sends, which the reader's law is stated over. -/
@[expose] def FoldedValue.wire (v : FoldedValue) : ByteArray := v.first ++ foldsWire v.folds

/-- **The value RFC 9112 §5.2 says the user agent interprets**: each
obs-fold replaced with SP.
`@[expose]`d: the specification of what a folded value is read as — its body is
its meaning. -/
@[expose] def FoldedValue.unfolded (v : FoldedValue) : ByteArray := v.first ++ foldsUnfolded v.folds

/-- A fold of the grammar: `OWS CRLF RWS`, then a part of `field-content` (no
OWS at either end: those octets would be the obs-fold's).
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def FoldWF (fd : ByteArray × ByteArray × ByteArray) : Prop :=
  (∀ x ∈ fd.1.data.toList, isOWS x = true) ∧
  fd.2.1.data.toList ≠ [] ∧ (∀ x ∈ fd.2.1.data.toList, isOWS x = true) ∧
  fd.2.2.data.toList ≠ [] ∧ ValueOk fd.2.2

/-- A folded value of the grammar: a `field-content` value, nonempty when
folds follow it, then folds of the grammar.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def FoldedValue.WF (v : FoldedValue) : Prop :=
  ValueOk v.first ∧ (v.folds ≠ [] → v.first.data.toList ≠ []) ∧ ∀ fd ∈ v.folds, FoldWF fd

/-- The field lines of a head whose values may be folded.
`@[expose]`d: the wire spelling of a folded head is interface — the octets a
peer sends, which the reader's law is stated over. -/
@[expose] def foldedFieldsBytes : List (ByteArray × FoldedValue) → ByteArray
  | [] => ByteArray.empty
  | (n, v) :: fs => fieldBytes n v.wire ++ crlfB ++ foldedFieldsBytes fs

/-- The same field lines, unfolded.
`@[expose]`d: the specification of what a folded value is read as — its body is
its meaning. -/
@[expose] def unfoldFields (fs : List (ByteArray × FoldedValue)) : List (ByteArray × ByteArray) :=
  fs.map fun f => (f.1, f.2.unfolded)

set_option maxRecDepth 8000 in
theorem fieldVChar_or_ows_not_cr' : ∀ b : UInt8, (!(isFieldVChar b || isOWS b) || b != CR) = true :=
  forall_byte _ (by decide)

theorem ne_cr_of_value {b : UInt8} (h : (isFieldVChar b || isOWS b) = true) : b ≠ CR := by
  have := fieldVChar_or_ows_not_cr' b
  simp only [h, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at this
  exact this

theorem ne_cr_of_ows {b : UInt8} (h : isOWS b = true) : b ≠ CR := by
  intro hb; subst hb; rw [cr_not_ows] at h; cases h

set_option maxRecDepth 8000 in
theorem tchar_facts' : ∀ b : UInt8, (!isTChar b || (b != CR && !isOWS b)) = true :=
  forall_byte _ (by decide)

theorem tchar_facts {b : UInt8} (h : isTChar b = true) : b ≠ CR ∧ isOWS b = false := by
  have := tchar_facts' b
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at this
  exact this

/-- **The folds are written unfolded**: from the end of a value's first part,
each obs-fold is written as SP and each part as received. -/
theorem fieldsL_folds (R : List UInt8) :
    ∀ folds : List (ByteArray × ByteArray × ByteArray), (∀ fd ∈ folds, FoldWF fd) →
      fieldsL [] false ((foldsWire folds).data.toList ++ R)
        = (foldsUnfolded folds).data.toList ++ fieldsL [] false R
  | [], _ => by simp [foldsWire, foldsUnfolded]
  | (o, r, p) :: t, hwf => by
    obtain ⟨ho, hr0, hr, hp0, hpv⟩ := hwf (o, r, p) (by simp)
    dsimp only at ho hr0 hr hp0 hpv
    simp only [foldsWire, foldsUnfolded, ByteArray.data_append, Array.toList_append,
      List.append_assoc]
    rw [fieldsL_ows [] false _ _ ho, List.nil_append, show crlfB.data.toList = [CR, LF] from rfl,
      List.cons_append, List.cons_append, List.nil_append, fieldsL_fold' _ _ _ _ hr0 hr,
      fieldsL_part' _ true _ _ hp0 hpv.2.1 (fun z hz => ne_cr_of_value (hpv.1 z hz)) hpv.2.2,
      fieldsL_folds R t (fun fd hfd => hwf fd (by simp [hfd]))]
    simp only [flushL, ite_true, List.length_append, List.length_cons, List.length_nil, spaces,
      List.append_assoc, Array.toList_replicate, Array.length_toList]
    rw [show o.data.size + (0 + 1 + 1 + r.data.size) = o.size + 2 + r.size by
      simp only [ByteArray.size]; omega]

theorem colon_facts : COLON ≠ CR ∧ isOWS COLON = false := by decide

/-- The name, colon and SP of a field line, then a nonempty value part: no CR,
and neither end is OWS. -/
theorem line_facts {n : ByteArray} (hn : NameTok n) (x : List UInt8)
    (hx : ∀ z ∈ x, z ≠ CR) (hlast : ∀ z, x.getLast? = some z → isOWS z = false) :
    let p := n.data.toList ++ COLON :: x
    p ≠ [] ∧ (∀ z, p.head? = some z → isOWS z = false) ∧ (∀ z ∈ p, z ≠ CR) ∧
      (∀ z, p.getLast? = some z → isOWS z = false) := by
  obtain ⟨hn0, hnt⟩ := hn
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro z hz
    cases h : n.data.toList with
    | nil => exact absurd h hn0
    | cons a t =>
      rw [h] at hz; simp at hz; subst hz
      exact (tchar_facts (hnt _ (by rw [h]; simp))).2
  · intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact (tchar_facts (hnt z hz)).1
    · exact colon_facts.1
    · exact hx z hz
  · intro z hz
    rw [List.getLast?_append, List.getLast?_cons] at hz
    cases hx' : x.getLast? with
    | none =>
      rw [hx'] at hz
      simp only [Option.getD_none, Option.some_or] at hz
      cases hz; exact colon_facts.2
    | some w =>
      rw [hx'] at hz
      simp only [Option.getD_some, Option.some_or, Option.some.injEq] at hz
      subst hz; exact hlast _ hx'

/-- **One field line, whatever its folds**: written with its value unfolded,
then its CRLF, then what follows. -/
theorem fieldsL_field (n : ByteArray) (v : FoldedValue) (d : UInt8) (R : List UInt8)
    (hn : NameTok n) (hv : v.WF) (hd : isOWS d = false) :
    fieldsL [] false ((fieldBytes n v.wire).data.toList ++ CR :: LF :: d :: R)
      = (fieldBytes n v.unfolded).data.toList ++ CR :: LF :: afterLine (d :: R) := by
  obtain ⟨hfirst, hne, hfolds⟩ := hv
  simp only [fieldBytes, FoldedValue.wire, FoldedValue.unfolded, ByteArray.data_append,
    Array.toList_append, List.append_assoc, show colonB.data.toList = [COLON] from rfl,
    show spB.data.toList = [SP] from rfl, List.cons_append, List.nil_append]
  by_cases h0 : v.first.data.toList = []
  · have hf : v.folds = [] := by
      cases hfl : v.folds with
      | nil => rfl
      | cons _ _ => exact absurd h0 (hne (by rw [hfl]; simp))
    rw [h0, hf]
    simp only [foldsWire, foldsUnfolded, List.nil_append, show ByteArray.empty.data.toList = [] from rfl]
    obtain ⟨hp0, hph, hpc, hpl⟩ := line_facts hn [] (by simp) (by simp)
    rw [show n.data.toList ++ COLON :: SP :: CR :: LF :: d :: R
        = (n.data.toList ++ [COLON]) ++ [SP] ++ (CR :: LF :: d :: R) by simp,
      List.append_assoc, fieldsL_part' [] false _ _ hp0 hph hpc hpl,
      fieldsL_ows [] false _ [SP] (by decide), fieldsL_crlf _ _ d R hd]
    simp [flushL]
  · obtain ⟨hp0, hph, hpc, hpl⟩ := line_facts hn (SP :: v.first.data.toList)
      (fun z hz => by
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · decide
        · exact ne_cr_of_value (hfirst.1 z hz))
      (fun z hz => by
        obtain ⟨w, l', hwl⟩ : ∃ w l', v.first.data.toList = w :: l' := by
          cases hh : v.first.data.toList with
          | nil => exact absurd hh h0
          | cons w l' => exact ⟨w, l', rfl⟩
        rw [hwl, List.getLast?_cons_cons, ← hwl] at hz
        exact hfirst.2.2 z hz)
    rw [show n.data.toList ++ COLON :: SP :: (v.first.data.toList ++ ((foldsWire v.folds).data.toList ++ CR :: LF :: d :: R))
        = (n.data.toList ++ COLON :: SP :: v.first.data.toList) ++ ((foldsWire v.folds).data.toList ++ CR :: LF :: d :: R) by simp,
      fieldsL_part' [] false _ _ hp0 hph hpc hpl, fieldsL_folds _ _ hfolds, fieldsL_crlf _ _ d R hd]
    simp [flushL]

/-- The first octet of a field line is its name's first, a `tchar`. -/
theorem foldedFieldsBytes_head (g : ByteArray × FoldedValue) (gs : List (ByteArray × FoldedValue))
    (hg : NameTok g.1) (R : List UInt8) :
    ∃ d R', (foldedFieldsBytes (g :: gs)).data.toList ++ R = d :: R' ∧ isOWS d = false ∧ d ≠ CR := by
  obtain ⟨hn0, hnt⟩ := hg
  cases h : g.1.data.toList with
  | nil => exact absurd h hn0
  | cons a t =>
    have heq : (foldedFieldsBytes (g :: gs)).data.toList ++ R
        = a :: ((foldedFieldsBytes (g :: gs)).data.toList.tail ++ R) := by
      simp only [foldedFieldsBytes, fieldBytes, ByteArray.data_append, Array.toList_append, h,
        List.cons_append, List.append_assoc, List.tail_cons]
    exact ⟨a, _, heq, (tchar_facts (hnt a (by rw [h]; simp))).2,
      (tchar_facts (hnt a (by rw [h]; simp))).1⟩

/-- **The field section, whatever its folds**: written with every value
unfolded; the empty line and the body after it as received. -/
theorem fieldsL_fields (body : List UInt8) :
    ∀ (g : ByteArray × FoldedValue) (gs : List (ByteArray × FoldedValue)),
      (∀ f ∈ g :: gs, NameTok f.1 ∧ f.2.WF) →
      fieldsL [] false ((foldedFieldsBytes (g :: gs)).data.toList ++ CR :: LF :: body)
        = (fieldsBytes (unfoldFields (g :: gs))).data.toList ++ CR :: LF :: body
  | g, [], hwf => by
    obtain ⟨hn, hv⟩ := hwf g (by simp)
    simp only [foldedFieldsBytes, ByteArray.data_append, Array.toList_append, List.append_assoc,
      show crlfB.data.toList = [CR, LF] from rfl, show ByteArray.empty.data.toList = [] from rfl,
      List.cons_append, List.nil_append]
    rw [fieldsL_field g.1 g.2 CR (LF :: body) hn hv (by decide)]
    simp [unfoldFields, fieldsBytes, afterLine, crlfB]
  | g, g' :: gs, hwf => by
    obtain ⟨hn, hv⟩ := hwf g (by simp)
    obtain ⟨d, R', hdR, hd, hdcr⟩ := foldedFieldsBytes_head g' gs (hwf g' (by simp)).1 (CR :: LF :: body)
    have ih := fieldsL_fields body g' gs (fun f hf => hwf f (by
      simp only [List.mem_cons] at hf ⊢; rcases hf with h | h <;> simp [h]))
    have hfb : (foldedFieldsBytes (g :: g' :: gs)).data.toList ++ CR :: LF :: body
        = (fieldBytes g.1 g.2.wire).data.toList ++ CR :: LF :: d :: R' := by
      rw [← hdR]
      simp only [foldedFieldsBytes, ByteArray.data_append, Array.toList_append, List.append_assoc,
        show crlfB.data.toList = [CR, LF] from rfl, List.cons_append, List.nil_append]
    rw [hfb, fieldsL_field g.1 g.2 d R' hn hv hd]
    have hafter : afterLine (d :: R') = fieldsL [] false (d :: R') := by
      unfold afterLine
      rw [ite_eq_right (by cases R' <;> simp [hdcr])]
    rw [hafter, ← hdR, ih]
    simp only [unfoldFields, List.map_cons, fieldsBytes, ByteArray.data_append, Array.toList_append,
      List.append_assoc, show crlfB.data.toList = [CR, LF] from rfl, List.cons_append, List.nil_append]

/-- The status line: everything up to its CRLF as received. -/
theorem headL_status (L : List UInt8) :
    ∀ s : List UInt8, (∀ x ∈ s, x ≠ CR) → headL (s ++ CR :: LF :: L) = s ++ CR :: LF :: afterLine L
  | [], _ => by
    rw [List.nil_append, headL, ite_eq_left (by simp)]
    simp only [List.tail_cons, afterLine]
    by_cases ht : (List.take 2 L == [CR, LF]) = true
    · simp only [ht, ↓reduceIte, List.nil_append]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  | x :: s, h => by
    rw [List.cons_append, headL, ite_eq_right (by simp [h x (by simp)]),
      headL_status L s (fun y hy => h y (by simp [hy]))]
    rfl

theorem bytes_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; congr; exact Array.ext' h

/-- **A head of folded field lines is unfolded, and only unfolded**: after a
status line `s CRLF` (no CR in `s`), field lines whose values carry obs-folds
of the grammar become the same field lines with every value unfolded; the
empty line and the body after it are copied as received. -/
theorem unfoldObsFold_wire (s : ByteArray) (hs : ∀ x ∈ s.data.toList, x ≠ CR)
    (fs : List (ByteArray × FoldedValue)) (hfs : ∀ f ∈ fs, NameTok f.1 ∧ f.2.WF)
    (body : ByteArray) :
    unfoldObsFold (s ++ crlfB ++ (foldedFieldsBytes fs ++ crlfB) ++ body)
      = s ++ crlfB ++ (fieldsBytes (unfoldFields fs) ++ crlfB) ++ body := by
  apply bytes_ext
  rw [unfoldObsFold_data]
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc,
    show crlfB.data.toList = [CR, LF] from rfl, List.cons_append, List.nil_append]
  rw [headL_status _ _ hs]
  congr 2
  cases fs with
  | nil =>
    simp [foldedFieldsBytes, unfoldFields, fieldsBytes, afterLine]
  | cons g gs =>
    obtain ⟨d, R', hdR, hd, hdcr⟩ :=
      foldedFieldsBytes_head g gs (hfs g (by simp)).1 (CR :: LF :: body.data.toList)
    rw [hdR]
    unfold afterLine
    rw [ite_eq_right (by cases R' <;> simp [hdcr]), ← hdR, fieldsL_fields _ g gs hfs]

/-! ## Whitespace after the status line is not an obs-fold -/

/-- A field section that starts on OWS is written starting on OWS: the run is
written as received, or as SP. -/
theorem fieldsL_head_ows (ws : List UInt8) (f : Bool) (l : List UInt8) :
    ws ≠ [] → (∀ x, ws.head? = some x → isOWS x = true) →
      ∀ y, (fieldsL ws f l).head? = some y → isOWS y = true := by
  have hflush : ∀ (ws : List UInt8) (f : Bool) (t : List UInt8), ws ≠ [] →
      (∀ x, ws.head? = some x → isOWS x = true) →
      ∀ y, (flushL ws f ++ t).head? = some y → isOWS y = true := by
    intro ws f t hne hh y hy
    cases ws with
    | nil => exact absurd rfl hne
    | cons a w =>
      unfold flushL at hy
      cases f
      · simp at hy; subst hy; exact hh a rfl
      · simp [List.replicate_succ] at hy; subst hy; decide
  induction ws, f, l using fieldsL.induct with
  | case1 ws f =>
    intro hne hh y hy; rw [fieldsL] at hy
    exact hflush ws f [] hne hh y (by simpa using hy)
  | case2 ws f x l hx ih =>
    intro hne hh y hy
    rw [fieldsL, ite_eq_left hx] at hy
    exact ih (by simp) (fun z hz => hh z (by cases ws <;> simp_all)) y hy
  | case3 ws f x l hx hc ho ih =>
    intro hne hh y hy
    rw [fieldsL, ite_eq_right hx, ite_eq_left hc, ite_eq_left ho] at hy
    exact ih (by simp) (fun z hz => hh z (by cases ws <;> simp_all)) y hy
  | case4 ws f x l hx hc ho he =>
    intro hne hh y hy
    rw [fieldsL, ite_eq_right hx, ite_eq_left hc, ite_eq_right ho, ite_eq_left he] at hy
    exact hflush ws f _ hne hh y hy
  | case5 ws f x l hx hc ho he ih =>
    intro hne hh y hy
    rw [fieldsL, ite_eq_right hx, ite_eq_left hc, ite_eq_right ho, ite_eq_right he] at hy
    exact hflush ws f _ hne hh y hy
  | case6 ws f x l hx hc ih =>
    intro hne hh y hy
    rw [fieldsL, ite_eq_right hx, ite_eq_right hc] at hy
    exact hflush ws f _ hne hh y hy

/-- **Whitespace after the status line stays whitespace** (rfc9112-2.2-9): a
head whose first field line begins with SP or HTAB is written with that line
still beginning with SP or HTAB — the status line's CRLF is never an
obs-fold's — so the reader refuses it as before (`headerBlockAux_ows`). -/
theorem unfoldObsFold_leading_ows (s : ByteArray) (hs : ∀ x ∈ s.data.toList, x ≠ CR)
    (w : UInt8) (hw : isOWS w = true) (rest : ByteArray) :
    ∃ y t, unfoldObsFold (s ++ crlfB ++ ⟨#[w]⟩ ++ rest) = s ++ crlfB ++ ⟨(y :: t).toArray⟩ ∧
      isOWS y = true := by
  have hnc : w ≠ CR := ne_cr_of_ows hw
  have hL : (unfoldObsFold (s ++ crlfB ++ ⟨#[w]⟩ ++ rest)).data.toList
      = s.data.toList ++ CR :: LF :: fieldsL [w] false rest.data.toList := by
    rw [unfoldObsFold_data]
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc,
      show crlfB.data.toList = [CR, LF] from rfl, List.cons_append, List.nil_append]
    rw [headL_status _ _ hs]
    unfold afterLine
    rw [ite_eq_right (by cases rest.data.toList <;> simp [hnc]), fieldsL, ite_eq_left hw]
    rfl
  cases hf : fieldsL [w] false rest.data.toList with
  | nil =>
    have := congrArg List.length hf
    rw [fieldsL_length] at this; simp at this
  | cons y t =>
    refine ⟨y, t, bytes_ext ?_, fieldsL_head_ows [w] false _ (by simp) (by simpa using hw) y
      (by rw [hf]; rfl)⟩
    rw [hL, hf]
    simp [ByteArray.data_append, show crlfB.data.toList = [CR, LF] from rfl]

/-! ## The unfolded value is a field value -/

theorem foldsUnfolded_bytes : ∀ folds : List (ByteArray × ByteArray × ByteArray),
    (∀ fd ∈ folds, FoldWF fd) →
      ∀ b ∈ (foldsUnfolded folds).data.toList, (isFieldVChar b || isOWS b) = true
  | [], _, b, hb => by simp [foldsUnfolded] at hb
  | (o, r, p) :: t, hwf, b, hb => by
    obtain ⟨_, _, _, _, hpv⟩ := hwf (o, r, p) (by simp)
    simp only [foldsUnfolded, ByteArray.data_append, Array.toList_append, List.mem_append, spaces,
      Array.toList_replicate, List.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩ | hb | hb
    · decide
    · exact hpv.1 b hb
    · exact foldsUnfolded_bytes t (fun fd hfd => hwf fd (by simp [hfd])) b hb

theorem foldsUnfolded_last : ∀ folds : List (ByteArray × ByteArray × ByteArray),
    (∀ fd ∈ folds, FoldWF fd) → folds ≠ [] →
      ∃ z, (foldsUnfolded folds).data.toList.getLast? = some z ∧ isOWS z = false
  | [], _, h => absurd rfl h
  | (o, r, p) :: t, hwf, _ => by
    obtain ⟨_, _, _, hp0, hpv⟩ := hwf (o, r, p) (by simp)
    simp only [foldsUnfolded, ByteArray.data_append, Array.toList_append]
    cases t with
    | nil =>
      cases hl : p.data.toList.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hp0
      | some z =>
        refine ⟨z, ?_, hpv.2.2 z hl⟩
        simp [foldsUnfolded, List.getLast?_append, hl]
    | cons fd t =>
      obtain ⟨z, hz, hzo⟩ := foldsUnfolded_last (fd :: t)
        (fun g hg => hwf g (by simp at hg ⊢; rcases hg with h | h <;> simp [h])) (by simp)
      exact ⟨z, by simp [List.getLast?_append, hz], hzo⟩

/-- **An unfolded value of the grammar is a field value**: visible octets and
interior SP or HTAB, with neither end OWS — so the reader returns it whole. -/
theorem FoldedValue.WF.unfolded_ok {v : FoldedValue} (h : v.WF) : ValueOk v.unfolded := by
  obtain ⟨hfirst, hne, hfolds⟩ := h
  unfold FoldedValue.unfolded
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp only [ByteArray.data_append, Array.toList_append, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hfirst.1 b hb
    · exact foldsUnfolded_bytes _ hfolds b hb
  · intro b hb
    simp only [ByteArray.data_append, Array.toList_append] at hb
    cases h0 : v.first.data.toList with
    | nil =>
      have hf : v.folds = [] := by
        cases hfl : v.folds with
        | nil => rfl
        | cons _ _ => exact absurd h0 (hne (by rw [hfl]; simp))
      rw [h0, hf] at hb
      simp [foldsUnfolded] at hb
    | cons a t =>
      rw [h0] at hb
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact hfirst.2.1 a (by rw [h0]; rfl)
  · intro b hb
    simp only [ByteArray.data_append, Array.toList_append] at hb
    cases hfl : v.folds with
    | nil =>
      rw [hfl] at hb
      simp only [foldsUnfolded, show ByteArray.empty.data.toList = [] from rfl, List.append_nil] at hb
      exact hfirst.2.2 b hb
    | cons fd t =>
      rw [hfl] at hb hfolds
      obtain ⟨z, hz, hzo⟩ := foldsUnfolded_last (fd :: t) hfolds (by simp)
      rw [List.getLast?_append, hz] at hb
      simp only [Option.some_or, Option.some.injEq] at hb
      subst hb; exact hzo

end Rfc9112.Unfold
