-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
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
@[expose] section

/-!
# `text/event-stream` — Server-Sent Events framing (WHATWG HTML §9.2)

The wire format of a streamed HTTP response: a sequence of *events*, each a
block of `field: value` lines ended by an empty line.

```
event: message
id: 7
data: {"a":1}
data: second line of the same event

: a comment, used as a heartbeat
```

## Why this module exists

SSE is the response-side twin of request smuggling. The frame boundary is a
blank line and the field boundary is a line break, so **a payload that carries
a newline can forge structure**: an encoder that writes

```
"data: " ++ payload ++ "\n\n"
```

turns the payload `x\n\nevent: admin\ndata: forged` into TWO events, the
second one named by the attacker. Every hand-rolled SSE writer that
interpolates a string has this defect; the payload is usually a JSON document
(where `JSON.stringify` happens to escape newlines, so it does not bite) until
the day it is a log line, a chat message or a model's output.

The rule, stated where the bytes are made:

* `data` may contain **any** characters. The encoder splits it at every line
  break the decoder recognises — CR LF, CR and LF (§9.2.6 "end-of-line") — and
  writes one `data:` line per piece. The decoder re-joins the pieces with LF,
  so a payload's CR and CR LF come back as LF: that normalisation is the
  format's, not a choice of ours, and `Wire.data` states it.
* An **event name** and an **id** are single field values; there is no
  splitting that preserves them. So they are TYPES, `EventName` and
  `EventId`, whose values carry the proof that they hold no CR or LF (and, for
  an id, no NUL — the parser ignores an `id` containing U+0000, §9.2.6). A
  name that could forge a line has no inhabitant.
* A **comment** (`: text`, the heartbeat) is a `Line`, likewise CR/LF-free.

## What is proved

* `encode_lines` — **the injection theorem.** The lines an event encodes to
  are exactly its field lines and one terminating blank line. How many lines
  there are depends on the event's shape (one per data piece), never on what
  the pieces contain, and every line is a field line (`event:`, `id:` or
  `data:`).
* `decode_encode` — **the round trip.** Decoding an encoded sequence of frames
  (events and comments) gives back exactly its events, each as the decoder
  sees it (`Event.wire`): no event lost, none added, no field altered.
* `encoderSpec` — a `Formality.Spec` over encoders whose counter is the naive
  encoder above, refuted by a kernel-evaluated payload.

## The decoder is the WHATWG algorithm, not a reading of the grammar

`decode` follows §9.2.6 "Interpreting an event stream" step by step: strip
one leading BOM; split lines at CR LF / CR / LF; a blank line dispatches; a
line starting with `:` is a comment; otherwise the field name is everything
before the first `:`, and the value everything after it minus ONE leading
space; `event` sets the type buffer, `data` appends to the data buffer plus
LF, `id` sets the id unless it contains NUL, `retry` and unknown fields are
ignored; dispatch does nothing if the data buffer is empty, and otherwise
removes the data buffer's final LF. At end of stream an unterminated event is
discarded ("If the file ends in the middle of an event, before the final empty
line, the incomplete event is not dispatched").

One deliberate projection, stated: the DOM's `lastEventId` is a buffer that
PERSISTS across events. `Wire.id` is the value THIS event's block set (if
any), which is what an encoder wrote and what a round trip can be stated
about; `lastEventIds` recovers the DOM's view from it.

## What is not here

Byte-level decoding (UTF-8 with replacement, §9.2.6 "decoded using UTF-8
decode") is the caller's: the decoder takes `List Char`. The `retry` field is
produced (`Frame.retry`, digits only) but not surfaced: the decoder ignores
it, as the events it reports do not depend on it. Incremental (chunk-at-a-time) decoding is not
provided; `decode` reads a whole body.
-/

namespace Whatwg.EventStream

/-! ## Characters and lines -/

/-- CR or LF: the two characters that end a line (§9.2.5 `end-of-line`). -/
def isEol (c : Char) : Bool := c == '\n' || c == '\r'

/-- No line break anywhere in `l`. -/
def noEol (l : List Char) : Bool := l.all (fun c => !isEol c)

/-- A single line's worth of characters: no CR, no LF. -/
structure Line where
  chars : List Char
  valid : noEol chars = true := by decide
  deriving DecidableEq

/-- An event name (the `event` field). Non-empty, because an empty `event:`
value is indistinguishable on the wire from no `event` field at all (both
dispatch as `message`), and an encoding with two spellings for one meaning is
not one a round trip can be stated about. -/
structure EventName where
  chars : List Char
  nonempty : chars ≠ [] := by decide
  valid : noEol chars = true := by decide
  deriving DecidableEq

/-- An event id (the `id` field). May be empty — `id:` with no value resets
the client's last event id, which is meaningful — but holds no CR, LF or NUL:
the parser ignores an `id` field whose value contains U+0000 (§9.2.6), so an
id with one would silently not be sent. -/
structure EventId where
  chars : List Char
  valid : (chars.all fun c => !isEol c && c != '\x00') = true := by decide
  deriving DecidableEq

/-- An event, as an application produces it. `data` is any text. -/
structure Event where
  name : Option EventName := none
  id : Option EventId := none
  data : List Char
  deriving DecidableEq

/-- What goes on the wire: an event, a comment (a heartbeat), or the
reconnection time a client waits before reopening the stream (`retry`, in
milliseconds: §9.2.6 "If the field value consists of only ASCII digits, then
interpret the field value as an integer in base ten, and set the event
stream's reconnection time to that integer"). -/
inductive Frame where
  | event (e : Event)
  | comment (text : Line)
  | retry (ms : Nat)
  deriving DecidableEq

/-- An event as the decoder reports it. `name` is the event type buffer
(empty means the default, `message`); `id` is the value this event's block
set, if it set one; `data` is the dispatched data. -/
structure Wire where
  name : List Char
  id : Option (List Char)
  data : List Char
  deriving DecidableEq, Repr

/-! ## Splitting data at line breaks -/

/-- Split text at every CR LF, CR or LF — the line breaks the decoder
recognises. Never empty: `""` is one empty piece, `"a\n"` is `["a", ""]`. -/
def pieces (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | '\r' :: '\n' :: rest => cur.reverse :: pieces [] rest
  | '\r' :: rest => cur.reverse :: pieces [] rest
  | '\n' :: rest => cur.reverse :: pieces [] rest
  | c :: rest => pieces (c :: cur) rest

/-- The pieces a `data` value is written as, one `data:` line each. -/
def dataLines (d : List Char) : List (List Char) := pieces [] d

/-- `data` as the decoder will report it: its pieces joined by LF. The only
change is CR LF and CR becoming LF (`normalize_of_noCr`). -/
def normalize (d : List Char) : List Char := ['\n'].intercalate (dataLines d)

/-- The decoder's view of an event — what `decode ∘ encode` returns. -/
def Event.wire (e : Event) : Wire :=
  { name := (e.name.map (·.chars)).getD []
    id := e.id.map (·.chars)
    data := normalize e.data }

/-! ## The encoder -/

/-- The four field names this stack writes, as characters (spelled once). -/
def eventField : List Char := ['e', 'v', 'e', 'n', 't']
def dataField : List Char := ['d', 'a', 't', 'a']
def idField : List Char := ['i', 'd']
def retryField : List Char := ['r', 'e', 't', 'r', 'y']

/-- `name: value`, without its line terminator. -/
def fieldLine (name value : List Char) : List Char := name ++ ':' :: ' ' :: value

/-- The field lines of an event, without line terminators, in the order
written: `event`, then `id`, then one `data` line per piece. -/
def Event.fieldLines (e : Event) : List (List Char) :=
  (match e.name with | some n => [fieldLine eventField n.chars] | none => [])
  ++ (match e.id with | some i => [fieldLine idField i.chars] | none => [])
  ++ (dataLines e.data).map (fieldLine dataField)

/-- Terminate each line with LF. -/
def terminate (ls : List (List Char)) : List Char := ls.flatMap (· ++ ['\n'])

/-- **The encoder.** An event's field lines, then the blank line that
dispatches it. -/
def encodeEvent (e : Event) : List Char := terminate (e.fieldLines ++ [[]])

/-- A comment line: `: text`. Ignored by every client; used as a heartbeat,
because bytes on an idle connection are what keep a proxy (and Lean's
`Std.Http` server, whose idle timeout is 10 s) from closing it. -/
def encodeComment (c : Line) : List Char := terminate [':' :: ' ' :: c.chars]

/-- `retry: <ms>` on a line of its own. The value is ASCII digits only
(`Nat.toDigits 10`), the one form a client honours; the field dispatches
nothing, so it is invisible to the events (`decode_encode`). -/
def encodeRetry (ms : Nat) : List Char := terminate [fieldLine retryField (Nat.toDigits 10 ms)]

def encodeFrame : Frame → List Char
  | .event e => encodeEvent e
  | .comment c => encodeComment c
  | .retry ms => encodeRetry ms

/-- A whole stream. -/
def encode (fs : List Frame) : List Char := fs.flatMap encodeFrame

/-- The events of a frame sequence, in order. -/
def events (fs : List Frame) : List Event :=
  fs.filterMap fun | .event e => some e | .comment _ | .retry _ => none

/-! ## The decoder (§9.2.6) -/

/-- Split a stream into its COMPLETE lines. A trailing line with no
terminator is dropped: it can only be part of an event that the end of the
stream leaves undispatched. -/
def lines (cur : List Char) : List Char → List (List Char)
  | [] => []
  | '\r' :: '\n' :: rest => cur.reverse :: lines [] rest
  | '\r' :: rest => cur.reverse :: lines [] rest
  | '\n' :: rest => cur.reverse :: lines [] rest
  | c :: rest => lines (c :: cur) rest

/-- One BOM, if present, is skipped (§9.2.6). -/
def stripBom : List Char → List Char
  | '﻿' :: rest => rest
  | cs => cs

/-- A non-comment line as `(field name, value)`: the name runs to the first
colon; the value is the rest after the colon, minus one leading space. A line
with no colon is a field with an empty value. -/
def splitField (l : List Char) : List Char × List Char :=
  match l.span (· != ':') with
  | (name, []) => (name, [])
  | (name, _ :: ' ' :: v) => (name, v)
  | (name, _ :: v) => (name, v)

/-- The buffers of §9.2.6, for the event being assembled. -/
structure Buffers where
  data : List Char := []
  name : List Char := []
  id : Option (List Char) := none

/-- One field, applied. -/
def Buffers.field (b : Buffers) (name value : List Char) : Buffers :=
  if name = eventField then { b with name := value }
  else if name = dataField then { b with data := b.data ++ value ++ ['\n'] }
  else if name = idField then
    (if value.all (· != '\x00') then { b with id := some value } else b)
  else b

/-- Dispatch: nothing if no data was buffered, else the event with the data
buffer's final LF removed. -/
def Buffers.dispatch (b : Buffers) : List Wire :=
  if b.data.isEmpty then [] else [{ name := b.name, id := b.id, data := b.data.dropLast }]

/-- Interpret complete lines. -/
def interpret (b : Buffers) : List (List Char) → List Wire
  | [] => []
  | [] :: ls => b.dispatch ++ interpret {} ls
  | (':' :: _) :: ls => interpret b ls
  | l@(_ :: _) :: ls => interpret (b.field (splitField l).1 (splitField l).2) ls

/-- **The decoder.** -/
def decode (cs : List Char) : List Wire := interpret {} (lines [] (stripBom cs))

/-- The DOM's `lastEventId` for each event: the id buffer persists across
events, so an event whose block set no id carries the previous one. -/
def lastEventIds (ws : List Wire) : List (List Char) :=
  (ws.foldl (fun (acc : List (List Char) × List Char) w =>
    let cur := w.id.getD acc.2
    (acc.1 ++ [cur], cur)) ([], [])).1

/-! ## Theory: the encoder's lines -/


theorem lines_ordinary (acc rest : List Char) (c : Char) (h1 : c ≠ '\r') (h2 : c ≠ '\n') :
    lines acc (c :: rest) = lines (c :: acc) rest := by
  cases rest <;> simp [lines, h1]

theorem lines_line (acc l rest : List Char) (h : noEol l = true) :
    lines acc (l ++ '\n' :: rest) = (acc.reverse ++ l) :: lines [] rest := by
  induction l generalizing acc with
  | nil => simp [lines]
  | cons c l ih =>
    simp [noEol, isEol] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have : noEol l = true := by simp [noEol, isEol]; exact h3
    rw [List.cons_append, lines_ordinary _ _ _ h2 h1, ih _ this]; simp

theorem lines_terminate (ls : List (List Char)) (rest : List Char)
    (h : ∀ l ∈ ls, noEol l = true) : lines [] (terminate ls ++ rest) = ls ++ lines [] rest := by
  induction ls with
  | nil => simp [terminate]
  | cons l ls ih =>
    have e : terminate (l :: ls) ++ rest = l ++ '\n' :: (terminate ls ++ rest) := by
      simp [terminate]
    rw [e, lines_line _ _ _ (h l (by simp)), ih (fun x hx => h x (by simp [hx]))]
    simp

theorem pieces_ne_nil (cur s : List Char) : pieces cur s ≠ [] := by
  fun_induction pieces cur s <;> simp_all

theorem pieces_noEol (cur s : List Char) (hc : noEol cur = true) :
    ∀ l ∈ pieces cur s, noEol l = true := by
  fun_induction pieces cur s with
  | case1 cur => simpa [noEol] using hc
  | case5 cur c rest _ h1 h2 ih =>
    exact ih (by simp_all [noEol, isEol])
  | case2 cur rest ih | case3 cur rest _ ih | case4 cur rest ih =>
    intro l hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · simpa [noEol] using hc
    · exact ih rfl l hl

theorem dataLines_ne_nil (d : List Char) : dataLines d ≠ [] := pieces_ne_nil _ _

theorem dataLines_noEol (d : List Char) : ∀ l ∈ dataLines d, noEol l = true :=
  pieces_noEol [] d rfl

theorem noEol_append (a b : List Char) : noEol (a ++ b) = (noEol a && noEol b) := by
  simp [noEol, List.all_append]

theorem fieldLine_noEol (n v : List Char) (hn : noEol n = true) (hv : noEol v = true) :
    noEol (fieldLine n v) = true := by
  simp only [fieldLine, noEol_append, hn, Bool.true_and]
  simp [noEol, isEol] at hv ⊢; exact hv

theorem fieldLines_noEol (e : Event) : ∀ l ∈ e.fieldLines, noEol l = true := by
  intro l hl
  simp only [Event.fieldLines, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · cases h : e.name with
    | none => simp [h] at hl
    | some n => simp [h] at hl; subst hl; exact fieldLine_noEol _ _ rfl n.valid
  · cases h : e.id with
    | none => simp [h] at hl
    | some i =>
      simp [h] at hl; subst hl
      apply fieldLine_noEol _ _ rfl
      have := i.valid
      simp [noEol] at this ⊢
      intro x hx; exact (this x hx).1
  · simp only [List.mem_map] at hl
    obtain ⟨d, hd, rfl⟩ := hl
    exact fieldLine_noEol _ _ rfl (dataLines_noEol _ d hd)

/-- **The injection theorem.** -/
theorem encode_lines (e : Event) (rest : List Char) :
    lines [] (encodeEvent e ++ rest) = e.fieldLines ++ [] :: lines [] rest := by
  unfold encodeEvent
  rw [lines_terminate]
  · simp
  · intro l hl
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact fieldLines_noEol e l hl
    · rfl


/-! ## Theory: interpreting an encoded event -/


theorem interpret_data (b : Buffers) (d : List Char) (ls : List (List Char)) :
    interpret b (fieldLine dataField d :: ls) = interpret { b with data := b.data ++ d ++ ['\n'] } ls := rfl

theorem interpret_event (b : Buffers) (d : List Char) (ls : List (List Char)) :
    interpret b (fieldLine eventField d :: ls) = interpret { b with name := d } ls := rfl

theorem interpret_id (b : Buffers) (d : List Char) (ls : List (List Char))
    (h : d.all (· != '\x00') = true) :
    interpret b (fieldLine idField d :: ls) = interpret { b with id := some d } ls := by
  show interpret (b.field (splitField (fieldLine idField d)).1 (splitField (fieldLine idField d)).2) ls = _
  have : splitField (fieldLine idField d) = (idField, d) := rfl
  rw [this]
  simp [Buffers.field, idField, eventField, dataField, h]

theorem interpret_comment (b : Buffers) (c : List Char) (ls : List (List Char)) :
    interpret b ((':' :: c) :: ls) = interpret b ls := by
  simp [interpret]

theorem interpret_blank (b : Buffers) (ls : List (List Char)) :
    interpret b ([] :: ls) = b.dispatch ++ interpret {} ls := by simp [interpret]

theorem interpret_dataLines (b : Buffers) (ds : List (List Char)) (ls : List (List Char)) :
    interpret b (ds.map (fieldLine dataField) ++ ls) =
      interpret { b with data := b.data ++ terminate ds } ls := by
  induction ds generalizing b with
  | nil => simp [terminate]
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append]
    rw [interpret_data, ih]
    simp [terminate, List.append_assoc]

theorem terminate_eq (ds : List (List Char)) (h : ds ≠ []) :
    terminate ds = ['\n'].intercalate ds ++ ['\n'] := by
  induction ds with
  | nil => exact absurd rfl h
  | cons d ds ih =>
    cases ds with
    | nil => simp [terminate]
    | cons d' ds' =>
      have e : terminate (d :: d' :: ds') = d ++ '\n' :: terminate (d' :: ds') := by
        simp [terminate]
      rw [e, ih (by simp), List.intercalate_cons_cons]
      simp

theorem terminate_dropLast (ds : List (List Char)) (h : ds ≠ []) :
    (terminate ds).dropLast = ['\n'].intercalate ds := by
  rw [terminate_eq ds h, List.dropLast_concat]

theorem terminate_ne_nil (ds : List (List Char)) (h : ds ≠ []) : (terminate ds).isEmpty = false := by
  cases ds with
  | nil => exact absurd rfl h
  | cons d ds => simp [terminate]

theorem interpret_data_block (b : Buffers) (hb : b.data = []) (ds : List (List Char))
    (hd : ds ≠ []) (ls : List (List Char)) :
    interpret b (ds.map (fieldLine dataField) ++ [] :: ls) =
      { name := b.name, id := b.id, data := ['\n'].intercalate ds } :: interpret {} ls := by
  rw [interpret_dataLines, interpret_blank]
  simp only [Buffers.dispatch, hb, List.nil_append, terminate_ne_nil ds hd, terminate_dropLast ds hd]
  rfl

theorem interpret_event_block (e : Event) (ls : List (List Char)) :
    interpret {} (e.fieldLines ++ [] :: ls) = e.wire :: interpret {} ls := by
  have hd : dataLines e.data ≠ [] := pieces_ne_nil _ _
  have hid : ∀ i : EventId, i.chars.all (· != '\x00') = true := fun i => by
    have := i.valid
    simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢
    exact fun x hx => (this x hx).2
  cases hn : e.name <;> cases hi : e.id <;>
    simp only [Event.fieldLines, hn, hi, List.nil_append, List.cons_append]
  · rw [interpret_data_block {} rfl _ hd]; simp [Event.wire, hn, hi, normalize]
  · rw [interpret_id _ _ _ (hid _), interpret_data_block _ rfl _ hd]; simp [Event.wire, hn, hi, normalize]
  · rw [interpret_event, interpret_data_block _ rfl _ hd]; simp [Event.wire, hn, hi, normalize]
  · rw [interpret_event, interpret_id _ _ _ (hid _), interpret_data_block _ rfl _ hd]
    simp [Event.wire, hn, hi, normalize]

/-! ## Theory: the round trip -/

/-- The lines a frame is written as, without terminators. -/
def Frame.lines : Frame → List (List Char)
  | .event e => e.fieldLines ++ [[]]
  | .comment c => [':' :: ' ' :: c.chars]
  | .retry ms => [fieldLine retryField (Nat.toDigits 10 ms)]

theorem encodeFrame_eq (f : Frame) : encodeFrame f = terminate f.lines := by
  cases f <;> rfl

theorem terminate_append (a b : List (List Char)) : terminate (a ++ b) = terminate a ++ terminate b := by
  simp [terminate]

theorem encode_eq (fs : List Frame) : encode fs = terminate (fs.flatMap Frame.lines) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [encode, List.flatMap_cons] at ih ⊢
    rw [ih, encodeFrame_eq, terminate_append]

theorem frame_lines_noEol (f : Frame) : ∀ l ∈ f.lines, noEol l = true := by
  cases f with
  | event e =>
    intro l hl
    simp only [Frame.lines, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact fieldLines_noEol e l hl
    · rfl
  | comment c =>
    intro l hl
    simp only [Frame.lines, List.mem_singleton] at hl
    subst hl
    have := c.valid
    simp [noEol, isEol] at this ⊢; exact this
  | retry ms =>
    intro l hl
    simp only [Frame.lines, List.mem_singleton] at hl
    subst hl
    refine fieldLine_noEol _ _ (by decide) ?_
    simp only [noEol, List.all_eq_true]
    intro c hc
    have hd := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
    by_cases h1 : c = '\n'
    · subst h1; exact absurd hd (by decide)
    by_cases h2 : c = '\r'
    · subst h2; exact absurd hd (by decide)
    simp [isEol, h1, h2]

/-- A `retry` line changes no buffer: the decoder ignores the field. -/
theorem interpret_retry (ms : Nat) (ls : List (List Char)) :
    interpret {} (fieldLine retryField (Nat.toDigits 10 ms) :: ls) = interpret {} ls := by
  show interpret (({} : Buffers).field (splitField (fieldLine retryField (Nat.toDigits 10 ms))).1
    (splitField (fieldLine retryField (Nat.toDigits 10 ms))).2) ls = _
  have : splitField (fieldLine retryField (Nat.toDigits 10 ms)) = (retryField, Nat.toDigits 10 ms) := rfl
  rw [this]
  simp [Buffers.field, retryField, idField, eventField, dataField]

theorem interpret_frames (fs : List Frame) (ls : List (List Char)) :
    interpret {} (fs.flatMap Frame.lines ++ ls) = (events fs).map Event.wire ++ interpret {} ls := by
  induction fs with
  | nil => simp [events]
  | cons f fs ih =>
    cases f with
    | event e =>
      have : (Frame.event e :: fs).flatMap Frame.lines ++ ls
          = e.fieldLines ++ [] :: (fs.flatMap Frame.lines ++ ls) := by
        simp [Frame.lines]
      rw [this, interpret_event_block, ih]
      simp [events]
    | comment c =>
      have : (Frame.comment c :: fs).flatMap Frame.lines ++ ls
          = (':' :: ' ' :: c.chars) :: (fs.flatMap Frame.lines ++ ls) := by
        simp [Frame.lines]
      rw [this, interpret_comment, ih]
      simp [events]
    | retry ms =>
      have : (Frame.retry ms :: fs).flatMap Frame.lines ++ ls
          = fieldLine retryField (Nat.toDigits 10 ms) :: (fs.flatMap Frame.lines ++ ls) := by
        simp [Frame.lines]
      rw [this, interpret_retry, ih]
      simp [events]

/-- No frame starts with a byte-order mark, so the decoder's BOM skip never
eats the first character of an encoded stream. -/
theorem encodeFrame_head (f : Frame) : (encodeFrame f).head? ≠ some '\uFEFF' := by
  rw [encodeFrame_eq]
  cases f with
  | comment c => simp [Frame.lines, terminate]
  | retry ms => simp [Frame.lines, terminate, fieldLine, retryField]
  | event e =>
    obtain ⟨d, ds, hds⟩ : ∃ d ds, dataLines e.data = d :: ds := by
      cases h : dataLines e.data with
      | nil => exact absurd h (pieces_ne_nil _ _)
      | cons d ds => exact ⟨d, ds, rfl⟩
    cases hn : e.name <;> cases hi : e.id <;>
      simp [Frame.lines, Event.fieldLines, hn, hi, hds, terminate, fieldLine, eventField, idField,
        dataField]

theorem stripBom_encode (fs : List Frame) : stripBom (encode fs) = encode fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    have h := encodeFrame_head f
    simp only [encode, List.flatMap_cons]
    cases hf : encodeFrame f with
    | nil =>
      exact absurd hf (by rw [encodeFrame_eq]; cases f <;> simp [Frame.lines, terminate])
    | cons c cs =>
      rw [hf] at h
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
      simp [stripBom, h]

/-- **The round trip.** Decoding an encoded stream returns exactly its events
— comments and `retry` lines vanish, nothing is added, every field is what was written (data
with its line breaks normalised to LF, `Event.wire`). -/
theorem decode_encode (fs : List Frame) : decode (encode fs) = (events fs).map Event.wire := by
  unfold decode
  rw [stripBom_encode, encode_eq]
  have := lines_terminate (fs.flatMap Frame.lines) []
    (fun l hl => by
      obtain ⟨f, _, hl⟩ := List.mem_flatMap.mp hl
      exact frame_lines_noEol f l hl)
  rw [List.append_nil] at this
  rw [this, show lines [] ([] : List Char) = [] from rfl, List.append_nil]
  have := interpret_frames fs []
  rw [List.append_nil] at this
  rw [this]; simp [interpret]

/-- Data with no CR comes back exactly: the only change the wire makes to a
payload is CR LF and CR becoming LF. -/
theorem pieces_noCr (cur d : List Char) (h : '\r' ∉ d) :
    ['\n'].intercalate (pieces cur d) = cur.reverse ++ d := by
  fun_induction pieces cur d with
  | case1 cur => simp
  | case2 cur rest _ => simp at h
  | case3 cur rest _ _ => simp at h
  | case4 cur rest ih =>
    rw [List.intercalate_cons_of_ne_nil (pieces_ne_nil _ _), ih (by simpa using h)]
    simp
  | case5 cur c rest _ _ _ ih =>
    rw [ih (by simp at h; exact h.2)]
    simp

theorem normalize_of_noCr (d : List Char) (h : '\r' ∉ d) : normalize d = d := by
  have := pieces_noCr [] d h
  simpa [normalize, dataLines] using this

/-- Round trip over events alone (no comments). -/
theorem decode_encodeEvents (es : List Event) :
    decode (es.flatMap encodeEvent) = es.map Event.wire := by
  have he : events (es.map Frame.event) = es := by
    induction es with
    | nil => rfl
    | cons e es ih => exact congrArg (e :: ·) ih
  have h := decode_encode (es.map Frame.event)
  have hf : encode (es.map Frame.event) = es.flatMap encodeEvent := by
    simp [encode, List.flatMap_map, encodeFrame]
  rw [hf, he] at h
  exact h

/-! ## The property has teeth

`Formality.Spec` over **encoders**: an encoder is faithful when decoding what
it wrote returns exactly the events it was given. The counter is the encoder
everyone writes first — the `event` and `id` lines done properly, and the
payload interpolated into one `data:` line. It is refuted by a payload that
forges a second event with a name of the attacker's choosing. -/

/-- An encoder is faithful: every sequence of events survives the wire. -/
def Faithful (enc : Event → List Char) : Prop :=
  ∀ es : List Event, decode (es.flatMap enc) = es.map Event.wire

/-- The naive encoder: `data: ` + payload + a blank line. -/
def naiveEncode (e : Event) : List Char :=
  (match e.name with | some n => fieldLine eventField n.chars ++ ['\n'] | none => [])
  ++ (match e.id with | some i => fieldLine idField i.chars ++ ['\n'] | none => [])
  ++ fieldLine dataField e.data ++ ['\n', '\n']

/-- The forging payload: a blank line ends the real event, and the rest is a
second event the attacker names. -/
def forgingPayload : List Char := "x\n\nevent: admin\ndata: forged".toList

/-- **What the naive encoder does with it**: two events, the second named
`admin`. Kernel-evaluated. -/
theorem naive_forges :
    decode (naiveEncode { data := forgingPayload }) =
      [ { name := [], id := none, data := ['x'] },
        { name := "admin".toList, id := none, data := "forged".toList } ] := by
  decide

/-- **And the real one does not**: one event, carrying the payload. -/
theorem encode_does_not_forge :
    decode (encodeEvent { data := forgingPayload }) =
      [ { name := [], id := none, data := forgingPayload } ] := by
  decide

def encoderSpec : Formality.Spec (Event → List Char) where
  prop := Faithful
  impl := encodeEvent
  satisfies := decode_encodeEvents
  counter := naiveEncode
  rejects := fun h => by
    have := h [{ data := forgingPayload }]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil] at this
    rw [naive_forges] at this
    exact absurd this (by decide)

/-! ## The decoder on streams the encoder never writes

`decode_encode` constrains the decoder only on OUR encoder's output: a lone CR,
a BOM, an `id` with NUL and an event with no `data` are things other servers
send. The mutation table (tool/mutations.sh, D1, D2, D4, D5) found that each
of these decoder rules could be broken with every theorem above still
standing; each is now a kernel-evaluated vector of §9.2.6. -/

/-- A lone CR ends a line (§9.2.5). -/
theorem decode_lone_cr :
    decode "data: a\rdata: b\n\n".toList = [{ name := [], id := none, data := "a\nb".toList }] := by
  decide

/-- One leading BOM is skipped (§9.2.6): the first field keeps its name. -/
theorem decode_bom :
    decode ('\uFEFF' :: "data: x\n\n".toList) = [{ name := [], id := none, data := ['x'] }] := by
  decide

/-- An `id` containing U+0000 is ignored (§9.2.6). -/
theorem decode_nul_id :
    decode "id: a\x00b\ndata: x\n\n".toList = [{ name := [], id := none, data := ['x'] }] := by
  decide

/-- An event with no `data` dispatches nothing (§9.2.6): a comment, a `retry` or
a name alone cannot forge one. -/
theorem decode_no_data_no_event :
    decode "event: x\n\n: hb\n\nretry: 5\n\n".toList = [] := by
  decide

/-! ## String facade -/

def encodeString (fs : List Frame) : String := String.ofList (encode fs)
def decodeString (s : String) : List Wire := decode s.toList

end Whatwg.EventStream
