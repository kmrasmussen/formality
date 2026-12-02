-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import Spec

public section
@[expose] section

/-!
# What is provable about streaming responses

Most of a stream's behaviour is scheduling and sockets — measured in
`test/StreamTest.lean` and `test/StreamProbe.lean`, not proved. What IS a
statement about values:

* a stream route is DOCUMENTED as a stream (`anyStreamRoute_documented`):
  derived from `EventStream`'s `ResponseKind`, so removing that instance —
  the route silently falling back to `.api` and an `application/json` entry
  for a body that is not JSON — breaks this theorem;
* a stream route's kind is `.eventStream` (`anyStreamRoute_kind`), which
  `Refusal.pick` maps to the API form — never a redirect an `EventSource`
  would follow into an HTML page. (A separate `pick .eventStream = api`
  lemma was dropped: `fl-vacuity` rightly flagged it as an unfolding lemma.)
* the heartbeat is invisible to a client: a decoder that reads the stream sees
  exactly the events (`heartbeat_invisible`), a corollary of the round trip in
  `Whatwg.EventStream`;
* the policy's heartbeat beats `Std.Http`'s idle cut — a field of
  `StreamPolicy`, so a policy that would let the server end the stream has no
  inhabitant (`StreamPolicy.recommended` is checked by `decide` where written).

What is not: that the driver releases its slot, cancels the producer, or
writes a heartbeat in time. "You cannot prove a function is called" — each is
a `finally` or a timer in `ResponseStream.drive`, and each is checked by
`streamtest` against a real socket.
-/

namespace Ndugueo

open Whatwg.EventStream
open Rfc8259 (jsonText)

theorem anyStreamRoute_kind {Env Deps In Ev Err : Type}
    [ApiType In] [ApiType Ev] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In (EventStream Ev) Err) :
    (anyStreamRoute provide r).kind = .eventStream := rfl

/-- **A stream route's success is documented as `text/event-stream`** — the
first entry of its responses; the others are its refusals
(`AnyRoute.refusalResponses`), which are not streams. -/
theorem anyStreamRoute_documented {Env Deps In Ev Err : Type}
    [ApiType In] [ApiType Ev] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In (EventStream Ev) Err) :
    ((anyStreamRoute provide r).toOperation.responses.head?.map (·.2.media)) = some .eventStream := by
  simp only [AnyRoute.toOperation, refusalResponses, List.cons_append, List.head?_cons,
    Option.map_some]
  split <;> rfl

/-- **And its event schema is `Ev`'s.** -/
theorem anyStreamRoute_schema {Env Deps In Ev Err : Type}
    [ApiType In] [ApiType Ev] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In (EventStream Ev) Err) :
    (anyStreamRoute provide r).responseSchema = Json.Schema.schemaOf Ev := rfl

/-- **The heartbeat is invisible**: whatever follows it decodes as if it were
not there. -/
theorem heartbeat_invisible (fs : List Frame) :
    decode (encode (heartbeat :: fs)) = decode (encode fs) := by
  rw [decode_encode, decode_encode]; rfl

/-- The recommended policy beats the idle cut with room: half of it. -/
theorem recommended_heartbeat_half : StreamPolicy.recommended.heartbeatMs * 2 = stdIdleCutMs := rfl

/-! ## A planned stream (`EventBatch`) and the bytes it is sent as

A live stream is run by a host that has `IO`; a batch is a VALUE, so every host
sends it — the native host frame by frame on the connection, the Worker's
`Outbound` as a chunk per frame (the Worker host). "The two hosts send the
same bytes" is therefore not a theorem about two code paths: there is one
function, `streamWrites`, and both call it. What is stated here is that what it
writes IS the document the format defines, and what a client decodes from it
is exactly the events the handler returned. -/

/-- The writes ARE the document: concatenating a planned stream's writes,
in order, gives `Whatwg.EventStream.encode` of its frames — so a client cannot
tell a host that writes frame by frame from one that writes the whole document
at once, because they are the same characters. -/
private theorem flatten_map_eq_flatMap {α β : Type} (f : α → List β) (l : List α) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem filterMap_some_comp {α β : Type} (g : α → β) (l : List α) :
    l.filterMap (fun a => some (g a)) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem streamWrites_flatten (fs : List Frame) :
    (streamWrites fs).flatten = Whatwg.EventStream.encode fs := by
  simp [streamWrites, Whatwg.EventStream.encode, flatten_map_eq_flatMap]

/-- **A client of a planned stream decodes exactly its events**, in order, each
as the format's round trip reports it (`Event.wire`: no event added, none lost,
no field altered). This is the delivery claim: whatever a host does with the
chunks, the bytes it sends are the document, and the document is the frames. -/
theorem decode_streamWrites (fs : List Frame) :
    Whatwg.EventStream.decode ((streamWrites fs).flatten)
      = (Whatwg.EventStream.events fs).map Whatwg.EventStream.Event.wire := by
  rw [streamWrites_flatten, Whatwg.EventStream.decode_encode]

/-- **A batch's document decodes to the batch's events, in order, under the
batch's name, carrying exactly their JSON.** `jsonText` writes no CR or LF
(`Rfc8259.jsonText_no_eol`), so the decoder's line-break normalisation changes
nothing: a client sees the value the program encoded, not a re-encoding of it.
-/
theorem decode_batchFrames {Ev : Type} [Json.Encode Ev] (b : EventBatch Ev) :
    Whatwg.EventStream.decode ((streamWrites b.frames).flatten) =
      b.events.map (fun ev =>
        { name := (b.eventName.map (·.chars)).getD []
          id := none
          data := (jsonText (Json.encode ev)).toList }) := by
  rw [decode_streamWrites]
  have hframes : Whatwg.EventStream.events b.frames
      = b.events.map (fun ev =>
          ({ name := b.eventName, id := none, data := (jsonText (Json.encode ev)).toList }
            : Whatwg.EventStream.Event)) := by
    unfold EventBatch.frames Whatwg.EventStream.events
    rw [List.filterMap_map]
    simpa only [Function.comp_def, eventFrame] using
      filterMap_some_comp (fun ev => ({ name := b.eventName, id := none, data := (jsonText (Json.encode ev)).toList } : Whatwg.EventStream.Event)) b.events
  rw [hframes, List.map_map]
  congr 1
  funext ev
  simp only [Function.comp, Whatwg.EventStream.Event.wire, Option.map_none]
  rw [normalize_of_noCr _ (Rfc8259.jsonText_no_eol (Json.encode ev)).2]

/-- **The chunking is the format's, and the plausible shortcut is refused.**
`impl` is `streamWrites` — one write per frame, what both hosts send;
`counter` is the shortcut someone writes under deadline: send each event's
`data` and nothing else, because the client only reads the data and the
document is "obviously" the concatenation. It is not SSE: no `data:` prefix,
no blank line, so a client decodes nothing (or one merged event) while the
response says `text/event-stream` — the exact defect
`Whatwg.EventStream.encode_lines` exists to make unrepresentable, on the
delivery side. `rejects` is by kernel evaluation on two events. -/
def streamWritesSpec : Formality.Spec (List Whatwg.EventStream.Frame → List (List Char)) where
  prop := fun c => ∀ fs, (c fs).flatten = Whatwg.EventStream.encode fs
  impl := streamWrites
  satisfies := streamWrites_flatten
  counter := fun fs => fs.filterMap fun
    | .event e => some e.data
    | .comment _ | .retry _ => none
  rejects := by
    intro h
    have := h [.event ⟨none, none, ['a']⟩, .event ⟨none, none, ['b']⟩]
    exact absurd this (by decide)

end Ndugueo
