-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Adapter
public import ApiCompat.Wire

public section
@[expose] section

/-
  ApiCompat.Report — a change to one request or response, in words: where an
  old client breaks, and what changed compatibly.

  Every BREAKING finding about a shape is a `Problem` from `problems` — the
  checker whose empty result is proved sound — put into words for its
  direction. So "the gate passed this change" and "the theorem covers this
  change" are the same fact; there is no second judgement here that could pass
  what the checker refuses. Through an adapter, every finding is a `Problem` of
  the same checker run on the adapted shape, a silent `Loss`, or a note listing
  what a certified adapter declares it loses.

  Non-breaking notes (additive changes) come from a separate, unverified walker
  (`shapeNotes`). They inform a reviewer; they decide nothing.

  A framework's gate compares its own places — its endpoints, their methods,
  kinds, body formats and reads — and hands each request and response here.
  Until 2026-11-19 this was the first half of that comparison; the words are
  unchanged.
-/

open Rfc8259 (JsonValue)

open Rfc8259 (jsonText)

namespace ApiCompat

def Direction.root : Direction → String
  | .request => "request"
  | .response => "response"

inductive Severity where
  /-- An old client may fail. The gate refuses. -/
  | breaking
  /-- A compatible change worth a reviewer's eye. The gate passes. -/
  | note
  deriving DecidableEq, Repr

/-- One line of the gate's report. -/
structure Finding where
  endpoint : String
  path : String
  severity : Severity
  message : String
  deriving Repr

/-- `POST /api/review → response.unlocked[].term: removed (breaks old clients)` -/
def Finding.render (f : Finding) : String :=
  s!"{f.endpoint} → {f.path}: {f.message}"

def showRange : Option Int × Option Int → String
  | (lo, hi) =>
    let l := match lo with | some l => toString l | none => "-∞"
    let h := match hi with | some h => toString h | none => "∞"
    s!"[{l}, {h}]"

/-- A breach, in words, for the direction it was found in. In a request the
source is the OLD shape and the target the NEW; in a response the reverse. -/
def Breach.describe : Direction → Breach → String
  | .request, .kind src tgt => s!"type changed from {src} to {tgt} (old clients still send {src}; breaks old clients)"
  | .response, .kind src tgt => s!"type changed from {tgt} to {src} (old clients expect {tgt}; breaks old clients)"
  | .request, .enumCases cs => s!"enum case(s) {cs} removed (old clients may still send them; breaks old clients)"
  | .response, .enumCases cs => s!"new enum case(s) {cs} (old clients refuse them; breaks old clients)"
  | .request, .enumOpened => "became an enumeration (old clients send any string; breaks old clients)"
  | .response, .enumOpened => "no longer an enumeration (old clients refuse unlisted strings; breaks old clients)"
  | .request, .range src tgt => s!"integer range narrowed from {showRange src} to {showRange tgt} (old clients may send values outside it; breaks old clients)"
  | .response, .range src tgt => s!"integer range widened from {showRange tgt} to {showRange src} (old clients refuse values outside it; breaks old clients)"
  | .request, .missing => "newly required (old clients do not send it; breaks old clients)"
  | .response, .missing => "removed or made optional (old clients require it; breaks old clients)"
  | .request, .unknown => "removed (old clients may still send it, and the server refuses unknown fields; breaks old clients)"
  | .response, .unknown => "added inside a constructor tag (old clients refuse unknown keys there; breaks old clients)"
  | .request, .openSource => "no longer accepts unmodelled fields (old clients may send them; breaks old clients)"
  | .response, .openSource => "may now carry unmodelled fields where old clients refuse them (breaks old clients)"
  | .request, .undeclaredOpen => "declared now, but old clients could send anything under it (unverifiable; refused)"
  | .response, .undeclaredOpen => "expected by old clients, but the new shape does not declare it (unverifiable; refused)"
  | .request, .noAlternative => "no alternative of the new shape accepts what old clients send (breaks old clients)"
  | .response, .noAlternative => "a form old clients accept no alternative of (breaks old clients)"
  | _, .depth => "too deep to check (refused rather than guessed)"

def renderPath (root : String) (segs : List Seg) : String :=
  root ++ String.join (segs.map Seg.render)

/-- The verified half: every way the change can refuse an old client. A
request is read by `requestReader` (`Endpoint.requestReader`: the server, or
for a query the decoder alone); a response by a client. -/
def shapeBreaks (dir : Direction) (old new : Shape) (requestReader : Reader := .server) :
    List Problem :=
  match dir with
  | .request => problemsFor requestReader old new
  | .response => problemsFor .client new old

/-! ## Notes: what changed compatibly (unverified, informational) -/

/-- Field-level additions and removals, and enum changes, for a reviewer. -/
def shapeNotes (dir : Direction) : Nat → List Seg → Shape → Shape → List (List Seg × String)
  | 0, _, _, _ => []
  | n + 1, at_, o, nw =>
    match o, nw with
    | .obj fo _, .obj fn _ =>
        let added := fn.toList.filterMap fun (k, r, _) =>
          if fo.declares k then none
          else some (at_ ++ [.field k], match dir, r with
            | .request, _ => "added optional field (old clients do not send it; fine)"
            | .response, _ => "added field (old clients ignore it)")
        let removed := fo.toList.filterMap fun (k, _, _) =>
          if fn.declares k then none
          else some (at_ ++ [.field k], match dir with
            | .request => "field removed (old clients' value is accepted and ignored)"
            | .response => "no longer sent: old clients read it as absent — information loss, not an error")
        let common := fo.toList.flatMap fun (k, ro, so) =>
          match fn.find? k with
          | none => []
          | some (rn, sn) =>
            (if ro != rn then
              [(at_ ++ [.field k], if rn then "became required" else "became optional")]
             else []) ++ shapeNotes dir n (at_ ++ [.field k]) so sn
        added ++ removed ++ common
    | .arr a, .arr b => shapeNotes dir n (at_ ++ [.item]) a b
    | .str (some a), .str (some b) =>
        let plus := b.filter (!a.contains ·)
        let minus := a.filter (!b.contains ·)
        (if plus.isEmpty then [] else [(at_, s!"enum case(s) added: {plus}")]) ++
        (if minus.isEmpty then [] else [(at_, s!"enum case(s) removed: {minus}")])
    | a, b =>
        if jsonText a.toJson == jsonText b.toJson then []
        else [(at_, s!"changed compatibly ({a.head} → {b.head})")]

/-! ## Comparing a request or response -/

def breaking (ep path msg : String) : Finding := ⟨ep, path, .breaking, msg⟩
def note (ep path msg : String) : Finding := ⟨ep, path, .note, msg⟩

def Finding.isBreaking (f : Finding) : Bool := f.severity == .breaking

/-- A request or response, compared, its findings' paths rooted at `root`. -/
def compareWireAt (dir : Direction) (root ep : String) (old new : Wire)
    (requestReader : Reader := .server) : List Finding :=
  match old, new with
  | .shape o, .shape n =>
      let ps := shapeBreaks dir o n requestReader
      if ps.isEmpty then
        (shapeNotes dir (o.size + n.size + 1) [] o n).map fun (p, m) => note ep (renderPath root p) m
      else
        ps.map fun p => breaking ep (renderPath root p.path) (p.breach.describe dir)
  | .unmodelled _ po, .unmodelled why pn =>
      if jsonText po == jsonText pn then []
      else [breaking ep root s!"changed, and is outside the model ({why}); compatibility cannot be checked, so the change is refused"]
  | .shape _, .unmodelled why _ =>
      [breaking ep root s!"is now outside the model ({why}); compatibility cannot be checked, so the change is refused"]
  | .unmodelled _ _, .shape _ =>
      [breaking ep root "was outside the model and is now inside it; the old shape is unknown, so the change is refused"]

/-- A request or response, compared. -/
def compareWire (dir : Direction) (ep : String) (old new : Wire)
    (requestReader : Reader := .server) : List Finding :=
  compareWireAt dir dir.root ep old new requestReader

/-- **`compareWire` is this at its own root**: the entry point every caller
used before the two were split is the same judgement, worded under `request` /
`response`. -/
theorem compareWire_eq_compareWireAt (dir : Direction) (ep : String) (old new : Wire)
    (requestReader : Reader := .server) :
    compareWire dir ep old new requestReader = compareWireAt dir dir.root ep old new requestReader :=
  rfl

/-! ## Comparing through an adapter

A breaking change may still serve the clients of an old release, through an
adapter (`ApiCompat.Adapter`). The comparison is then made on the ADAPTED
shape, by `Certified.check` — so every finding is either a `Problem` of the
proved-sound checker run on `up.shapeOf old` (or `down.shapeOf new`), a silent
`Loss`, or, when the adapter is certified, a note listing what it declares it
loses. There is no second judgement here either. -/


/-- A loss, in words, at its path in the value the adapter reads. -/
def Loss.describe (root : String) (l : Loss) : String :=
  let at_ := renderPath root l.path
  let groups (gs : List (List String)) := ", ".intercalate (gs.map fun g => " = ".intercalate g)
  match l.kind with
  | .dropped why => s!"{at_}: dropped by the adapter ({why})"
  | .invented why => s!"{at_}: invented by the adapter ({why})"
  | .merged gs why => s!"{at_}: cases merged by the adapter: {groups gs} ({why})"
  | .silentDrop => s!"{at_}: neither carried by the adapter nor declared dropped (a silent loss; carry it, or list it in `dropped` with a reason)"
  | .silentMerge gs => s!"{at_}: the adapter merges cases {groups gs} without a reason (a silent loss)"
  | .blankReason => s!"{at_}: the adapter gives a blank reason"
  | .dangling k => s!"{at_}: the adapter reads `{k}`, which the shape it reads does not declare"
  | .danglingDrop k => s!"{at_}: the adapter drops `{k}`, which the shape it reads does not declare, or which it also carries"
  | .opaque => s!"{at_}: the adapter rewrites a value whose shape the model cannot see (`@[open_world]` or `Json`); it would discard what it cannot see"

/-- The note a certified adapter leaves on the endpoint it serves. -/
def servedThroughAdapter : String := "served to these clients through an adapter"

/-- A request or response, compared THROUGH an adapter. `a` reads the OLD
request, or the NEW response. -/
def compareWireVia (dir : Direction) (ep : String) (reader : Reader) (a : Adapt)
    (old new : Wire) : List Finding :=
  match a with
  | .keep => compareWire dir ep old new reader
  | _ =>
  match old, new with
  | .shape o, .shape n =>
    let (src, tgt) := match dir with | .request => (o, n) | .response => (n, o)
    match Certified.check reader src tgt a with
    | .ok c =>
        note ep dir.root servedThroughAdapter ::
        (c.adapt.losses src).map fun l => note ep dir.root (l.describe dir.root)
    | .error .malformed =>
        [breaking ep dir.root "the adapter names one target field twice"]
    | .error (.refused ps ls) =>
        (ps.map fun p => breaking ep (renderPath dir.root p.path)
          s!"through the adapter: {p.breach.describe dir}") ++
        ls.map fun l => breaking ep dir.root (l.describe dir.root)
  | _, _ =>
    [breaking ep dir.root "an adapter cannot rewrite a schema outside the model; the change is refused"]

end ApiCompat
