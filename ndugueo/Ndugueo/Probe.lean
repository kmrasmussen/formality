-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
public import Rfc8259

public section
@[expose] section

/-!
# `Ndugueo.Probe` — what an app answers a plain `GET`, decided without serving it

A deploy's health check asks a running deployment for a path and compares the
answer with what the app is DECLARED to answer there. Hand-listed expectations
("`/` is 200 and contains
`<title>`") drift from the app the moment a page is added; this module makes
the expectation a function of the app value itself:

* `expect app path` is the dispatcher's own plan (`classify`, `planFor`) for a
  `GET` of `path` carrying no field line, when that plan is a FIXED answer — a
  page's shell, a framework refusal, or the `404` an unrouted `GET` gets when
  no static file is there. Those answers read nothing of the request, so the
  status, every field line (`WireResponse.lines`: the fields, the security
  headers, `Content-Type`) and the body are known before any request is made.
* A route (`.route`) is not a fixed answer — it runs a program against an
  environment — and is `none`: a probe of a route needs the route's own
  expectation, which this module does not invent.

What a host adds after the plan is NOT in the expectation: the `Date` the
dispatcher stamps at the send (`sendDated`), and whatever the platform adds.
A probe checks that every line of the expectation is in the answer, not that
the answer has no other line.

`expect_page` says a page's expectation is its shell, and `expect_route` that
a routed path has none — the two facts a caller relies on.
-/

namespace Ndugueo.Probe

/-- **What a path is declared to answer**: the status, every field line the
plan writes, and the body's bytes. -/
structure Expect where
  path : String
  status : Nat
  lines : List (String × String)
  body : ByteArray

/-- The bytes a fixed answer's content plan sends; `none` for a live stream,
whose body is produced while it is sent. A planned stream's frames are a
value, so its document is fixed (`Whatwg.EventStream.encode` of them). -/
def bodyOf : BodyPlan → Option ByteArray
  | .bytes _ t => some t.toUTF8
  | .binary _ d => some d
  | .stream _ => none
  | .events fs => some (String.ofList (Whatwg.EventStream.encode fs)).toUTF8

/-- A `GET` of `path` with no field line and no query. -/
def getHead (path : String) : RequestHead :=
  { method? := some .get, path, fieldLines := fun _ => [], query := #[], target := path }

/-- The fixed answer `w`, as an expectation for `path`. -/
def ofWire (path : String) (w : WireResponse) : Option Expect :=
  (bodyOf w.content).map fun b => { path, status := w.status.toCode.toNat, lines := w.lines, body := b }

/-- **The app's declared answer to `GET path`**, when the dispatcher plans a
fixed one. An unrouted path is expected to be the `404`: the caller chooses
paths no static file is served at (a probe of a static file is a probe of the
file, not of the app). -/
def expect {Env : Type} (app : App Env) (path : String) : Option Expect :=
  let head := getHead path
  match planFor app head (classify app head.method? head.path) with
  | .answer w => ofWire path w
  | .static => ofWire path notFoundResponse
  | .route _ => none

/-- **The one path a parameterless pattern renders to**; `none` when it has a
parameter (its paths are the caller's: which arguments exist is the app's
data, not the pattern's). -/
def literalPath? (segs : List Pages.Seg) : Option String :=
  (segs.mapM fun (g : Pages.Seg) => match g with | .lit s => some s.val | .param .. => none).map fun xs => "/" ++ "/".intercalate xs

/-- **An expectation as JSON** (`ndugueo-probes/1`'s element): the body as
text when it is UTF-8 (a shell, a refusal), else refused — a binary fixed
answer has no probe in this format yet. -/
def Expect.toJson (e : Expect) : Option Rfc8259.JsonValue :=
  (String.fromUTF8? e.body).map fun body =>
    .obj [ ("path", .str e.path), ("served", .str "module"), ("status", .num (.ofNat e.status))
         , ("lines", .arr (e.lines.map fun (n, v) => .arr [.str n, .str v]))
         , ("body", .str body) ]

/-- A page's expectation is its shell, exactly. -/
theorem expect_page {Env : Type} (app : App Env) (path : String) (pg : Pages.PageMatch)
    (h : classify app (some .get) path = .page pg) :
    expect app path = ofWire path (shellResponse (app.pages.shell pg)) := by
  simp [expect, getHead, h, planFor, unsupportedCoding]

/-- A routed path has no fixed expectation: a route runs a program. -/
theorem expect_route {Env : Type} (app : App Env) (path : String) (r : AnyRoute Env)
    (h : classify app (some .get) path = .route r) : expect app path = none := by
  simp [expect, getHead, h, planFor, unsupportedCoding, partialPut]

end Ndugueo.Probe
