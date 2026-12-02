-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import Ndugueo.EventsThen
public import ApiCompat.Wire

public section
@[expose] section

/-
  Ndugueo.Api.Surface — an application's API surface, as one canonical value.

  What each endpoint's request and response ARE — a `Wire` of the
  API-compatibility model, and the model itself — is formality-api-compat's
  (`ApiCompat`), which knows nothing of routes. What is Ndugueo's, and here, is
  the surface OF A ROUTE TABLE: which `(method, path)`s the dispatcher serves,
  with the kind, body format and reads each route declares, and the theorems
  that it is exactly the dispatcher's view (split out of this module on
  2026-11-19).

  The surface is everything a client depends on that the server can change:
  for each `(method, path)` the dispatcher serves, the response kind, the body
  format, the headers and cookies the route reads, the request shape, the
  response shape — and, for a route whose answer may be preceded by events,
  the events' shape (`Endpoint.events`, `ApiType.eventsThen?`). It is computed
  from the SAME route list the server dispatches from and the OpenAPI document
  is generated from, so it cannot describe a route the server does not serve —
  and that is a theorem here, not a convention:

  * `mem_ofRoutes_iff` — an endpoint is in the surface **iff** the table's
    lookup at its written method and path (`findRouteExact`) answers with the
    route it came from — which is the dispatcher's answer for every normal
    path (`findRoute_eq_exact`; the dispatcher normalises, rfc9110-4.2.3).
    A shadowed duplicate route — one the dispatcher never reaches — is not in
    the surface.
  * `ofRoutes_eq_of_dispatch_eq` — two route lists that dispatch alike have
    the SAME surface. In particular, reordering routes does not change the
    surface unless it changes which route answers a request — and when it does
    (two routes on one method and path, first wins), the surface changes with
    it, because the served API did.

  What is deliberately NOT in it: summaries and descriptions (documentation,
  not contract — a reworded summary must not invalidate every client), and the
  OpenAPI document's own formatting. See `Ndugueo.Api`'s module documentation for what is
  missing and why: the error channel and query parameters have no schema to
  record.

  ## Identity

  `Surface.canonical` is the one rendering; its compact bytes
  (`canonicalBytes`) are what a client's build embeds the SHA-256 of. Ndugueo
  does not compute the digest itself: SHA-256 is `formality-crypto`'s, which is
  OpenSSL behind FFI, and the API core deliberately links no C (see
  `Ndugueo.lean`). The caller passes the digest function; `Ndugueo.Api.Gate`
  is the one place that does.
-/

open ApiCompat

namespace Ndugueo.Api

/-! ## The parts of an endpoint -/


/-- Where a read lives, for the surface. Cookies and headers reuse the OpenAPI
`in` vocabulary (`ParamLocation.name`, the one spelling of those words). -/
inductive ReadPlace where
  | cookie
  | credentialCookie
  | cookieFamily
  | header
  | authorization
  deriving DecidableEq, Repr

def ReadPlace.name : ReadPlace → String
  | .cookie => ParamLocation.cookie.name
  | .header => ParamLocation.header.name
  | .credentialCookie => "credential-" ++ ParamLocation.cookie.name
  | .cookieFamily => "prefixed-" ++ ParamLocation.cookie.name
  | .authorization => "authorization"

def ReadPlace.ofName? (n : String) : Option ReadPlace :=
  [ReadPlace.cookie, .credentialCookie, .cookieFamily, .header, .authorization].find? (·.name == n)

/-- One header or cookie a route reads, as a client must know it. -/
structure ReadDecl where
  place : ReadPlace
  /-- The names (cookie names, header name, authorization schemes), sorted. -/
  names : List String
  required : Bool
  deriving DecidableEq, Repr

private def sortStrings (xs : List String) : List String :=
  xs.mergeSort (fun a b => decide (a ≤ b))

@[no_expose] def ReadDecl.ofRead : Read → ReadDecl
  | .cookie n need _ => ⟨.cookie, [n.value], need.isRequired⟩
  | .credentialCookie ns need _ _ _ => ⟨.credentialCookie, sortStrings (ns.map (·.value)), need.isRequired⟩
  | .cookieFamily p _ => ⟨.cookieFamily, [p.value], false⟩
  | .header n _ need _ _ => ⟨.header, [n.value], need.isRequired⟩
  | .authorization ss need _ => ⟨.authorization, sortStrings (ss.map (·.name)), need.isRequired⟩

def ReadDecl.label (d : ReadDecl) : String := s!"{d.place.name} {", ".intercalate d.names}"

def _root_.Ndugueo.Kind.name : Kind → String
  | .page => "page"
  | .api => "api"
  | .eventStream => "eventStream"

def _root_.Ndugueo.BodyFormat.name : BodyFormat → String
  | .json => "json"
  | .form => "form"
  | .raw => "raw"

/-- **The events a response may be preceded by, as a surface RECORD knows
them.** Three states, not two, because a record written before
has no `events` member at all — and that absence cannot be read as "no
events": the route may have streamed events all along, which the format could
not hold. Reading it as `none` would make every such release break on the day
the member is added (a false alarm, and the only way past it would be
`update --break`, which RETIRES the release); reading it as `unrecorded` says
what is true, and `compareEvents` says so in the report. -/
inductive Events where
  /-- The record does not say: written before the member existed. -/
  | unrecorded
  /-- Recorded: the answer is sent alone. -/
  | none
  /-- Recorded: one event of this shape may precede the answer. -/
  | some (wire : Wire)

/-- One `(method, path)` the dispatcher serves. -/
structure Endpoint where
  method : Method
  path : String
  kind : Kind
  body : BodyFormat
  reads : List ReadDecl
  request : Wire
  /-- `none` for a page: its response is a document a browser renders, not a
  value a program decodes, so it has no response contract to keep. -/
  response : Option Wire
  /-- **One event the response may be preceded by**, for a route that streams
  events before it answers (`EventsThen Ev A`, registered with
  `Route.answering` / `anyEventsRoute`): the schema of one event, which a
  client reading the `text/event-stream` alternative decodes (`response` is
  then the answer's). `none` when the answer is sent alone — every ordinary
  route, and a page. A pure stream's events are its `response` (its kind is
  `eventStream`), so they are not repeated here.

  Until 2026-11-22 this was not recorded, so the surface saw
  only an events route's ANSWER: a change to the events a route streams was
  invisible to the gate, and a client would meet it at runtime. -/
  events : Events

/-- The dispatcher's key: path, then method. -/
def Endpoint.key (e : Endpoint) : String × String := (e.path, e.method.name)

def Endpoint.label (e : Endpoint) : String := s!"{e.method.httpName} {e.path}"

/-- The endpoint a route presents. -/
def Endpoint.ofRoute {Env : Type} (r : AnyRoute Env) : Endpoint :=
  { method := r.method
    path := r.path
    kind := r.kind
    body := r.bodyFormat
    reads := (r.reads.map ReadDecl.ofRead).mergeSort
      (fun a b => decide (a.place.name < b.place.name) || (a.place == b.place && decide (a.names.toString ≤ b.names.toString)))
    request := Wire.ofSchema r.requestSchema
    response := match r.kind with
      | .page => none
      -- A stream's contract is its event: the schema of `EventStream Ev` is
      -- `Ev`'s, so changing the event type is a change this gate sees.
      | .api | .eventStream => some (Wire.ofSchema r.responseSchema)
    -- ...and an events route's is its events beside its answer
    -- (`ApiType.eventsThen?`): the same fact the document publishes as
    -- `precededBy`, recorded so a change to what a route streams is judged.
    events := match r.eventsSchema with
      | none => .none
      | some s => .some (Wire.ofSchema s) }

/-- **An events route's endpoint carries the event type's shape, beside its
answer's**: `response` is `A`'s wire and `events` is `Ev`'s — the two facts
`anyEventsRoute_documented` publishes as the two media types of the OpenAPI
response.

The regression this pins: until 2026-11-22 `Endpoint.ofRoute`
recorded only the answer, so an events route and the same route without the
capability presented one surface, and changing what a route streams was a
change the gate could not see. Record only the answer again — or record the
answer's wire under `events` — and this statement stops type-checking. -/
theorem ofRoute_eventsThen {Env Deps In Ev A Err : Type}
    [ApiType In] [ApiType Ev] [ApiType A] [ApiErrorLike Err]
    (provide : Env → Deps) (envelopeOf : A → Envelope)
    (r : Route Deps In (EventsThen Ev A) Err) (h : r.program = none) :
    let ep := Endpoint.ofRoute (anyEventsRoute provide envelopeOf r h)
    ep.response = some (Wire.ofSchema (Json.Schema.schemaOf A)) ∧
      ep.events = .some (Wire.ofSchema (Json.Schema.schemaOf Ev)) := ⟨rfl, rfl⟩

/-! ## The surface -/

/-- Keep the first endpoint for each key — the one the dispatcher reaches. -/
def firstPerKey : List Endpoint → List Endpoint
  | [] => []
  | e :: es => e :: (firstPerKey es).filter (fun x => x.key != e.key)

section
attribute [local instance] lexOrd

/-- Sorted by key. -/
def keyLe (a b : Endpoint) : Bool := (compare a.key b.key).isLE

/-- An application's API surface: the endpoints its dispatcher serves, one per
key, sorted by key. -/
structure Surface where
  endpoints : List Endpoint

def Surface.ofEndpoints (es : List Endpoint) : Surface := ⟨(firstPerKey es).mergeSort keyLe⟩

/-- **The surface of a route table.** -/
def Surface.ofRoutes {Env : Type} (rs : List (AnyRoute Env)) : Surface :=
  Surface.ofEndpoints (rs.map Endpoint.ofRoute)

/-! ### It is the dispatcher's view -/

theorem mem_firstPerKey {x : Endpoint} :
    ∀ {es : List Endpoint}, x ∈ firstPerKey es ↔ es.find? (·.key == x.key) = some x
  | [] => by simp [firstPerKey]
  | e :: es => by
    have ih := @mem_firstPerKey x es
    simp only [firstPerKey, List.find?_cons]
    by_cases hk : e.key = x.key
    · have hb : (e.key == x.key) = true := by simp [hk]
      rw [hb]
      simp only [List.mem_cons, List.mem_filter]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        · rfl
        · simp [hk] at h
      · intro h; cases h; exact .inl rfl
    · have hb : (e.key == x.key) = false := by simp [hk]
      rw [hb, ← ih]
      simp only [List.mem_cons, List.mem_filter]
      constructor
      · rintro (rfl | ⟨hm, _⟩)
        · exact absurd rfl hk
        · exact hm
      · intro hm; exact .inr ⟨hm, by simp; exact fun h => hk h.symm⟩

theorem mem_ofEndpoints {x : Endpoint} {es : List Endpoint} :
    x ∈ (Surface.ofEndpoints es).endpoints ↔ es.find? (·.key == x.key) = some x := by
  simp only [Surface.ofEndpoints, List.mem_mergeSort]
  exact mem_firstPerKey

private theorem name_inj : ∀ {m m' : Method}, m.name = m'.name → m = m' := by
  intro m m'; cases m <;> cases m' <;> simp [Method.name]

private theorem method_beq : ∀ {m m' : Method}, (m == m') = true ↔ m = m' := by
  intro m m'; cases m <;> cases m' <;> decide

private theorem key_ofRoute {Env : Type} (r : AnyRoute Env) (m : Method) (p : String) :
    ((Endpoint.ofRoute r).key == (p, m.name)) = (r.method == m && r.path == p) := by
  rw [Bool.eq_iff_iff]
  simp only [Endpoint.key, Endpoint.ofRoute, beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true]
  constructor
  · rintro ⟨hp, hm⟩; exact ⟨method_beq.mpr (name_inj hm), hp⟩
  · rintro ⟨hm, hp⟩; exact ⟨hp, method_beq.mp hm ▸ rfl⟩

/-- **The surface is exactly what the dispatcher serves.** An endpoint with
method `m` and path `p` is in the surface iff `findRouteExact` answers `(m, p)`
with the route that presents it (the dispatcher's `findRoute`, on a normal
path: `findRoute_eq_exact`). -/
theorem mem_ofRoutes_iff {Env : Type} (rs : List (AnyRoute Env)) (e : Endpoint) :
    e ∈ (Surface.ofRoutes rs).endpoints ↔
      (findRouteExact rs e.method e.path).map Endpoint.ofRoute = some e := by
  simp only [Surface.ofRoutes, mem_ofEndpoints, List.find?_map, findRouteExact]
  have : (fun x : Endpoint => x.key == e.key) ∘ Endpoint.ofRoute =
      (fun r : AnyRoute Env => r.method == e.method && r.path == e.path) := by
    funext r; exact key_ofRoute r e.method e.path
  rw [this]

/-! ### It is determined by the dispatcher's behaviour -/

private theorem pairwise_key_ne :
    ∀ {es : List Endpoint}, (firstPerKey es).Pairwise (fun a b => a.key ≠ b.key)
  | [] => by simp [firstPerKey]
  | e :: es => by
    simp only [firstPerKey, List.pairwise_cons, List.mem_filter]
    refine ⟨fun x ⟨_, hx⟩ h => ?_, List.Pairwise.filter _ pairwise_key_ne⟩
    simp [h] at hx

private theorem keyLe_trans (a b c : Endpoint) : keyLe a b = true → keyLe b c = true → keyLe a c = true :=
  fun h₁ h₂ => Std.TransCmp.isLE_trans h₁ h₂

private theorem keyLe_total (a b : Endpoint) : (keyLe a b || keyLe b a) = true := by
  simp only [keyLe]
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := b.key) (b := a.key)]
  cases compare a.key b.key <;> rfl

private theorem eq_of_key_eq : ∀ {l : List Endpoint}, l.Pairwise (fun a b => a.key ≠ b.key) →
    ∀ {a b : Endpoint}, a ∈ l → b ∈ l → a.key = b.key → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, hk => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd hk (h.1 b hb')
    · subst hb'; exact absurd hk.symm (h.1 a ha')
    · exact eq_of_key_eq h.2 ha' hb' hk

private theorem key_eq_of_keyLe {a b : Endpoint} (h₁ : keyLe a b = true) (h₂ : keyLe b a = true) :
    a.key = b.key :=
  Std.LawfulEqCmp.eq_of_compare (Std.OrientedCmp.isLE_antisymm h₁ h₂)

/-- **Two route lists that dispatch alike have the same surface.** The
statement about ORDER: permuting a route list without changing which route
answers each request leaves the surface — and so its identity — unchanged. -/
theorem ofEndpoints_eq_of_find_eq {es₁ es₂ : List Endpoint}
    (h : ∀ k, es₁.find? (·.key == k) = es₂.find? (·.key == k)) :
    Surface.ofEndpoints es₁ = Surface.ofEndpoints es₂ := by
  have pw₁ := (List.mergeSort_perm (firstPerKey es₁) keyLe).symm.pairwise pairwise_key_ne
    (fun h e => h e.symm)
  have pw₂ := (List.mergeSort_perm (firstPerKey es₂) keyLe).symm.pairwise pairwise_key_ne
    (fun h e => h e.symm)
  have nd₁ : ((firstPerKey es₁).mergeSort keyLe).Nodup :=
    pw₁.imp fun h e => h (congrArg Endpoint.key e)
  have nd₂ : ((firstPerKey es₂).mergeSort keyLe).Nodup :=
    pw₂.imp fun h e => h (congrArg Endpoint.key e)
  have mem : ∀ x, x ∈ (Surface.ofEndpoints es₁).endpoints ↔ x ∈ (Surface.ofEndpoints es₂).endpoints :=
    fun x => by rw [mem_ofEndpoints, mem_ofEndpoints, h]
  have perm := (List.perm_ext_iff_of_nodup nd₁ nd₂).mpr mem
  have eq := List.Perm.eq_of_pairwise (le := fun a b => keyLe a b = true)
    (fun a b ha hb hab hba =>
      eq_of_key_eq pw₁ ha (perm.symm.mem_iff.mp hb) (key_eq_of_keyLe hab hba))
    (List.pairwise_mergeSort keyLe_trans keyLe_total _)
    (List.pairwise_mergeSort keyLe_trans keyLe_total _)
    perm
  simp only [Surface.ofEndpoints] at eq ⊢
  rw [eq]

/-- **The surface depends only on how the route table dispatches.** Two route
lists that answer every `(method, path)` with routes presenting the same
endpoint have the same surface — whatever their order, and whatever dead
duplicates they carry. -/
theorem ofRoutes_eq_of_dispatch_eq {Env : Type} {rs₁ rs₂ : List (AnyRoute Env)}
    (h : ∀ m p, (findRouteExact rs₁ m p).map Endpoint.ofRoute = (findRouteExact rs₂ m p).map Endpoint.ofRoute) :
    Surface.ofRoutes rs₁ = Surface.ofRoutes rs₂ := by
  apply ofEndpoints_eq_of_find_eq
  rintro ⟨p, mn⟩
  simp only [List.find?_map]
  by_cases hm : ∃ m : Method, m.name = mn
  · obtain ⟨m, rfl⟩ := hm
    have e : (fun x : Endpoint => x.key == (p, m.name)) ∘ Endpoint.ofRoute =
        fun (r : AnyRoute Env) => r.method == m && r.path == p :=
      funext fun r => key_ofRoute r m p
    rw [e]
    exact h m p
  · have none_of : ∀ (rs : List (AnyRoute Env)),
        rs.find? ((fun x : Endpoint => x.key == (p, mn)) ∘ Endpoint.ofRoute) = none := by
      intro rs
      rw [List.find?_eq_none]
      intro r _ hr
      simp only [Function.comp, Endpoint.key, Endpoint.ofRoute, beq_iff_eq, Prod.mk.injEq] at hr
      exact hm ⟨_, hr.2⟩
    rw [none_of, none_of]

end

end Ndugueo.Api
