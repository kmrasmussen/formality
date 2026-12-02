-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Http.Reply
public import Ndugueo.Observable

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Http.Origin` — the Origin screen every guarded MCP route registers

Streamable HTTP, "Security Warning": "Servers MUST validate the `Origin`
header on all incoming connections … If the `Origin` header is present and
invalid, servers MUST respond with HTTP 403 Forbidden." `McpHttp`'s section
"Origin before authentication" has the rule and its order; this module has the
screen and its theorems, separate from `McpHttp` so that the program route
(`McpProgram.Route`) registers the same screen without linking the
resource-server role's native half.
-/

open Ndugueo Std.Http Mcp
open Rfc8259 (JsonValue)

namespace McpHttp

/-- A header declared by `reads` is still declared with more reads after it. -/
theorem declaresSingletonHeader_append (extra : Reads) (n : Header.Name)
    (h : reads.declaresSingletonHeader n = true) :
    (reads ++ extra).declaresSingletonHeader n = true := by
  unfold Reads.declaresSingletonHeader at *
  rw [List.any_append, h, Bool.true_or]


/-- **The answer to a refused `Origin`**: `403`, with a JSON-RPC error that has
no id (http§security-endpoint: "The HTTP response body MAY comprise a JSON-RPC
_error response_ that has no `id`") — the body `Http.admit` sends for the
same refusal. -/
def originRefused : HttpErrorResponse :=
  { status := .forbidden
  , body := encodeError none (.invalidRequest "Origin not allowed") }

/-- `originRefused`, whatever the route produces. -/
def originRefusal : Refusal := .uniform originRefused

/-- `originRefusal` is `originRefused` for a route of any kind. -/
theorem originRefusal_pick (k : Kind) : originRefusal.pick k = originRefused := by
  cases k <;> rfl

/-- **The Origin screen.** The screen every guarded MCP route registers
(`Ndugueo.Route.screen`): a request whose `Origin` the policy refuses is
refused with `originRefusal` — before Ndugueo looks at any required read, the
guard (which may verify a token or start an introspection) or the body. -/
def originScreen {rs : Reads} (policy : Http.OriginPolicy)
    (hO : rs.declaresSingletonHeader originHeader = true) :
    RequestContext rs → Option Refusal :=
  fun ctx => if policy.admits (field (ctx.header originHeader hO)) then none else some originRefusal

/-- The `Origin` of a request, as a route declaring `rs` reads it. -/
def requestOrigin (rs : Reads) (hO : rs.declaresSingletonHeader originHeader = true)
    (req : RawRequest) : Http.Field :=
  field ((req.context rs).header originHeader hO)

/-- **The screen refuses exactly the Origins the policy refuses**, read on the
request's head — which is the same `Origin` the guard and the handler see
(`RequestContext.head_header`). -/
theorem originScreen_head {rs : Reads} (policy : Http.OriginPolicy)
    (hO : rs.declaresSingletonHeader originHeader = true) (req : RawRequest)
    (h : policy.admits (requestOrigin rs hO req) = false) :
    originScreen policy hO (req.headContext rs) = some originRefusal := by
  simp only [requestOrigin] at h
  simp only [originScreen, RawRequest.headContext, RequestContext.head_header, h]
  rfl

/-- **What the Origin screen refuses with, declared**: `originRefusal`'s shape
— `403`, no challenge, no `Location`. The guarded routes declare it as their
screen's refusals (`Ndugueo.Route.screenRefusals`), so the OpenAPI document
lists the `403`. -/
def originScreenRefusals : List RefusalShape := [originRefusal.shape]

/-- **The Origin screen refuses only with `originRefusal`** — the proof
`Ndugueo.Route.screenDeclared` asks of every route that sets it. -/
theorem originScreen_declared {rs : Reads} (policy : Http.OriginPolicy)
    (hO : rs.declaresSingletonHeader originHeader = true) :
    ∀ ctx f, originScreen policy hO ctx = some f → f.shape ∈ originScreenRefusals := by
  intro ctx f h
  simp only [originScreen] at h
  split at h
  · cases h
  · cases h; exact List.mem_singleton_self _

/-- **The general form**: a guarded route (of `Reply`, or of the live
endpoint's `Answered JsonValue Reply`; any output and envelope) whose screen is
`originScreen` refuses a request with a refused `Origin` before anything else
— with `originRefused`, whatever its guard, its required reads and its body.
Stated over the route's own `prepare` (the checks Ndugueo runs before the
handler, `AnyRoute.prepare_screened`). -/
theorem prepare_originScreen {Env P In Out : Type} [ApiType In] [ApiType Out] [ResponseKind Out]
    {envelopeOf : Out → Envelope} (r : Route P In Out Empty)
    (policy : Http.OriginPolicy) (hO : r.reads.declaresSingletonHeader originHeader = true)
    (hs : r.screen = originScreen policy hO)
    (provide : Env → RequestContext r.reads → Except Refusal P) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin r.reads hO req) = false) :
    (anyRouteGuarded r provide envelopeOf).prepare env req = .error originRefused := by
  rw [AnyRoute.prepare_screened _ env req originRefusal
    (by simp only [anyRouteGuarded, AnyRoute.screen, AnyRoute.reads, hs]
        exact originScreen_head policy hO req h),
    originRefusal_pick]

/-- `Origin` is declared by every guarded route's reads. -/
theorem originDeclared (extra : Reads) : (reads ++ extra).declaresSingletonHeader originHeader = true :=
  declaresSingletonHeader_append extra originHeader (by decide)

/-! ### A refused Origin, for the counterexamples (`originFirstSpec`,
`McpProgram.programOriginFirstSpec`) -/

/-- A request carrying `Origin: o`, and no other field. -/
def withOrigin (o : String) : RawRequest :=
  { fieldLines := fun n => if n == originHeader then [o] else [] }

/-- `withOrigin o`'s Origin is `o`, as any guarded route reads it. -/
theorem requestOrigin_withOrigin (extra : Reads) (o : String) :
    requestOrigin (reads ++ extra) (originDeclared extra) (withOrigin o) = .value o := by
  simp only [requestOrigin, RawRequest.context, withOrigin]
  rw [← capture_eq_captureAt, header_capture]
  simp [Single.ofList, field]

/-- The guard's refusal of a request with no token, as the counter meets it. -/
def noTokenRefusal : Refusal :=
  .uniform (.unauthorized (challenge "Bearer" "mcp") .null)

/-- The MCP reads are optional — the endpoint refuses them itself, with the
codes the transport names — so a route reading only them has no required-read
refusal. -/
theorem missingRequired_reads (kind : Kind) (c : RequestContext (reads ++ [])) :
    c.missingRequired kind = none := by
  cases hm : c.missingRequired kind with
  | none => rfl
  | some e =>
    obtain ⟨r, hr, f, hreq, -, -⟩ := missingRequired_sound kind c e hm
    simp only [reads, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Read.plainHeader, Read.need?] at hreq

end McpHttp
