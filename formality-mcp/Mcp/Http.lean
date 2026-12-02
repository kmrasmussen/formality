-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Wire
public import Mcp.Legacy
public import Rfc4648
public import Rfc3986.Dereference
public import Url.Loopback
public import Rfc9110
public import Whatwg.EventStream
import KernelDecide
meta import KernelDecide

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

universe u

/-!
# `Mcp.Http` — the Streamable HTTP binding, as a pure function

```
handle : Server m → OriginPolicy → (now : Nat) → HttpRequest → m HttpResponse
```

The transport adds three kinds of rule to the protocol, and each is decided
here, before or after `serve`, never inside it:

* **Who may talk to us.** "Servers MUST validate the `Origin` header … If the
  `Origin` header is present and invalid, servers MUST respond with HTTP 403."
  `OriginPolicy` has no default: the operator states which origins are allowed.
* **Headers mirror the body, and must agree with it.** `MCP-Protocol-Version`,
  `Mcp-Method` and (for `tools/call`, `resources/read`, `prompts/get`)
  `Mcp-Name` are REQUIRED; a missing one, an undecodable one, or one that
  disagrees with the body is `400` + `-32020` HeaderMismatch. The reason the
  spec gives is the reason this project exists: "different components in the
  network rely on different sources of truth (e.g., a load balancer routing on
  the header value while the MCP server executes based on the body value)".
  `Mcp.Theory` states the rule as a `Formality.Spec` whose counterexample is the
  validator that checks the method and version but not `Mcp-Name`.
* **Status codes.** `-32601` ⇒ `404` ("MUST respond with 404 Not Found and …
  -32601"), `-32603` ⇒ `500`, every other error ⇒ `400` (the spec's MUST for
  `-32602` missing `_meta`, `-32020`, `-32021`, `-32022`), results ⇒ `200`,
  an accepted notification ⇒ `202` with no body.

## What is not here

* `Mcp-Param-{Name}` headers (`x-mcp-header`). This package's derived input
  schemas never carry `x-mcp-header`, so a server built with it *recognises*
  no `Mcp-Param-*` header, and the spec asks a server to reject only
  recognised ones that mismatch. When `ApiType` grows a way to mark a field as
  mirrored, the check belongs here.
* Live delivery. This module is the BUFFERED endpoint, a pure function the
  theorems are about: notifications are collected and returned ahead of the
  response. `McpHttp` delivers live (progress as it happens, a long-lived
  `subscriptions/listen`) on Ndugueo's `EventStream`, admitting through the
  same `admit` (`handleWith_admits`).
* Authorization. The bearer admission is formality-oauth's (`Oauth.ResourceServer`),
  and this buffered endpoint does not run it.
-/

open Rfc8259 (JsonValue Decimal)

namespace Mcp.Http

/-! ## Requests and responses -/

/-- One request header as the transport saw it. `invalid` covers a header sent
more than once or one that did not decode: never resolved to one of the copies,
because which copy is "right" is the question an attacker who planted the
second one wants answered in their favour (Ndugueo's `Single.repeated`). -/
inductive Field where
  | absent
  | value (s : String)
  | invalid

/-- The parts of an HTTP request the MCP endpoint reads. One field per header,
so the Ndugueo route's declared reads and this record correspond one to one —
there is no header map to look a name up in. -/
structure HttpRequest where
  origin : Field
  protocolVersion : Field
  mcpMethod : Field
  mcpName : Field
  body : String

/-- A response body. `sse` is a complete `text/event-stream`: the notifications
scoped to the request, then its response. Both hold `Mcp.Message`s: a message
that cannot be framed has no inhabitant, so neither delivery has a refusal to
answer. -/
inductive HttpBody where
  | empty
  | json (j : Message)
  | sse (events : List Message)

structure HttpResponse where
  status : Nat
  body : HttpBody
  /-- Set when the reply is an authorization refusal: the transport binding
  that knows where the protected-resource metadata is (`McpHttp`) adds the
  RFC 6750 challenge for it. -/
  refusal : Option AuthzRefusal := none

/-! ## Origins -/

/-- Which `Origin`s are allowed. Required configuration; no default.

`loopback` is the policy for a server bound to localhost: it admits exactly
`http(s)://` a loopback host, with any port — `localhost`, an IPv4 address in
`127.0.0.0/8`, or the IPv6 address `::1`, **compared as values**
(`Origin.isLoopback`). That is the DNS-rebinding defence: a page on
`evil.example` that resolves to 127.0.0.1 still sends
`Origin: http://evil.example`. -/
inductive OriginPolicy where
  | loopback
  | exact (allowed : List String)

namespace Origin

/-- A loopback host, by value (RFC 3986 §7.4: *"literals should be converted
to numeric form and filtered based on the numeric value, and not on a prefix
or suffix of the string form"*): `127.0.0.0/8`, `::1`, or the name
`localhost` (case-insensitive, RFC 6761 §6.3). Until 2026-10-30 this compared
the spellings `127.0.0.1` and `[::1]` as string prefixes; since 2026-11-07 it
is formality-parse's `Url.LoopbackHost` — the one definition formality-oauth's
`RedirectUri` also reads — rather than a copy of it. The name `localhost` is
admitted here as the browser sends it: an `Origin` of `http://localhost:…`
is a page on this machine. -/
def loopbackHost (h : Rfc3986.HostValue) : Bool := Url.LoopbackHost.isLoopback h

/-- The port of an `Origin` (RFC 6454 §6.2): absent, or one to five digits. -/
def portOk : Option String → Bool
  | none => true
  | some p => !p.isEmpty && p.length ≤ 5

/-- A serialized origin's components (RFC 6454 §6.2: scheme `://` host
[`:` port], nothing else — no userinfo, path, query or fragment), `http` or
`https`, with a loopback host. -/
def loopbackComponents (c : Rfc3986.Components) : Bool :=
  (c.scheme == some "http" || c.scheme == some "https") && c.path.isEmpty
    && c.query.isNone && c.fragment.isNone
    && match c.authority with
      | some a => a.userinfo.isNone && portOk a.port && loopbackHost a.hostValue
      | none => false

/-- `http(s)://` + a loopback host + an optional `:port`, and nothing else —
in particular no path, and no userinfo (`http://localhost@evil.example` is
the host `evil.example`). Parsed by formality-rfc3986. -/
def isLoopback (o : String) : Bool :=
  match Rfc3986.UriReference.parse? o with
  | some u => loopbackComponents u.toComponents
  | none => false

/-- **RFC 3986 §7.4: the filter reads the host only through its value.** Two
origins whose components agree but for the host's spelling, with hosts of the
same value, get the same verdict. -/
theorem loopbackComponents_hostValue {c d : Rfc3986.Components} {a b : Rfc3986.Authority}
    (hc : c.authority = some a) (hd : d.authority = some b)
    (hrest : c.scheme = d.scheme ∧ c.path = d.path ∧ c.query = d.query ∧ c.fragment = d.fragment)
    (hauth : a.userinfo = b.userinfo ∧ a.port = b.port) (hv : a.hostValue = b.hostValue) :
    loopbackComponents c = loopbackComponents d := by
  obtain ⟨h1, h2, h3, h4⟩ := hrest
  obtain ⟨h5, h6⟩ := hauth
  simp [loopbackComponents, hc, hd, h1, h2, h3, h4, h5, h6, hv]

set_option maxRecDepth 100000 in
/-- Spellings of the same address get the same verdict; a host that merely
begins with a loopback spelling does not pass. -/
theorem isLoopback_examples :
    isLoopback "http://127.0.0.1:8080" = true ∧ isLoopback "http://127.1.2.3" = true
      ∧ isLoopback "http://[::1]:3000" = true ∧ isLoopback "https://[0:0:0:0:0:0:0:1]" = true
      ∧ isLoopback "http://LOCALHOST" = true ∧ isLoopback "http://127.0.0.1.evil.example" = false
      ∧ isLoopback "http://localhost@evil.example" = false ∧ isLoopback "http://[::2]" = false
      ∧ isLoopback "http://localhost/x" = false ∧ isLoopback "http://localhost:" = false := by
  -- `kernel_decide`, not `decide +kernel`: if this ever turns false, the
  -- latter's failure diagnosis re-runs the RFC 3986 parser in `MetaM` without
  -- a memory bound (16 GB+, 2026-11-09). Hence `kernel_decide`.
  kernel_decide

end Origin

/-- Absent `Origin` is admitted: non-browser clients do not send one, and a
browser always does, so absence is not the attack. -/
def OriginPolicy.admits : OriginPolicy → Field → Bool
  | _, .absent => true
  | _, .invalid => false
  | .loopback, .value o => Origin.isLoopback o
  | .exact os, .value o => os.contains o

/-! ## Header values: plain ASCII or the Base64 sentinel -/

def sentinelOpen : List Char := "=?base64?".toList
def sentinelClose : List Char := "?=".toList

/-- A plain header value: printable ASCII, no leading or trailing space. -/
def plainOk (cs : List Char) : Bool :=
  cs.all (fun c => 0x20 ≤ c.toNat && c.toNat ≤ 0x7E) &&
  cs.head? != some ' ' && cs.getLast? != some ' '

/-- Decode `Mcp-Name` (and, later, `Mcp-Param-*`): `=?base64?…?=` is standard
Base64 (RFC 4648 §4, `formality-parse`'s strict decoder) of UTF-8; anything
else must be a plain value. `none` is "contains invalid characters" — itself a
HeaderMismatch. -/
def decodeValue (v : String) : Option String :=
  let cs := v.toList
  if cs.take sentinelOpen.length == sentinelOpen &&
     cs.drop (cs.length - sentinelClose.length) == sentinelClose &&
     cs.length ≥ sentinelOpen.length + sentinelClose.length then
    let inner := (cs.drop sentinelOpen.length).take
      (cs.length - sentinelOpen.length - sentinelClose.length)
    (Rfc4648.decode .base64 (String.ofList inner)).bind String.fromUTF8?
  else if plainOk cs then some v else none

/-- Encode a value for `Mcp-Name` (client side). Plain when it is plain ASCII
AND could not be mistaken for the sentinel; Base64 otherwise ("clients MUST
also Base64-encode any plain-ASCII value that matches the sentinel pattern").
`decodeValue (encodeValue s) = some s` is checked on the spec's table and on
hostile strings in `McpTest`; it is not proved — the obstacle is the
`String`/UTF-8 boundary (`String.toUTF8` vs a `List Char` view), which no
lemma in this tree bridges for this shape yet. -/
def encodeValue (s : String) : String :=
  let cs := s.toList
  let looksSentinel := cs.take sentinelOpen.length == sentinelOpen
  if plainOk cs && !looksSentinel then s
  else
    String.ofList sentinelOpen ++ Rfc4648.encodeString .base64 s.toUTF8 ++ String.ofList sentinelClose

/-! ## `x-mcp-header`: tool parameters mirrored into `Mcp-Param-{Name}` (client side)

A tool's `inputSchema` may mark a property `"x-mcp-header": "Region"`; a client
on Streamable HTTP then sends the argument's value as `Mcp-Param-Region`. The
spec's constraints on the annotation, each checked by `headerParams`:

* not empty, and an HTTP token (`1*tchar`, RFC 9110 §5.6.2) — which also
  excludes control characters and non-ASCII;
* case-insensitively unique within the schema;
* only on a property of primitive type `string`, `integer` or `boolean`
  (`number` is excluded, as are objects, arrays and `null`);
* only on a *statically reachable* property: reached from the root through
  `properties` alone — never through `items`, a composition keyword, or `$ref`.

"Clients … MUST reject tool definitions where any `x-mcp-header` value
violates these constraints … MUST exclude the invalid tool from the result of
`tools/list`." A schema with an annotation anywhere *else* — inside `items`,
`anyOf`, … — is therefore rejected too: `headerParams` counts every
annotation in the document and refuses unless all of them were reachable. -/

/-- One mirrored parameter: the header name and the property path. -/
structure HeaderParam where
  header : String
  path : List String
  deriving Repr, BEq

/-- Every `x-mcp-header` anywhere in a JSON document, counted. Fuel-bounded
by the document's depth bound. -/
def countAnnotations : Nat → JsonValue → Nat
  | 0, _ => 0
  | d + 1, .obj kvs => kvs.foldl (fun n (k, v) =>
      n + (if k == "x-mcp-header" then 1 else 0) + countAnnotations d v) 0
  | d + 1, .arr xs => xs.foldl (fun n v => n + countAnnotations d v) 0
  | _ + 1, _ => 0

/-- One property's own annotation, validated: `[]` when it carries none, the
mirrored parameter when it carries a valid one, the reason otherwise.
(Factored out of `reachable` on 2026-11-15 so `annotationOf_token` can be a
statement about this function alone.) -/
def annotationOf (path : List String) (k : String) (v : JsonValue) :
    Except String (List HeaderParam) :=
  match v.lookup "x-mcp-header" with
  | none => .ok []
  | some (.str h) =>
    if h.isEmpty then .error s!"x-mcp-header on '{k}' is empty"
    -- RFC 9110's own `token`, not a copy: a second spelling of
    -- `tchar` here is a second opinion about what a field name is, and the two
    -- drift apart silently.
    else if !Rfc9110.isToken h.toList then .error s!"x-mcp-header '{h}' is not an HTTP token"
    else match v.lookup "type" with
      | some (.str "string") | some (.str "integer") | some (.str "boolean") =>
        .ok [⟨h, path ++ [k]⟩]
      | _ => .error s!"x-mcp-header '{h}' is on a property that is not string, integer or boolean"
  | some _ => .error s!"x-mcp-header on '{k}' is not a string"

/-- The statically reachable annotations, validated. -/
def reachable : Nat → List String → JsonValue → Except String (List HeaderParam)
  | 0, _, _ => .ok []
  | d + 1, path, schema =>
    match schema.lookup "properties" with
    | some (.obj props) => props.foldlM (init := []) fun acc (k, v) => do
        let here ← annotationOf path k v
        let below ← reachable d (path ++ [k]) v
        pure (acc ++ here ++ below)
    | _ => .ok []

/-- Validate a tool's `inputSchema` and return its mirrored parameters. -/
def headerParams (inputSchema : JsonValue) : Except String (List HeaderParam) := do
  let ps ← reachable Rfc8259.defaultMaxDepth [] inputSchema
  let lower := ps.map (·.header.toLower)
  unless lower.Nodup do throw "x-mcp-header values are not case-insensitively unique"
  unless ps.length == countAnnotations Rfc8259.defaultMaxDepth inputSchema do
    throw "x-mcp-header on a property that is not statically reachable"
  return ps

/-! ### Every mirrored header name is an RFC 9110 token

http§schema-extension: an `x-mcp-header` value "MUST match HTTP field-name
token syntax (`1*tchar`, RFC 9110 Section 5.1)". The predicate is
formality-rfc9110's `Rfc9110.isToken` — the one the stack's HTTP/1.1 parser
reads field names with (its byte twin `Rfc9110.isTChar`; formality-rfc6265
proves the two agree on every byte) — so "a token" here and "a field name" on the wire are one
definition, not two that agree today. Until 2026-11-15 this file carried its
own copy of tchar. -/

/-- An `Except` fold preserves an invariant its step preserves. -/
theorem foldlM_except_inv {α β ε : Type} (P : β → Prop) (f : β → α → Except ε β) :
    ∀ (l : List α) (init : β), P init →
      (∀ b a b', a ∈ l → P b → f b a = .ok b' → P b') →
      ∀ r, l.foldlM f init = .ok r → P r
  | [], init, h0, _, r, h => by
    simp only [List.foldlM_nil] at h
    cases h; exact h0
  | a :: l, init, h0, hf, r, h => by
    rw [List.foldlM_cons] at h
    cases hb : f init a with
    | error e => rw [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      exact foldlM_except_inv P f l b (hf init a b (List.mem_cons_self ..) h0 hb)
        (fun b a' b' ha => hf b a' b' (List.mem_cons_of_mem _ ha)) r h

theorem annotationOf_token (path : List String) (k : String) (v : JsonValue)
    (ps : List HeaderParam) (h : annotationOf path k v = .ok ps) :
    ∀ p ∈ ps, Rfc9110.isToken p.header.toList = true := by
  unfold annotationOf at h
  split at h
  · cases h; simp
  · rename_i hs
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hTok
        split at h <;> (try cases h) <;> simp_all
  · cases h

theorem reachable_token : ∀ (d : Nat) (path : List String) (schema : JsonValue)
    (ps : List HeaderParam), reachable d path schema = .ok ps →
      ∀ p ∈ ps, Rfc9110.isToken p.header.toList = true
  | 0, _, _, ps, h => by simp only [reachable] at h; cases h; simp
  | d + 1, path, schema, ps, h => by
    simp only [reachable] at h
    split at h
    · refine foldlM_except_inv (fun b => ∀ p ∈ b, Rfc9110.isToken p.header.toList = true)
        _ _ [] (by simp) ?_ ps h
      intro acc ⟨k, v⟩ b' _ hacc hstep
      simp only [bind, Except.bind] at hstep
      cases ha : annotationOf path k v with
      | error e => rw [ha] at hstep; cases hstep
      | ok here =>
        rw [ha] at hstep
        cases hr : reachable d (path ++ [k]) v with
        | error e => rw [hr] at hstep; cases hstep
        | ok below =>
          rw [hr] at hstep
          cases hstep
          intro p hp
          simp only [List.mem_append] at hp
          rcases hp with (hp | hp) | hp
          · exact hacc p hp
          · exact annotationOf_token path k v here ha p hp
          · exact reachable_token d (path ++ [k]) v below hr p hp
    · cases h; simp

/-- **Every header a validated schema mirrors is an RFC 9110 token**, and so
is the field name built from it, `Mcp-Param-{name}`: a tool definition cannot
make the client write a header line whose name is not a field name (a CR, LF,
`:` or space in it is a header-injection primitive). -/
theorem headerParams_token (s : JsonValue) (ps : List HeaderParam)
    (h : headerParams s = .ok ps) (p : HeaderParam) (hp : p ∈ ps) :
    Rfc9110.isToken p.header.toList = true ∧
      Rfc9110.isToken ("Mcp-Param-".toList ++ p.header.toList) = true := by
  unfold headerParams at h
  cases hr : reachable Rfc8259.defaultMaxDepth [] s with
  | error e => rw [hr] at h; cases h
  | ok qs =>
    rw [hr] at h
    simp only [bind, Except.bind] at h
    have hq : qs = ps := by
      by_cases hN : (qs.map fun p => p.header.toLower).Nodup
      · by_cases hC : qs.length = countAnnotations Rfc8259.defaultMaxDepth s
        · simp only [hN, hC, ite_true, beq_self_eq_true, pure, Except.pure] at h
          injection h
        · simp [hN, hC, throw, throwThe, MonadExceptOf.throw] at h
      · simp [hN, throw, throwThe, MonadExceptOf.throw] at h
    subst hq
    have ht := reachable_token _ _ _ _ hr p hp
    refine ⟨ht, ?_⟩
    simp only [Rfc9110.isToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at ht ⊢
    refine ⟨by simp, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · have hpre : ∀ c ∈ "Mcp-Param-".toList, Rfc9110.isTokenChar c = true := by decide
      exact hpre c hc
    · exact ht.2 c hc

/-- **The largest integer a mirrored header may carry**, 2^53 − 1
(http§schema-extension: "Integer values MUST be within the safe range for
integers represented using IEEE754 double-precision floating point numbers
(−2^53+1 to 2^53−1)"). Past it a double no longer represents every integer,
so a server comparing the header and the body numerically, as
http§server-validation recommends, may read two different values as one. -/
def maxSafeInteger : Nat := 2 ^ 53 - 1

/-- Is `i` in the safe range, −(2^53 − 1) … 2^53 − 1? -/
def safeInteger (i : Int) : Bool := i.natAbs ≤ maxSafeInteger

/-- A JSON number's integer value, if it has one: `42`, and also `42.0` or
`4.2e1` (JSON Schema's `integer` is a mathematical integer, not a spelling).
`none` for a number with a fractional part. -/
def integerValue (n : Decimal) : Option Int :=
  let d : Int := 10 ^ n.exponent
  if n.mantissa % d == 0 then some (n.mantissa / d) else none

/-- What a call's argument does to its mirrored header. -/
inductive ParamHeader where
  /-- Send this header line. -/
  | send (name value : String)
  /-- No header: the argument is absent or `null` ("Client MUST omit the
  header"). -/
  | omit
  /-- The argument has a value no header can carry faithfully — an integer
  outside the safe range, a fraction, an object or array — so the call cannot
  be sent conformingly: with the header it breaks the range rule, without it
  the server "MUST reject the request" ("Client omits header but value is in
  body: Non-conforming client"). The client refuses the call instead. -/
  | unsendable (why : String)
  deriving Repr, BEq

/-- The header line for one parameter of a call. Until 2026-11-11 this mirrored
any integer, however large (the protocol's integer rule), and silently omitted a
`42.0` or an object — leaving a value in the body with no header, which the
server must reject. -/
def paramHeader (args : JsonValue) (p : HeaderParam) : ParamHeader :=
  let v := p.path.foldl (fun j k => j.bind (·.lookup k)) (some args)
  match v with
  | none | some .null => .omit
  | some (.str s) => .send s!"Mcp-Param-{p.header}" (encodeValue s)
  | some (.bool b) => .send s!"Mcp-Param-{p.header}" (if b then "true" else "false")
  | some (.num n) =>
    match integerValue n with
    | none => .unsendable s!"the argument mirrored into Mcp-Param-{p.header} is not an integer"
    | some i =>
      if safeInteger i then .send s!"Mcp-Param-{p.header}" (toString i)
      else .unsendable s!"the integer mirrored into Mcp-Param-{p.header} is outside ±(2^53−1)"
  | some (.obj _) | some (.arr _) =>
    .unsendable s!"the argument mirrored into Mcp-Param-{p.header} is not a string, integer or boolean"

/-- **Every integer `paramHeader` writes is in the safe range**
(http§schema-extension), for every argument document and annotation: an
integer outside it is never sent, it is `unsendable`. -/
theorem paramHeader_integer_safe (args : JsonValue) (p : HeaderParam) (n : Decimal) (i : Int)
    (hv : p.path.foldl (fun j k => j.bind (·.lookup k)) (some args) = some (.num n))
    (hi : integerValue n = some i) :
    (∃ name, paramHeader args p = .send name (toString i)) ↔ safeInteger i = true := by
  simp only [paramHeader, hv, hi]
  split <;> simp_all

/-- The two edges, and one past each. -/
theorem safeInteger_edges :
    safeInteger (2 ^ 53 - 1) = true ∧ safeInteger (-(2 ^ 53 - 1)) = true
      ∧ safeInteger (2 ^ 53) = false ∧ safeInteger (-(2 ^ 53)) = false := by decide

/-- The headers of a call: every `send`, or the first reason it cannot be sent. -/
def paramHeaders (args : JsonValue) (ps : List HeaderParam) : Except String (List (String × String)) :=
  ps.foldlM (init := []) fun acc p =>
    match paramHeader args p with
    | .send n v => pure (acc ++ [(n, v)])
    | .omit => pure acc
    | .unsendable why => throw why

/-! ## Server-Sent Events, read side (for the client) -/

/-- The `data` of each event in a `text/event-stream` body, by the WHATWG
decoder in `formality-parse` (`Whatwg.EventStream.decode`, round trip
proved against the encoder the server side uses). Until 2026-10-15 this was a
second, hand-written SSE parser here — two parsers of one format, the
request-smuggling shape — which also dispatched an event the stream's end left
unterminated, where §9.2.6 discards it. `event`, `id` and `retry` carry no
meaning in MCP 2026-07-28 and are dropped here. -/
def parseSse (body : String) : List String :=
  (Whatwg.EventStream.decodeString body).map fun w => String.ofList w.data

/-! ## Validation -/

/-- The body field `Mcp-Name` mirrors: `params.name`, or `params.uri` for
`resources/read`. -/
def mirroredName (method : String) (params : Option JsonValue) : Option String :=
  let str? (p : JsonValue) (k : String) : Option String :=
    match p.lookup k with
    | some (.str v) => some v
    | _ => none
  match Method.parse method, params with
  | some .toolsCall, some p | some .promptsGet, some p => str? p "name"
  | some .resourcesRead, some p => str? p "uri"
  | _, _ => none

def needsName (method : String) : Bool :=
  match Method.parse method with
  | some .toolsCall | some .promptsGet | some .resourcesRead => true
  | _ => false

/-- A header validator: given the headers and the decoded request, either
admit it or name the mismatch. Abstracted so the theorems can compare the real
one against a plausible wrong one. -/
abbrev HeaderCheck := HttpRequest → Request → Option String

/-- The real check. Every REQUIRED header present and well-formed, and each
equal to what the body says. A version header that disagrees with `_meta` is a
mismatch only when `_meta` is readable: when it is not, `serve` reports the
body as malformed (`-32602`), which is the more specific error. -/
def versionCheck (r : Request) (v : String) : Option String :=
  match RequestMeta.decode r.params with
  | .ok rm => if rm.protocolVersion != v then
      some s!"MCP-Protocol-Version header '{v}' does not match _meta '{rm.protocolVersion}'"
    else none
  | .error _ => none

def checkHeaders : HeaderCheck := fun h r =>
  match h.protocolVersion, h.mcpMethod with
  | .absent, _ => some "missing MCP-Protocol-Version header"
  | .invalid, _ => some "MCP-Protocol-Version header repeated or malformed"
  | _, .absent => some "missing Mcp-Method header"
  | _, .invalid => some "Mcp-Method header repeated or malformed"
  | .value v, .value m =>
    if m != r.method then some s!"Mcp-Method header '{m}' does not match body method '{r.method}'"
    else if needsName r.method then
      match h.mcpName with
      | .absent => some "missing Mcp-Name header"
      | .invalid => some "Mcp-Name header repeated or malformed"
      | .value raw =>
        match decodeValue raw with
        | none => some "Mcp-Name header contains invalid characters"
        | some n =>
          if some n != mirroredName r.method r.params then
            some s!"Mcp-Name header value '{n}' does not match the body"
          else versionCheck r v
    else versionCheck r v

/-! ## Two eras on one endpoint (2026-11-07)

The endpoint speaks the stateless 2026-07-28 revision, and — so that
claude.ai's connector and Claude Code's v1 runtime can reach it — the
handshake-era revisions too (`Legacy.versions`: 2025-11-25, 2025-06-18,
2025-03-26). Not by a second server: by `Mcp.Legacy`'s **lift**, the one
already used over stdio. A handshake-era request is rewritten into a
2026-07-28 request and handed to the SAME `serve`; only `initialize`, `ping`
and `server/discover` are answered by the front itself (`Legacy.step`).

**Which era a request is in** (`eraOf`), read from the request alone:

* `MCP-Protocol-Version: v` with `v` a handshake-era revision → that era.
  (A 2025-06-18+ client sends the header on every request after
  `initialize`, with the negotiated revision.)
* any other `MCP-Protocol-Version` value, or a repeated/malformed one → the
  2026-07-28 path, which refuses what it does not speak exactly as before.
* no header, and the body's `_meta` names no protocol version → the
  handshake era, revision 2025-03-26: `initialize` itself (sent before any
  version is agreed), and a 2025-03-26 client, which never sends the header.
  "If the server does not receive an `MCP-Protocol-Version` header, and has
  no other way to identify the version … the server SHOULD assume protocol
  version 2025-03-26" (2025-06-18, Transports §Protocol Version Header).
* no header, but `_meta` names a version → the 2026-07-28 path, which
  refuses it `-32020` exactly as before. A modern client cannot fall into
  the old era by forgetting the header.

**Sessions: none.** "A server using the Streamable HTTP transport MAY assign
a session ID at initialization time" (2025-03-26 … 2025-11-25): MAY, and this
server does not. No `Mcp-Session-Id` is sent, so a conforming client sends
none back, and nothing here reads one (it is not among the route's declared
reads). The cost, stated: the handshake's state cannot be held across POSTs,
so a request is answered as if `initialize` had happened, at the revision its
header names, with no `clientInfo` and no client capabilities. That is what
every stateless handshake-era server does (the Python SDK's
`stateless_http`). The rule "requests other than `ping` before `initialize`
are refused" is therefore enforced over stdio (`Legacy.step` from `.fresh`)
and NOT over HTTP — not provable without sessions, and not hidden.

**Headers.** A handshake-era client sends no `Mcp-Method`/`Mcp-Name`, so they
are not required in that era. But when one IS present it must agree with the
body (`legacyCheckHeaders`): a load balancer routing on `Mcp-Name` is fooled
by a disagreeing header whatever revision the body speaks. So
`RefusesNameMismatch` (`Mcp.Theory`) holds of the endpoint in both eras.

**Status codes in the old era.** A JSON-RPC error answering a well-formed
request goes out with `200`: the handshake-era clients (the TypeScript SDK's
`StreamableHTTPClientTransport`) do not read the body of a non-2xx answer, so
a `404` for an unserved `prompts/list` would surface as a transport failure,
not as the `-32601` it is. Authorization refusals keep `401`/`403` and their
challenge (`legacyStatus_refusal`): that status is what starts the client's
OAuth flow. Malformed messages (not JSON, not JSON-RPC) stay `400`.

**What is shared, by construction.** Origin first, the JSON parser, and the
authorization guard — which runs in the Ndugueo route before this function is
reached, and whose server value this endpoint needs in order to answer
anything, `initialize` included (`McpHttp`). -/

/-- Which revision family a request belongs to. -/
inductive Era where
  /-- 2026-07-28: stateless, header-mirrored. -/
  | modern
  /-- A handshake-era revision, one of `Legacy.versions` (`eraOf_legacy_mem`). -/
  | legacy (version : String)
  deriving DecidableEq

/-- Does the request's `_meta` name a protocol version (the 2026-07-28 shape)? -/
def declaresModernVersion (params : Option JsonValue) : Bool :=
  match params with
  | some (.obj kvs) =>
    match Json.member? kvs MetaKey.field with
    | some (.obj m) => (Json.member? m MetaKey.protocolVersion).isSome
    | _ => false
  | _ => false

/-- The era of a request, from its version header and its body (see above). -/
def eraOf (h : HttpRequest) (r : Request) : Era :=
  match h.protocolVersion with
  | .value v => if Legacy.versions.contains v then .legacy v else .modern
  | .invalid => .modern
  | .absent => if declaresModernVersion r.params then .modern else .legacy Legacy.assumedVersion

/-- **A request is put in the old era only at a revision this front speaks.** -/
theorem eraOf_legacy_mem (h : HttpRequest) (r : Request) (v : String)
    (he : eraOf h r = .legacy v) : v ∈ Legacy.versions := by
  unfold eraOf at he
  split at he
  · split at he
    · cases he; simpa using ‹Legacy.versions.contains _ = true›
    · cases he
  · cases he
  · split at he
    · cases he
    · cases he; decide

/-- **The 2026-07-28 header is never read as the old era**, so every refusal
the modern path makes of a modern request is unchanged. -/
theorem eraOf_modern_header (h : HttpRequest) (r : Request)
    (hv : h.protocolVersion = .value protocolVersion) : eraOf h r = .modern := by
  simp [eraOf, hv, Legacy.versions, protocolVersion]

/-- A request whose `_meta` names a version is never put in the old era by
the absence of the header: it meets the modern path's `-32020`. -/
theorem eraOf_absent_modern (h : HttpRequest) (r : Request)
    (hv : h.protocolVersion = .absent) (hm : declaresModernVersion r.params = true) :
    eraOf h r = .modern := by
  simp [eraOf, hv, hm]

/-- The old era's header rule: `Mcp-Method` and `Mcp-Name` are optional, and
each, when present, must agree with the body exactly as in the modern era. -/
def legacyCheckHeaders : HeaderCheck := fun h r =>
  let nameCheck : Option String :=
    match h.mcpName with
    | .absent => none
    | .invalid => some "Mcp-Name header repeated or malformed"
    | .value raw =>
      match decodeValue raw with
      | none => some "Mcp-Name header contains invalid characters"
      | some n =>
        if needsName r.method && some n != mirroredName r.method r.params then
          some s!"Mcp-Name header value '{n}' does not match the body"
        else none
  match h.mcpMethod with
  | .absent => nameCheck
  | .invalid => some "Mcp-Method header repeated or malformed"
  | .value m => if m != r.method then
      some s!"Mcp-Method header '{m}' does not match body method '{r.method}'"
    else nameCheck

/-! ## Status codes -/

def statusOfError : ErrorCode → Nat
  | .methodNotFound => 404
  | .internalError => 500
  | _ => 400

def statusOf : Body → Nat
  | .error (.unauthorized (.insufficient _ _)) => 403
  | .error (.unauthorized (.invalidGrant _)) => 401
  | .error (.unauthorized (.userAuthentication _ _ _)) => 401
  | .error e => statusOfError e.code
  | _ => 200

/-- The refusal a reply carries, for the challenge. -/
def refusalOf : Body → Option AuthzRefusal
  | .error (.unauthorized r) => some r
  | _ => none

/-- The old era's status: `200` for every answer to a well-formed request,
except an authorization refusal, which keeps its `401`/`403`. -/
def legacyStatus (b : Body) : Nat :=
  if (refusalOf b).isSome then statusOf b else 200

theorem legacyStatus_refusal (b : Body) (r : AuthzRefusal) (h : refusalOf b = some r) :
    legacyStatus b = statusOf b := by
  simp [legacyStatus, h]

/-! ## The endpoint -/

def errorResponse (status : Nat) (id : Option RequestId) (e : McpError) : HttpResponse :=
  { status, body := .json (encodeError id e) }

/-- What the transport decides about a POST before any handler runs: answer
it now (a refusal, `202` for a notification, or the old era's `initialize`
and `ping`), or dispatch this request to `serve`, in this era.

**One function, used by both deliveries.** The buffered endpoint
(`handleParsed`, `handle`) and the live one (`McpHttp`, which streams
notifications as they happen) both admit through this, so the origin policy,
the header/body agreement and the status codes cannot differ between them
(`handleWith_admits`). Every theorem below about `handleParsed` refusing a
request is therefore a theorem about the live path's admission too. -/
inductive Admission where
  | answer (r : HttpResponse)
  | dispatch (r : Request) (era : Era)

/-- What the handshake-era front says over HTTP: `Legacy.step` from an open
connection at revision `v` (no session holds the handshake; see above). The
`experimental` capabilities advertised are the server's own
(`Server.handshakeExperimental`): a server mounted with a `GET` stream
(`McpHttp.Push`) carries `claude/channel`; one without carries none, and its
`GET` is `405`. -/
def admitLegacy {m : Type → Type u} (s : Server m) (v : String) (r : Request) : Admission :=
  match (Legacy.step s {} (.open v none true) (.request r)).2 with
  | .dispatch r' => .dispatch r' (.legacy v)
  | .answer [j] => .answer { status := 200, body := .json j }
  | .answer js => .answer { status := 200, body := .sse js }
  | .ready | .nothing => .answer { status := 202, body := .empty }

/-- Admission of a body that has already been parsed. -/
def admitParsed {m : Type → Type u} (check : HeaderCheck) (s : Server m) (h : HttpRequest) (j : Message) :
    Admission :=
  match decodeIncoming j with
  | .notification _ _ => .answer { status := 202, body := .empty }
  | .ignored why => .answer (errorResponse 400 none (.invalidRequest why))
  | .invalid id e => .answer (errorResponse 400 id e)
  | .request r =>
    match eraOf h r with
    | .modern =>
      match check h r with
      | some why => .answer (errorResponse 400 (some r.id) (.headerMismatch why))
      | none => .dispatch r .modern
    | .legacy v =>
      match legacyCheckHeaders h r with
      | some why => .answer (errorResponse 400 (some r.id) (.headerMismatch why))
      | none => admitLegacy s v r

/-- Admission of a raw POST: origin, then JSON, then `admitParsed`. -/
def admit {m : Type → Type u} (check : HeaderCheck) (s : Server m) (policy : OriginPolicy) (h : HttpRequest) :
    Admission :=
  if !policy.admits h.origin then
    .answer (errorResponse 403 none (.invalidRequest "Origin not allowed"))
  else
    match JsonValue.Bounded.parse h.body with
    | .error _ => .answer (errorResponse 400 none (.parse "the body is not valid JSON"))
    | .ok j => admitParsed check s h j

/-- **http§security-endpoint at the unguarded endpoint: a refused `Origin` is
`403`, before anything else is read** — for every header check, server, and
request: no JSON is parsed and no header is compared, whatever the body and
the other fields hold. Over `admit`'s output, which both deliveries are built
from (`handleWith_admits`). The guarded routes put the same check before
their guard, as their screen (`McpHttp.originScreen`). -/
theorem admit_origin {m : Type → Type u} (check : HeaderCheck) (s : Server m) (policy : OriginPolicy)
    (h : HttpRequest) (hr : policy.admits h.origin = false) :
    admit check s policy h = .answer (errorResponse 403 none (.invalidRequest "Origin not allowed")) := by
  simp [admit, hr]

/-- A dispatched request's reply as one HTTP response: JSON when the reply
carries no notifications, otherwise a (finite) event stream of them and the
response. -/
def replyResponse (info : Implementation) (reply : Reply) : HttpResponse :=
  let msgs := encodeReply info reply
  let body := if reply.notifications.isEmpty then
      .json (msgs.getLastD (encodeBody info reply.id reply.body))
    else .sse msgs
  { status := statusOf reply.body, body, refusal := refusalOf reply.body }

/-- A reply, as the era's client reads it: the same messages, the same
refusal; only the status of a non-refusal error differs (`legacyStatus`). -/
def Era.respond (e : Era) (info : Implementation) (reply : Reply) : HttpResponse :=
  match e with
  | .modern => replyResponse info reply
  | .legacy _ => { replyResponse info reply with status := legacyStatus reply.body }

/-- Both eras put the same messages on the wire and carry the same refusal
(so `McpHttp.replyAt` adds the same challenge). -/
theorem Era.respond_same (e : Era) (info : Implementation) (reply : Reply) :
    (e.respond info reply).body = (replyResponse info reply).body ∧
      (e.respond info reply).refusal = (replyResponse info reply).refusal := by
  cases e <;> exact ⟨rfl, rfl⟩

/-- **An authorization refusal has the same status in both eras.** -/
theorem Era.respond_refusal_status (e : Era) (info : Implementation) (reply : Reply)
    (r : AuthzRefusal) (h : refusalOf reply.body = some r) :
    (e.respond info reply).status = statusOf reply.body := by
  cases e
  · rfl
  · exact legacyStatus_refusal _ r h

/-- Handle one POST whose body has already been parsed. Separated from
`handle` so the theorems need not run the JSON parser in the kernel. -/
def handleParsed {m : Type → Type u} [Monad m] (check : HeaderCheck) (s : Server m)
    (now : Nat) (fresh : s.Fresh) (scope : Scope m) (h : HttpRequest)
    (j : Message) : m HttpResponse :=
  match admitParsed check s h j with
  | .answer a => pure a
  | .dispatch r e => serve s now fresh scope r >>= fun reply => pure (e.respond s.info reply)

def handleWith {m : Type → Type u} [Monad m] (check : HeaderCheck) (s : Server m)
    (policy : OriginPolicy) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (h : HttpRequest) :
    m HttpResponse :=
  if !policy.admits h.origin then
    pure (errorResponse 403 none (.invalidRequest "Origin not allowed"))
  else
    match JsonValue.Bounded.parse h.body with
    | .error _ => pure (errorResponse 400 none (.parse "the body is not valid JSON"))
    | .ok j => handleParsed check s now fresh scope h j

/-- **The buffered endpoint is `admit` followed by `serve`**: the admission the
live path uses (`McpHttp`) is literally the one these theorems are about. -/
theorem handleWith_admits {m : Type → Type u} [Monad m] (check : HeaderCheck) (s : Server m)
    (policy : OriginPolicy) (now : Nat) (fresh : s.Fresh) (scope : Scope m)
    (h : HttpRequest) :
    handleWith check s policy now fresh scope h =
      match admit check s policy h with
      | .answer a => pure a
      | .dispatch r e => serve s now fresh scope r >>= fun reply => pure (e.respond s.info reply) := by
  unfold handleWith admit
  split
  · rfl
  · split
    · rfl
    · rfl

/-- **The endpoint.** -/
def handle {m : Type → Type u} [Monad m] (s : Server m) (policy : OriginPolicy) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (h : HttpRequest) :
    m HttpResponse :=
  handleWith checkHeaders s policy now fresh scope h

/-! ## Rendering -/

/-- Every MCP message on an event stream is an `event: message`. (Here, beside
the renderer, since 2026-11-15; `McpHttp`'s live streams name it too.) -/
def messageEvent : Whatwg.EventStream.EventName :=
  { chars := ['m', 'e', 's', 's', 'a', 'g', 'e'] }

/-- The event-stream frame of one framed message: an `event: message` whose
data is the line. -/
def sseFrameOf (line : String) : Whatwg.EventStream.Frame :=
  .event { name := some messageEvent, data := line.toList }

/-- A stream of already-framed messages, by formality-event-stream's encoder —
the one whose output no payload can forge an event through
(`Whatwg.EventStream.encoderSpec`) and whose round trip is proved
(`Whatwg.EventStream.decode_encode`). -/
def renderLines (lines : List String) : String :=
  Whatwg.EventStream.encodeString (lines.map sseFrameOf)

/-- **One SSE event per message**, each a framed message (`frame`).

Until 2026-11-15 this interpolated `event: message\ndata: {l}\n\n`
by hand: a second SSE encoder in the stack beside formality-event-stream's,
correct only because `frame` then happened to refuse a newline. The output is
byte-for-byte what it was (one `data:` line per message, as
`Whatwg.EventStream.Event.fieldLines` writes for a payload with no line
break), and the round trip with `parseSse` is a theorem
(`parseSse_renderSse`) rather than a test.

Every message frames — a `Message` is within the printer's budget by its type
and the printer writes no line break (`Mcp.frame_no_eol`) — so there is no
refusal to answer and nothing to leave out: the `frameOrError` stand-in this
function used to map over is gone with the `Option` it answered. -/
def renderSse (events : List Message) : String :=
  renderLines (events.map frame)

/-! ### The SSE round trip -/

/-- The events of a rendered line list: one `event: message` per line. -/
theorem events_map_sseFrameOf (ls : List String) :
    Whatwg.EventStream.events (ls.map sseFrameOf) =
      ls.map fun l => { name := some messageEvent, data := l.toList } := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact congrArg (_ :: ·) ih

/-- **Lines without a line break survive the stream exactly.** The precondition
is the honest one: a line with a CR or LF in it would be split into several
`data:` lines and come back with its breaks normalised to LF
(`Whatwg.EventStream.normalize`) — never forged into a second event, but not
the same string. `frame` never produces such a line (`frame_no_eol`). -/
theorem parseSse_renderLines (ls : List String)
    (h : ∀ l ∈ ls, '\r' ∉ l.toList) :
    parseSse (renderLines ls) = ls := by
  simp only [parseSse, renderLines, Whatwg.EventStream.encodeString,
    Whatwg.EventStream.decodeString, String.toList_ofList, Whatwg.EventStream.decode_encode]
  rw [events_map_sseFrameOf, List.map_map, List.map_map]
  conv => rhs; rw [← List.map_id ls]
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp_apply, Whatwg.EventStream.Event.wire,
    Whatwg.EventStream.normalize_of_noCr _ (h l hl), String.ofList_toList, id]

/-- **What a client reads from a rendered stream is one event per message, in
order** — each message's own line, for every list of messages. No message is
lost: a stream has as many events as the reply has messages
(`parseSse_renderSse_length`). -/
theorem parseSse_renderSse (events : List Message) :
    parseSse (renderSse events) = events.map frame := by
  apply parseSse_renderLines
  intro l hl
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
  exact (frame_no_eol j).2

theorem parseSse_renderSse_length (events : List Message) :
    (parseSse (renderSse events)).length = events.length := by
  rw [parseSse_renderSse, List.length_map]

/-- **The stream and the JSON body agree on the response**: for every reply,
the last event a client reads from the stream is the line `McpHttp.bodyContent`
sends as the body when the reply goes as JSON. Both are `Mcp.frame` of the same
message, so there is no second answer to give. -/
theorem renderSse_response (info : Implementation) (r : Reply) :
    (parseSse (renderSse (encodeReply info r))).getLast? =
      some (frame (encodeBody info r.id r.body)) := by
  rw [parseSse_renderSse, encodeReply, List.map_append, List.getLast?_append]
  simp

/-! ### The property has teeth

`Formality.Spec` over **line renderers**: a renderer is faithful when a
conforming reader (`parseSse`, the WHATWG decoder) gets back exactly the lines
it was given. The counter is the renderer that separates events with a blank
line instead of terminating each one — `"\n\n".intercalate` over the events,
which looks the same in every log until the last event: WHATWG HTML §9.2.6
discards an event the end of the stream leaves undispatched, so the stream's
final message — in MCP, the *response*, after its notifications — never
arrives. The client sees notifications and then nothing. -/

/-- A line renderer is faithful: every list of break-free lines comes back. -/
def SseFaithful (render : List String → String) : Prop :=
  ∀ ls : List String, (∀ l ∈ ls, '\r' ∉ l.toList) → parseSse (render ls) = ls

/-- The separator renderer: events joined by a blank line, the last one left
unterminated. Over characters, so its refutation is a kernel computation. -/
def separatedLines (ls : List String) : String :=
  String.ofList (['\n', '\n'].intercalate (ls.map fun l =>
    Whatwg.EventStream.fieldLine Whatwg.EventStream.eventField messageEvent.chars ++ ['\n'] ++
      Whatwg.EventStream.fieldLine Whatwg.EventStream.dataField l.toList))

theorem separatedLines_drops_last :
    parseSse (separatedLines [String.ofList []]) = [] := by
  simp only [parseSse, separatedLines, Whatwg.EventStream.decodeString, String.toList_ofList,
    List.map_cons, List.map_nil]
  have : Whatwg.EventStream.decode
      (['\n', '\n'].intercalate
        [Whatwg.EventStream.fieldLine Whatwg.EventStream.eventField messageEvent.chars ++ ['\n'] ++
          Whatwg.EventStream.fieldLine Whatwg.EventStream.dataField []]) = [] := by
    decide
  rw [this]; rfl

def renderLinesSpec : Formality.Spec (List String → String) where
  prop := SseFaithful
  impl := renderLines
  satisfies := parseSse_renderLines
  counter := separatedLines
  rejects := fun h => by
    have := h [String.ofList []] (by simp)
    rw [separatedLines_drops_last] at this
    cases this

/-! ### No message is lost, structurally

`CarriesEach` was the `Formality.Spec` over message renderers: its counter was
the renderer that dropped a message `frame` refused, refuted on a value nested
one level deeper than the printer's budget. There is no such value now: a
message is a `Mcp.Message` (`JsonValue.Bounded 512`), so `renderSse` takes
`List Message` and has nothing to filter, and `parseSse_renderSse` states the
carrying property unconditionally. The defect is unrepresentable, not ruled
out by a Spec. -/

end Mcp.Http
